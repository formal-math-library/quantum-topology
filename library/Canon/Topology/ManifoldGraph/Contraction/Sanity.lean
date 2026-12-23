import Canon.Topology.ManifoldGraph.Contraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.Instances.Real

open Set
open scoped Manifold ContDiff

namespace ContractionSanity

/-- The empty labeled graph in `ℝ`. -/
def emptyℝ :
    LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Unit → Unit) ∅ (fun _ => ()) where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 0
  edge := Fin.elim0
  loop := Fin.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop i := i.elim0
  mfderiv_loop_ne_zero i := i.elim0
  periodic_loop i := i.elim0
  edge_end_mem i := i.elim0
  cell_notMem := by rintro (c | c) <;> exact c.elim0
  cell_inj := by rintro (c | c) <;> exact c.elim0
  valence_ne_two := by simp
  valence_ext := by simp
  label c := Sum.elim (fun i => i.elim0) (fun i => i.elim0) c
  involutive _ := rfl
  label_not c := by rcases c with i | i <;> exact i.elim0
  ext_eq := empty_inter _
  label_outward i := i.elim0

/-- The graph in `ℝ` with the single vertex `0` and no edges. -/
def pointℝ :
    LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Unit → Unit) ∅ (fun _ => ()) where
  V := {0}
  finite_V := toFinite _
  nE := 0
  nC := 0
  edge := Fin.elim0
  loop := Fin.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop i := i.elim0
  mfderiv_loop_ne_zero i := i.elim0
  periodic_loop i := i.elim0
  edge_end_mem i := i.elim0
  cell_notMem := by rintro (c | c) <;> exact c.elim0
  cell_inj := by rintro (c | c) <;> exact c.elim0
  valence_ne_two _ _ := by
    rw [Nat.card_eq_zero.2 (.inl ⟨fun p => p.1.1.elim0⟩)]
    decide
  valence_ext _ _ hv := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
    exact hv.elim
  label c := Sum.elim (fun i => i.elim0) (fun i => i.elim0) c
  involutive _ := rfl
  label_not c := by rcases c with i | i <;> exact i.elim0
  ext_eq := by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]
  label_outward i := i.elim0

/-- The empty graph has empty support. -/
private theorem support_emptyℝ : emptyℝ.support = ∅ := by
  simp [ManifoldGraph.support, emptyℝ]

/-- The empty graph in `ℝ` contracted (along the identity, no glued points) with the empty graph
is the empty graph. -/
theorem isContraction_emptyℝ : emptyℝ.IsContraction id emptyℝ emptyℝ where
  isSmoothEmbedding := Manifold.IsSmoothEmbedding.id
  support_inter_range := by rw [support_emptyℝ, empty_inter, image_empty]
  glued_mem _ h := h.elim
  support_eq := by rw [support_emptyℝ, image_empty, union_empty]
  V_eq := by
    show (∅ : Set ℝ) = (id '' ∅ ∪ ∅) \ id '' ∅
    simp
  map_cell c := by rcases c with i | i <;> exact i.elim0
  map_cell' c := by rcases c with i | i <;> exact i.elim0

/-- A graph `Γ'` meeting `ι(M)` away from the glued points has no contraction: the point `0 ∈ ℝ`
cannot be contracted along the identity with any graph without external vertices. -/
theorem not_isContraction_pointℝ
    (Γ Γ'' : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℝ) ℝ (id : Unit → Unit) ∅ (fun _ => ())) :
    ¬ Γ.IsContraction id pointℝ Γ'' := fun h => by
  have h0 : (0 : ℝ) ∈ pointℝ.support ∩ range id :=
    ⟨mem_union_left _ (mem_singleton (0 : ℝ)), 0, rfl⟩
  rw [h.support_inter_range, image_empty] at h0
  exact h0

/-- Each glued point `ι(x)`, `x ∈ A`, becomes an interior point of the contraction: it lies on
`Γ''` but is not a vertex of `Γ''`. -/
theorem IsContraction.mem_support_diff_V {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] {Λ : Type*} {τ : Λ → Λ} {A : Set M} {β : M → Λ}
    {B' : Set N} {β' : N → Λ} {ι : M → N} {Γ : LabeledManifoldGraph.WithBoundary I M τ A β}
    {Γ' Γ'' : LabeledManifoldGraph.WithBoundary J N τ B' β'} (h : Γ.IsContraction ι Γ' Γ'')
    {x : M} (hx : x ∈ A) : ι x ∈ Γ''.support \ Γ''.V := by
  refine ⟨?_, fun hV => ?_⟩
  · rw [h.support_eq]
    have hxV : x ∈ Γ.V := by
      rw [← Γ.ext_eq] at hx
      exact hx.1
    exact mem_union_left _ ⟨x, mem_union_left _ hxV, rfl⟩
  · rw [h.V_eq] at hV
    exact hV.2 ⟨x, hx, rfl⟩

/-- The identity isotopy of a graph, fixing every point. -/
def isotopyRefl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (Γ : ManifoldGraph I M) : Γ.Isotopy Γ where
  toFun _ := Homeomorph.refl M
  continuous_uncurry := (Homeomorph.refl M).continuous.comp continuous_snd
  toFun_zero := rfl
  fix_boundary _ _ _ := rfl
  image_V := by simp
  σ := Equiv.refl _
  rev _ := false
  reparam _ := ⟨id, strictMonoOn_id, by simp, fun _ _ => rfl⟩

/-- The linear contraction in `ℝ` keeps coefficients: `⟨2·[∅], ∅⟩ = 2·[∅]` along the identity. -/
theorem isLinearContraction_emptyℝ :
    LabeledManifoldGraph.IsLinearContraction id (Finsupp.single (Quot.mk _ emptyℝ) (2 : ℤ))
      emptyℝ (Finsupp.single (Quot.mk _ emptyℝ) 2) :=
  ⟨fun _ => Quot.mk _ emptyℝ, fun _ hc => ⟨emptyℝ, emptyℝ, emptyℝ,
    (Finset.mem_singleton.1 (Finsupp.support_single_subset hc)).symm, rfl,
    ⟨isotopyRefl _, fun _ _ _ => rfl, fun e => by rcases e with i | i <;> exact i.elim0⟩,
    isContraction_emptyℝ⟩, by rw [Finsupp.mapDomain_single]⟩

/-- A linear graph with a summand that has no contraction has no linear contraction, whatever
the proposed value: `⟨2·[∅], point⟩` along the identity of `ℝ` is undefined (an isotopy fixing
`ι(M) = ℝ` leaves the point where it is). -/
theorem not_isLinearContraction_pointℝ
    (Y : LabeledManifoldGraph.LinearManifoldGraph 𝓘(ℝ, ℝ) ℝ (id : Unit → Unit) ℤ ∅ fun _ => ()) :
    ¬ LabeledManifoldGraph.IsLinearContraction id (Finsupp.single (Quot.mk _ emptyℝ) (2 : ℤ))
      pointℝ Y := by
  rintro ⟨ρ, hρ, -⟩
  obtain ⟨T, T', T'', -, -, ⟨h, hfix, -⟩, hT⟩ := hρ (Quot.mk _ emptyℝ) (by simp)
  have h0 : (0 : ℝ) ∈ T'.support ∩ range id := by
    refine ⟨mem_union_left _ ?_, 0, rfl⟩
    rw [← h.image_V]
    exact ⟨0, mem_singleton 0, hfix 1 0 ⟨0, rfl⟩⟩
  rw [hT.support_inter_range, image_empty] at h0
  exact h0

noncomputable section HalfLine

/-- The line `ℝ¹`, model of both manifolds. -/
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- The closed half-line `[0, ∞)`. -/
abbrev HS := EuclideanHalfSpace 1

/-- The unit vector of `ℝ¹`. -/
def u : E1 := EuclideanSpace.single 0 1

/-- The coordinate of `u`. -/
@[simp] private theorem u_apply : u 0 = 1 := by simp [u]

/-- `u ≠ 0`. -/
@[simp] private theorem u_ne_zero : u ≠ 0 := fun h => by simpa using congrArg (fun y : E1 => y 0) h

/-- Every point of `ℝ¹` is a multiple of `u`. -/
private theorem eq_smul_u (y : E1) : y = y 0 • u := by
  ext i
  fin_cases i
  simp

/-- `s • u` determines `s`. -/
@[simp] private theorem smul_u_inj {s t : ℝ} : s • u = t • u ↔ s = t :=
  ⟨fun h => by simpa using congrArg (fun y : E1 => y 0) h, fun h => h ▸ rfl⟩

/-- The inclusion `[0, ∞) → ℝ¹` is a smooth embedding. -/
private theorem isSmoothEmbedding_halfSpace :
    Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, E1) ∞ (𝓡∂ 1) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x => ?_,
    (𝓡∂ 1).isClosedEmbedding.isEmbedding⟩
  exact Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (𝓡∂ 1).continuousAt
    (.prodUnique _ _ _) (.refl _) (.refl _) (by simp) (by simp)
    (IsManifold.subset_maximalAtlas (by simp)) (IsManifold.subset_maximalAtlas (by simp))
    fun y hy => by
      have hy' : y ∈ range (𝓡∂ 1) := by simpa using hy
      simpa using (𝓡∂ 1).right_inv hy'

/-- The boundary of `[0, ∞)` is `{0}`. -/
private theorem mem_boundary_halfSpace (x : HS) : x ∈ (𝓡∂ 1).boundary HS ↔ x.val 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm, chartAt_self_eq]

/-- A one-edge graph with distinct ends has both ends `1`-valent. -/
private theorem card_ends {X : Type*} (f : ℝ → X) (h : f 0 ≠ f 1) {v : X} (hv : v = f 0 ∨ v = f 1) :
    Nat.card {p : Fin 1 × Bool // f (if p.2 then 1 else 0) = v} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  have key : ∀ c : Bool, f (if c then 1 else 0) = v → ∀ d : Bool,
      f (if d then 1 else 0) = v → c = d := by
    intro c hc d hd
    cases c <;> cases d
    · rfl
    · exact absurd (hc.trans hd.symm) h
    · exact absurd (hd.trans hc.symm) h
    · rfl
  rcases hv with rfl | rfl
  · exact ⟨⟨(0, false), rfl⟩, fun ⟨⟨_, c⟩, hc⟩ =>
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (key c hc false rfl))⟩
  · exact ⟨⟨(0, true), rfl⟩, fun ⟨⟨_, c⟩, hc⟩ =>
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (key c hc true rfl))⟩

/-- A path with nonzero velocity has nonzero derivative within `[0, 1]`. -/
private theorem fderivWithin_Icc_ne_zero {g : ℝ → E1} {c : E1} {t : ℝ} (hg : HasDerivAt g c t)
    (hc : c ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) : fderivWithin ℝ g (Icc 0 1) t ≠ 0 := by
  intro h
  have h1 := congrArg (fun L : ℝ →L[ℝ] E1 => L 1) h
  simp only [fderivWithin_derivWithin, zero_apply] at h1
  rw [hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h1
  exact hc h1

/-- The straight path `t ↦ (a + b t) • u`, `b ≠ 0`, is smooth with nonzero derivative. -/
private theorem hasDerivAt_line (a b t : ℝ) :
    HasDerivAt (fun t : ℝ => (a + b * t) • u) (b • u) t := by
  simpa using
    HasDerivAt.smul_const (HasDerivAt.const_add a (HasDerivAt.const_mul b (hasDerivAt_id t))) u

/-- The straight path is smooth. -/
private theorem contDiff_line (a b : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => (a + b * t) • u) := by
  fun_prop

/-- The straight path `t ↦ (a + b t) • u` in `ℝ¹`. -/
def line (a b t : ℝ) : E1 := (a + b * t) • u

/-- Membership in the image of a straight path. -/
private theorem mem_line_image {a b : ℝ} (y : E1) :
    y ∈ line a b '' Icc 0 1 ↔ ∃ t ∈ Icc (0 : ℝ) 1, a + b * t = y 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [line]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [eq_smul_u y, ← h]; rfl⟩

/-- A straight path with `b ≠ 0` is injective. -/
private theorem line_inj {a b s s' : ℝ} (hb : b ≠ 0) (h : line a b s = line a b s') : s = s' :=
  mul_left_cancel₀ hb (add_left_cancel (smul_u_inj.1 h))

/-- The straight edge `t ↦ (a + b t) • u`, `t ∈ [0, 1]`, in `ℝ¹` (no boundary vertices). -/
def lineGraph (a b : ℝ) (hb : b ≠ 0) :
    LabeledManifoldGraph.WithBoundary 𝓘(ℝ, E1) E1 (id : Unit → Unit) ∅ (fun _ => ()) where
  V := {line a b 0, line a b 1}
  finite_V := toFinite _
  nE := 1
  nC := 0
  edge _ := line a b
  loop := Fin.elim0
  contMDiffOn_edge _ := (contDiff_line a b).contMDiff.contMDiffOn
  mfderivWithin_edge_ne_zero _ t ht := by
    rw [mfderivWithin_eq_fderivWithin]
    exact fderivWithin_Icc_ne_zero (hasDerivAt_line a b t) (smul_ne_zero hb u_ne_zero) ht
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by cases b <;> simp
  cell_notMem := by
    rintro (_ | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      show line a b s ∉ ({line a b 0, line a b 1} : Set E1) ∪ 𝓘(ℝ, E1).boundary E1
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      rintro (h | h)
      · linarith [hs'.1, line_inj hb h]
      · linarith [hs'.2, line_inj hb (mem_singleton_iff.1 h)]
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · exact ⟨congrArg Sum.inl (Subsingleton.elim _ _), line_inj hb h⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rw [card_ends (line a b) (fun h => by simpa using line_inj hb h) hv]
    decide
  valence_ext v _ hv := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
    exact hv.elim
  label _ _ := ()
  involutive _ := rfl
  label_not _ _ := rfl
  ext_eq := by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]
  label_outward _ _ h := h.elim

/-- The support of a straight edge. -/
private theorem support_lineGraph {a b : ℝ} (hb : b ≠ 0) :
    (lineGraph a b hb).support = line a b '' Icc 0 1 := by
  have h : (⋃ c, (lineGraph a b hb).path c '' (lineGraph a b hb).dom c) = line a b '' Icc 0 1 := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨(_ | j), hy⟩
      · exact hy
      · exact j.elim0
    · intro hy
      exact ⟨.inl (0 : Fin 1), hy⟩
  rw [ManifoldGraph.support, h]
  apply union_eq_self_of_subset_left
  rintro _ (rfl | rfl)
  · exact ⟨0, by simp, rfl⟩
  · exact ⟨1, by simp, rfl⟩

/-- The edge of `Γ`, from `1` to `0` in `[0, ∞)`. -/
def γ (t : ℝ) : HS := (𝓡∂ 1).symm ((1 + -1 * t) • u)

/-- `γ t` in coordinates. -/
private theorem val_γ {t : ℝ} (ht : t ≤ 1) : (γ t).val = (1 + -1 * t) • u := by
  have : (1 + -1 * t) • u ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ ((1 + -1 * t) • u) 0
    simp
    linarith
  exact (𝓡∂ 1).right_inv this

/-- The ends of `γ` differ. -/
private theorem γ_zero_ne_one : γ 0 ≠ γ 1 := fun h => by
  have := congrArg Subtype.val h
  rw [val_γ zero_le_one, val_γ le_rfl, smul_u_inj] at this
  norm_num at this

/-- `γ` ends at `0`. -/
private theorem γ_one : γ 1 = 0 := Subtype.ext (by rw [val_γ le_rfl]; simp; rfl)

/-- `γ` is smooth on `[0, 1]`. -/
private theorem contMDiffOn_γ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ γ (Icc 0 1) :=
  ((𝓡∂ 1).contMDiffOn_symm).comp (contDiff_line 1 (-1)).contMDiff.contMDiffOn fun t ht => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ ((1 + -1 * t) • u) 0
    simp
    linarith [ht.2]

/-- The half-arc in `[0, ∞)` from the internal vertex `1` to the boundary vertex `0`. -/
def halfArcHS : LabeledManifoldGraph.WithBoundary (𝓡∂ 1) HS (id : Unit → Unit) {0}
    (fun _ => ()) where
  V := {γ 0, γ 1}
  finite_V := toFinite _
  nE := 1
  nC := 0
  edge _ := γ
  loop := Fin.elim0
  contMDiffOn_edge _ := contMDiffOn_γ
  mfderivWithin_edge_ne_zero _ t ht h0 := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) γ (Icc 0 1) t :=
      (contMDiffOn_γ t ht).mdifferentiableWithinAt (by simp)
    have hI : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, E1) (𝓡∂ 1) (γ t) :=
      (((𝓡∂ 1).contMDiff (n := ∞)) (γ t)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_mfderivWithin t hI hγ hu
    rw [h0, ContinuousLinearMap.comp_zero,
      mfderivWithin_congr (f₁ := (𝓡∂ 1) ∘ γ) (f := fun t : ℝ => (1 + -1 * t) • u)
        (fun s hs => val_γ hs.2)
        (val_γ ht.2), mfderivWithin_eq_fderivWithin] at hcomp
    exact fderivWithin_Icc_ne_zero (hasDerivAt_line 1 (-1) t) (by simp) ht hcomp
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by cases b <;> simp
  cell_notMem := by
    rintro (_ | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      show γ s ∉ ({γ 0, γ 1} : Set HS) ∪ (𝓡∂ 1).boundary HS
      rintro ((h | h) | h)
      · have := congrArg Subtype.val h
        rw [val_γ hs'.2.le, val_γ zero_le_one, smul_u_inj] at this
        linarith [hs'.1]
      · have := congrArg Subtype.val h
        rw [val_γ hs'.2.le, val_γ le_rfl, smul_u_inj] at this
        linarith [hs'.2]
      · rw [mem_boundary_halfSpace] at h
        have := congrArg (fun y : E1 => y 0) (val_γ hs'.2.le)
        simp only [PiLp.smul_apply, u_apply, smul_eq_mul, mul_one] at this
        linarith [hs'.2]
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · have hs1 : s ∈ Ioo (0 : ℝ) 1 := hs
      have hs2 : s' ∈ Ioo (0 : ℝ) 1 := hs'
      have := congrArg Subtype.val h
      change (γ s).val = (γ s').val at this
      rw [val_γ hs1.2.le, val_γ hs2.2.le, smul_u_inj] at this
      exact ⟨congrArg Sum.inl (Subsingleton.elim _ _), by linarith⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rw [card_ends γ γ_zero_ne_one hv]
    decide
  valence_ext v hv _ := card_ends γ γ_zero_ne_one hv
  label _ _ := ()
  involutive _ := rfl
  label_not _ _ := rfl
  ext_eq := by
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_boundary_halfSpace]
    constructor
    · rintro ⟨rfl | rfl, hb⟩
      · rw [val_γ zero_le_one] at hb
        simp at hb
      · exact γ_one
    · rintro rfl
      exact ⟨.inr γ_one.symm, rfl⟩
  label_outward _ _ _ := rfl

/-- The support of the half-arc in `[0, ∞)`. -/
private theorem support_halfArcHS : halfArcHS.support = γ '' Icc 0 1 := by
  have h : (⋃ c, halfArcHS.path c '' halfArcHS.dom c) = γ '' Icc 0 1 := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨(_ | j), hy⟩
      · exact hy
      · exact j.elim0
    · intro hy
      exact ⟨.inl (0 : Fin 1), hy⟩
  rw [ManifoldGraph.support, h]
  apply union_eq_self_of_subset_left
  rintro _ (rfl | rfl)
  · exact ⟨0, by simp, rfl⟩
  · exact ⟨1, by simp, rfl⟩

/-- `γ` through the inclusion `[0, ∞) → ℝ¹`. -/
private theorem ι_γ {t : ℝ} (ht : t ≤ 1) : (𝓡∂ 1) (γ t) = line 1 (-1) t := val_γ ht

/-- The half-arc `[-1, 0]` in `ℝ¹`, from the glued point `0` to `-1`. -/
def halfArcℝ := lineGraph 0 (-1) (by norm_num)

/-- The arc `[-1, 1]` in `ℝ¹`. -/
def arcℝ := lineGraph (-1) 2 (by norm_num)

/-- Sikora–Westbury's contraction (§1) in its manifold reading, on the smallest genuine gluing:
the half-arc `Γ` from `1` to the boundary vertex `0` of `[0, ∞)`, pushed into `ℝ¹` by the
inclusion `ι` and glued at `ι(0) = 0` to the half-arc `Γ' = [-1, 0]`, contracts to the arc
`Γ'' = [-1, 1]`: the glued vertex `0` is removed and the two edges run along the one edge of
`Γ''` (restated from `QT.Witnesses.Topology.ManifoldGraph.Contraction.isContraction_halfArc`).
False if the glued vertices were kept (`0` is not a vertex of `[-1, 1]`). -/
theorem isContraction_halfArcHS :
    halfArcHS.IsContraction (𝓡∂ 1) halfArcℝ arcℝ where
  isSmoothEmbedding := isSmoothEmbedding_halfSpace
  support_inter_range := by
    ext y
    rw [halfArcℝ, mem_inter_iff, support_lineGraph, mem_line_image,
      range_modelWithCornersEuclideanHalfSpace, image_singleton, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t, ht, h⟩, hy⟩
      rw [eq_smul_u y, ← h]
      have : t = 0 := by linarith [ht.1]
      subst this
      simp
      rfl
    · rintro rfl
      exact ⟨⟨0, by simp, by simp; rfl⟩, le_of_eq (by simp; rfl)⟩
  glued_mem x hx := by
    rw [mem_singleton_iff] at hx
    subst hx
    have h0 : (𝓡∂ 1) (0 : HS) = line 0 (-1) 0 := by simp [line]; rfl
    refine ⟨Or.inl h0, ?_⟩
    exact card_ends (line 0 (-1)) (fun h => by simpa using line_inj (by norm_num) h) (Or.inl h0)
  support_eq := by
    ext y
    rw [arcℝ, halfArcℝ, mem_union, support_lineGraph, support_lineGraph, support_halfArcHS,
      image_image, mem_line_image, mem_line_image,
      image_congr (fun t ht => ι_γ (t := t) ht.2), mem_line_image]
    constructor
    · rintro ⟨t, ht, h⟩
      rcases le_total 0 (y 0) with hy | hy
      · exact .inl ⟨1 - y 0, ⟨by linarith [ht.2], by linarith⟩, by ring⟩
      · exact .inr ⟨-y 0, ⟨by linarith, by linarith [ht.1]⟩, by ring⟩
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨(2 - t) / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [← h]; ring⟩
      · exact ⟨(1 - t) / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [← h]; ring⟩
  V_eq := by
    ext y
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, y = s • u := ⟨y 0, eq_smul_u y⟩
    have h0 : (𝓡∂ 1) (0 : HS) = line 0 1 0 := by simp [line]; rfl
    change s • u ∈ ({line (-1) 2 0, line (-1) 2 1} : Set E1) ↔
      s • u ∈ ((𝓡∂ 1) '' {γ 0, γ 1} ∪ {line 0 (-1) 0, line 0 (-1) 1}) \ (𝓡∂ 1) '' {0}
    rw [image_insert_eq, image_singleton, image_singleton, ι_γ zero_le_one, ι_γ le_rfl, h0]
    simp only [line, mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff, smul_u_inj]
    norm_num
    constructor
    · rintro (rfl | rfl) <;> norm_num
    · rintro ⟨((rfl | rfl) | rfl | rfl), h⟩ <;> norm_num at *
  map_cell := by
    rintro (i | j)
    · refine ⟨.inl (0 : Fin 1), true, fun t => 1 - t / 2, ?_, ?_, ?_, fun _ => rfl⟩
      · show StrictAntiOn (fun t : ℝ => 1 - t / 2) (Icc 0 1)
        exact fun a _ b _ hab => by dsimp only; linarith
      · show MapsTo (fun t : ℝ => 1 - t / 2) (Icc 0 1) (Icc 0 1)
        exact fun t ht => ⟨by dsimp only; linarith [ht.2], by dsimp only; linarith [ht.1]⟩
      · intro t ht
        have ht : t ∈ Icc (0 : ℝ) 1 := ht
        show (𝓡∂ 1) (γ t) = line (-1) 2 (1 - t / 2)
        rw [ι_γ ht.2, line, line, smul_u_inj]
        ring
    · exact j.elim0
  map_cell' := by
    rintro (i | j)
    · refine ⟨.inl (0 : Fin 1), true, fun t => (1 - t) / 2, ?_, ?_, ?_, fun _ => rfl⟩
      · show StrictAntiOn (fun t : ℝ => (1 - t) / 2) (Icc 0 1)
        exact fun a _ b _ hab => by dsimp only; linarith
      · show MapsTo (fun t : ℝ => (1 - t) / 2) (Icc 0 1) (Icc 0 1)
        exact fun t ht => ⟨by dsimp only; linarith [ht.2], by dsimp only; linarith [ht.1]⟩
      · intro t _
        show line 0 (-1) t = line (-1) 2 ((1 - t) / 2)
        rw [line, line, smul_u_inj]
        ring
    · exact j.elim0

end HalfLine

end ContractionSanity

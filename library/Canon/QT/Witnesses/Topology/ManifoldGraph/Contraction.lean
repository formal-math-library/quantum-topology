import Canon.Topology.ManifoldGraph.Contraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.Instances.Real


open Set
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Topology.ManifoldGraph.Contraction

abbrev E1 := EuclideanSpace ℝ (Fin 1)

abbrev HS := EuclideanHalfSpace 1

def u : E1 := EuclideanSpace.single 0 1

@[simp] theorem u_apply : u 0 = 1 := by simp [u]

@[simp] theorem u_ne_zero : u ≠ 0 := fun h => by simpa using congrArg (fun y : E1 => y 0) h

theorem eq_smul_u (y : E1) : y = y 0 • u := by
  ext i
  fin_cases i
  simp

@[simp] theorem smul_u_inj {s t : ℝ} : s • u = t • u ↔ s = t :=
  ⟨fun h => by simpa using congrArg (fun y : E1 => y 0) h, fun h => h ▸ rfl⟩

theorem isSmoothEmbedding_halfSpace : Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, E1) ∞ (𝓡∂ 1) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x => ?_,
    (𝓡∂ 1).isClosedEmbedding.isEmbedding⟩
  exact Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (𝓡∂ 1).continuousAt
    (.prodUnique _ _ _) (.refl _) (.refl _) (by simp) (by simp)
    (IsManifold.subset_maximalAtlas (by simp)) (IsManifold.subset_maximalAtlas (by simp))
    fun y hy => by
      have hy' : y ∈ range (𝓡∂ 1) := by simpa using hy
      simpa using (𝓡∂ 1).right_inv hy'

theorem mem_boundary_halfSpace (x : HS) : x ∈ (𝓡∂ 1).boundary HS ↔ x.val 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm, chartAt_self_eq]

theorem card_ends {X : Type*} (f : ℝ → X) (h : f 0 ≠ f 1) {v : X} (hv : v = f 0 ∨ v = f 1) :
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

theorem fderivWithin_ne_zero {g : ℝ → E1} {c : E1} {t : ℝ} (hg : HasDerivAt g c t)
    (hc : c ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) : fderivWithin ℝ g (Icc 0 1) t ≠ 0 := by
  intro h
  have h1 := congrArg (fun L : ℝ →L[ℝ] E1 => L 1) h
  simp only [fderivWithin_derivWithin, zero_apply] at h1
  rw [hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h1
  exact hc h1

theorem hasDerivAt_line (a b t : ℝ) : HasDerivAt (fun t : ℝ => (a + b * t) • u) (b • u) t := by
  simpa using
    HasDerivAt.smul_const (HasDerivAt.const_add a (HasDerivAt.const_mul b (hasDerivAt_id t))) u

theorem contDiff_line (a b : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => (a + b * t) • u) := by
  fun_prop

def line (a b t : ℝ) : E1 := (a + b * t) • u

theorem mem_line_image {a b : ℝ} (y : E1) :
    y ∈ line a b '' Icc 0 1 ↔ ∃ t ∈ Icc (0 : ℝ) 1, a + b * t = y 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [line]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [eq_smul_u y, ← h]; rfl⟩

theorem line_inj {a b s s' : ℝ} (hb : b ≠ 0) (h : line a b s = line a b s') : s = s' :=
  mul_left_cancel₀ hb (add_left_cancel (smul_u_inj.1 h))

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
    exact fderivWithin_ne_zero (hasDerivAt_line a b t) (smul_ne_zero hb u_ne_zero) ht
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

theorem support_lineGraph {a b : ℝ} (hb : b ≠ 0) :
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


def γ (t : ℝ) : HS := (𝓡∂ 1).symm ((1 + -1 * t) • u)

theorem val_γ {t : ℝ} (ht : t ≤ 1) : (γ t).val = (1 + -1 * t) • u := by
  have : (1 + -1 * t) • u ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ ((1 + -1 * t) • u) 0
    simp
    linarith
  exact (𝓡∂ 1).right_inv this

theorem γ_zero_ne_one : γ 0 ≠ γ 1 := fun h => by
  have := congrArg Subtype.val h
  rw [val_γ zero_le_one, val_γ le_rfl, smul_u_inj] at this
  norm_num at this

theorem γ_one : γ 1 = 0 := Subtype.ext (by rw [val_γ le_rfl]; simp; rfl)

theorem contMDiffOn_γ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ γ (Icc 0 1) :=
  ((𝓡∂ 1).contMDiffOn_symm).comp (contDiff_line 1 (-1)).contMDiff.contMDiffOn fun t ht => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ ((1 + -1 * t) • u) 0
    simp
    linarith [ht.2]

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
    exact fderivWithin_ne_zero (hasDerivAt_line 1 (-1) t) (by simp) ht hcomp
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

theorem support_halfArcHS : halfArcHS.support = γ '' Icc 0 1 := by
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

theorem ι_γ {t : ℝ} (ht : t ≤ 1) : (𝓡∂ 1) (γ t) = line 1 (-1) t := val_γ ht


def halfArcℝ := lineGraph 0 (-1) (by norm_num)

def arcℝ := lineGraph (-1) 2 (by norm_num)

theorem isContraction_halfArc :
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

end QT.Witnesses.Topology.ManifoldGraph.Contraction

/-
Tests for the piecewise linear compatibility of complexes.
-/
import Canon.Lemmas.Checks.PiecewiseLinearMaps
import Canon.Lemmas.FurtherTheory.PositiveCube.BentShear
import Canon.Lemmas.PiecewiseLinear.InfiniteComplexes
import Canon.PL.Groupoid.Witnesses.NotPL
import Canon.Published2.SmoothComplex.Compatible

/-!
# Tests for `Published2.SmoothComplex.IsPLCompatibleOn`

* The relation is symmetric, holds between an embedded complex and itself, and holds over every
  smaller set.
* Link: when a homeomorphism of the polyhedra is the transition map, the complexes are compatible
  exactly when it is piecewise linear in both directions, in the sense of `PL.IsPLMap`.
* Examples on the line: the cube map is compatible with the identity over a point only; a kink is
  allowed.
* Both directions matter: the cubic parabola in the plane.
-/

namespace Published2.SmoothComplex.CompatibleSanity

open Set Filter Topology Geometry
open scoped Manifold

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {f : E → M} {L : SimplicialComplex ℝ F} {g : F → M}
  {A B : Set M}

/-- A selection among affine maps, read along a continuous map. -/
private theorem isAffineSelectionAt_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Y → E} {k : Y → F} {e : X → Y} {x : X} (h : PL.IsAffineSelectionAt ι k (e x))
    (he : Continuous e) : PL.IsAffineSelectionAt (ι ∘ e) (k ∘ e) x := by
  obtain ⟨u, hu, S, hS⟩ := h
  exact ⟨e ⁻¹' u, he.continuousAt hu, S, fun q hq => hS (e q) hq⟩

/-- Compatibility is symmetric. -/
theorem isPLCompatibleOn_symm (h : IsPLCompatibleOn K f L g A) : IsPLCompatibleOn L g K f A := by
  let e : {p : L.space × K.space // g p.1 = f p.2 ∧ g p.1 ∈ A} →
      {p : K.space × L.space // f p.1 = g p.2 ∧ f p.1 ∈ A} := fun p =>
    ⟨p.1.swap, p.2.1.symm, p.2.1 ▸ p.2.2⟩
  have he : Continuous e := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  exact fun p => ⟨isAffineSelectionAt_comp (h (e p)).2 he, isAffineSelectionAt_comp (h (e p)).1 he⟩

/-- Complexes that are compatible over a set are compatible over every smaller set. -/
theorem isPLCompatibleOn_mono (h : IsPLCompatibleOn K f L g A) (hB : B ⊆ A) :
    IsPLCompatibleOn K f L g B := by
  let e : {p : K.space × L.space // f p.1 = g p.2 ∧ f p.1 ∈ B} →
      {p : K.space × L.space // f p.1 = g p.2 ∧ f p.1 ∈ A} := fun p => ⟨p.1, p.2.1, hB p.2.2⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  exact fun p => ⟨isAffineSelectionAt_comp (h (e p)).1 he, isAffineSelectionAt_comp (h (e p)).2 he⟩

/-- Link. When the transition map is a homeomorphism `φ` of the polyhedra, the complexes are
compatible exactly when `φ` and its inverse are piecewise linear. -/
theorem isPLCompatibleOn_univ_iff (hf : InjOn f K.space) (φ : K.space ≃ₜ L.space)
    (hφ : ∀ x, g (φ x) = f x) :
    IsPLCompatibleOn K f L g univ ↔ PL.IsPLMap 𝓘(ℝ, F) (fun x => (φ x : F)) ∧
      PL.IsPLMap 𝓘(ℝ, E) (fun y => (φ.symm y : E)) := by
  rw [Checks.PiecewiseLinearMaps.isPLMap_iff_isAffineSelectionAt,
    Checks.PiecewiseLinearMaps.isPLMap_iff_isAffineSelectionAt]
  constructor
  · intro h
    let e : K.space → {p : K.space × L.space // f p.1 = g p.2 ∧ f p.1 ∈ univ} := fun x =>
      ⟨(x, φ x), (hφ x).symm, mem_univ _⟩
    have he : Continuous e := (continuous_id.prodMk φ.continuous).subtype_mk _
    refine ⟨⟨continuous_subtype_val.comp φ.continuous, fun x =>
      isAffineSelectionAt_comp (h (e x)).1 he⟩, continuous_subtype_val.comp φ.symm.continuous,
      fun y => ?_⟩
    have := isAffineSelectionAt_comp (x := y) (h (e (φ.symm y))).2 (he.comp φ.symm.continuous)
    simpa [e, Function.comp_def] using this
  · rintro ⟨⟨-, h⟩, -, h'⟩ p
    have hp : ∀ q : {p : K.space × L.space // f p.1 = g p.2 ∧ f p.1 ∈ univ}, φ q.1.1 = q.1.2 :=
      fun q => by
        obtain ⟨x, hx⟩ := φ.surjective q.1.2
        have h1 : f q.1.1 = f x := by rw [q.2.1, ← hx, hφ]
        rw [← hx, Subtype.ext (hf q.1.1.2 x.2 h1)]
    have h1 := isAffineSelectionAt_comp (x := p) (h p.1.1)
      (continuous_fst.comp continuous_subtype_val)
    have h2 := isAffineSelectionAt_comp (x := p) (h' p.1.2)
      (continuous_snd.comp continuous_subtype_val)
    simp only [Function.comp_def, hp, ← φ.eq_symm_apply.2 (hp _)] at h1 h2
    exact ⟨h1, h2⟩

/-- An embedded complex is compatible with itself, over every set. -/
theorem isPLCompatibleOn_self (hf : InjOn f K.space) : IsPLCompatibleOn K f K f A := by
  have h : PL.IsPLMap 𝓘(ℝ, E) (fun x : K.space => (x : E)) :=
    Checks.PiecewiseLinearMaps.isPLMap_iff_isAffineSelectionAt.2 ⟨continuous_subtype_val, fun _ =>
      PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ E)
        (Eventually.of_forall fun _ => rfl)⟩
  exact isPLCompatibleOn_mono ((isPLCompatibleOn_univ_iff hf (.refl _) fun _ => rfl).2 ⟨h, h⟩)
    (subset_univ A)

/-- The cube map of the line is compatible with the identity over a point, but not over the whole
line. -/
theorem isPLCompatibleOn_cube :
    IsPLCompatibleOn SimplicialComplex.intLine id SimplicialComplex.intLine (fun y : ℝ => y ^ 3)
      {0} ∧ ¬ IsPLCompatibleOn SimplicialComplex.intLine id SimplicialComplex.intLine
        (fun y : ℝ => y ^ 3) univ := by
  have h0 : ∀ x : ℝ, x ∈ SimplicialComplex.intLine.space := fun x =>
    SimplicialComplex.space_intLine.ge (mem_univ x)
  constructor
  · intro p
    have h1 : ∀ q : {p : SimplicialComplex.intLine.space × SimplicialComplex.intLine.space //
        id p.1.1 = p.2.1 ^ 3 ∧ id p.1.1 ∈ ({0} : Set ℝ)}, q.1.1.1 = 0 ∧ q.1.2.1 = 0 := fun q =>
      have h : q.1.1.1 = 0 := q.2.2
      ⟨h, pow_eq_zero_iff three_ne_zero |>.1 (q.2.1.symm.trans h)⟩
    exact ⟨PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.const ℝ ℝ 0)
      (Eventually.of_forall fun q => (h1 q).2),
      PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.const ℝ ℝ 0)
      (Eventually.of_forall fun q => (h1 q).1)⟩
  · intro h
    let e : ℝ → {p : SimplicialComplex.intLine.space × SimplicialComplex.intLine.space //
        id p.1.1 = p.2.1 ^ 3 ∧ id p.1.1 ∈ univ} := fun y =>
      ⟨(⟨y ^ 3, h0 _⟩, ⟨y, h0 y⟩), rfl, mem_univ _⟩
    have he : Continuous e := by fun_prop
    exact PL.not_isAffineSelectionAt_cube 0 (isAffineSelectionAt_comp (h (e 0)).2 he)

/-- A map with a kink is compatible with the identity. -/
theorem isPLCompatibleOn_kink : IsPLCompatibleOn SimplicialComplex.intLine id
    SimplicialComplex.intLine (fun y : ℝ => max y (2 * y)) univ := by
  classical
  refine fun p => ⟨⟨univ, univ_mem, {AffineMap.id ℝ ℝ, (1 / 2 : ℝ) • AffineMap.id ℝ ℝ},
    fun q _ => ?_⟩, univ, univ_mem, {AffineMap.id ℝ ℝ, (2 : ℝ) • AffineMap.id ℝ ℝ}, fun q _ => ?_⟩
  all_goals
    have h : q.1.1.1 = max q.1.2.1 (2 * q.1.2.1) := q.2.1
    rcases max_choice q.1.2.1 (2 * q.1.2.1) with h1 | h1
    · exact ⟨_, Finset.mem_insert_self _ _, by simp [h, h1]⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp [h, h1]⟩

/-- The cubic parabola is no piecewise linear curve in a triangle of the plane, although the
parameter of the curve is an affine function on the plane. -/
theorem not_isPLCompatibleOn_parabola : ¬ IsPLCompatibleOn FurtherTheory.PositiveCube.triangle id
    SimplicialComplex.intLine (fun t : ℝ => ![t, t ^ 3]) univ := by
  classical
  intro h
  have hK : ∀ t : Icc (-1 : ℝ) 1, ![t.1, t.1 ^ 3] ∈ FurtherTheory.PositiveCube.triangle.space := by
    rintro ⟨t, ht⟩
    have h1 : |t ^ 3| ≤ 1 := (abs_pow t 3).trans_le (pow_le_one₀ (abs_nonneg t) (abs_le.2 ht))
    rw [abs_le] at h1
    refine FurtherTheory.PositiveCube.square_subset_triangle ⟨fun i => ?_, fun i => ?_⟩ <;>
      fin_cases i <;> simp <;> linarith [ht.1, ht.2]
  let e : Icc (-1 : ℝ) 1 → {p : FurtherTheory.PositiveCube.triangle.space ×
      SimplicialComplex.intLine.space // id p.1.1 = ![p.2.1, p.2.1 ^ 3] ∧ id p.1.1 ∈ univ} :=
    fun t => ⟨(⟨_, hK t⟩, ⟨t, SimplicialComplex.space_intLine.ge (mem_univ _)⟩), rfl, mem_univ _⟩
  have h1 : Continuous fun t : Icc (-1 : ℝ) 1 => ![t.1, t.1 ^ 3] :=
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  have he : Continuous e :=
    ((h1.subtype_mk _).prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  obtain ⟨u, hu, S, hS⟩ := (h (e ⟨0, h0⟩)).2
  refine PL.not_isAffineSelectionAt_cube 0 ⟨Subtype.val '' (e ⁻¹' u), ?_,
    S.image fun a => (LinearMap.proj 1).toAffineMap.comp a, ?_⟩
  · rw [← map_nhds_subtype_coe_eq_nhds h0 (Icc_mem_nhds (by norm_num) (by norm_num))]
    exact image_mem_map (he.continuousAt hu)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha, hat⟩ := hS (e t) ht
    exact ⟨_, Finset.mem_image_of_mem _ ha, congrFun hat 1⟩

end Published2.SmoothComplex.CompatibleSanity

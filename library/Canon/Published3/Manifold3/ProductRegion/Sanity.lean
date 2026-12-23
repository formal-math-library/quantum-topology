/-
Tests for the product region between two parallel surfaces.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.ParallelSpheres.Sanity
import Canon.Published3.Manifold3.ProductRegion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for `Published3.IsProductRegion`

* `isProductRegion_univ`: the cylinder `F × [0, 1]` is the product region between its ends.
* `isProductRegion_shell`: the closed shell between two concentric spheres.
* `isProductRegion_upper`, `isProductRegion_lower`: two different product regions between the same
  two level tori of the 3-torus.
* `IsProductRegion.symm`, `IsProductRegion.disjoint`, `IsProductRegion.nonempty_homeomorph`: the two
  ends play the same role, they are disjoint, and they are homeomorphic.
* `areParallelSpheres_iff`: two 2-spheres are parallel if and only if there is a product region
  between them, so there is none between two spheres of space outside each other,
  `not_isProductRegion_apart`.
* `IsProductRegion.isBoundaryParallel`: a surface with a product region between it and a part of the
  boundary is boundary parallel.
-/

namespace Published3

open Set Metric Topology

variable {M : Type*} [TopologicalSpace M] {W S S' : Set M}

/-- A product region, parametrised by any copy of its ends. -/
theorem isProductRegion_range {F : Type*} [TopologicalSpace F] {g : F × unitInterval → M}
    (hg : IsEmbedding g) :
    IsProductRegion (range g) (range fun x => g (x, 0)) (range fun x => g (x, 1)) := by
  have h0 : IsEmbedding fun x => g (x, 0) := hg.comp (.of_comp (by fun_prop) continuous_fst .id)
  let e := h0.toHomeomorph
  refine ⟨fun p => g (e.symm p.1, p.2),
    hg.comp (e.symm.prodCongr (Homeomorph.refl _)).isEmbedding,
    fun s => congrArg Subtype.val (e.apply_symm_apply s), ?_, ?_⟩
  · exact e.symm.surjective.range_comp fun x => g (x, 1)
  · exact (e.symm.prodCongr (Homeomorph.refl unitInterval)).surjective.range_comp g

/-- The two ends of a product region play the same role. -/
theorem IsProductRegion.symm (h : IsProductRegion W S S') : IsProductRegion W S' S := by
  obtain ⟨g, hg, h0, rfl, rfl⟩ := h
  convert isProductRegion_range (hg.comp
    ((Homeomorph.refl S).prodCongr unitInterval.symmHomeomorph).isEmbedding) using 1
  · exact (((Homeomorph.refl S).prodCongr unitInterval.symmHomeomorph).surjective.range_comp g).symm
  · simp
  · simp [h0]

/-- The two ends of a product region are disjoint. -/
theorem IsProductRegion.disjoint (h : IsProductRegion W S S') : Disjoint S S' := by
  obtain ⟨g, hg, h0, rfl, rfl⟩ := h
  rw [Set.disjoint_left]
  rintro s hs ⟨y, hy⟩
  exact zero_ne_one (α := unitInterval)
    (congrArg Prod.snd (hg.injective ((h0 ⟨s, hs⟩).trans hy.symm)))

/-- The two ends of a product region are homeomorphic, and the region is a product. -/
theorem IsProductRegion.nonempty_homeomorph (h : IsProductRegion W S S') :
    Nonempty (S ≃ₜ S') ∧ Nonempty (S × unitInterval ≃ₜ W) := by
  obtain ⟨g, hg, -, rfl, rfl⟩ := h
  exact ⟨⟨(hg.comp (.of_comp (g := Prod.fst) (by fun_prop) continuous_fst .id) :
    IsEmbedding fun s => g (s, 1)).toHomeomorph⟩, ⟨hg.toHomeomorph⟩⟩

/-- An embedding carries product regions to product regions. -/
theorem IsProductRegion.image {N : Type*} [TopologicalSpace N] (h : IsProductRegion W S S')
    {e : M → N} (he : IsEmbedding e) : IsProductRegion (e '' W) (e '' S) (e '' S') := by
  obtain ⟨g, hg, h0, rfl, rfl⟩ := h
  convert isProductRegion_range (he.comp hg) using 1
  · exact (range_comp e g).symm
  · ext y
    simp [h0]
  · exact (range_comp e fun s => g (s, 1)).symm

/-- The cylinder over `F` is the product region between its two ends. -/
theorem isProductRegion_univ (F : Type*) [TopologicalSpace F] :
    IsProductRegion (univ : Set (F × unitInterval)) (univ ×ˢ {0}) (univ ×ˢ {1}) := by
  convert isProductRegion_range (IsEmbedding.id (X := F × unitInterval)) using 1
  · simp
  all_goals
  · ext ⟨x, t⟩
    simp [eq_comm]

/-- The closed shell between two concentric spheres is a product region. -/
theorem isProductRegion_shell :
    IsProductRegion {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ∈ Icc 1 2} (sphere 0 1) (sphere 0 2) := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => (1 + (p.2 : ℝ)) • (p.1 : EuclideanSpace ℝ (Fin 3))
  have h0 : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval, 0 < 1 + (p.2 : ℝ) :=
    fun p => by linarith [p.2.2.1]
  have hn : ∀ p, ‖g p‖ = 1 + (p.2 : ℝ) := fun p => by simp [g, norm_smul, abs_of_pos (h0 p)]
  have hi : Function.Injective g := fun p q h => by
    have ht : p.2 = q.2 := Subtype.ext (by simpa [hn] using congrArg norm h)
    refine Prod.ext (Subtype.ext (smul_right_injective _ (h0 p).ne' ?_)) ht
    simpa only [g, ← ht] using h
  refine ⟨g, (Continuous.isClosedEmbedding (by fun_prop) hi).isEmbedding, fun s => by simp [g],
    ?_, ?_⟩
  · ext y
    rw [mem_sphere_zero_iff_norm]
    refine ⟨?_, fun hy => ⟨⟨(2 : ℝ)⁻¹ • y, by simp [norm_smul, hy]⟩, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      rw [hn]
      norm_num
    · simp only [g, Icc.coe_one, smul_smul]
      norm_num
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩
      rw [mem_ofPred_eq, hn]
      exact ⟨by linarith [x.2.2.1], by linarith [x.2.2.2]⟩
    · have hy0 : ‖y‖ ≠ 0 := by linarith [hy.1]
      refine ⟨(⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0]⟩,
        ⟨‖y‖ - 1, by linarith [hy.1], by linarith [hy.2]⟩), ?_⟩
      simp [g, smul_smul, hy0]

/-- The upper half of the 3-torus is a product region between two level tori. -/
theorem isProductRegion_upper :
    IsProductRegion {p : (Circle × Circle) × Circle | 0 ≤ (p.2 : ℂ).im} (univ ×ˢ {1})
      (univ ×ˢ {Circle.exp Real.pi}) := by
  let g : (Circle × Circle) × unitInterval → (Circle × Circle) × Circle :=
    Prod.map id fun t => Circle.exp (Real.pi * t)
  have hb : ∀ t : unitInterval, Real.pi * t ∈ Icc 0 Real.pi := fun t =>
    ⟨mul_nonneg Real.pi_nonneg t.2.1, mul_le_of_le_one_right Real.pi_nonneg t.2.2⟩
  have ha : ∀ t : unitInterval, (Circle.exp (Real.pi * t) : ℂ).arg = Real.pi * t := fun t =>
    Circle.arg_exp (by linarith [(hb t).1, Real.pi_pos]) (hb t).2
  have hi : Function.Injective g := Function.injective_id.prodMap fun t t' h => Subtype.ext <|
    mul_left_cancel₀ Real.pi_ne_zero <| by rw [← ha t, ← ha t', h]
  convert isProductRegion_range (Continuous.isClosedEmbedding (f := g) (by fun_prop) hi).isEmbedding
    using 1
  · ext ⟨x, z⟩
    refine ⟨fun h => ?_, ?_⟩
    · have h0 := Complex.arg_nonneg_iff.2 h
      refine ⟨(x, ⟨(z : ℂ).arg / Real.pi, by positivity,
        (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩), Prod.ext rfl ?_⟩
      simp [g, mul_div_cancel₀, Real.pi_ne_zero]
    · rintro ⟨⟨y, t⟩, h⟩
      obtain rfl : Circle.exp (Real.pi * t) = z := congrArg Prod.snd h
      exact Complex.arg_nonneg_iff.1 ((hb t).1.trans_eq (ha t).symm)
  all_goals
  · ext ⟨x, t⟩
    simp [g, eq_comm]

/-- The lower half of the 3-torus is another product region between the same level tori. -/
theorem isProductRegion_lower :
    IsProductRegion {p : (Circle × Circle) × Circle | (p.2 : ℂ).im ≤ 0} (univ ×ˢ {1})
      (univ ×ˢ {Circle.exp Real.pi}) := by
  convert isProductRegion_upper.image
    ((Homeomorph.refl (Circle × Circle)).prodCongr (Homeomorph.inv Circle)).isEmbedding using 1
  · ext ⟨x, z⟩
    refine ⟨fun h => ⟨(x, z⁻¹), ?_, by simp⟩, ?_⟩
    · simpa using h
    · rintro ⟨⟨y, w⟩, hw, h⟩
      obtain rfl : w⁻¹ = z := congrArg Prod.snd h
      simpa using hw
  · ext ⟨x, z⟩
    simp [eq_comm]
  · have h : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := Circle.ext (by simp)
    ext ⟨x, z⟩
    simp [h, eq_comm]

/-- Two 2-spheres are parallel if and only if there is a product region between them. -/
theorem areParallelSpheres_iff (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S) :
    Manifold3.AreParallelSpheres S S' ↔ ∃ W, IsProductRegion W S S' := by
  constructor
  · rintro ⟨g, hg, rfl, rfl⟩
    exact ⟨_, isProductRegion_range hg⟩
  · rintro ⟨W, g, hg, h0, h1, -⟩
    refine ⟨fun p => g (e p.1, p.2), hg.comp (e.prodCongr (Homeomorph.refl _)).isEmbedding, ?_, ?_⟩
    · simp only [h0]
      exact (e.surjective.range_comp Subtype.val).trans Subtype.range_val
    · exact (e.surjective.range_comp fun s => g (s, 1)).trans h1

/-- There is no product region between two spheres of space that lie outside each other. -/
theorem not_isProductRegion_apart (W : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsProductRegion W (sphere 0 1) (sphere (EuclideanSpace.single 0 3) 1) := fun h =>
  Manifold3.ParallelSpheresSanity.not_areParallelSpheres_apart
    ((areParallelSpheres_iff (Homeomorph.refl _)).2 ⟨W, h⟩)

/-- A surface inside a 3-manifold with a product region between it and a part of the boundary is
boundary parallel. -/
theorem IsProductRegion.isBoundaryParallel (h : IsProductRegion W S S')
    (hS : Disjoint S (TopManifold.boundary 3 M)) (hS' : S' ⊆ TopManifold.boundary 3 M) :
    Manifold3.IsBoundaryParallel S := by
  obtain ⟨g, hg, h0, rfl, -⟩ := h
  exact ⟨g, hg, h0, fun s => hS' ⟨s, rfl⟩, fun s hs => absurd hs (Set.disjoint_left.1 hS s.2)⟩

end Published3

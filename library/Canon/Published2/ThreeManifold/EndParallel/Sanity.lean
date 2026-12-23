/-
Tests for surfaces that are parallel to an end.
-/
import Canon.Lemmas.Manifold3.Transport
import Canon.Manifold3.EssentialTorus
import Canon.Published2.ThreeManifold.EndParallel
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for `Published2.ThreeManifold.IsEndParallel`

* Link: an essential torus (`Manifold3.IsEssentialTorus`) is not parallel to an end; for a torus
  the condition is the last one of that notion.
* Examples: the level tori of `T² × ℝ`, the unit sphere of `ℝ³`.
* Non-examples: the surfaces of a compact 3-manifold, and those of a compact component.
* Invariance under homeomorphisms.
-/

namespace Published2.ThreeManifold.EndParallelSanity

open Set Metric Topology Manifold3

variable {M : Type*} [TopologicalSpace M]

/-! ### Link -/

/-- A torus is parallel to an end exactly when a product `T² × [0, ∞)` starts at it. -/
theorem isEndParallel_iff_torus {T : Set M} (f : T ≃ₜ Circle × Circle) :
    IsEndParallel T ↔ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧
      e '' {p | p.2 = 0} = T := by
  constructor
  · rintro ⟨e, he, h0⟩
    refine ⟨fun p => e (f.symm p.1, p.2),
      he.comp (f.symm.isClosedEmbedding.prodMap IsClosedEmbedding.id), ?_⟩
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, rfl, rfl⟩
      simp only [h0]
      exact (f.symm p).2
    · intro hx
      exact ⟨(f ⟨x, hx⟩, 0), rfl, by simp [h0]⟩
  · rintro ⟨e, he, h0⟩
    let i : Circle × Circle → M := fun p => e (p, 0)
    have hi : IsEmbedding i := he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    have hr : range i = T := by
      rw [← h0]
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p, 0), rfl, rfl⟩
      · rintro ⟨⟨p, t⟩, rfl, rfl⟩
        exact ⟨p, rfl⟩
    let g : T ≃ₜ Circle × Circle := (Homeomorph.setCongr hr.symm).trans hi.toHomeomorph.symm
    refine ⟨fun p => e (g p.1, p.2),
      he.comp (g.isClosedEmbedding.prodMap IsClosedEmbedding.id), fun s => ?_⟩
    have := congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hr.symm s))
    exact this

/-- An essential torus is not parallel to an end. -/
theorem not_isEndParallel_of_isEssentialTorus {T : Set M} (h : IsEssentialTorus T) :
    ¬ IsEndParallel T := by
  obtain ⟨⟨c, hc, rfl⟩, -, -, -, hn⟩ := h
  let f : Circle × Circle ≃ₜ {p : (Circle × Circle) × ℝ | p.2 = 0} :=
    { toFun := fun x => ⟨(x, 0), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact fun h => hn ((isEndParallel_iff_torus
    (f.trans (hc.isEmbedding.homeomorphImage _)).symm).1 h)

/-! ### Examples -/

/-- The torus `T² × {0}` of `T² × ℝ`. -/
theorem isEndParallel_levelTorus : IsEndParallel {p : (Circle × Circle) × ℝ | p.2 = 0} := by
  let f : {p : (Circle × Circle) × ℝ | p.2 = 0} ≃ₜ Circle × Circle :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, 0), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.2))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨fun q => (f q.1, (q.2 : ℝ)), f.isClosedEmbedding.prodMap NNReal.isClosedEmbedding_coe,
    fun s => Prod.ext rfl (Eq.symm s.2)⟩

/-- The unit sphere of `ℝ³`, which is parallel to the end at infinity. -/
theorem isEndParallel_sphere : IsEndParallel (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × NNReal → EuclideanSpace ℝ (Fin 3) :=
    fun q => (1 + (q.2 : ℝ)) • (q.1 : EuclideanSpace ℝ (Fin 3))
  have hn : ∀ q, ‖e q‖ = 1 + (q.2 : ℝ) := fun q => by
    simp only [e, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere q.1, mul_one]
    exact abs_of_pos (by positivity)
  have hc : Continuous e := by fun_prop
  refine ⟨e, .of_continuous_injective_isClosedMap hc (fun p q h => ?_)
    (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap, fun s => by simp [e]⟩
  · have h2 : (p.2 : ℝ) = q.2 := by
      have h1 := hn p
      rw [h, hn q] at h1
      linarith
    refine Prod.ext (Subtype.ext ?_) (NNReal.coe_injective h2)
    have h3 : (1 + (p.2 : ℝ)) • (p.1 : EuclideanSpace ℝ (Fin 3)) = (1 + (p.2 : ℝ)) • q.1 := by
      rw [h2]
      simpa [e, h2] using h
    exact smul_right_injective _ (by positivity : 1 + (p.2 : ℝ) ≠ 0) h3
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine (isCompact_univ.prod (NNReal.isClosedEmbedding_coe.isCompact_preimage
      (isCompact_Icc (a := (0 : ℝ)) (b := R)))).of_isClosed_subset (hK.isClosed.preimage hc)
      fun q hq => ⟨mem_univ _, q.2.2, ?_⟩
    have h1 := mem_closedBall_zero_iff.1 (hR hq)
    rw [hn] at h1
    linarith

/-! ### Non-examples -/

/-- A surface in a compact component of `M` is not parallel to an end of another component. -/
theorem not_isEndParallel_inl {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] {S : Set K} (hS : S.Nonempty) :
    ¬ IsEndParallel (Sum.inl '' S : Set (K ⊕ L)) := by
  rintro ⟨e, he, h0⟩
  obtain ⟨x, hx⟩ := hS
  let s : (Sum.inl '' S : Set (K ⊕ L)) := ⟨Sum.inl x, x, hx, rfl⟩
  have hray : ∀ t, e (s, t) ∈ range (Sum.inl : K → K ⊕ L) := fun t =>
    (isPreconnected_range (f := fun t => e (s, t)) (he.continuous.comp (by fun_prop))
      ).subset_isClopen ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨e (s, 0), ⟨0, rfl⟩, h0 s ▸ ⟨x, rfl⟩⟩ ⟨t, rfl⟩
  obtain ⟨R, hR⟩ := ((he.isCompact_preimage (isCompact_range continuous_inl)).image
    (NNReal.continuous_coe.comp continuous_snd)).bddAbove
  have h1 : |R| + 1 ≤ R := hR ⟨(s, ⟨|R| + 1, by positivity⟩), hray _, rfl⟩
  linarith [le_abs_self R]

/-- A compact 3-manifold has no ends: no surface in it is parallel to one. -/
theorem not_isEndParallel_of_compactSpace [CompactSpace M] {S : Set M} (hS : S.Nonempty) :
    ¬ IsEndParallel S := by
  rintro ⟨e, he, -⟩
  obtain ⟨x, hx⟩ := hS
  obtain ⟨R, hR⟩ := ((he.isCompact_preimage isCompact_univ).image
    (NNReal.continuous_coe.comp continuous_snd)).bddAbove
  have h1 : |R| + 1 ≤ R := hR ⟨(⟨x, hx⟩, ⟨|R| + 1, by positivity⟩), mem_univ _, rfl⟩
  linarith [le_abs_self R]

/-! ### Invariance -/

/-- Homeomorphisms carry surfaces that are parallel to an end to such surfaces. -/
theorem IsEndParallel.image {N : Type*} [TopologicalSpace N] (f : M ≃ₜ N) {S : Set M}
    (h : IsEndParallel S) : IsEndParallel (f '' S) := by
  obtain ⟨e, he, h0⟩ := h
  refine ⟨fun q => f (e ((f.image S).symm q.1, q.2)), f.isClosedEmbedding.comp
    (he.comp ((f.image S).symm.isClosedEmbedding.prodMap IsClosedEmbedding.id)), fun s => ?_⟩
  simp only [h0]
  exact congrArg Subtype.val ((f.image S).apply_symm_apply s)

end Published2.ThreeManifold.EndParallelSanity

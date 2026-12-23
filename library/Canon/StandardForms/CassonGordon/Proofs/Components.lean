/-
The components of the reduced surface, and the notions of the theorem along diffeomorphisms.
-/
import Canon.Bridge.Proofs.CassonGordon.Copy
import Canon.Bridge.Proofs.CassonGordon.Spheres
import Canon.Lemmas.Manifold3.Transport
import Canon.StandardForms.CassonGordon

/-!
# Components of the reduced surface, and transport

A component of the compressed surface that is not removed is a component of the reduced surface.
A diffeomorphism carries collections, compressions and reduced surfaces to collections,
compressions and reduced surfaces.

## Main results

* `StandardForms.CassonGordon.connectedComponentIn_reducedSurface`
* `StandardForms.CassonGordon.boundsBall_of_boundsSmoothBallIn`
* `StandardForms.CassonGordon.IsWeaklyReducingCollection.image`,
  `StandardForms.CassonGordon.IsCompression.image`,
  `StandardForms.CassonGordon.image_reducedSurface`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.CassonGordon

variable {M : Type*} [TopologicalSpace M]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A component with a point in the reduced surface is one of its components. -/
theorem connectedComponentIn_reducedSurface {H₁ H₂ A B : Set M} {Δ₁ Δ₂ : Set (Set M)}
    {hc : IsCompression H₁ H₂ Δ₁ Δ₂ A B} {x : M} (hx : x ∈ reducedSurface hc) :
    connectedComponentIn (reducedSurface hc) x = connectedComponentIn (A ∩ B) x := by
  refine Subset.antisymm (connectedComponentIn_mono x fun y hy => hy.1)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
  rw [← connectedComponentIn_eq hy]
  exact hx.2

/-- A smooth ball in a set is a ball of that set. -/
theorem boundsBall_of_boundsSmoothBallIn {A K : Set M} (h : Canon.BoundsSmoothBallIn A K) :
    Manifold3.BoundsBall (M := ↥A) (Subtype.val ⁻¹' K) := by
  obtain ⟨Φ, -, -, h3, h4, h5⟩ := h
  have hsrc : ∀ y, y ∈ Φ.symm.source := fun y => show y ∈ Φ.target from h3 ▸ mem_univ y
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ↥A :=
    fun p => ⟨Φ.symm p, h5 (mem_image_of_mem _ p.2)⟩
  have hf : IsEmbedding (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => Φ.symm p) :=
    Φ.symm.isOpenEmbedding_restrict.isEmbedding.comp
      (IsEmbedding.inclusion fun y _ => hsrc y)
  refine ⟨f, hf.codRestrict _ _, ?_, ?_⟩
  · convert (Φ.symm.isOpen_image_of_subset_source
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1)) fun y _ => hsrc y).preimage
      (continuous_subtype_val (p := fun a => a ∈ A)) using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_ball_zero_iff.2 hp, rfl⟩
    · rintro ⟨q, hq, he⟩
      exact ⟨⟨q, ball_subset_closedBall hq⟩, mem_ball_zero_iff.1 hq, Subtype.ext he⟩
  · rw [h4]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_sphere_zero_iff_norm.2 hp, rfl⟩
    · rintro ⟨q, hq, he⟩
      exact ⟨⟨q, sphere_subset_closedBall hq⟩, mem_sphere_zero_iff_norm.1 hq, Subtype.ext he⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A diffeomorphism carries a weakly reducing collection to one. -/
theorem IsWeaklyReducingCollection.image {H₁ H₂ : Set M} {Δ₁ Δ₂ : Set (Set M)}
    (h : IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsWeaklyReducingCollection (φ '' H₁) (φ '' H₂) (image φ '' Δ₁) (image φ '' Δ₂) := by
  have hinj : Injective φ := φ.injective
  have hfr : ∀ H : Set M, φ '' frontier H = frontier (φ '' H) :=
    φ.toHomeomorph.image_frontier
  refine ⟨h.finite_fst.image _, h.finite_snd.image _, h.nonempty_fst.image _,
    h.nonempty_snd.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact (h.essential_fst D hD).image φ
  · rintro _ ⟨D, hD, rfl⟩
    exact (h.essential_snd D hD).image φ
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
    exact (disjoint_image_iff hinj).2 (h.pairwiseDisjoint_fst hD hE fun e => hne (e ▸ rfl))
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
    exact (disjoint_image_iff hinj).2 (h.pairwiseDisjoint_snd hD hE fun e => hne (e ▸ rfl))
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩
    rw [← hfr, ← hfr, ← image_inter hinj, ← image_inter hinj]
    exact (disjoint_image_iff hinj).2 (h.disjoint_boundary D hD E hE)

/-- A diffeomorphism carries a smooth surface to one. -/
theorem isSmoothSurface_image {S : Set M} (h : Manifold3.IsSmoothSurface S)
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : Manifold3.IsSmoothSurface (φ '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := h x hx
  have hse : ∀ z, φ.symm (φ z) = z := φ.symm_apply_apply
  refine ⟨φ.symm.toPartialDiffeomorph.trans Φ,
    ⟨trivial, show φ.symm (φ x) ∈ Φ.source by rwa [hse]⟩, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨⟨-, hys⟩, z, hz, rfl⟩, rfl⟩
    have hys' : φ.symm (φ z) ∈ Φ.source := hys
    have hzs : z ∈ Φ.source := by rwa [hse] at hys'
    refine ⟨⟨Φ.toPartialEquiv.map_source hys, trivial⟩, ?_⟩
    have := (hΦ.subset ⟨z, ⟨hzs, hz⟩, rfl⟩).2
    show Φ.toPartialEquiv (φ.symm (φ z)) ∈ _
    rwa [hse]
  · rintro p ⟨⟨hp, -⟩, hp2⟩
    obtain ⟨z, ⟨hzs, hz⟩, rfl⟩ := hΦ.superset ⟨hp, hp2⟩
    exact ⟨φ z, ⟨⟨trivial, show φ.symm (φ z) ∈ Φ.source by rwa [hse]⟩, mem_image_of_mem φ hz⟩,
      show Φ.toPartialEquiv (φ.symm (φ z)) = _ by rw [hse]⟩

/-- A diffeomorphism carries a compression to one. -/
theorem IsCompression.image {H₁ H₂ A B : Set M} {Δ₁ Δ₂ : Set (Set M)}
    (h : IsCompression H₁ H₂ Δ₁ Δ₂ A B) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsCompression (φ '' H₁) (φ '' H₂) (image φ '' Δ₁) (image φ '' Δ₂) (φ '' A) (φ '' B) := by
  obtain ⟨e, σ, ht₁, ht₂, hd, hσ, rfl, rfl, hS⟩ := h
  have hinj : Injective φ := φ.injective
  have hback : ∀ D : Set M, φ ⁻¹' (φ '' D) = D := hinj.preimage_image
  let e' : Set N → PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) N ∞ :=
    fun D => (e (φ ⁻¹' D)).trans φ.toPartialDiffeomorph
  have he' : ∀ D (S : Set (ℂ × ℝ)), e' (φ '' D) '' S = φ '' (e D '' S) := fun D S => by
    show (e' (φ '' D)) '' S = _
    rw [← image_comp]
    show ((φ : M → N) ∘ e (φ ⁻¹' (φ '' D))) '' S = _
    rw [hback]
  have htube : ∀ {H D : Set M}, IsTube H D (e D) → IsTube (φ '' H) (φ '' D) (e' (φ '' D)) := by
    intro H D ⟨h1, h2, h3⟩
    have hsrc : ∀ p, p ∈ (e' (φ '' D)).source ↔ p ∈ (e D).source := fun p => by
      show (p ∈ (e (φ ⁻¹' (φ '' D))).source ∧ e (φ ⁻¹' (φ '' D)) p ∈ (univ : Set M)) ↔ _
      rw [hback]
      exact and_iff_left (mem_univ _)
    refine ⟨fun p hp => (hsrc p).2 (h1 hp), by rw [he', h2], fun p hp => ?_⟩
    show φ (e (φ ⁻¹' (φ '' D)) p) ∈ φ '' H ↔ _
    rw [hinj.mem_set_image, hback]
    exact h3 p ((hsrc p).1 hp)
  refine ⟨e', fun D => σ (φ ⁻¹' D), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact htube (ht₁ D hD)
  · rintro _ ⟨D, hD, rfl⟩
    exact htube (ht₂ D hD)
  · rw [← image_union]
    rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
    simp only [Function.onFun, he']
    exact (disjoint_image_iff hinj).2 (hd hD hE fun e'' => hne (e'' ▸ rfl))
  · rw [← image_union]
    rintro _ ⟨D, hD, rfl⟩
    simp only [hback]
    exact hσ D hD
  · simp only [image_union, image_sdiff hinj, image_iUnion, biUnion_image, he', hback]
  · simp only [image_union, image_sdiff hinj, image_iUnion, biUnion_image, he', hback]
  · rw [← image_inter hinj]
    exact isSmoothSurface_image hS φ

/-- A homeomorphism carrying a compression to another carries the reduced surface to the reduced
surface. -/
theorem image_reducedSurface (φ : M ≃ₜ N) {H₁ H₂ A B : Set M} {Δ₁ Δ₂ : Set (Set M)}
    {K₁ K₂ : Set N} {Δ₁' Δ₂' : Set (Set N)} (hc : IsCompression H₁ H₂ Δ₁ Δ₂ A B)
    (hc' : IsCompression K₁ K₂ Δ₁' Δ₂' (φ '' A) (φ '' B)) (h₁ : φ '' H₁ = K₁)
    (h₂ : φ '' H₂ = K₂) : φ '' reducedSurface hc = reducedSurface hc' := by
  subst h₁ h₂
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [φ.injective.mem_set_image]
  show x ∈ A ∩ B ∧ ¬ _ ∧ ¬ _ ↔ φ x ∈ φ '' A ∩ φ '' B ∧ ¬ _ ∧ ¬ _
  rw [← image_inter φ.injective, φ.injective.mem_set_image]
  refine and_congr_right fun hx => ?_
  rw [← φ.image_connectedComponentIn hx, image_subset_image_iff φ.injective,
    image_subset_image_iff φ.injective]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Whether a component of the common boundary of two pieces is a sphere bounding a ball in one of
them is kept by homeomorphisms. -/
theorem sphere_boundsBall_image_iff (φ : M ≃ₜ N) (A B : Set M) {x : M} (hx : x ∈ A ∩ B) :
    (Nonempty (connectedComponentIn (φ '' A ∩ φ '' B) (φ x) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (Manifold3.BoundsBall (M := ↥(φ '' A))
          (Subtype.val ⁻¹' connectedComponentIn (φ '' A ∩ φ '' B) (φ x)) ∨
        Manifold3.BoundsBall (M := ↥(φ '' B))
          (Subtype.val ⁻¹' connectedComponentIn (φ '' A ∩ φ '' B) (φ x)))) ↔
      Nonempty (connectedComponentIn (A ∩ B) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (Manifold3.BoundsBall (M := ↥A) (Subtype.val ⁻¹' connectedComponentIn (A ∩ B) x) ∨
          Manifold3.BoundsBall (M := ↥B) (Subtype.val ⁻¹' connectedComponentIn (A ∩ B) x)) := by
  have hball : ∀ P C : Set M, Manifold3.BoundsBall (M := ↥(φ '' P)) (Subtype.val ⁻¹' (φ '' C)) ↔
      Manifold3.BoundsBall (M := ↥P) (Subtype.val ⁻¹' C) := fun P C => by
    rw [← Manifold3.Transport.boundsBall_image_iff (φ.image P) (S := Subtype.val ⁻¹' C)]
    refine iff_of_eq (congrArg _ ?_)
    ext ⟨_, z, hz, rfl⟩
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain rfl := φ.injective hwz
      exact ⟨⟨w, hz⟩, hw, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      exact ⟨w, hw, congrArg Subtype.val hwz⟩
  rw [← image_inter φ.injective, ← φ.image_connectedComponentIn hx, hball, hball]
  exact and_congr_left' ⟨fun ⟨ψ⟩ => ⟨(φ.image _).trans ψ⟩, fun ⟨ψ⟩ => ⟨(φ.image _).symm.trans ψ⟩⟩

end StandardForms.CassonGordon

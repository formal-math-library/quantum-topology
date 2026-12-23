/-
Tests of what may be thrown away in a surgery.
-/
import Canon.Lemmas.Published5.RemovablePieces
import Canon.Lemmas.Published5.SphereCirclePieces
import Canon.Lemmas.Published5.TorusCover
import Canon.Published5.RicciSurgery.Capped.Sanity
import Canon.Published5.RicciSurgery.Removable

/-!
# Tests for `Published5.RicciSurgery.IsRemovable`
-/

namespace Published5.RicciSurgery

universe u

open scoped Manifold ContDiff
open Metric Riemannian Set TopologicalSpace

section

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The class of the standard pieces is invariant under diffeomorphisms. -/
theorem IsStandardPiece.of_bijective (h : IsStandardPiece M) {f : M → N}
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hf' : Function.Bijective f) : IsStandardPiece N := by
  obtain ⟨Γ, hΓ, hΓ', π, hπ, hd, hfib⟩ | ⟨π, hπ, hd, h⟩ := h
  · exact .inl ⟨Γ, hΓ, hΓ', f ∘ π, hf'.2.comp hπ, fun p => IsLocalDiffeomorphAt.comp _ _
      (hd p) (hf _),
      fun p q => hf'.1.eq_iff.trans (hfib p q)⟩
  · exact .inr ⟨f ∘ π, hf'.2.comp hπ, fun p => IsLocalDiffeomorphAt.comp _ _ (hd p) (hf _),
      h.imp hf'.1.comp fun h p q => hf'.1.eq_iff.trans (h p q)⟩

/-- The standard pieces are compact. -/
theorem IsStandardPiece.compactSpace (h : IsStandardPiece M) : CompactSpace M := by
  obtain ⟨_, _, _, π, hπ, hd, _⟩ | ⟨π, hπ, hd, _⟩ := h
  · exact ⟨hπ.range_eq ▸ isCompact_range hd.contMDiff.continuous⟩
  · exact ⟨hπ.range_eq ▸ isCompact_range hd.contMDiff.continuous⟩

/-- The flat three-torus is no standard piece. -/
theorem not_isStandardPiece_flatTorus : ¬ IsStandardPiece (Manifold.FlatTorus 3) := by
  rintro (⟨_, _, _, π, _, hd, _⟩ | ⟨π, _, hd, _⟩)
  · exact not_isLocalHomeomorph_sphere π hd.isLocalHomeomorph
  · exact not_isLocalHomeomorph_sphere_prod_circle π hd.isLocalHomeomorph

end

/-- If the part `K` is closed, then nothing is glued to it. -/
theorem IsClosing.surjective {M N : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {K : Opens M}
    {φ : K → N} (h : IsClosing φ) (hK : IsClosed (K : Set M)) : Function.Surjective φ := by
  obtain ⟨n, ρ, e, c, hc⟩ := h
  exact (bijective_of_isCapped hK hc).2

/-- A closed three-manifold can be thrown away as a whole if and only if all its components are
standard pieces. -/
theorem isRemovable_top_iff {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] :
    IsRemovable (⊤ : Opens M) ↔
      ∀ C : Opens M, IsClosed (C : Set M) → IsConnected (C : Set M) → IsStandardPiece C := by
  constructor
  · rintro ⟨D, _, _, _, _, ψ, ⟨n, ρ, e, c, hc⟩, hD⟩ C hC hC'
    obtain ⟨F⟩ := nonempty_diffeomorph_of_isCapped hc
    refine (hD ⟨F.symm ⁻¹' C, C.isOpen.preimage F.symm.continuous⟩ (hC.preimage F.symm.continuous)
      ?_).of_bijective (f := fun p => ⟨F.symm p, p.2⟩)
        (Manifold.isLocalDiffeomorph_codRestrict_opens (fun p => IsLocalDiffeomorphAt.comp _ _
          (Manifold.isLocalDiffeomorph_subtype_val _ p) (F.symm.isLocalDiffeomorph _)) C _) ⟨?_, ?_⟩
    · exact (F.toEquiv.image_eq_preimage_symm C).subst (hC'.image F F.continuous.continuousOn)
    · exact fun p q h => Subtype.ext (F.symm.injective (congrArg Subtype.val h))
    · exact fun x => ⟨⟨F x, by simp⟩, Subtype.ext (F.symm_apply_apply x)⟩
  · exact isRemovable_of_bijective isClosed_univ (Manifold.isLocalDiffeomorph_subtype_val ⊤)
      ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩

/-- A connected standard piece can be thrown away as a whole. -/
theorem IsStandardPiece.isRemovable_top {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (h : IsStandardPiece M) : IsRemovable (⊤ : Opens M) :=
  isRemovable_top_iff.2 fun C hC hC' => h.of_bijective
    (f := fun x => ⟨x, (IsClopen.eq_univ ⟨hC, C.isOpen⟩ hC'.nonempty).ge trivial⟩)
      (Manifold.isLocalDiffeomorph_codRestrict_opens
        (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph C _)
          ⟨fun _ _ => congrArg Subtype.val, fun p => ⟨p, rfl⟩⟩

namespace IsRemovable

/-- The product of the two-sphere and the circle can be thrown away as a whole.  It is no spherical
space form. -/
theorem exists_prod : ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M),
    Nonempty ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M) ∧
      ¬ IsSphericalSpaceForm 3 M ∧ IsRemovable (⊤ : Opens M) := by
  obtain ⟨M, _, _, _, _, ⟨f⟩⟩ := exists_sphere_prod_circle
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := f.surjective.connectedSpace f.continuous
  refine ⟨M, _, inferInstance, _, inferInstance, ⟨f⟩, ?_, IsStandardPiece.isRemovable_top
    (.inr ⟨f, f.surjective, f.isLocalDiffeomorph, .inl f.injective⟩)⟩
  rintro ⟨_, _, _, π, _, hd, _⟩
  exact not_isLocalHomeomorph_sphere_three _
    (f.symm.toHomeomorph.isLocalHomeomorph.comp hd.isLocalHomeomorph)

/-- The connected sum of two real projective spaces can be thrown away as a whole: the quotient of
the product of the two-sphere and the circle by the involution `(x, z) ↦ (-x, z⁻¹)`.  It is neither
a spherical space form nor the product itself. -/
theorem exists_quotient : ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
    (π : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → M), Function.Surjective π ∧
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ π ∧
      (∀ p q, π p = π q ↔ q = p ∨ q = (-p.1, p.2⁻¹)) ∧ ¬ IsSphericalSpaceForm 3 M ∧
      IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ M) ∧
      IsRemovable (⊤ : Opens M) := by
  obtain ⟨M, _, _, _, _, π, hπ, hd, hc, hfib⟩ := exists_quotient_sphere_prod_circle
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := hπ.connectedSpace hc.continuous
  refine ⟨M, _, inferInstance, _, inferInstance, π, hπ, hd, hfib, ?_, ⟨fun g => ?_⟩,
    IsStandardPiece.isRemovable_top (.inr ⟨π, hπ, hd, .inr hfib⟩)⟩
  · rintro ⟨_, _, _, ρ, _, hρ, _⟩
    exact not_isLocalHomeomorph_quotient hc hπ ρ hρ.isLocalHomeomorph
  · exact not_isLocalHomeomorph_of_invariant (f := g.symm ∘ π)
      (fun p => congrArg g.symm ((hfib p _).2 (.inr rfl)).symm)
        (g.symm.isLocalHomeomorph.comp hd.isLocalHomeomorph)

/-- A three-manifold that is diffeomorphic to the three-torus cannot be thrown away as a whole. -/
theorem not_top {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (f : Manifold.FlatTorus 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : ¬ IsRemovable (⊤ : Opens M) := by
  intro h
  refine not_isStandardPiece_flatTorus ((isRemovable_top_iff.1 h ⊤ isClosed_univ ?_).of_bijective
    (f := fun p => f.symm p) (fun p => IsLocalDiffeomorphAt.comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val _ p) (f.symm.isLocalDiffeomorph _)) ⟨?_, ?_⟩)
  · have : Function.Surjective (f ∘ Manifold.FlatTorus.proj) :=
      f.surjective.comp Manifold.FlatTorus.proj_surjective
    exact this.range_eq.subst (isConnected_range
      (f.continuous.comp Manifold.FlatTorus.continuous_proj))
  · exact fun p q h => Subtype.ext (f.symm.injective h)
  · exact fun x => ⟨⟨f x, trivial⟩, f.symm_apply_apply x⟩

/-- A connected three-manifold that is thrown away as a whole is compact. -/
theorem compactSpace {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (h : IsRemovable (⊤ : Opens M)) : CompactSpace M :=
  ⟨isCompact_iff_compactSpace.2
    (isRemovable_top_iff.1 h ⊤ isClosed_univ isConnected_univ).compactSpace⟩

/-- A ball can be thrown away: the complement of what is kept when a ball is glued in. -/
theorem of_isCapped {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {K : Opens M} {ρ : ℝ}
    {e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (h : IsCapped ρ (fun _ : Unit => e) (Subtype.val : K → M) fun _ => c) :
    IsRemovable (Opens.interior (K : Set M)ᶜ) :=
  isRemovable_of_isCapped h

end IsRemovable

end Published5.RicciSurgery

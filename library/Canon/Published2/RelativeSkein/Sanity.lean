/-
Tests for the homomorphisms of relative skein modules induced by inclusions.
-/
import Canon.Published2.RelativeSkein
import Canon.Skein.ArcSlideIdeal.Sanity

/-!
# Tests for the homomorphisms induced by inclusions

The homomorphisms are determined by their values on links and they are functorial.  If the inclusion
of a region in the region with a 2-handle induces an epimorphism, so does the quotient by the
arc-slide ideal.

Not tested here, for the skein modules of directed bands: that attaching a 2-handle does induce an
epimorphism, and that the homomorphism need not be injective.
-/

noncomputable section

namespace Published2.RelativeSkein.Tests

open Set Skein SlabBand
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N N' N'' h γ : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {o : Manifold.Orientation I W} {R : Type*} [CommRing R] {A : Rˣ}

/-- The class of a link goes to the class of the same link. -/
theorem inclusionMap_mk (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) {L : Set W}
    (hL : Directed.IsRelLink I N ξ L) :
    inclusionMap hN hξ o R A (Directed.RelSkeinModule.mk o N ξ R A L) =
      Directed.RelSkeinModule.mk o N' ξ R A L :=
  Directed.RelSkeinModule.lift_mk _ _ _ _ hL

/-- The values on the classes of links determine the homomorphism. -/
theorem eq_inclusionMap (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (f : Directed.RelSkeinModule o N ξ R A →ₗ[R] Directed.RelSkeinModule o N' ξ R A)
    (hf : ∀ L, Directed.IsRelLink I N ξ L →
      f (Directed.RelSkeinModule.mk o N ξ R A L) = Directed.RelSkeinModule.mk o N' ξ R A L) :
    f = inclusionMap hN hξ o R A :=
  Directed.RelSkeinModule.hom_ext fun L hL => (hf L hL).trans (inclusionMap_mk hN hξ hL).symm

/-- The inclusion of a region in itself induces the identity. -/
theorem inclusionMap_refl (hξ : IsFramedPoints I N ξ) :
    inclusionMap subset_rfl hξ o R A = LinearMap.id :=
  (eq_inclusionMap subset_rfl hξ LinearMap.id fun _ _ => rfl).symm

/-- Two inclusions one after the other induce the composition. -/
theorem inclusionMap_comp (hN : N ⊆ N') (hN' : N' ⊆ N'') (hξ : IsFramedPoints I N' ξ)
    (hξ' : IsFramedPoints I N'' ξ) :
    inclusionMap hN' hξ' o R A ∘ₗ inclusionMap hN hξ o R A =
      inclusionMap (hN.trans hN') hξ' o R A :=
  eq_inclusionMap _ hξ' _ fun L hL => by
    rw [LinearMap.comp_apply, inclusionMap_mk hN hξ hL,
      inclusionMap_mk hN' hξ' (hL.of_subset hN hξ)]

/-- The class of a link in the quotient by the arc-slide ideal goes to its class in the region with
the handle. -/
theorem handleMap_mk (hξ : IsFramedPoints I (N ∪ h) ξ) {L : Set W}
    (hL : Directed.IsRelLink I N ξ L) :
    handleMap hξ o γ R A (Submodule.Quotient.mk (Directed.RelSkeinModule.mk o N ξ R A L)) =
      Directed.RelSkeinModule.mk o (N ∪ h) ξ R A L :=
  (Submodule.liftQ_apply _ _ _).trans (inclusionMap_mk _ hξ hL)

/-- If the inclusion in the region with the handle induces an epimorphism, then so does the quotient
by the arc-slide ideal. -/
theorem handleMap_surjective_of_inclusionMap (hξ' : IsFramedPoints I (N ∪ h) ξ)
    (h1 : Function.Surjective (inclusionMap (N := N) subset_union_left hξ' o R A)) :
    Function.Surjective (handleMap hξ' o γ R A) := by
  intro x
  obtain ⟨y, rfl⟩ := h1 x
  exact ⟨Submodule.Quotient.mk y, Submodule.liftQ_apply _ _ _⟩

/-- They are the homomorphisms of `Canon.Lemmas.Skein.Relative`. -/
theorem inclusionMap_eq (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξ' : IsFramedPoints I (N ∪ h) ξ) :
    inclusionMap hN hξ o R A = Directed.RelSkeinModule.inclusion o R A hN hξ ∧
      handleMap hξ' o γ R A = Directed.RelSkeinModule.slideQuotientMap o N h γ R A hξ' :=
  ⟨rfl, rfl⟩

end Published2.RelativeSkein.Tests

end

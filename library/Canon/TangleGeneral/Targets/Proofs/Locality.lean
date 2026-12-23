import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.TangleGeneral.Local.Proofs.Closure
import Canon.TangleGeneral.Targets.Proofs.Restriction
import Canon.TangleGeneral.Targets.Proofs.Truncation
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Locality in one more direction

Diagrams in `N` directions are read in `N + 1` by forgetting the last one.  This reading is left
adjoint to truncation at the last index zero, which keeps targets, so it keeps local maps.

## Main results

* `TangleGeneral.Local.IsTarget.appendZero`: truncations of targets are targets.
* `TangleGeneral.Local.isWeakEquivalence_precomp_forgetLast`: what the truncation of a diagram
  sees as an equivalence, the diagram sees as one in one more direction.
* `TangleGeneral.Local.IsLocal.forgetLast`: local maps stay local in one more direction.
-/

open CategoryTheory Limits HigherCat

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

/-- Truncations of targets are targets. -/
theorem IsTarget.appendZero {Z : Diagram (N + 1)} (hZ : IsTarget Z) :
    IsTarget ((appendZeroFunctor N 1).op ⋙ Z) where
  fibrant := Canon.IsInjectivelyFibrant.of_adjunction
    ((appendInitAdjunction N).whiskerLeft SSet.{0}) hZ.fibrant
  segal := ⟨fun K ↦ hZ.segal.isKan _, fun i K ↦ by
    have e : Canon.MultiSimplicialSpace.direction ((appendZeroFunctor N 1).op ⋙ Z) i K =
        Canon.MultiSimplicialSpace.direction Z i.castSucc (Fin.snoc K (SimplexCategory.mk 0)) :=
      slice_truncation Z i K
    exact e ▸ hZ.segal.isSegal _ _⟩

/-- What the truncation of a diagram sees as an equivalence, the diagram sees as one when read
in one more direction. -/
theorem isWeakEquivalence_precomp_forgetLast {X Y : Diagram N} {α : X ⟶ Y} (Z : Diagram (N + 1))
    (h : Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp α ((appendZeroFunctor N 1).op ⋙ Z))) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft (initFunctor N).op α) Z) := by
  let adj : (Functor.whiskeringLeft (Fin (N + 1) → SimplexCategory)ᵒᵖ
      (Fin N → SimplexCategory)ᵒᵖ SSet.{0}).obj (initFunctor N).op ⊣
        (Functor.whiskeringLeft (Fin N → SimplexCategory)ᵒᵖ
          (Fin (N + 1) → SimplexCategory)ᵒᵖ SSet.{0}).obj (appendZeroFunctor N 1).op :=
    (appendInitAdjunction N).whiskerLeft SSet.{0}
  have e : Canon.mapSpace.precomp α ((appendZeroFunctor N 1).op ⋙ Z) ≫
      (Canon.mapSpace.adjointIso adj X Z).hom = (Canon.mapSpace.adjointIso adj Y Z).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft (initFunctor N).op α) Z :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      adj.homEquiv_naturality_left_symm _ φ
  have hX : Canon.IsWeakEquivalence (Canon.mapSpace.adjointIso adj X Z).hom :=
    Canon.IsWeakEquivalence.of_isIso _
  have hY : Canon.IsWeakEquivalence (Canon.mapSpace.adjointIso adj Y Z).hom :=
    Canon.IsWeakEquivalence.of_isIso _
  have hc := h.comp hX
  rw [e] at hc
  exact (Canon.IsWeakEquivalence.comp_iff_right hY).1 hc

/-- **Local maps stay local in one more direction.** -/
theorem IsLocal.forgetLast {X Y : Diagram N} {α : X ⟶ Y} (hα : IsLocal α) :
    IsLocal (Functor.whiskerLeft (initFunctor N).op α) := fun Z hZ ↦
  isWeakEquivalence_precomp_forgetLast Z (hα _ hZ.appendZero)

end TangleGeneral.Local

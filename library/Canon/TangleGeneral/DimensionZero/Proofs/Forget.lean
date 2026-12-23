import Canon.TangleGeneral.DimensionZero.Proofs.Intervals
import Canon.TangleGeneral.DimensionZero.Proofs.ToLabelled

/-!
# Forgetting the intervals of tangles of dimension zero

A tangle of dimension zero is a spread configuration with intervals that fit it.  So the map that
forgets the intervals is a weak equivalence at each multi-index.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_toSpreadHom`.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle HigherCat

noncomputable section

namespace TangleGeneral.DimensionZero

variable {k : ℕ} (K : Fin (k + 0) → SimplexCategory)

/-- The tangles of dimension zero at a multi-index are the fitted configurations. -/
def tangToFitted : (Tang 0 k 0).obj (op K) ⟶ fitted K where
  app _ := TypeCat.ofHom fun σ ↦
    ⟨toSpread σ, σ.I, fun _ ha i s ↦ between_of_mem_toSpread ha i s⟩
  naturality _ _ f := by
    ext σ : 3
    exact Fitted.ext (toSpread_spatial σ f.unop.toOrderHom) rfl

/-- The tangle of a fitted configuration. -/
def fittedToTang : fitted K ⟶ (Tang 0 k 0).obj (op K) where
  app _ := TypeCat.ofHom fun σ ↦ ofSpread σ.I σ.config σ.fits
  naturality _ _ f := by
    ext σ : 3
    exact eq_of_toSpread_eq rfl
      ((toSpread_ofSpread (fun i ↦ (σ.I i).spatial f.unop.toOrderHom)
        (σ.config.spatial f.unop.toOrderHom) (σ.fits.spatial _)).trans
          ((toSpread_spatial (ofSpread σ.I σ.config σ.fits) f.unop.toOrderHom).trans
            (congrArg (Spread.spatial f.unop.toOrderHom)
              (toSpread_ofSpread σ.I σ.config σ.fits))).symm)

/-- Passing to fitted configurations is bijective. -/
theorem isIso_tangToFitted : IsIso (tangToFitted K) :=
  ⟨fittedToTang K,
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
      refine eq_of_toSpread_eq ?_ ?_
      · rfl
      · exact toSpread_ofSpread σ.I (toSpread σ) fun _ ha i s ↦ between_of_mem_toSpread ha i s,
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
      refine Fitted.ext ?_ rfl
      exact toSpread_ofSpread σ.I σ.config σ.fits⟩

/-- **Forgetting the intervals of tangles of dimension zero is a weak equivalence.** -/
theorem isWeakEquivalence_toSpreadHom : IsWeakEquivalence (toSpreadHom K) := by
  have := isIso_tangToFitted K
  have e : toSpreadHom K = tangToFitted K ≫ fittedForget K :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_fittedForget K)

end TangleGeneral.DimensionZero

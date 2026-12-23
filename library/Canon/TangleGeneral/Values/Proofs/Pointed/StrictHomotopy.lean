import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.ValueAtLabel
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandStrict

/-!
# Homotopic restrictions of maps constant on a base

Maps out of two copies of a diagram joined by a family along the interval, sent to the base on the
copies of the base, give homotopic restrictions of maps constant on the base, read as pointed maps.

## Main results

* `TangleGeneral.Values.isHomotopic_strictPointed_map`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat
open TangleGeneral.Local (Diagram insertAt evVertex)
open TangleGeneral.DimensionOne

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {A₀ A Q₀ Q : Diagram N} {g : A₀ ⟶ A} {j : Q₀ ⟶ Q}
  (h : Q₀ ⋙ tensorRight Δ[1] ⟶ A₀) (v : Q ⋙ tensorRight Δ[1] ⟶ A)
  (w : Functor.whiskerRight j (tensorRight Δ[1]) ≫ v = h ≫ g)

/-- **The restrictions along the two ends of a family are homotopic.** -/
theorem isHomotopic_strictPointed_map (Z : Diagram N) (z : NUpleSimplicialSpace.Obj Z) :
    Canon.IsHomotopic
      (strictPointed g Z z ≫ pointedMapSpace.map
        (insertAt Q₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ h)
        (insertAt Q (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ v)
        (insertAt_comm h v w _) Z z)
      (strictPointed g Z z ≫ pointedMapSpace.map
        (insertAt Q₀ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ h)
        (insertAt Q (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ v)
        (insertAt_comm h v w _) Z z) := by
  have key : ∀ u : Fin 2, strictPointed g Z z ≫ pointedMapSpace.map
      (insertAt Q₀ (SSet.stdSimplex.obj₀Equiv.symm u) ≫ h)
      (insertAt Q (SSet.stdSimplex.obj₀Equiv.symm u) ≫ v) (insertAt_comm h v w _) Z z =
      (strictUnit g Z z ≫ (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm u)) ≫
        (β_ _ _).hom ≫ uncurry (boundaryFamilies (C := Z) h v w z))) ≫
          toPointedMapSpace z j := fun u ↦ by
    rw [lift_braiding_hom_assoc, ← Local.comp_evVertex, boundaryFamilies_evVertex, strictPointed,
      Category.assoc, Category.assoc, ← constFibreMap_toPointedMapSpace]
  rw [key 0, key 1]
  exact ((Canon.IsHomotopic.of_homotopy ((β_ _ _).hom ≫ uncurry (boundaryFamilies h v w z)) rfl
    rfl).precomp _).postcomp _

end TangleGeneral.Values

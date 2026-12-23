import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The representations at loop value one in which all diagrams act as one

At loop value one every diagram may act as the identity of a fixed Hilbert space: examples for
the tests of Hilbert representations of annular categories.
-/

namespace AnnularTL.Witnesses

universe u

/-- Every diagram acts as the identity of `E`, at loop value one. -/
noncomputable def constRep {X : Type} (size : X → ℕ)
    (Admissible : ∀ x y, Diagram (size x) (size y) → Prop)
    (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : HilbertRep.{u} size Admissible 1 where
  space _ := E
  map _ := ContinuousLinearMap.id ℂ E
  map_eq_of_looselyEquivalent _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := by simp
  inner_map _ _ _ _ := rfl

/-- The trivial representation of the shaded category on the line. -/
noncomputable def lineRep : ShadedRep 1 :=
  constRep ShadedObj.size _ ℂ

/-- The same on a plane. -/
noncomputable def planeRep : ShadedRep 1 :=
  constRep ShadedObj.size _ (EuclideanSpace ℂ (Fin 2))

end AnnularTL.Witnesses

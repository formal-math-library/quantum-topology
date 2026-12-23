import Canon.AlgebraicGeometry.Stack.BunG.GenericReduction
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.Algebra.Category.ModuleCat.Abelian

open CategoryTheory

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.GenericReduction

/-- Attempted carrier (not a witness): the homotopy coherent nerve of simplicial `ℚ`-modules, the
candidate for `V = Vect_ℚ` and `QCoh(Spec ℚ)`. Its `Quasicategory` instance is not available. -/
noncomputable def vectQ : SSet.{1} :=
  SimplicialNerve (SimplicialObject (ModuleCat.{0} ℚ))

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.GenericReduction

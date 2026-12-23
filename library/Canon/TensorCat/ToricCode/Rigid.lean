import Canon.FurtherTheory.VecG.Rigid
import Canon.TensorCat.ToricCode

/-!
# Duals in the toric code

The toric code category is graded vector spaces with trivial 3-cocycle, so it has the duals of
`Vec_G^ω` of `FurtherTheory.VecG.rigidCategory`.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory TensorCat groupCohomology.mulAbelianCocycles₃

/-- The duals of the toric code category are those of `Vec_G^ω`. -/
instance ToricCode.instRigidCategory : RigidCategory TensorCat.ToricCode.1 :=
  (VecG.rigidCategory (toCocycle TensorCat.ToricCode.cocycle) :
    RigidCategory (TensorCat.VecG ℂ (toCocycle TensorCat.ToricCode.cocycle)))

end FurtherTheory

end

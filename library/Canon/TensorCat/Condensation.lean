import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.Ostrik.RigidAlgebra.Separable
import Canon.TensorCat.RightModule.Monoidal

/-!
# Condensation in braided fusion categories

Let `A` be a condensable algebra in a braided fusion category `C` over a field `k`.  The
category `TensorCat.RightMod A` of right `A`-modules, with the tensor product over `A`, and
inside it the braided category `TensorCat.LocalMod A` of local modules, are built over any
braided monoidal category that has coequalizers preserved by the tensor product.  A fusion
category has them, by `TensorCat.IsMultitensor.hasCoequalizers`,
`TensorCat.IsMultitensor.preservesColimits_tensorLeft` and
`TensorCat.IsMultitensor.preservesColimits_tensorRight`.  If `C` has a ribbon structure that is
trivial on `A`, then `A` is a rigid algebra, by `TensorCat.IsCondensable.isRigidAlgebra`, and the
local modules inherit duals and the ribbon structure.  This file puts these facts next to the
constructions, for `Canon.TensorCat.Condensation.Statements`.
-/

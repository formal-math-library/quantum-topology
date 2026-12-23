/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GappedBoundary.Statements
import Canon.TensorCat.GappedBoundary.Proofs.LagrangianCriterion

example : type_of% @TensorCat.lagrangian_iff_localMod_isBraidedEquivalent_fgModuleCat := @TensorCat.lagrangian_iff_localMod_isBraidedEquivalent_fgModuleCat_proved
#print axioms TensorCat.lagrangian_iff_localMod_isBraidedEquivalent_fgModuleCat_proved

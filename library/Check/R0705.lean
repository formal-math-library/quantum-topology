/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GroupTheoretical.Statements
import Canon.TensorCat.GroupTheoretical.Proofs.EquivalenceCriterion

example : type_of% @TensorCat.isRightModuleEquivalent_twistedModuleCat_iff := @TensorCat.isRightModuleEquivalent_twistedModuleCat_iff_proved
#print axioms TensorCat.isRightModuleEquivalent_twistedModuleCat_iff_proved

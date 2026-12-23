/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Unitary.ModuleEquivalence.Statements
import Canon.TensorCat.Unitary.ModuleEquivalence.Proofs

example : type_of% @TensorCat.exists_moduleIso_isUnitaryModuleEquivalence := @TensorCat.exists_moduleIso_isUnitaryModuleEquivalence_proved
#print axioms TensorCat.exists_moduleIso_isUnitaryModuleEquivalence_proved

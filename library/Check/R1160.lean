/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lescop.Invariant.Statements
import Canon.Lescop.Invariant.Proofs

example : type_of% @Lescop.globalSurgeryFormula_wellDefined := @Lescop.globalSurgeryFormula_wellDefined_proved
#print axioms Lescop.globalSurgeryFormula_wellDefined_proved

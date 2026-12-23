/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Tau.Statements
import Canon.KnotFloer.Tau.Proofs

example : type_of% @KnotFloer.existsUnique_isTau_and_eq_of_concordant := @KnotFloer.existsUnique_isTau_and_eq_of_concordant_proved
#print axioms KnotFloer.existsUnique_isTau_and_eq_of_concordant_proved

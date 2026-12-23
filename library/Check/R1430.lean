/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Menasco.Statements
import Canon.Knot.Menasco.Proofs.Prime

example : type_of% @Knot.isPrime_and_not_isSplitLink_iff_isPrime_of_isAlternating := @Knot.isPrime_and_not_isSplitLink_iff_isPrime_of_isAlternating_proved
#print axioms Knot.isPrime_and_not_isSplitLink_iff_isPrime_of_isAlternating_proved

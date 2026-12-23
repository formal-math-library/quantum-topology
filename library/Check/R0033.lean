/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.PimsnerPopa.Statements
import Canon.Subfactor.PimsnerPopa.Proofs

example : type_of% @Subfactor.index_eq_one_iff_and_index_mul := @Subfactor.index_eq_one_iff_and_index_mul_proved
#print axioms Subfactor.index_eq_one_iff_and_index_mul_proved

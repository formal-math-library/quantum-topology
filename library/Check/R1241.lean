/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.YangLee.Statements
import Canon.YangLee.Proofs.StringNet

example : type_of% @YangLee.yangLee_stringNet_gapped_not_hermitian := @YangLee.yangLee_stringNet_gapped_not_hermitian_proved
#print axioms YangLee.yangLee_stringNet_gapped_not_hermitian_proved

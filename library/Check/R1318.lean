/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.NLTS.Statements
import Canon.Quantum.NLTS.Proofs.GoodCode

example : type_of% @Quantum.exists_good_css_ldpc_hamiltonians := @Quantum.exists_good_css_ldpc_hamiltonians_proved
#print axioms Quantum.exists_good_css_ldpc_hamiltonians_proved

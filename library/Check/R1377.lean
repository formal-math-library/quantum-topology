/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.JohnsonHomomorphism.Statements
import Canon.Surface.JohnsonHomomorphism.Proofs.KernelTheorem

example : type_of% @Surface.existsUnique_isJohnsonHomomorphism_and_ker_eq := @Surface.existsUnique_isJohnsonHomomorphism_and_ker_eq_proved
#print axioms Surface.existsUnique_isJohnsonHomomorphism_and_ker_eq_proved

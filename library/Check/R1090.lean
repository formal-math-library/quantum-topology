/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LMOV.Statements
import Canon.LMOV.Proofs.GenusExpansion

example : type_of% @LMOV.genusExpansion_finite := @LMOV.genusExpansion_finite_proved
#print axioms LMOV.genusExpansion_finite_proved

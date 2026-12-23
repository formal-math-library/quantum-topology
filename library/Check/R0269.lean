/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Metaplectic.Statements
import Canon.Metaplectic.Proofs

example : type_of% @Metaplectic.hasPropertyF_of_isMetaplectic := @Metaplectic.hasPropertyF_of_isMetaplectic_proved
#print axioms Metaplectic.hasPropertyF_of_isMetaplectic_proved

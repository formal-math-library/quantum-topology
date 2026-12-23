/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.ThreeSphere.Statements
import Canon.ChernSimons.ThreeSphere.Proofs

example : type_of% @ChernSimons.tHooftGenusExpansion := @ChernSimons.tHooftGenusExpansion_proved
#print axioms ChernSimons.tHooftGenusExpansion_proved

/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.YifiedHomology.Statements
import Canon.Soergel.YifiedHomology.Proofs.Lefschetz

example : type_of% @Soergel.hard_lefschetz_reduced := @Soergel.hard_lefschetz_reduced_proved
#print axioms Soergel.hard_lefschetz_reduced_proved

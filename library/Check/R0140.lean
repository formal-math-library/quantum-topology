/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kirby.Statements
import Canon.Kirby.Proofs.LickorishWallace

example : type_of% @Kirby.exists_isSurgery := @Kirby.exists_isSurgery_proved
#print axioms Kirby.exists_isSurgery_proved

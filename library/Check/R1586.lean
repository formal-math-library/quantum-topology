/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.OblomkovRozansky.Statements
import Canon.OblomkovRozansky.Proofs.BraidToSheaf

example : type_of% @OblomkovRozansky.braid_to_sheaf := @OblomkovRozansky.braid_to_sheaf_proved
#print axioms OblomkovRozansky.braid_to_sheaf_proved

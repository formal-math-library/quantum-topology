/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.OblomkovRozansky.Statements
import Canon.OblomkovRozansky.Proofs.BraidHomologyConj

example : type_of% @OblomkovRozansky.braidHomology_conj := @OblomkovRozansky.braidHomology_conj_proved
#print axioms OblomkovRozansky.braidHomology_conj_proved

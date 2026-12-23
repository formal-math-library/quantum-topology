/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Yamada.Statements
import Canon.Braid.Yamada.Proofs

example : type_of% @Braid.exists_vogel_braiding := @Braid.exists_vogel_braiding_proved
#print axioms Braid.exists_vogel_braiding_proved

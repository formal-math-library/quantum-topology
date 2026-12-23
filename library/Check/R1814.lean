/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityFoundations.Yoneda.Statements
import Canon.InfinityFoundations.Yoneda.Proofs

example : type_of% @InfinityFoundations.yoneda_and_presheaves := @InfinityFoundations.yoneda_and_presheaves_proved
#print axioms InfinityFoundations.yoneda_and_presheaves_proved

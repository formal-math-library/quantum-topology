/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.JonesTower.Statements
import Canon.Subfactor.JonesTower.Proofs

example : type_of% @Subfactor.temperleyLieb_jones_relations := @Subfactor.temperleyLieb_jones_relations_proved
#print axioms Subfactor.temperleyLieb_jones_relations_proved

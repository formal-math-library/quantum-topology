/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SeibergWitten.Chamber.Statements
import Canon.SeibergWitten.Chamber.Proofs.Milnor

example : type_of% @SeibergWitten.isInvariant_eq_milnorTorsion := @SeibergWitten.isInvariant_eq_milnorTorsion_proved
#print axioms SeibergWitten.isInvariant_eq_milnorTorsion_proved

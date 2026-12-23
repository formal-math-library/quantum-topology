/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SeibergWitten.Count.Statements
import Canon.SeibergWitten.Count.Proofs

example : type_of% @SeibergWitten.isMonopoleCount_iff_of_homologous := @SeibergWitten.isMonopoleCount_iff_of_homologous_proved
#print axioms SeibergWitten.isMonopoleCount_iff_of_homologous_proved

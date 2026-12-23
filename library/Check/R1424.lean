/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.Modularity.Statements
import Canon.VolumeConjecture.Modularity.Proofs

example : type_of% @VolumeConjecture.bettinDrappeau_modularity := @VolumeConjecture.bettinDrappeau_modularity_proved
#print axioms VolumeConjecture.bettinDrappeau_modularity_proved

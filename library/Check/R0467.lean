/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SeibergWitten.Invariant.Statements
import Canon.SeibergWitten.Invariant.Proofs.TuraevChamber

example : type_of% @SeibergWitten.isChamberInvariant_iff_eq_tExpansion_maximalAbelianTorsion := @SeibergWitten.isChamberInvariant_iff_eq_tExpansion_maximalAbelianTorsion_proved
#print axioms SeibergWitten.isChamberInvariant_iff_eq_tExpansion_maximalAbelianTorsion_proved

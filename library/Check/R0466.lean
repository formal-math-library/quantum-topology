/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SeibergWitten.Invariant.Statements
import Canon.SeibergWitten.Invariant.Proofs.Turaev

example : type_of% @SeibergWitten.isInvariant_iff_eq_coeff_maximalAbelianTorsion := @SeibergWitten.isInvariant_iff_eq_coeff_maximalAbelianTorsion_proved
#print axioms SeibergWitten.isInvariant_iff_eq_coeff_maximalAbelianTorsion_proved

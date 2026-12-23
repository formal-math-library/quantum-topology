/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.HigherCentralCharge.Statements
import Canon.TensorCat.HigherCentralCharge.Proofs.InfiniteRank

example : type_of% @TensorCat.infiniteRank_closure_torsion_anisotropic_sSimple := @TensorCat.infiniteRank_closure_torsion_anisotropic_sSimple_proved
#print axioms TensorCat.infiniteRank_closure_torsion_anisotropic_sSimple_proved

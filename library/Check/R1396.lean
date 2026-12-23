/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.GromovNorm.Statements
import Canon.Manifold3.GromovNorm.Proofs.TorusPieces

example : type_of% @Manifold3.smallBoundaryVolume_eq_tsum_jsjPieces := @Manifold3.smallBoundaryVolume_eq_tsum_jsjPieces_proved
#print axioms Manifold3.smallBoundaryVolume_eq_tsum_jsjPieces_proved

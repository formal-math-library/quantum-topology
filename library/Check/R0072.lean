/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.CullerShalen.Statements
import Canon.Manifold3.CullerShalen.Proofs.PositiveDimension

example : type_of% @Manifold3.exists_surface_of_one_le_dim_characterVariety := @Manifold3.exists_surface_of_one_le_dim_characterVariety_proved
#print axioms Manifold3.exists_surface_of_one_le_dim_characterVariety_proved

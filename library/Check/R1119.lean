/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.DiscStringLink.Milnor.Statements
import Canon.Knot.DiscStringLink.Milnor.Proofs

example : type_of% @DiscStringLink.linkHomotopic_iff_milnorInvariant_eq := @DiscStringLink.linkHomotopic_iff_milnorInvariant_eq_proved
#print axioms DiscStringLink.linkHomotopic_iff_milnorInvariant_eq_proved

/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex.Statements
import Canon.Khovanov.JonesWenzlProjector.TwistComplex.Proofs

example : type_of% @BarNatan.twistComplex_tendsto_projector := @BarNatan.twistComplex_tendsto_projector_proved
#print axioms BarNatan.twistComplex_tendsto_projector_proved

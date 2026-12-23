/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.SeifertInvariants.Statements
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy

example : type_of% @Manifold3.seifertFibrations_isotopic := @Manifold3.seifertFibrations_isotopic_proved
#print axioms Manifold3.seifertFibrations_isotopic_proved

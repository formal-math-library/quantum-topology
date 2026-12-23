/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold.Statements
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold.Proofs.MultipleCover

example : type_of% @GromovWitten.multipleCoverFormula_resolvedConifold := @GromovWitten.multipleCoverFormula_resolvedConifold_proved
#print axioms GromovWitten.multipleCoverFormula_resolvedConifold_proved

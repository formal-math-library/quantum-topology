/-
The λ-lattices that come from subfactors.
-/
import Canon.Subfactor.StandardInvariant

/-!
# λ-lattices realised by subfactors

The higher relative commutants of a subfactor form a λ-lattice.  Popa's reconstruction theorem says
which λ-lattices arise in this way.

## Main definition

* `Published2.LambdaLattice.IsRealised G`: the λ-lattice `G` is the standard invariant of a subfactor.
-/

namespace Published2.LambdaLattice

open Subfactor

universe u v

/-- The λ-lattice `G` is **realised by a subfactor**: it is the standard invariant of an inclusion
`N ⊆ M` of factors of type II₁ of finite index, that is, the lattice of the higher relative commutants
of its Jones tower.  The index of the inclusion is then the square of the modulus of `G`.

See more: chen-standard-lambda-lattices p.11
See more: chen-standard-lambda-lattices p.1 -/
def IsRealised {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (G : CommutingSquareLattice 𝔄) : Prop :=
  ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (N M : VonNeumannAlgebra H), IsStandardInvariant N M G

end Published2.LambdaLattice

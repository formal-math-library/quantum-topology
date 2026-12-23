import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finite torsion-free algebras

An algebra `A` over a commutative ring `O` is finite torsion-free when, as an `O`-module through
its structure map, it is finitely generated and has no nonzero torsion. For the complete
noetherian local algebras over a complete discrete valuation ring `O` these are the objects that
Darmon, Diamond and Taylor call finite flat: over a discrete valuation ring, a finitely
generated module without torsion is flat, and free.

## Main definitions

* `Algebra.IsFiniteTorsionFree O A`: the `O`-algebra `A` is finitely generated and torsion-free
  as an `O`-module.
-/

namespace Algebra

/-- The algebra `A` over the commutative ring `O` is finitely generated as an `O`-module and has
no nonzero `O`-torsion: an element of `O` that is not a zero divisor kills no nonzero element of
`A`. For the complete noetherian local `O`-algebras with the residue field of `O`, over a
complete discrete valuation ring `O`, these are the finite flat objects.

See more: darmon-diamond-taylor-flt p.138
Convention: torsion is read with the elements of `O` that are not zero divisors, so that over a domain no nonzero element of `O` kills a nonzero element of `A`; every commutative ring `O` and every commutative `O`-algebra `A` are allowed, and outside Dedekind domains such an algebra need not be flat. -/
def IsFiniteTorsionFree (O A : Type*) [CommRing O] [CommRing A] [Algebra O A] : Prop :=
  Module.Finite O A ∧ Module.IsTorsionFree O A

end Algebra

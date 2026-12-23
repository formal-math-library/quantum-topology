/-
The Wang sequence of chains with twisted coefficients.
-/
import Canon.Lemmas.Links3.TwistedHomology.Wang
import Mathlib.Algebra.Homology.ShortComplex.Basic

/-!
# The Wang sequence of an infinite cyclic covering

The chains of a space, with coefficients twisted by a character, are the quotient of the chains of
an infinite cyclic covering by the image of an operator that is given by the generating deck
transformation.

## Main definition

* `Published3.wangSequence`: this short sequence of chain complexes, from which the Wang sequence of
  homology groups comes.
-/

universe u

open CategoryTheory Published3.TwistedHomology

noncomputable section

namespace Published3

/-- The *short exact sequence of the chain complexes of an infinite cyclic covering*, with
coefficients twisted by a character.  Its long exact homology sequence is the Wang sequence of the
covering.  Let a group `G` act on a simplicial set `L`, and let `A` be a representation of `G` on
which `G` acts by scalars, through a character `χ` with values in the commutative ring `k`.  For an
element `z` of `G` and an element `a` of `A` these are the maps of chain complexes
`C_*(L; k) ⟶ C_*(L; k) ⟶ C_*(L) ⊗_{k[G]} A`.
The first sends a simplex `x` to `χ(z) z x - x`, and the second sends it to the class of `x ⊗ a`.
If `L` are the singular simplices of an infinite cyclic covering `E` of a space `X`, `z` generates
the group of deck transformations and `a` generates the free module `A` of rank one, this is the
short exact sequence `0 ⟶ C_*(E) ⟶ C_*(E) ⟶ C_*(X; A) ⟶ 0`.  For trivial coefficients its first map
is `z - 1`.

Original citation: Milnor, Infinite cyclic coverings.
See more: standard notion (Kulikov, Alexander modules of irreducible C-groups, arXiv:math/0603165, Section 4.1,
before (22) (after Milnor, 1968))
Convention: L is any simplicial set with an action, and z and a are any elements; the sequence is short exact if z generates an infinite cyclic group that acts freely and a generates the free module A. -/
def wangSequence {k G : Type u} [CommRing k] [Group G] (L : SimplicialObject (Action (Type u) G))
    {A : Rep.{u} k G} (χ : G →* k) (hA : ∀ g a, A.ρ g a = χ g • a) (a : A.V) (z : G) :
    ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk (χ z • SSet.chainComplexMap (translation L z) (ModuleCat.of k k) - 𝟙 _)
    (chainsToTwistedChains L A a) (smul_translation_sub_comp (hA z a))

end Published3

end

/-
Orbit counting with orientations.
-/
import Canon.Published3.OrbitCounting.Modification
import Mathlib.Data.Finset.Prod

/-!
# Orbit counting with orientations

The orbits of the pairings of a normal surface are its components.  To find out whether the surface
has a transverse orientation, perhaps one that is given on some elementary discs, each number is
taken twice, once with each of its two orientations, and the pairings are lifted to the numbers with
orientations.  Both copies of a number have a weight of their own, for example the signed
intersection number of the disc with an edge, which changes its sign with the orientation.

## Main definitions

* `Published3.OrbitCounting.OrientedPairingSystem`: a system of pairings that keep or exchange the
  orientations.
* `Published3.OrbitCounting.OrientedPairingSystem.SameLift`: the orbits of the numbers with
  orientations.
* `Published3.OrbitCounting.OrientedPairingSystem.census`: the total weights of these orbits.
-/

namespace Published3.OrbitCounting

/-- An input of the orbit counting algorithm **with orientations**.  Every number has two
orientations, one of which is called positive, and a weight for each of them: `weight x false` is
the weight of `x` with the positive orientation and `weight x true` that of `x` with the negative
one.  A pairing carries the positive orientations of the numbers in its domain either to the
positive or to the negative ones of their partners.

See more: lackenby-certification-knottedness p.79
Convention: the orientations of the source are the transverse orientations of the elementary discs of a surface; here they are abstract, and the size is the number of the discs, half of the `N` of the source, which counts each disc with both orientations. -/
structure OrientedPairingSystem (A : Type*) extends PairingSystem (Bool → A) where
  /-- The pairings, with the sign `true` for those that carry positive orientations to negative
  ones. -/
  signed : Multiset (IntervalPairing × Bool)
  map_fst_signed : signed.map Prod.fst = pairings

namespace OrientedPairingSystem

variable {A : Type*}

/-- Two **numbers with orientations** lie in the same orbit if some pairings and inverses of
pairings carry the first one to the second.  The orientation is `false` if it is positive.

See more: lackenby-certification-knottedness p.79 -/
def SameLift (S : OrientedPairingSystem A) : ℤ × Bool → ℤ × Bool → Prop :=
  Relation.EqvGen fun p q => ∃ g ∈ S.signed, p.1 ∈ g.1.domain ∧ q = (g.1.map p.1, g.2 ^^ p.2)

open Classical in
/-- The **output of the orbit counting algorithm with orientations**: the total weights of the
orbits of the numbers with orientations, each orbit counted once.

See more: lackenby-certification-knottedness p.73
See more: lackenby-certification-knottedness p.79
Convention: the numbers with orientations are pairs, where the source takes the first half of its numbers for one orientation and the second half for the other one. -/
noncomputable def census [AddCommMonoid A] (S : OrientedPairingSystem A) : Multiset A :=
  ((Finset.Icc 1 (S.size : ℤ) ×ˢ {false, true}).image fun p =>
    {q ∈ Finset.Icc 1 (S.size : ℤ) ×ˢ {false, true} | S.SameLift p q}).val.map fun o =>
      ∑ p ∈ o, S.weight p.1 p.2

end OrientedPairingSystem

end Published3.OrbitCounting

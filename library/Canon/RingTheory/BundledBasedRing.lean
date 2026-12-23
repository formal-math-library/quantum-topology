/-
Based rings as objects: a ring, its distinguished basis and its involution in one structure.
-/
import Canon.RingTheory.ZPlusRing

/-!
# Bundled based rings

`IsBasedRing b` of `Canon.RingTheory.ZPlusRing` is a property of a `ℤ`-basis `b` of a ring that
is already given.  Here the ring, the index set, the basis and the involution of the index set
are the fields of one structure, so that a based ring is a single term: an object that a
construction such as "the categorifications of a based ring" can take as its argument, and
that an example such as the Tambara–Yamagami ring can be.

* `BundledBasedRing`: a based ring with its ring, its basis and its involution.

The involution is recorded, where `IsBasedRing` asks that one exists: a based ring has exactly
one, so nothing is chosen.
-/

universe u

/-- A **based ring** as one object: a ring `carrier`, a `ℤ`-basis `basis` of it indexed by
`Index`, and a map `star` of `Index`, written `i ↦ i*`, such that

* the ring with this basis is a based ring in the sense of `IsBasedRing`: the products of two
  basis elements and the identity have non-negative coordinates, and an involution of the index
  set as follows exists;
* `star` is that involution: `(i*)* = i`, the additive map that sends `basis i` to
  `basis (i*)` reverses products, so that it is an anti-involution of the ring, and, with `τ`
  the additive map to `ℤ` that is `1` on the basis elements occurring in the identity and `0`
  on the others, `τ (basis i * basis j)` is `1` for `i = j*` and `0` for `i ≠ j*`.

Convention: the involution, whose existence is what the source asks, is a field here; a based ring has exactly one such involution, so the field adds no choice.

See more: egno-tensor-categories p.66 -/
structure BundledBasedRing : Type (u + 1) where
  /-- The underlying ring. -/
  carrier : Type u
  /-- The ring structure of `carrier`. -/
  [ring : Ring carrier]
  /-- The set that indexes the distinguished basis. -/
  Index : Type u
  /-- The distinguished basis. -/
  basis : Module.Basis Index ℤ carrier
  /-- The ring with its basis is a based ring. -/
  isBasedRing : IsBasedRing basis
  /-- The involution `i ↦ i*` of the index set. -/
  star : Index → Index
  /-- `(i*)* = i`. -/
  star_involutive : Function.Involutive star
  /-- The additive map `basis i ↦ basis (i*)` reverses products. -/
  star_mul : ∀ x y : carrier, basis.constr ℤ (fun i => basis (star i)) (x * y) =
    basis.constr ℤ (fun i => basis (star i)) y * basis.constr ℤ (fun i => basis (star i)) x
  /-- `τ (basis (j*) * basis j) = 1`. -/
  tau_star_mul : ∀ j, ZPlusRingB.tau basis (basis (star j) * basis j) = 1
  /-- `τ (basis i * basis j) = 0` for `i ≠ j*`. -/
  tau_mul_of_ne : ∀ i j, i ≠ star j → ZPlusRingB.tau basis (basis i * basis j) = 0

namespace BundledBasedRing

instance (R : BundledBasedRing.{u}) : Ring R.carrier :=
  R.ring

end BundledBasedRing

/-
The cases in the uniqueness of Seifert fibrations up to isotopy.
-/
import Canon.Published3.Seifert.EulerNumber

/-!
# The cases of the uniqueness of Seifert fibrations

Most closed orientable 3-manifolds have at most one Seifert fibration up to isotopy.  The exceptions
are recognised from the Seifert invariants.  Off the list the fibrations over a sphere with three
cone points need arguments of their own, when the manifold contains no incompressible surface.

## Main definitions

* `Published3.Seifert.HasTriangleBase I`: the base is a sphere with exactly three cone points.
* `Published3.Seifert.IsSmallTriangle I`: moreover the Euler number is not zero.
* `Published3.Seifert.IsIsotopyException I`: the invariants `I` are on the list of exceptions.
-/

open Manifold3

namespace Published3.Seifert

/-- The base of a Seifert fibration with the normalised invariants `I` is a **triangle orbifold**
`S²(p, q, r)`: a sphere with exactly three cone points.

See more: hara-kitayama-character-varieties-splittings p.29
Convention: the invariants are normalised, so that every pair is a cone point of order at least 2; the source has the orders at least 3. -/
def HasTriangleBase (I : SeifertSymbol) : Prop :=
  I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 3

/-- The normalised invariants `I` are those of a **small Seifert manifold that is not Haken** and
has three exceptional fibres: the base is a sphere with exactly three cone points, and the Euler
number is not zero.

See more: hara-kitayama-character-varieties-splittings p.29
Convention: the invariants are normalised, so that every pair is a cone point of order at least 2; that the first homology group is finite is expressed by the Euler number. -/
def IsSmallTriangle (I : SeifertSymbol) : Prop :=
  HasTriangleBase I ∧ symbolEulerNumber I ≠ 0

/-- The normalised Seifert invariants `I` are on the **list of exceptions to the uniqueness of
Seifert fibrations up to isotopy**: a closed orientable 3-manifold that has no fibration on the list
has at most one Seifert fibration up to isotopy.  The invariants on the list are of one of these
kinds:

1. a sphere with at most two cone points as base, for the 3-sphere, the lens spaces and `S² × S¹`;
2. a sphere with three cone points of orders `2`, `2`, `n`, for the prism manifolds;
3. a projective plane with at most one cone point, for `RP³ # RP³`, prism manifolds and lens spaces;
4. Euler number zero over one of four flat bases, for the 3-torus, the mapping torus of `-1` on the
   2-torus and the Hantzsche–Wendt manifold: the torus, the sphere with four cone points of order
   `2`, the Klein bottle, and the projective plane with two cone points of order `2`.

See more: standard textbooks
Convention: the list is the one up to isotopy, longer than the one up to isomorphism: the 3-torus and the Hantzsche–Wendt manifold have isomorphic fibrations that are not isotopic. -/
def IsIsotopyException (I : SeifertSymbol) : Prop :=
  (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs ≤ 2) ∨
  (I.orientableBase = true ∧ I.genus = 0 ∧ ∃ n, I.pairs.map Prod.fst = {2, 2, n}) ∨
  (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs ≤ 1) ∨
  symbolEulerNumber I = 0 ∧
    ((I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) ∨
      (I.orientableBase = true ∧ I.genus = 0 ∧ I.pairs.map Prod.fst = {2, 2, 2, 2}) ∨
      (I.orientableBase = false ∧ I.genus = 2 ∧ I.pairs = 0) ∨
      (I.orientableBase = false ∧ I.genus = 1 ∧ I.pairs.map Prod.fst = {2, 2}))

end Published3.Seifert

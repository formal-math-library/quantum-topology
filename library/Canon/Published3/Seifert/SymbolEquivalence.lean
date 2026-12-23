/-
Seifert invariants of the same closed 3-manifold.
-/
import Canon.Manifold3.SeifertInvariants

/-!
# Seifert invariants of the same 3-manifold

A closed Seifert fibre space that is covered neither by the 3-sphere nor by `S² × ℝ` has, up to the
orientation, exactly one tuple of normalised Seifert invariants, apart from one flat manifold, which
has a fibration over the Klein bottle and another one over the sphere.

## Main definitions

* `Published3.Seifert.reverseSymbol I`: the invariants for the reversed orientation.
* `Published3.Seifert.kleinBottleSymbol`, `Published3.Seifert.pillowcaseSymbol`: the invariants of
  the two fibrations of the flat manifold.
* `Published3.Seifert.IsEquivalentSymbol I J`: the tuples `I` and `J` belong to one manifold.
-/

namespace Published3.Seifert

open Manifold3 (SeifertSymbol)

/-- The Seifert invariants `(-b - r, Σ; (α₁, α₁ - β₁), …, (α_r, α_r - β_r))` that a Seifert fibre
space with the invariants `(b, Σ; (α₁, β₁), …, (α_r, β_r))` has after its orientation is reversed.
They are normalised if the given ones are.

See more: wilkes-profinite-rigidity-seifert p.24 -/
def reverseSymbol (I : SeifertSymbol) : SeifertSymbol where
  b := -I.b - I.pairs.card
  orientableBase := I.orientableBase
  genus := I.genus
  pairs := I.pairs.map fun x => (x.1, x.1 - x.2)

/-- The Seifert invariants of the fibration of the flat manifold `S¹ ×~ S¹ ×~ S¹` over the Klein
bottle: no exceptional fibres, and `b = 0`.

Original citation: Orlik, Seifert Manifolds; Scott, The geometries of 3-manifolds.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Corollary
10.3.13, Corollary 10.3.35, Theorem 10.4.19; after Scott, 1983) -/
def kleinBottleSymbol : SeifertSymbol where
  b := 0
  orientableBase := false
  genus := 2
  pairs := 0

/-- The Seifert invariants of the fibration of the flat manifold `S¹ ×~ S¹ ×~ S¹` over the sphere:
four exceptional fibres with the invariants `(2, 1)`, and `b = -2`.

Original citation: Orlik, Seifert Manifolds; Scott, The geometries of 3-manifolds.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Corollary
10.3.13, Corollary 10.3.35, Theorem 10.4.19; after Scott, 1983) -/
def pillowcaseSymbol : SeifertSymbol where
  b := -2
  orientableBase := true
  genus := 0
  pairs := {(2, 1), (2, 1), (2, 1), (2, 1)}

/-- Two tuples of normalised Seifert invariants are **equivalent** if they are equal, or one is the
other after a reversal of the orientation, or they are the two of the flat manifold
`S¹ ×~ S¹ ×~ S¹`.  Over base orbifolds of non-positive Euler characteristic this means that the
closed manifolds with these invariants are homeomorphic, where a homeomorphism may reverse the
orientation.

Original citation: Orlik, Seifert Manifolds; Scott, The geometries of 3-manifolds.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Corollary
10.3.13, Corollary 10.3.35, Theorem 10.4.19; after Scott, 1983)
Convention: equivalent are the invariants of homeomorphic total spaces, orientation ignored, over bases of non-positive Euler characteristic; so the two fibrations of one flat manifold, over the Klein bottle and over the sphere, are equivalent. -/
def IsEquivalentSymbol (I J : SeifertSymbol) : Prop :=
  J = I ∨ J = reverseSymbol I ∨ I = kleinBottleSymbol ∧ J = pillowcaseSymbol ∨
    I = pillowcaseSymbol ∧ J = kleinBottleSymbol

end Published3.Seifert

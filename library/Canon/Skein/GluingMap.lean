/-
The gluing map of stated skein algebras, as a linear map given by a sum over states.
-/
import Canon.Skein.StatedAlgebra
import Canon.Skein.TangleLift
import Canon.Surface.EdgeGluing

/-!
# The gluing map of stated skein algebras

Let `S₀` be a punctured surface with two different boundary arcs `a` and `b`, and let `S` be the
surface obtained by gluing `a` to `b`, with the projection `pr : S₀ → S`; the two arcs have one
image `c` in `S`.  A stated tangle of `S` which is transverse to `c × ℝ`, with vertical framing
and distinct heights there, is cut along `c` into a tangle of `S₀`.  The cut tangle has the old
ends, which keep their states, and for every point of the tangle over `c` two new ends, one over
`a` and one over `b`.  The gluing map sends the class of the tangle to the sum of the classes of
the cut tangle over all the ways of giving the same state to the two new ends of each pair.

Here the map is a linear map and the formula is a relation between the map and the gluing.  That
the formula does not depend on the tangle in its class, so that there is such a map, and that
the map is a homomorphism of algebras, is the splitting theorem, whose homomorphism is
`Skein.IsSplittingHom` in `Canon.Skein.Splitting`.

## Main definitions

* `Skein.IsGluingMap.cuts pr T`: the cuts of the stated tangle `T` of `S`, the stated tangles of
  `S₀` which are `T` cut along the arc, with the states of `T` at the old ends and one state at
  the two new ends of each pair.
* `Skein.IsGluingMap a b pr i`: the surface `S` is `S₀` with its boundary arcs `a` and `b` glued
  by `pr`, and the map `i` is linear and sends the class of every stated tangle transverse to
  the arc to the sum of the classes of its cuts.
-/

namespace Skein

open scoped Manifold ContDiff

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {R : Type*} [CommRing R] {r : Rˣ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₀] in
/-- The *cuts* of the stated tangle `T` of the surface `S` along the projection `pr : S₀ → S`,
which glues two boundary arcs of `S₀`: the stated tangles `T₀` of the surface `S₀` such that

* the bands of `T₀` are the preimage of the bands of `T` under `(z, h) ↦ (pr z, h)`: the tangle
  `T₀` is `T` cut along the arc along which `S₀` is glued;
* the ends of `T₀` over the points which `pr` sends to the boundary of `S` are the ends of `T`,
  and they keep their states;
* two ends of `T₀` which `pr` glues to each other, at the same height over two points with the
  same image, have the same state.  These are the new ends: every point where `T` crosses the
  arc gives one end over each of the two glued boundary arcs.

So a cut of `T` is the cut tangle with a state `(s, s₀, s)`: the state `s₀` of `T` at the old
ends, and a state `s` of the crossing points used at the new ends over both arcs. -/
def IsGluingMap.cuts (pr : S₀ → S) (T : StatedSurfaceTangle I S) :
    Set (StatedSurfaceTangle I S₀) :=
  {T₀ | T₀.1.1 = Prod.map pr id ⁻¹' T.1.1 ∧
    (∀ l, ∀ p : S₀ × ℝ, pr p.1 ∈ I.boundary S → (p ∈ T₀.1.2 l ↔ (pr p.1, p.2) ∈ T.1.2 l)) ∧
    ∀ l, ∀ p p' : S₀ × ℝ, pr p.1 = pr p'.1 → p.2 = p'.2 → (p ∈ T₀.1.2 l ↔ p' ∈ T₀.1.2 l)}

/-- The map `i` from the stated skein algebra of `S` to the stated skein algebra of `S₀` is the
*gluing map* of the gluing of the boundary arcs `a` and `b` of `S₀`.  That is:

* the oriented surface `S` is obtained from the oriented punctured surface `S₀` by gluing its
  two different boundary arcs `a` and `b` to each other, with the projection `pr : S₀ → S`
  (`Surface.IsEdgeGluing`); the two arcs have the same image `c = pr '' a = pr '' b`;
* the map `i` is linear over the ring of coefficients;
* for every stated tangle `T` of `S` which is transverse to `c × ℝ`, with vertical framing and
  pairwise distinct heights at its points over `c`
  (`Skein.StatedTangle.IsVerticallyTransverse`), the image under `i` of the class of `T` is the
  sum of the classes of the cuts of `T` (`Skein.IsGluingMap.cuts`).

A cut of `T` is the tangle `T` cut along `c`, a tangle of `S₀`, with the states of `T` at the
ends which come from `T` and, for every point where `T` crosses `c`, one state at the two new
ends over `a` and over `b`.  So the sum runs over the states `s` of the crossing points, and its
term for `s` is the class of the cut tangle with the state `(s, s₀, s)`, where `s₀` is the state
of `T`.

The map goes from the stated skein algebra of the glued surface to that of the surface with the
two arcs.  Only its values on the classes of the transverse tangles are prescribed; that these
values do not depend on the tangle in its class, so that such a map exists, is not part of the
relation, and neither is the fact that the map respects products.

See more: korinman-unicity-reduced-stated p.5
See more: korinman-stated-skein-survey p.7
See more: le-triangular p.2
Convention: the glued surface `S` and the projection `pr` are given, not built from `S₀`; surfaces are thickened by `ℝ`, not `(0,1)`; a framed tangle is a system of bands; the sum over the states of the crossing points is a `finsum` over the cut tangles, which are finitely many.
-/
def IsGluingMap (a b : Set S₀) (pr : S₀ → S) (i : StatedSkein o R r → StatedSkein o₀ R r) :
    Prop :=
  Surface.IsEdgeGluing o₀ o a b pr ∧ IsLinearMap R i ∧
  ∀ T : StatedSurfaceTangle I S, T.IsVerticallyTransverse (pr '' a) →
    i (StatedSkein.mk o R r T) = ∑ᶠ T₀ ∈ IsGluingMap.cuts pr T, StatedSkein.mk o₀ R r T₀

end Skein

/-
Monomials in a family of compatible arcs of a marked surface, in the skein algebra of Muller.
-/
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.QuantumBracelet

/-!
# Monomials in the arcs of a triangulation

Let `(S, P)` be a marked surface and `Sk_q(S, P)` its skein algebra, in the sense of Muller, over
a ring with a square root `v` of `q`.  A finite family `Δ` of simple arcs `x i` between marked
points, no two of them isotopic and no two of them meeting away from the marked points, is a
simple multicurve; a triangulation of the marked surface is such a family that cannot be
enlarged.  For exponents `α i ≥ 0`, the multicurve `Δ^α` has `α i` parallel copies of the arc
`x i` for each `i`, and its class `[Δ^α]` in the skein algebra, with all the ends at a marked
point at one height, is the monomial of exponent `α` in the arcs: a cluster monomial, when `Δ`
is a triangulation.

The multicurve `Δ^α` is recorded as a weighted collection of curves, the arc `x i` with the
weight `α i`, and its class is the class of Muller of this collection
(`Skein.MullerSkein.IsBraceletClass`), in which an arc of weight `a` enters as `a` parallel
copies.

## Main definitions

* `Skein.MullerSkein.IsArcMonomial MS R v x α m`: the element `m` of the skein algebra of the
  marked surface `MS` is the monomial `[Δ^α]` in the arcs `x i`, with the exponents `α i`.
-/

open scoped Manifold ContDiff

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {P : Set S}

/-- The element `m` of the skein algebra of the marked surface `MS`, the oriented surface `S`
with the finite set `P` of marked points on its boundary, over `R` at the parameter `q = v ^ 2`,
is the *monomial* `[Δ^α]` *in the arcs* `x i`, *with the exponents* `α i`, for `i` in the finite
index type `ι`:

* the sets `x i` are different for different indices, and each of them contains a marked point;
* taken once each, they form an integer lamination of `(S, P)`: each is a simple arc between
  marked points, no two of them meet away from the marked points, and no two are isotopic;
* `m` is the class of Muller of the collection in which the arc `x i` has the weight `α i`:
  the class of the simple multicurve `Δ^α` that has `α i` parallel copies of the arc `x i` for
  each `i` and no other component, with all the ends at a marked point at one height.

So `Δ = {x i}` is a simple multicurve of arcs, no two of them homotopic, labelled by `ι`.  A
triangulation is such a family that is contained in no larger one, and its monomials, the
cluster monomials, are the elements `m` for which the relation holds with some `α`.  The class
`[Δ^α]` is formed in the same way whether `Δ` is maximal or not, so the relation does not ask
`Δ` to be maximal, nor the marked surface to have a triangulation: the monomials in a part of a
triangulation are its monomials with the exponent `0` on the other arcs.

Nothing is chosen: a family of arcs with exponents has at most one monomial, and the monomial
with all the exponents `0` is `1`.  For arcs `x_1, …, x_n` the monomial is
`q ^ (-1/2 ∑_{i<j} Λ_ij α_i α_j) [x_1] ^ α_1 ⋯ [x_n] ^ α_n` (Muller, Proposition 6.4).  An arc
is a curve through a marked point; curves that are not homotopic are curves that are not
isotopic, as in `MarkedSurface.IsIntegerLamination`; and `v` is Muller's `q ^ (1/2)`.

See more: muller-skein-cluster-marked-surfaces p.23
Convention: the standing assumption that `Δ = {x i}` is a triangulation is dropped: `Δ` is any simple multicurve of arcs (curves through a marked point), no two isotopic, maximal or not; the class of `Δ^α` is formed as for a triangulation: `IsBraceletClass` of the arcs `x i` with weights `α i`; `q = v ^ 2`. -/
def IsArcMonomial (MS : Skein.MarkedSurface S P) (R : Type*) [CommRing R] (v : Rˣ) {ι : Type*}
    [Fintype ι] (x : ι → Set S) (α : ι → ℕ) (m : MullerSkein MS.orientation P R (v ^ 2)) :
    Prop :=
  Function.Injective x ∧ (∀ i, (x i ∩ P).Nonempty) ∧
    MarkedSurface.IsIntegerLamination P (∑ i, Finsupp.single (x i) 1) ∧
    IsBraceletClass MS.orientation P R v (∑ i, Finsupp.single (x i) (α i)) m

end Skein.MullerSkein

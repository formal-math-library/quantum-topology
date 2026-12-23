/-
Cutting a stated boundary tangle of a thickened surface into the pieces of the surface.
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lifting tangles to the pieces of a cut surface

When a surface `S` is cut open along an arc, a boundary tangle of `S × ℝ` that crosses the arc
in the right way, vertically transversely, is cut into boundary tangles of the pieces, and a
state of the tangle together with a choice of labels at the cuts gives states of the pieces.
The pieces are related to `S` by maps `j : S₁ → S`, such as the projection that glues two
boundary edges of `S₁`, or the characteristic maps of the faces of an ideal triangulation of `S`.

## Main definitions

* `Skein.StatedTangle.IsVerticallyTransverse c T`: the stated tangle `T` of the surface `S` is
  transversal to `c × ℝ`, and its points over `c` have vertical framing and distinct heights.
* `Skein.StatedTangle.IsJointlyVerticallyTransverse c T`: the same for all the subsets `c k` of
  a family at once, with one parametrisation of `T`.
* `Skein.StatedTangle.IsFaceLift j T T₁`: the family of stated tangles `T₁ f` of `S₁ × ℝ` is a
  lift of the stated tangle `T` of `S × ℝ` along the family of maps `j f : S₁ → S`.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] {X : Set S} {X₁ : Set S₁} {L : Type*}

variable (I) in
/-- The curve `γ` of the surface `S` *crosses* the subset `c` *transversally* at the time `t`:
on a neighbourhood of the point `γ t` the set `c` is the zero set of a smooth real function `φ`,
and the function `φ ∘ γ` has a nonzero derivative at `t`.  So near this point `c` is a smooth
curve, and `γ` meets it there without being tangent to it. -/
def IsTransverseAtB (c : Set S) (γ : ℝ → S) (t : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (γ t), ∃ φ : S → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧ c ∩ U = {z ∈ U | φ z = 0} ∧
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (φ ∘ γ) d t

variable (I) in
/-- The band parametrised by `b`, the first variable running along the band and the second one
across it, *crosses* `c × ℝ` *vertically and transversally* at the parameter `p`:

* the segment across the band through the point `b p` is a vertical segment over one point of
  the surface, run through upwards;
* the curve along the band through the point `b p`, projected to the surface, crosses `c`
  transversally at that point (`Skein.IsTransverseAtB`). -/
def IsVerticalCrossing (c : Set S) (b : ℝ × ℝ → S × ℝ) (p : ℝ × ℝ) : Prop :=
  (∀ s ∈ Icc (-1 : ℝ) 1, (b (p.1, s)).1 = (b p).1) ∧
  StrictMonoOn (fun s => (b (p.1, s)).2) (Icc (-1) 1) ∧
  IsTransverseAtB I c (fun t => (b (t, p.2)).1) p.1

/-- The stated tangle `T` of the surface `S`, a stated `∂S`-tangle
(`Skein.StatedSurfaceTangle`), is *vertically transverse* to the subset `c` of the surface `S`;
in the applications `c` is an ideal arc in the interior of `S`.  The tangle is a system of
bands, and the condition is that it has a parametrisation by bands, as in
`Skein.IsTangleParam`, with the following properties.

* The tangle is transversal to `c × ℝ`: at every point of a band that lies over `c`, the curve
  that runs along the band through this point crosses `c` transversally; that is, near the point
  `c` is the zero set of a smooth function whose derivative along the curve is not zero.
* The framing is vertical at the points over `c`: the segment across the band through such a
  point is a vertical segment over one point of `c`, run through upwards.
* The points of the tangle over `c` have distinct heights: two different points of the bands
  that lie over `c` have different heights.

So the bands meet `c × ℝ` in vertical segments, no height occurring twice on them, and each band
passes through `c × ℝ` there.  The condition depends on the widths of the bands only through the
heights: if the crossing points of the cores have distinct heights and the segments through them
are vertical, some narrowing of the bands, which is an isotopy, has all the properties, provided
`c` is closed and misses the boundary of the surface.

See more: le-triangular p.13
See more: costantino-le-stated-skein p.17
Convention: a framed tangle is a system of bands, so its points over `c` are those of the segments across the bands there, and distinct heights means that no height is taken twice on them; `c` may be any subset of the surface, and a tangle can cross it only where it is a smooth curve. -/
def StatedTangle.IsVerticallyTransverse [IsManifold I ∞ S] (c : Set S)
    (T : StatedSurfaceTangle I S) : Prop :=
  ∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ),
    IsTangleParam I (I.boundary S) cl a ∧ T.1 = (bandSystemSet cl a, bandEnds a σ) ∧
    (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ c → IsVerticalCrossing I c (cl i) p) ∧
    (∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ c → IsVerticalCrossing I c (a j) p) ∧
    ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ c → q.1 ∈ c → p.2 = q.2 → p = q

/-- The stated tangle `T` of the surface `S` is *vertically transverse to all the subsets* `c k`
of the surface *at once*: it has one parametrisation by bands, as in `Skein.IsTangleParam`, that
has the three properties of `Skein.StatedTangle.IsVerticallyTransverse` for every `c k`.

* At every point of a band that lies over some `c k`, the curve that runs along the band through
  this point crosses `c k` transversally.
* The framing is vertical at these points: the segment across the band through such a point is a
  vertical segment over one point of `c k`, run through upwards.  One parametrisation serves for
  all `k`, so on a closed band the segments over the different `c k` are run through upwards
  for one and the same side of the band.
* The points of the tangle over one `c k` have distinct heights; heights over different members
  of the family are not compared.

In the applications the `c k` are the arcs along which a surface is cut, such as the interior
edges of an ideal triangulation: the framing of the tangle is vertical and points upwards at all
the edges.  For a family with one member this is vertical transversality to it.  Vertical
transversality to each `c k` separately is weaker: there the parametrisation may depend on `k`,
and a closed band may be run through upwards over one arc and downwards over another. -/
def StatedTangle.IsJointlyVerticallyTransverse [IsManifold I ∞ S] {ι : Type*} (c : ι → Set S)
    (T : StatedSurfaceTangle I S) : Prop :=
  ∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ),
    IsTangleParam I (I.boundary S) cl a ∧ T.1 = (bandSystemSet cl a, bandEnds a σ) ∧
    ∀ k, (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ c k →
        IsVerticalCrossing I (c k) (cl i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ c k → IsVerticalCrossing I (c k) (a j) p) ∧
      ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ c k → q.1 ∈ c k → p.2 = q.2 → p = q

/-- The family of stated tangles `T₁ f` of `S₁ × ℝ`, indexed by `f : F`, is a *lift* of the stated
tangle `T` of `S × ℝ` along the maps `j f : S₁ → S`:

* the band set of each `T₁ f` is the preimage of the band set of `T` under `(z, h) ↦ (j f z, h)`;
* an end of `T₁ f` over a point that `j f` sends to the end locus of `S` carries the same label
  as the corresponding end of `T`;
* two ends of the pieces that are glued to each other in `S`, that is, two points of the ends of
  `T₁ f` and `T₁ g` with the same height whose base points have the same image in `S`, carry the
  same label.

With the characteristic maps of the faces of an ideal triangulation of `S` as the maps `j f`,
these are the lifts of `T` to the disjoint union of the faces: the states of `T` are kept, and
every point where `T` crosses an edge gets one label, used on both sides of the edge.  All the
pieces are copies of one surface `S₁`, as the faces of a triangulation are copies of one
triangle, and the tangles are cut as they stand, without a preliminary isotopy.  For one map
that glues two boundary edges this is the lift of a tangle to the cut surface
(`Skein.StatedTangle.IsSelfGluing`, which also asks that the map is a gluing). -/
def StatedTangle.IsFaceLift {F : Type*} (j : F → S₁ → S) (T : StatedTangle I X L)
    (T₁ : F → StatedTangle I X₁ L) : Prop :=
  (∀ f, (T₁ f).1.1 = Prod.map (j f) id ⁻¹' T.1.1) ∧
  (∀ f l, ∀ p : S₁ × ℝ, j f p.1 ∈ X → (p ∈ (T₁ f).1.2 l ↔ (j f p.1, p.2) ∈ T.1.2 l)) ∧
  ∀ f g l, ∀ p q : S₁ × ℝ, j f p.1 = j g q.1 → p.2 = q.2 →
    (p ∈ (T₁ f).1.2 l ↔ q ∈ (T₁ g).1.2 l)

end Skein

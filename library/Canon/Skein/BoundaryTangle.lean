/-
Framed tangles with end points in a thickened surface, their states and their isotopy.
-/
import Canon.Skein.FramedLink
import Mathlib.Topology.Connected.Basic

/-!
# Boundary tangles in a thickened surface

Let `S` be a surface, possibly with boundary, and let `X` be a part of its boundary, the *end
locus*.  A *boundary tangle* is a compact framed unoriented one-dimensional submanifold of the
thickened surface `S × ℝ` whose end points lie over `X`, where the framing is vertical and points
upwards, and such that the end points over one connected component of `X` have pairwise distinct
heights.  The height of a point `(z, h)` is `h`.

Framed curves are presented by bands, as for framed links.  A closed component is an embedded
annulus and a component with end points is an embedded rectangle whose two ends are vertical
segments over `X`; the tangle itself is recorded by the set of points of its bands.  A state
assigns a label to each end; it is recorded by the set of points of the ends with a given label.

## Main definitions

* `Skein.IsBandSystem J c a`: the maps `c i` and `a j` parametrise pairwise disjoint embedded
  annuli in the interior of a manifold `M` and embedded rectangles meeting the boundary of `M`
  exactly in their two ends.
* `Skein.bandSystemSet c a`, `Skein.bandEnds a σ`: the set of points of the bands, and the ends
  with a given label.
* `Skein.IsTangleParam I X c a`: the maps `c i` and `a j` parametrise the closed components and
  the components with end points of a boundary tangle with end locus `X`.
* `Skein.IsStatedTangle I X L B e`: `B` is a boundary tangle with end locus `X`, and `e` is a state
  of `B` with labels in `L`.
* `Skein.StatedTangle I X L`: the type of stated boundary tangles.
* `Skein.StatedTangle.IsotopicB`, `Skein.StatedTangle.Class`: isotopy through boundary tangles and
  the type of isotopy classes.
* `Skein.StatedSurfaceTangle I S`: the type of stated tangles of the surface `S`, with ends over
  the boundary of `S` and the two signs as states.
* `Skein.MarkedTangle I P`: the type of `P`-tangles of a marked surface, with ends over the set
  `P` of marked points and without states.

The surface is any manifold `S` modelled on `I`; in the applications it has dimension two.  With
`X` the whole boundary and the two signs as labels the stated boundary tangles are the stated
tangles of Lê, `Skein.StatedSurfaceTangle I S`; with the one-point type of labels they are
tangles without states, the `P`-tangles `Skein.MarkedTangle I P` when `X` is a set `P` of marked
points; and with `X` empty they are framed links.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

section BandSystem

variable (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The rectangle `[0, 1] × [-1, 1]` of the plane, the domain of a band with two ends.  The first
variable runs along the band, from the end `t = 0` to the end `t = 1`, and the second variable
runs across it. -/
def bandRect : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-1) 1

/-- The subset swept out by a family of bands with ends: the union of the images of the rectangle
`[0, 1] × [-1, 1]`. -/
def arcBandSet {m : ℕ} (a : Fin m → ℝ × ℝ → M) : Set M :=
  ⋃ j, a j '' bandRect

/-- The set of points of the bands parametrised by the maps `c i` and `a j`: the union of the
annuli `c i '' (ℝ × [-1, 1])` and of the rectangles `a j '' ([0, 1] × [-1, 1])`. -/
def bandSystemSet {n m : ℕ} (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) : Set M :=
  bandSet c ∪ arcBandSet a

/-- The ends with label `l` of the rectangles parametrised by the maps `a j`, when the end
`t = 0` of the `j`-th rectangle has the label `σ j false` and its end `t = 1` has the label
`σ j true`: the set of all points `a j (0, s)` and `a j (1, s)`, `-1 ≤ s ≤ 1`, on ends labelled
`l`. -/
def bandEnds {m : ℕ} {L : Type*} (a : Fin m → ℝ × ℝ → M) (σ : Fin m → Bool → L) (l : L) : Set M :=
  {p | ∃ j, ∃ s ∈ Icc (-1 : ℝ) 1,
    (σ j false = l ∧ a j (0, s) = p) ∨ (σ j true = l ∧ a j (1, s) = p)}

/-- The maps `c i` (`i < n`) and `a j` (`j < m`) from the plane to the manifold `M` parametrise a
system of pairwise disjoint bands: embedded closed annuli in the interior of `M` and embedded
rectangles meeting the boundary of `M` exactly in their two ends.

* The maps `c i` parametrise pairwise disjoint smoothly embedded closed annuli in the interior of
  `M`, as in `Skein.IsBandFamily`: the `i`-th annulus is the image of the strip `ℝ × [-1, 1]`, the
  first variable being read modulo `1`.
* Each `a j` is smooth on the closed rectangle `[0, 1] × [-1, 1]`, its differential along the
  rectangle is injective at every point of the rectangle, and the rectangles are embedded and
  pairwise disjoint.
* A point `a j (t, s)` of a rectangle lies on the boundary of `M` exactly when `t = 0` or
  `t = 1`.
* No annulus meets a rectangle. -/
def IsBandSystem {n m : ℕ} (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) : Prop :=
  IsBandFamily J c ∧
  (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (a j) bandRect) ∧
  (∀ j, ∀ p ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (a j) bandRect p)) ∧
  (∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, a j p = a j' p' → j = j' ∧ p = p') ∧
  (∀ j, ∀ p ∈ bandRect, (a j p ∈ J.boundary M ↔ p.1 = 0 ∨ p.1 = 1)) ∧
  Disjoint (bandSet c) (arcBandSet a)

/-- The parametrisations `c u i` and `a u j` of bands in `M` depend smoothly on the real
parameter `u`: each `c u i (t, s)` is smooth in `(u, t, s)`, and each `a u j (t, s)` is smooth in
`(u, t, s)` on the product of the line with the closed rectangle `[0, 1] × [-1, 1]`. -/
def IsSmoothBandDeformation {n m : ℕ} (c : ℝ → Fin n → ℝ × ℝ → M)
    (a : ℝ → Fin m → ℝ × ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun p : ℝ × ℝ × ℝ => c p.1 i p.2) ∧
  ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (fun p : ℝ × ℝ × ℝ => a p.1 j p.2) (univ ×ˢ bandRect)

end BandSystem

variable (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The maps `c i` (`i < n`) and `a j` (`j < m`) from the plane to `S × ℝ` parametrise a
*boundary tangle with end locus `X`* in the thickened surface `S × ℝ`.  The first variable `t`
runs along a component and the second variable `s ∈ [-1, 1]` across its band.

* The maps parametrise a system of pairwise disjoint bands, as in `Skein.IsBandSystem`: the
  `c i` give embedded closed annuli in the interior of `S × ℝ`, the `a j` give embedded rectangles
  `[0, 1] × [-1, 1]` meeting the boundary of `S × ℝ` exactly in their two ends `t = 0` and
  `t = 1`.
* Each end is a vertical segment over a point of `X`, run through upwards as `s` increases: the
  framing is vertical and points upwards at the end points.
* Two distinct boundary points of the bands that lie over the same connected component of `X`
  have distinct heights.

A component may meet the boundary transversally or tangentially at an end point. -/
def IsTangleParam (X : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a ∧
  (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
    (a j (t, s)).1 ∈ X ∧ (a j (t, s)).1 = (a j (t, 0)).1) ∧
  (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (a j (t, s)).2) (Icc (-1) 1)) ∧
  ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a,
    p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
    connectedComponentIn X p.1 = connectedComponentIn X q.1 → p.2 = q.2 → p = q

/-- `B` is a *boundary tangle* in the thickened surface `S × ℝ` with end locus `X`, and `e` is a
*state* of `B` with labels in `L`.  That is, `B` is the set of points of the bands of a compact
framed unoriented one-dimensional submanifold of `S × ℝ` whose end points lie over `X`, with
vertical upward framing there and pairwise distinct heights over each connected component of `X`
(see `Skein.IsTangleParam`), each end carries a label in `L`, and `e l` is the set of points of
the ends labelled `l`.  For `L` the one-point type there is no choice of state, and `B` is any
boundary tangle; for `X` empty, `B` is a framed link in `S × ℝ`. -/
def IsStatedTangle (X : Set S) (L : Type*) (B : Set (S × ℝ)) (e : L → Set (S × ℝ)) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → L),
    IsTangleParam I X c a ∧ B = bandSystemSet c a ∧ e = bandEnds a σ

/-- The type of stated boundary tangles in the thickened surface `S × ℝ` with end locus `X` and
labels in `L`.  A boundary tangle is a compact framed unoriented one-dimensional submanifold of
`S × ℝ` whose end points lie over `X`, with vertical upward framing at the end points, such that
the end points over one connected component of `X` have pairwise distinct heights; a state gives
each end a label in `L`.  An element is a pair `(B, e)`: `B` is the set of points of the bands
of the tangle (embedded annuli for the closed components, embedded rectangles with vertical ends
for the others, as in `Skein.IsTangleParam`), and `e l` is the set of points of the ends
labelled `l`.  This is the common form of the stated tangles of a surface
(`Skein.StatedSurfaceTangle`: `X` the boundary of `S`, the two signs as labels), of tangles
without states (the one-point type of labels), of tangles ending at marked points (`X` a set of
marked points) and of framed links (`X` empty). -/
def StatedTangle (X : Set S) (L : Type*) : Type _ :=
  {T : Set (S × ℝ) × (L → Set (S × ℝ)) // IsStatedTangle I X L T.1 T.2}

variable {I} {X : Set S} {L : Type*}

/-- Two stated boundary tangles are *isotopic* if one can be deformed into the other through
stated boundary tangles: there is a family of parametrisations, depending smoothly on a real
parameter `u` jointly with the variables of the bands, which is a boundary tangle for every
`u ∈ [0, 1]`, gives the first tangle at `u = 0` and the second at `u = 1`, the ends keeping their
labels.  An isotopy is a smooth family of tangles, not a motion of the ambient space. -/
def StatedTangle.IsotopicB (T T' : StatedTangle I X L) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → S × ℝ) (a : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (σ : Fin m → Bool → L),
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) ∧
    T.1 = (bandSystemSet (c 0) (a 0), bandEnds (a 0) σ) ∧
    T'.1 = (bandSystemSet (c 1) (a 1), bandEnds (a 1) σ)

variable (I X L) in
/-- The type of isotopy classes of stated boundary tangles in `S × ℝ` with end locus `X` and
labels in `L`: the quotient by the equivalence relation generated by isotopy. -/
def StatedTangle.Class : Type _ :=
  Quot (StatedTangle.IsotopicB (I := I) (X := X) (L := L))

/-- The type of stated tangles of the surface `S`: the stated boundary tangles in the thickened
surface `S × ℝ` whose end points lie over the boundary of `S` and whose states are the two
signs.  Such a tangle is a compact framed unoriented one-dimensional submanifold of `S × ℝ` with
end points over the boundary of `S`, with vertical upward framing at the end points, such that
the end points over one connected component of the boundary of `S` have pairwise distinct
heights; each end carries a state `+` or `-`, the units `1` and `-1` of `ℤ`.  For a punctured
bordered surface, a compact oriented surface with boundary with finitely many points removed,
at least one of them on each boundary component, the connected components of the boundary of
`S` are its boundary edges.  An element is a pair `(B, e)`: `B` is the set of points of the
bands of the tangle (embedded annuli for the closed components, embedded rectangles with
vertical ends for the others, as in `Skein.IsTangleParam`), and `e 1`, `e (-1)` are the sets of
points of the ends with the state `+`, respectively `-`.  Two of them are isotopic when one can
be deformed into the other through stated tangles of `S`, the ends keeping their states
(`Skein.StatedTangle.IsotopicB`); the empty tangle is one of them.

See more: le-triangular p.5
See more: le-triangular p.6
See more: bonahon-wong-quantum-traces p.9
Convention: wider than the sources, S is any smooth manifold with boundary modelled on I, a surface for the half-plane model; heights are arbitrary reals, not in (0,1); a framed curve is given by a band, a tangle by the points of its bands, a state by the sets of ends with state + and -, the units 1, -1 of ℤ. -/
abbrev StatedSurfaceTangle (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] : Type _ :=
  StatedTangle I (I.boundary S) ℤˣ

/-- The type of `P`-tangles of the marked surface `(S, P)`.  A `P`-tangle is a compact framed
unoriented one-dimensional submanifold of the thickened surface `S × ℝ` whose end points lie on
the boundary, over points of `P`, the framing being vertical and upward at the end points.

It is presented by bands, as a boundary tangle with end locus `P` and without states
(`Skein.StatedTangle I P Unit`): the closed components are embedded annuli in the interior, the
components with end points are embedded rectangles that meet the boundary exactly in their two
ends, and each end is a vertical segment over a point of `P`.  An element is the set of points
of the bands together with the set of points of the ends.  Several ends may lie over one marked
point, at different heights, and the empty tangle is a `P`-tangle.

See more: le-triangular p.28
Convention: tangles lie in S × ℝ and are given by the points of their bands; S is any manifold and P any subset, and only the points of P on the boundary carry ends; ends over one connected component of P have distinct heights, which says nothing when the points of P are isolated, as in the source. -/
abbrev MarkedTangle (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (P : Set S) : Type _ :=
  StatedTangle I P Unit

end Skein

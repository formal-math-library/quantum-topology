/-
Links of a marked surface and their diagrams.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.MarkedLink
import Canon.Skein.Relative
import Canon.Skein.Stated
import Canon.Skein.SurfaceDiagram

/-!
# Diagrams of links of a marked surface

A link of the marked surface `(F, B)` has its ends over the marked points, several of them at
different heights over one point.  To be drawn in `F` it is first moved: the vertical line over each
marked point is pushed into the boundary of `F`, in the direction that the orientation of `F` gives
to the boundary, a point moving the further the higher it lies.  The link then ends at unmarked
boundary points in the level `F × {0}`, and a link in this position whose framing is parallel to `F`
is drawn by its projection to `F`, with a mark at each crossing that tells which strand is the upper
one.

## Main definitions

* `MixedLemmas.Skein.IsForwardFlow o B φ`: the flow `φ` on `F` moves the marked points forward
  along the boundary.
* `MixedLemmas.Skein.push φ`, `MixedLemmas.Skein.fibrePush φ η`: the push of the thickened surface
  along `φ`, projected to the surface and with the heights lowered by `η`.
* `MixedLemmas.Skein.IsDiagramOf o D c a`: the diagram `D` is the projection of the bands `c`, `a`.
* `MixedLemmas.Skein.IsDrawnBy o L D`: the link `L` of the marked surface has the diagram `D`.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The map `φ` is a smooth flow on the oriented surface `F` that moves the marked points, those of
`B`, forward along the boundary and nothing far from them.  There are pairwise disjoint half-discs
in `F`, one around each marked point, outside which every point stands still, and at all positive
times a marked point is at a boundary point of its half-disc that comes after it.  The direction of
the boundary is the one that the orientation of `F` induces: in an orientation-preserving chart of
the half-plane `{x₀ ≥ 0}` it is the direction of decreasing second coordinate. -/
def IsForwardFlow (o : Manifold.Orientation (𝓡∂ 2) F) (B : Set F) (φ : ℝ → F → F) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × F => φ p.1 p.2) ∧
  (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
  ∃ ψ : B → EuclideanHalfSpace 2 → F, (∀ b, IsOrientedHalfDisc o (ψ b) ∧ ψ b 0 = b) ∧
    (Pairwise fun b c => Disjoint (ψ b '' standardHalfDisc) (ψ c '' standardHalfDisc)) ∧
    (∀ t x, (∀ b, x ∉ ψ b '' standardHalfDisc) → φ t x = x) ∧
    ∀ b : B, ∀ t > 0, ∃ y ∈ standardHalfDisc, y.1 0 = 0 ∧ y.1 1 < 0 ∧ φ t b = ψ b y

/-- The push of the thickened surface onto the surface along the flow `φ`: the point `(x, h)` at
the height `h` moves with the flow for the time `exp h`.  So the higher of two points over a
marked point is pushed further along the boundary. -/
def push (φ : ℝ → F → F) (x : F × ℝ) : F :=
  φ (Real.exp x.2) x.1

/-- The push of the thickened surface `F × ℝ` along the flow `φ`, after which the heights are
lowered by the function `η` of the point reached.  Points over one point of `F` keep their order. -/
def fibrePush (φ : ℝ → F → F) (η : F → ℝ) (x : F × ℝ) : F × ℝ :=
  (push φ x, x.2 - η (push φ x))

/-- Over the crossing `x.1 = y.1` of the diagram `D` the curves `K` in the thickened surface pass
`x` on the upper and `y` on the lower strand.  There are smooth orientation-preserving coordinates
of `F` in which `D` is the union of the two axes with the first and third quadrant marked, while `K`
runs over the first axis near `x` and over the second axis near `y`: the marked corners are those
that the upper strand sweeps when it is turned anticlockwise. -/
def IsCrossingOf (o : Manifold.Orientation (𝓡∂ 2) F) (D : SurfaceDiagram B) (K : Set (F × ℝ))
    (x y : F × ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
    SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ x.1 ∈ e.source ∧ e x.1 = 0 ∧
    o.PreservesAt (Manifold.Orientation.euclidean 2) e x.1 ∧
    e '' (D.carrier ∩ e.source) = {p | p 0 = 0 ∨ p 1 = 0} ∩ e.target ∧
    D.mark x.1 = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 x.1) Prop) ∧
    (∀ᶠ z in 𝓝[K] x, e z.1 1 = 0) ∧ ∀ᶠ z in 𝓝[K] y, e z.1 0 = 0

/-- The diagram `D` is the **projection** of the system of bands `c`, `a` in the thickened surface
`F × ℝ`: the framing is parallel to `F`, that is, the projections of the bands are immersed; the
ends of the rectangles lie in the level `F × {0}`; the centre lines project onto the curves of `D`;
and where one point of the centre lines lies above another one, `D` has a crossing with the upper
strand through the former and the lower strand through the latter. -/
def IsDiagramOf (o : Manifold.Orientation (𝓡∂ 2) F) (D : SurfaceDiagram B) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : Prop :=
  (∀ i, IsFlatBand (𝓡∂ 2) (c i)) ∧ (∀ j, IsFlatBand (𝓡∂ 2) (a j)) ∧
  (∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (a j p).2 = 0) ∧
  D.carrier = Prod.fst '' relCoreSet c a ∧
  ∀ x ∈ relCoreSet c a, ∀ y ∈ relCoreSet c a, x.1 = y.1 → y.2 < x.2 →
    IsCrossingOf o D (relCoreSet c a) x y

/-- The link `L` of the marked surface `(F, B)`, with `F` oriented, is **represented by the
diagram** `D` in `F`.  The vertical lines over the marked points are pushed into the boundary of
`F`, in its direction; this makes `L` a link in `F × ℝ` whose ends lie in `(∂F ∖ B) × {0}` and whose
framing is parallel to `F`, and `D` is the projection of this link.

Precisely, there are a flow `φ` which moves the marked points forward
(`MixedLemmas.Skein.IsForwardFlow`), a smooth function `η` on `F` and a parametrisation of `L` by
annuli and rectangles, the centre lines of the rectangles ending over marked points.  The push moves
a point at the height `h` with the flow for the time `exp h` and then lowers it by the value of `η`
at the point reached.  The diagram `D` is the projection of the annuli and rectangles so moved
(`MixedLemmas.Skein.IsDiagramOf`).

Of several ends of `L` over one marked point the higher ones come to lie further along the boundary.

See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: przytycki-sikora-skein-algebras-surfaces p.5
See more: abdiel-frohman-frobenius p.3
Convention: a relation between a diagram and a link in position for it, not an isotopy class; the push and the new heights are chosen; heights are real; the boundary of {x₀ ≥ 0} in the plane has the direction of decreasing x₁; the upper strand sweeps the marked corners of a crossing anticlockwise. -/
def IsDrawnBy (o : Manifold.Orientation (𝓡∂ 2) F) (L : MarkedLink (𝓡∂ 2) B)
    (D : SurfaceDiagram B) : Prop :=
  ∃ (φ : ℝ → F → F) (η : F → ℝ) (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ), IsForwardFlow o B φ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧
    IsMarkedLinkParam (𝓡∂ 2) B c a ∧ L.1 = bandSystemSet c a ∧
    (∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) ∧
    IsDiagramOf o D (fun i p => fibrePush φ η (c i p)) fun j p => fibrePush φ η (a j p)

end MixedLemmas.Skein

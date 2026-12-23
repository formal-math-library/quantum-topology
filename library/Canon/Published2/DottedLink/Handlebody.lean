/-
The interior of the handlebody of a link with dotted components, inside another space.
-/
import Canon.Kirby.Dotted
import Canon.Published2.DottedLink.DottedBall
import Canon.Published2.DottedLink.SpanningDiscs

/-!
# The open handlebody of a link with dots

A framed link of the 3-sphere with some dotted components gives a four-dimensional handlebody: the
ball with a 1-handle for every dotted component, which is the ball without the disc of this
component pushed into it, and with a 2-handle for every other component. Its interior lies in a
space `W` by a map of the ball and a map of every 2-handle.

## Main definitions

* `Published2.DottedLink.openHandlebody r T f d Δ`: the interior of the handlebody, as a subset of
  the ball with its 2-handles.
* `Published2.DottedLink.IsOpenHandlebody r T d Δ g η`: the maps `g` and `η` exhibit a part of a
  topological space as the interior of the handlebody.
* `Published2.DottedLink.IsHandlebodyEmbedding r L d Δ o g η`: the same in an oriented smooth
  4-manifold, for a framed link.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.DottedLink

variable {n : ℕ}

/-- The ball with 2-handles attached along the components `f j` of a link with tube `T`, without its
boundary and without the discs of the components in `d`, pushed into the ball as far as the sphere
of radius `r`. -/
def openHandlebody (r : ℝ) {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Knot.Tube K) {m : ℕ} (f : Fin m → Fin n) (d : Set (Fin n))
    (Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Set (Kirby.Trace fun j => Kirby.attachingMap T (f j)) :=
  {x | x ∉ Kirby.Trace.surgeredSphere (fun j => Kirby.attachingMap T (f j)) ∧
    ∀ p, Kirby.Trace.ball (fun j => Kirby.attachingMap T (f j)) p = x →
      ∀ i ∈ d, p.1 ∉ pushedDisc r (Δ i)}

/-- The maps `g` of the ball and `η i` of the 2-handles exhibit an open part of the space `W` as the
**interior of the handlebody** of a link with the dotted components `d`: the dotted ball of the
spanning discs `Δ`, with a handle `D² × D²` attached along the solid torus of the tube `T` around
every component without a dot. So an open embedding of this interior is `g` on the ball and `η i` on
the `i`-th handle.

See more: barenz-barrett-dichromatic-state-sum p.20 ; gompf-scharlemann-thompson-property-2r p.19
Convention: the framings are those of the tube, the `i`-th handle being glued by `(e^{it}, b) ↦ T i (t, b)`; the values of `g` and `η i` off the interior, and of `η i` for a dotted component, play no part; no smoothness is asked. -/
def IsOpenHandlebody (r : ℝ) {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Knot.Tube K) (d : Set (Fin n)) (Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {W : Type*} [TopologicalSpace W] (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W) :
    Prop :=
  (0 < r ∧ r < 1) ∧ IsSpanningDiscs K d Δ ∧
    ∃ (m : ℕ) (f : Fin m ↪ Fin n) (φ : openHandlebody r T f d Δ → W),
      range f = dᶜ ∧ IsOpenEmbedding φ ∧
        (∀ p x, Kirby.Trace.ball _ p = x.1 → g p = φ x) ∧
          ∀ j q x, Kirby.Trace.handle _ j q = x.1 → η (f j) (q.1, q.2) = φ x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W]

/-- The maps `g` of the ball and `η i` of the 2-handles exhibit an open part of the oriented
4-manifold `(W, o)` as the **interior of the handlebody** of the framed link `L` with the dotted
components `d`: the dotted ball of the spanning discs `Δ`, with a 2-handle attached along every
component without a dot according to its framing. The maps are smooth up to the attaching regions,
with bijective differentials, and `g` preserves the orientation.

See more: barenz-barrett-dichromatic-state-sum p.20 ; gompf-scharlemann-thompson-property-2r p.19
Convention: a framing is the linking number of the component with its parallel; the ball has the orientation of `ℝ⁴`; the values of `g` and `η i` off the interior, and of `η i` for a dotted component, play no part. -/
def IsHandlebodyEmbedding (r : ℝ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (d : Set (Fin n))
    (Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (o : Manifold.Orientation I W)
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W) : Prop :=
  ∃ T : Knot.Tube L.toLink, (∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    IsOpenHandlebody r T d Δ g η ∧
    (∀ p ∈ dottedBall r d Δ ∪ ⋃ i ∈ dᶜ, Subtype.val '' (T i '' (univ ×ˢ ball 0 1)),
      Kirby.IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p) ∧
    (∀ i ∈ dᶜ, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      Kirby.IsLocalDiffeomorphWithinAt I (η i) (closedBall 0 1 ×ˢ closedBall 0 1) q) ∧
    ∀ p ∈ dottedBall r d Δ, (Manifold.Orientation.euclidean 4).PreservesAt o g p

end Published2.DottedLink

end

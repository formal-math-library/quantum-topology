/-
The splitting homomorphism of stated SLn skein algebras.
-/
import Canon.Skein.SLn.Stated
import Canon.Surface.EdgeGluing
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Cutting stated `SLₙ` skein algebras along an ideal arc

When the surface `S` is `S₀` with two boundary edges glued by `pr : S₀ → S`, a web of `S` that
crosses the wall over the arc of gluing vertically transversely, away from its vertices, has
lifts to `S₀`, one for each choice of states at the crossing points; the splitting homomorphism
sends it to the sum of its lifts.

## Main definitions

* `Skein.FramedWeb.lifts pr W`: the lifts of a web along `pr`.
* `Skein.StatedSLnSkein.IsSplittingHom a b pr θ`: `θ` is the splitting homomorphism.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]

/-- The *lifts* of a web `W` of `S` along `pr : S₀ → S`: the webs of `S₀` whose oriented framed
points and vertices are the preimages of those of `W` under `(x, h) ↦ (pr x, h)`, whose end points
over the boundary of `S` keep their states, and in which end points glued by `pr` have the same
state.  A web has a lift only if it crosses the arc of gluing away from its vertices, with upward
vertical framing and at different heights. -/
def FramedWeb.lifts {n : ℕ} (pr : S₀ → S) (W : FramedWeb I S n) : Set (FramedWeb I S₀ n) :=
  {W₀ | W₀.frames = tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W.frames ∧
    W₀.vertices = Prod.map pr id ⁻¹' W.vertices ∧
    (∀ k p, pr p.1 ∈ I.boundary S → (p ∈ W₀.states k ↔ Prod.map pr id p ∈ W.states k)) ∧
    ∀ k x y h, pr x = pr y → ((x, h) ∈ W₀.states k ↔ (y, h) ∈ W₀.states k)}

variable {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {R : Type*} [CommRing R] {n : ℕ} {v : Rˣ}

/-- The algebra homomorphism `θ` from the stated `SLₙ` skein algebra of `S` to that of `S₀` is
the **splitting homomorphism** of the cut of `S` into `S₀`: `S` is `S₀` with its boundary edges
`a` and `b` glued by `pr` (`Surface.IsEdgeGluing`), so that `S₀` is `S` cut open along the ideal
arc `pr '' a = pr '' b`, and `θ` sends every stated web that has lifts to the sum of its lifts
(`Skein.FramedWeb.lifts`).  These lifts differ exactly in the states at the crossings with the
arc, which run over all choices; the heights of the crossings give the order on the two new
edges.

See more: le-yu-quantum-traces-sl p.31
See more: le-yu-quantum-traces-sl p.30
Convention: the cut surface and the glued one are both given, related by the projection; a web is asked to have lifts in place of being drawn transverse to the arc; the sum is finite, as a web has finitely many end points. -/
def StatedSLnSkein.IsSplittingHom (a b : Set S₀) (pr : S₀ → S)
    (θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v) : Prop :=
  Surface.IsEdgeGluing o₀ o a b pr ∧
  ∀ W : FramedWeb I S n, (FramedWeb.lifts pr W).Nonempty →
    θ (StatedSLnSkein.mk o R v W) =
      ∑ᶠ W₀ ∈ FramedWeb.lifts pr W, StatedSLnSkein.mk o₀ R v W₀

end Skein

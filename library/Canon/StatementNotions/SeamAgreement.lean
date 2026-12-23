/-
Gauge fixings of two manifolds that agree at the seam along which these are glued.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.StatementNotions.AngularForm

/-!
# Gauge fixings that agree at a seam

Choose a metric on a glued manifold that is a product near the seam.  The propagators of the two
pieces made from it by image charges have matching singularities at the seam: with the angular form
`θ` of the metric and the reflection `r` at the seam they are `θ(x, y) - θ(x, r y)` on one side and
`θ(x, y) - θ(r x, y)` on the other.  The metric is given by an embedding into a Euclidean space.

## Main definitions

* `StatementNotions.AgreeAtSeam G g₁ g₂`: the gauge fixings of two pieces agree at the seam.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

open BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- The map `e` is a smooth embedding of the glued manifold that has **product shape** at the seam,
with the reflection `r`: for a unit vector `ν` normal to the image of the seam, near the seam `e x`
lies on the line through a point of this image in the direction `ν`, and `e (r x)` at the opposite
point of that line; the first piece is on the side of `ν`. -/
def HasProductShape (G : BoundaryGluing P₁ P₂ P) (e : P.M → EuclideanSpace ℝ (Fin N))
    (r : P.M → P.M) : Prop :=
  ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧ Injective e ∧
    (∀ x, Injective (differentialAt e x)) ∧
    ∃ ν : EuclideanSpace ℝ (Fin N), ‖ν‖ = 1 ∧ (∀ s, ⟪ν, e (G.seam s)⟫ = 0) ∧
      (∀ᶠ x in 𝓝ˢ (range G.seam), e x - ⟪ν, e x⟫ • ν ∈ range (e ∘ G.seam) ∧
        e (r x) = e x - (2 * ⟪ν, e x⟫) • ν) ∧
      ∀ᶠ x in 𝓝ˢ (range (P₁.incl ∘ G.seam₁)), 0 ≤ ⟪ν, e (G.fold (Sum.inl x))⟫

/-- Near `(x, x)` and off the diagonal, the forms `η` and `θ` on pairs of points differ by a smooth
form. -/
def HaveSameSingularityAt (x : P.M) (η θ : P.PairForm n) : Prop :=
  ∃ γ : P.PairForm n, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
    ∀ᶠ q in 𝓝 (x, x), q.1 ≠ q.2 → η q = θ q + γ q

/-- The gauge fixings `g₁` and `g₂` of two pieces **agree at the seam** along which these are
glued: like those of two half-spaces, their propagators are made by image charges from one
Euclidean propagator `θ` of the whole.  For an embedding of the glued manifold of product shape at
the seam, with angular form `θ` and reflection `r`, they have at the points of the seam the
singularities of `θ(x, y) - θ(x, r y)` on the first piece and of `θ(x, y) - θ(r x, y)` on the
second.

See more: cmr-perturbative-quantum-gauge p.98
See more: cmr-perturbative-quantum-gauge p.84
See more: cmr-perturbative-quantum-gauge p.32
Convention: the source's pair for the two half-planes, on any glued manifold: the pieces and the reflection at the seam replace half-planes and conjugation, the angular form of an embedded manifold the propagator of the plane; only the singularities at the seam are compared. -/
def AgreeAtSeam (G : BoundaryGluing P₁ P₂ P) (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) : Prop :=
  ∃ (N : ℕ) (e : P.M → EuclideanSpace ℝ (Fin N)) (r : P.M → P.M), HasProductShape G e r ∧
    let θ := symmetricAngularForm e
    let f₁ := G.fold ∘ Sum.inl
    let f₂ := G.fold ∘ Sum.inr
    ∀ s, HaveSameSingularityAt (P₁.incl (G.seam₁ s)) g₁.propagator
        (pairPullback f₁ f₁ θ - pairPullback f₁ (r ∘ f₁) θ) ∧
      HaveSameSingularityAt (P₂.incl (G.seam₂ s)) g₂.propagator
        (pairPullback f₂ f₂ θ - pairPullback (r ∘ f₂) f₂ θ)

end StatementNotions

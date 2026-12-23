import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Other.Proofs.Manifold.Surgery.Charge
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The quadratic linking function of a spinᶜ structure on a surgery presentation

A spinᶜ structure of a manifold obtained by surgery on a framed link is given by a Chern vector,
which corresponds to a charge of the link. With the lift of a first cohomology class with values
in `ℂ / 2ℤ` to the meridians it gives a value in `ℂ / ℤ`, by the formula for Deloup and Massuyeau's
quadratic linking function on the trace of the surgery.

## Main definitions

* `chernVectorOfCharge`: the Chern vector of the structure with a given charge.
* `SpatialFramedLink.IsMeridianLift`: complex lifts of the values of a class on the meridians.
* `SpatialFramedLink.IsSpincPhase`: the function `ψ_σ`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The Chern vector of the spinᶜ structure with charge `k` on a link with linking matrix `B`:
`sᵢ = 1 - kᵢ + ∑ⱼ Bᵢⱼ`.

-/
def chernVectorOfCharge {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n → ℤ) (i : Fin n) : ℤ :=
  1 - k i + ∑ j, B i j

/-- The quadratic function `- (y·y + y·c) / 2` of the class `y` with coefficients `a i / 2` on the
capped surfaces of the components, whose intersection matrix is `B` and on which `c` has the
values `s i`. -/
def surgeryQuadratic {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ) (a : Fin n → ℂ) : ℂ :=
  -((∑ i, ∑ j, a i / 2 * (B i j : ℂ) * (a j / 2)) + ∑ i, a i / 2 * (s i : ℂ)) / 2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The numbers `a i` lift the values of the class `c` with values in `ℂ / 2ℤ` on the positive
meridians of the components, carried into the surgered manifold by `ψ`: the colouring induced by
`c` on a surgery presentation. It is used with a surgery gluing only. -/
def SpatialFramedLink.IsMeridianLift (L : SpatialFramedLink) (ψ : SphereThree → M)
    (c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (a : Fin L.numComponents → ℂ) : Prop :=
  ∀ i (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, M)),
    IsMeridianLoop (standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ →
    (∀ z, γ' z = ψ (toSphereThree (γ z))) →
      QuotientAddGroup.mk (a i) = c (loopHomologyClass γ')

/-- On the surgery presentation of `M` by the framed link `L`, on which the spinᶜ structure `σ` of
the nonsingular field `u` has the charge `k`, `q` is the value at the class `c` of `ψ_σ`: the
quadratic function at half the class dual to `c`. That half has as coefficients halves of lifts
`w` of the values of `c` on the meridians, and the value is `- w·w / 8 - w·c(σ̃) / 4` modulo `1`,
with `c(σ̃)` the Chern vector of `σ`.


-/
def SpatialFramedLink.IsSpincPhase [ConnectedSpace M] (L : SpatialFramedLink)
    (o : ManifoldOrientation (𝓡 3) M)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
    (σ : Fin L.numComponents → ℝ × ℂ → M) (u : NonsingularVectorField 3 M)
    (k : Fin L.numComponents → ℤ)
    (c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  L.toLink.HasTubeFramings τ L.framingNumber ∧ L.toLink.HasCharge o τ ψ σ u k ∧
    ∃ a : Fin L.numComponents → ℂ, L.IsMeridianLift ψ c a ∧
      q = QuotientAddGroup.mk
        (surgeryQuadratic L.linkingMatrix (chernVectorOfCharge L.linkingMatrix k) a)

end Canon

end

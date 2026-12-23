import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootAtlas

/-!
# Cut-out functions of the local models in space

A local model in the cube is cut out by a complex function, and along the vertical framing the
direction of its derivative has a square root that jumps exactly at finitely many points of the
inner cube.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Skein

/-- The closed cube of half side `24/25`, outside which two models that are compared agree. -/
def innerCube : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, |p i| ≤ 24 / 25}

/-- A function that cuts out a model in the cube, with square roots of the direction of its
derivative along the vertical framing that jump exactly at a finite set in the inner cube. -/
structure IsModelCut (S : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (q : EuclideanSpace ℝ (Fin 3) → Circle) (P : Finset (EuclideanSpace ℝ (Fin 3))) : Prop where
  contDiff : ContDiff ℝ 1 f
  eq_zero_iff : ∀ p ∈ modelBox, f p = 0 ↔ p ∈ S
  surjective : ∀ p ∈ modelBox, p ∈ S → Function.Surjective (fderiv ℝ f p)
  subset : (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S ∩ innerCube
  sq : ∀ p ∈ modelBox, p ∈ S → q p ^ 2 = direction (fderiv ℝ f p vertical)
  continuousWithinAt : ∀ p ∈ modelBox, p ∈ S → p ∉ P → ContinuousWithinAt q S p
  not_tendsto : ∀ p ∈ P, ∀ b, ¬Tendsto q (𝓝[S \ {p}] p) (𝓝 b)

end Canon.Skein

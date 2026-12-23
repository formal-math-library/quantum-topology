/-
The band of the first curve of the model.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.AnnulusBand
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.BaseTwist

/-!
# The band of the first curve

A band of a surface with boundary whose twist acts in a marking as the twist of the first curve of
the model.

## Main definition

* `StableMappingClass.BaseBand o hx₀ μ`: the band of the first curve of the model.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval

namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)
open Surface (diffeoGroup)
open Surface.Johnson (expo)

open BirmanCraggs

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {x₀ : S} {g : ℕ} [NeZero g]

/-- A band whose twist acts as the twist of the first curve of the model, with a path from the
base point to its core, which then has the class of that curve, and a path joining its sides off
the middle strip. -/
structure BaseBand (o : Manifold.Orientation (𝓡∂ 2) S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S x₀ ≃* HandleFree g) where
  /-- The band. -/
  band : ℝ × ℝ → S
  isAnnularBand : Canon.IsAnnularBand (𝓡∂ 2) band
  /-- The sense in which the twist is that of the model. -/
  sign : ℤˣ
  /-- The twist. -/
  twist : diffeoGroup o (∅ : Set S)
  twist_eq : ∀ z, (twist : S ≃ₜ S) z = Canon.Band.twist band (sign : ℤ) z
  markedAction_twist : markedAction hx₀ μ (QuotientGroup.mk twist) = baseTwist g
  /-- The path to the core. -/
  path : Path x₀ (band (0, 0))
  /-- The core. -/
  core : Path (band (0, 0)) (band (0, 0))
  core_apply : ∀ t : I, core t = band (t, 0)
  expo_core : expo (μ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((path.trans core).trans path.symm)))) =
    Finsupp.single (Sum.inl 0) 1
  /-- The path across. -/
  crossing : Path (band (0, 1)) (band (0, -1))
  crossing_notMem : ∀ t, crossing t ∉ band '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))

end StableMappingClass

import Canon.AlgebraicGeometry.Stack.BunG.Uniformization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

open Topology OnePoint

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Uniformization

/-- The closed unit disk around `x = 2` in the Riemann sphere `ℙ¹(ℂ) = OnePoint ℂ`, embedded by
`z ↦ z + 2`: the source's `D ⊆ X` for the smooth projective curve `X = ℙ¹`.
See more: ben-zvi-nadler-betti, §4.5, unnumbered (pdf p. 25).
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
def riemannSphereDisk : EmbeddedDisk (OnePoint ℂ) ((2 : ℂ) : OnePoint ℂ) where
  toFun z := ((z.1 + 2 : ℂ) : OnePoint ℂ)
  isEmbedding :=
    isOpenEmbedding_coe.isEmbedding.comp
      ((Homeomorph.addRight (2 : ℂ)).isEmbedding.comp IsEmbedding.subtypeVal)
  map_center := by simp
  isOpen_interior := by
    have h : (fun z : Metric.closedBall (0 : ℂ) 1 => ((z.1 + 2 : ℂ) : OnePoint ℂ)) ''
        ((↑) ⁻¹' Metric.ball (0 : ℂ) 1) =
        ((↑) : ℂ → OnePoint ℂ) '' ((fun z : ℂ => z + 2) '' Metric.ball (0 : ℂ) 1) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.1 + 2, ⟨z.1, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨⟨w, Metric.ball_subset_closedBall hw⟩, hw, rfl⟩
    rw [h]
    exact isOpenMap_coe _ ((Homeomorph.addRight (2 : ℂ)).isOpenMap _ Metric.isOpen_ball)

/-- `S = ℙ¹ \ D°` for `riemannSphereDisk`: the centre `2` is removed, the boundary point `3` and
the point `∞` are kept.
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
theorem riemannSphereDisk_puncturedSurface :
    ((2 : ℂ) : OnePoint ℂ) ∉ riemannSphereDisk.puncturedSurface ∧
      ((3 : ℂ) : OnePoint ℂ) ∈ riemannSphereDisk.puncturedSurface ∧
      (∞ : OnePoint ℂ) ∈ riemannSphereDisk.puncturedSurface := by
  refine ⟨fun h => h ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, by simp,
    riemannSphereDisk.map_center⟩, ?_, ?_⟩
  · rintro ⟨z, hz, hz3⟩
    have h1 : z.1 + 2 = 3 := coe_injective hz3
    have h2 : z.1 = 1 := by linear_combination h1
    simp [h2] at hz
  · rintro ⟨z, -, hz⟩
    exact coe_ne_infty _ hz

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Uniformization

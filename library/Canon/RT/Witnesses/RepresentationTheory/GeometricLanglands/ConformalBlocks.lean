import Canon.RepresentationTheory.GeometricLanglands.ConformalBlocks
import Canon.RepresentationTheory.GeometricLanglands.ConformalBlocks.Sanity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open CategoryTheory

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.ConformalBlocks

/-- `x ↦ arctan x mod 2π`: `ℝ ≅ (-π/2, π/2) ⊂ S¹`. -/
def arctanAngle (x : ℝ) : Real.Angle := (Real.arctan x : Real.Angle)

/-- `arctanAngle` is an open embedding `ℝ ↪ S¹`. -/
theorem isOpenEmbedding_arctanAngle : Topology.IsOpenEmbedding arctanAngle := by
  have hat : Topology.IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  refine .of_continuous_injective_isOpenMap
    (Real.Angle.continuous_coe.comp hat.continuous) (fun x y h => ?_)
    ((QuotientAddGroup.isOpenMap_coe).comp hat.isOpenMap)
  have hx := Real.arctan_mem_Ioo x
  have hy := Real.arctan_mem_Ioo y
  have ex : ((Real.arctan x : Real.Angle)).toReal = Real.arctan x :=
    Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith [hx.1, Real.pi_pos], by
      linarith [hx.2, Real.pi_pos]⟩
  have ey : ((Real.arctan y : Real.Angle)).toReal = Real.arctan y :=
    Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith [hy.1, Real.pi_pos], by
      linarith [hy.2, Real.pi_pos]⟩
  apply Real.arctan_injective
  rw [← ex, ← ey]
  exact congrArg Real.Angle.toReal h

/-- The torus `T² = S¹ × S¹`. -/
abbrev torus : TopCat.{0} := TopCat.of (Real.Angle × Real.Angle)

/-- The loop `S¹ × {0}` in the torus `T² = S¹ × S¹`, framed by the tubular neighbourhood
`(θ, x) ↦ (θ, arctan x)` (the band `S¹ × (-π/2, π/2)`).
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def torusFramedLoop : TopCat.FramedLoop torus where
  tube := ⟨Prod.map id arctanAngle, continuous_id.prodMap isOpenEmbedding_arctanAngle.continuous⟩
  isOpenEmbedding := Topology.IsOpenEmbedding.id.prodMap isOpenEmbedding_arctanAngle

/-- The core of the band is the circle `S¹ × {0}`. -/
theorem torusFramedLoop_core (θ : Real.Angle) : torusFramedLoop.tube (θ, 0) = (θ, 0) := by
  simp [torusFramedLoop, arctanAngle]

/-- Nondegeneracy: the tube is a proper open subset of the torus (it misses `S¹ × {π}`). -/
theorem torusFramedLoop_not_surjective : ¬ Function.Surjective torusFramedLoop.tube := by
  intro h
  obtain ⟨⟨θ, x⟩, hx⟩ := h ((0 : Real.Angle), (Real.pi : Real.Angle))
  have h2 : (Real.arctan x : Real.Angle) = Real.pi := congrArg Prod.snd hx
  have := congrArg Real.Angle.toReal h2
  have hm := Real.arctan_mem_Ioo x
  rw [Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith [hm.1, Real.pi_pos], by
      linarith [hm.2, Real.pi_pos]⟩, Real.Angle.toReal_pi] at this
  linarith [hm.2, Real.pi_pos]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.ConformalBlocks

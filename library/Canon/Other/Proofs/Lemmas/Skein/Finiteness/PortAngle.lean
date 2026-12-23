import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The directions of the ports of a graph model

The direction in which an end enters its ball, as an angle in `[0, 2π)`: different ends at one
vertex have different directions.
-/

noncomputable section

open scoped Real Manifold ContDiff
open Set

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- The direction of an end, in `[0, 2π)`. -/
def portAngle (a : Γ.Edge × Bool) : ℝ := toIcoMod Real.two_pi_pos 0 (Γ.angle a)

/-- The direction of an end lies in `[0, 2π)`. -/
lemma portAngle_mem (a : Γ.Edge × Bool) : Γ.portAngle a ∈ Ico 0 (2 * π) := by
  simpa [portAngle] using toIcoMod_mem_Ico Real.two_pi_pos 0 (Γ.angle a)

/-- The direction of an end, as an angle. -/
lemma coe_portAngle (a : Γ.Edge × Bool) : (Γ.portAngle a : Real.Angle) = Γ.angle a := by
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨-toIcoDiv Real.two_pi_pos 0 (Γ.angle a), ?_⟩
  rw [portAngle, ← self_sub_toIcoDiv_zsmul]
  push_cast
  simp only [zsmul_eq_mul]
  ring

/-- The ends at a vertex have different directions. -/
lemma eq_of_portAngle_eq {a b : Γ.Edge × Bool} (hv : Γ.endPoint a = Γ.endPoint b)
    (h : Γ.portAngle a = Γ.portAngle b) : a = b := by
  obtain ⟨e, s⟩ := a
  obtain ⟨e', s'⟩ := b
  have hang : (Γ.angle (e, s) : Real.Angle) = Γ.angle (e', s') := by
    rw [← Γ.coe_portAngle, h, Γ.coe_portAngle]
  have hc := congrArg Real.Angle.cos hang
  have hs := congrArg Real.Angle.sin hang
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
  have hmem : ∀ t : Bool, (!₂[endSign t * (7 / 4), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ closedSlab :=
    fun t => by cases t <;> simp [closedSlab, endSign] <;> norm_num
  have hge : ∀ t : Bool, (1 : ℝ) / 2 ≤ endSign t *
      (!₂[endSign t * (7 / 4), 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 :=
    fun t => by cases t <;> simp [endSign] <;> norm_num
  have hport : ∀ (t : Bool) (θ : ℝ), portMap Γ.width θ t !₂[endSign t * (7 / 4), 0, 0] =
      (9 / 4 : ℝ) • radialVector θ := by
    intro t θ
    cases t <;> simp [portMap, endSign] <;> norm_num
  have heq : Γ.tube e !₂[endSign s * (7 / 4), 0, 0] = Γ.tube e' !₂[endSign s' * (7 / 4), 0, 0] := by
    rw [Γ.tube_eq_ball e s _ (hmem s) (hge s), Γ.tube_eq_ball e' s' _ (hmem s') (hge s'),
      hport, hport, hv]
    simp [radialVector, hc, hs]
  obtain rfl : e = e' := by
    by_contra hne
    exact Set.disjoint_left.1 (Γ.disjoint_tube e e' hne) ⟨_, hmem s, rfl⟩ ⟨_, hmem s', heq.symm⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
    ((Γ.isPositiveEmbedding_tube e).1.injective heq)
  cases s <;> cases s' <;> norm_num [endSign] at this <;> rfl

end GraphModel

end Canon.Skein

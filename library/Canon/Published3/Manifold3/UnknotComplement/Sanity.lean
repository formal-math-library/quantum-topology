/-
Tests for the complement of the unknot as an open solid torus.
-/
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Published3.Manifold3.UnknotComplement
import Canon.Published3.Topology.CliffordTorus

/-!
# Tests for `Published3.unknotComplementHomeomorph`

* The values: a formula, and the core of the solid torus.
* The points over the closed unit disc form the exterior of the standard tube of the unknot.
* On the first solid torus of the Clifford decomposition it is inverse to the homeomorphism given
  there.
* Near the end of the solid torus the points come near to the unknot.
-/

namespace Published3

namespace UnknotComplementSanity

open Metric

/-- Value. The four coordinates of the image of `(u, w)`. -/
theorem unknotComplementHomeomorph_apply (u : Circle) (w : ℂ) :
    ((unknotComplementHomeomorph (u, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      (√(‖w‖ ^ 2 + 1))⁻¹ • !₂[w.re, w.im, (u : ℂ).re, (u : ℂ).im] := rfl

/-- Value. The core of the solid torus goes to the great circle `x₀ = x₁ = 0`. -/
theorem unknotComplementHomeomorph_core (u : Circle) :
    ((unknotComplementHomeomorph (u, 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, (u : ℂ).re, (u : ℂ).im] := by
  simp [unknotComplementHomeomorph_apply]

/-- Value. The circle `z ↦ (1, z)` around the core goes to a circle parallel to the unknot. -/
theorem unknotComplementHomeomorph_one (z : Circle) :
    ((unknotComplementHomeomorph (1, z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = (√2)⁻¹ • !₂[(z : ℂ).re, (z : ℂ).im, 1, 0] := by
  rw [unknotComplementHomeomorph_apply, Circle.norm_coe, one_pow, one_add_one_eq_two]
  rfl

/-- The sum `x₂² + x₃²`, which measures the distance from the unknot. -/
theorem sq_add_sq (u : Circle) (w : ℂ) :
    (unknotComplementHomeomorph (u, w)).1.1 2 ^ 2 + (unknotComplementHomeomorph (u, w)).1.1 3 ^ 2 =
      (‖w‖ ^ 2 + 1)⁻¹ := by
  have h1 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h
    rw [sq, sq, h]
  have h2 : (√(‖w‖ ^ 2 + 1))⁻¹ ^ 2 = (‖w‖ ^ 2 + 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [unknotComplementHomeomorph_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, h2]
  rw [← mul_add]
  exact (congrArg _ h1).trans (mul_one _)

/-- Link. The points over the closed unit disc form the exterior of the standard tube of the unknot.
-/
theorem mem_exterior_iff (u : Circle) (w : ℂ) :
    (unknotComplementHomeomorph (u, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      (Knot.SphereTube.tube 0).exterior ↔ ‖w‖ ≤ 1 := by
  rw [Surgery.Unknot.exterior_tube_zero, Set.mem_ofPred_eq, sq_add_sq, one_div,
    inv_le_inv₀ two_pos (by positivity), ← sq_le_one_iff₀ (norm_nonneg _)]
  constructor <;> intro h <;> linarith

/-- Link. It extends the inverse of the homeomorphism of the first solid torus of the Clifford
decomposition with the product of the circle and the closed unit disc. -/
theorem unknotComplementHomeomorph_cliffordLower (u : Circle) (w : closedBall (0 : ℂ) 1) :
    (unknotComplementHomeomorph (u, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      cliffordLowerHomeomorph.symm (u, w) := rfl

/-- Property. The points near the end of the solid torus come near to the unknot: the sum
`x₂² + x₃²` is small when `|w|` is large. -/
theorem sq_add_sq_lt {ε : ℝ} (hε : 0 < ε) (u : Circle) (w : ℂ) (hw : ε⁻¹ ≤ ‖w‖ ^ 2) :
    (unknotComplementHomeomorph (u, w)).1.1 2 ^ 2 +
      (unknotComplementHomeomorph (u, w)).1.1 3 ^ 2 < ε := by
  rw [sq_add_sq, inv_lt_comm₀ (by positivity) hε]
  linarith

end UnknotComplementSanity

end Published3

import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumBox
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedCubes

/-!
# A thin column in the collar of a capped ball

A cube of small width, seen through the box of the capped ball a little below the middle, is a
column in the collar between the radii two and three, together with room for three cubes below it
and a half above.

## Main definitions

* `Canon.capColumn`

## Main results

* `Canon.norm_capColumn_mem`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

open Skein (axisAffine columnBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The column of width `c` below the middle of the box. -/
def capColumn (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ballBox (axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0] z)

lemma axisAffine_capColumn (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0] z =
      !₂[c * z 0, z 1 / 50 - 26 / 25, c * z 2] := by
  ext i
  fin_cases i <;> simp [axisAffine] <;> ring

/-- Up to the height twelve the column is given by products. -/
lemma capColumn_apply (c : ℝ) {z : EuclideanSpace ℝ (Fin 3)} (hz : z 1 ≤ 12) :
    capColumn c z = (11 / 5 : ℝ) •
      !₂[c * z 0 * (26 / 25 - z 1 / 50), z 1 / 50 - 26 / 25, c * z 2] := by
  have hw : ballBoxWidth (z 1 / 50 - 26 / 25) = 26 / 25 - z 1 / 50 := by
    rw [ballBoxWidth_eq (le_trans (by linarith) (neg_le_abs _)), abs_of_nonpos (by linarith)]
    ring
  rw [capColumn, axisAffine_capColumn]
  ext i
  fin_cases i <;> simp [ballBox, hw]

lemma contDiff_capColumn (c : ℝ) : ContDiff ℝ ∞ (capColumn c) := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  exact (hΦ ▸ Φ.smooth_at 1 : ContDiff ℝ ∞ ballBox).comp
    (Skein.contDiff_axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0])

lemma capColumn_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (capColumn c) := fun v w h => by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  have h' : axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0] v =
      axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0] w := (hΦ ▸ Φ.injective_at 1) h
  rw [axisAffine_capColumn, axisAffine_capColumn] at h'
  ext i
  have := congrArg (fun p : E3 => p i) h'
  fin_cases i <;> simpa [hc] using this

/-- With three cubes below and a half above the column lies between the radii two and three. -/
theorem norm_capColumn_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 20))
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ columnBox (-5) 2) :
    ‖capColumn c z‖ ∈ Ioo (2 : ℝ) 3 := by
  obtain ⟨h0, h2, h1, h1'⟩ := hz
  rw [capColumn_apply c (by linarith)]
  set w := 26 / 25 - z 1 / 50 with hw
  have hn : ‖(11 / 5 : ℝ) • (!₂[c * z 0 * w, z 1 / 50 - 26 / 25, c * z 2] : E3)‖ ^ 2 =
      121 / 25 * ((c * z 0 * w) ^ 2 + w ^ 2 + (c * z 2) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, hw, mul_pow, sq_abs]
    ring
  have hwl : 1 ≤ w := by linarith
  have hwu : w ≤ 57 / 50 := by linarith
  have hx : (c * z 0) ^ 2 ≤ (1 / 20) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_le.1 h0, hc.1, hc.2]
  have hy : (c * z 2) ^ 2 ≤ (1 / 20) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_le.1 h2, hc.1, hc.2]
  have hxw : (c * z 0 * w) ^ 2 ≤ (1 / 20) ^ 2 * (57 / 50) ^ 2 := by
    rw [mul_pow (c * z 0) w 2]; gcongr
  constructor
  · nlinarith [norm_nonneg ((11 / 5 : ℝ) •
      (!₂[c * z 0 * w, z 1 / 50 - 26 / 25, c * z 2] : E3)), sq_nonneg (c * z 0 * w),
      sq_nonneg (c * z 2)]
  · nlinarith [norm_nonneg ((11 / 5 : ℝ) •
      (!₂[c * z 0 * w, z 1 / 50 - 26 / 25, c * z 2] : E3))]

end Canon

end

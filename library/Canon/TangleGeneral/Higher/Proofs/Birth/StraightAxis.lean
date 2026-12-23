import Canon.TangleGeneral.Higher.Proofs.Birth.Class
import Canon.TangleGeneral.Higher.Proofs.Birth.SlopeCone
import Canon.TangleGeneral.Higher.Proofs.Birth.Straight
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightProfile
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthAxis

/-!
# Aligned births in the classes

Regular data with an aligned birth form whose axis lies in the cones of the matrices are in the
class of the births of these matrices.

## Main results

* `TangleGeneral.Higher.isPairClass_of_isAlignedBirthForm`: the births in the class.
-/

open Matrix Set CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {i : ℕ}

variable {k n : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J : CriticalData (n + 1) (FramedLabel (k + n) n)}

/-- **The births on the way are in the class**: aligned forms allowed by every slope, with an axis
in all their cones, the cubic term rising along it and the labels of the rows.  The slopes are read
at the rows with a time alone: at the top index the pairing is asked only where the other row
vanishes. -/
theorem isPairClass_of_isAlignedBirthForm (hJ : ∀ g, (slopeData g J).IsRegular)
    {B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ} {v : Fin (n + 1) → ℝ}
    (h : IsAlignedBirthForm B v (slopeData 1 J).hessianMatrix) (hB : IsUnit (B * Bᵀ).det)
    (hi : i ≤ n) (hv : rowProjection B *ᵥ v = v) (hz : 0 < dualRow B (Fin.last i) ⬝ᵥ v)
    (hc : 0 < J.cubic v)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ J.label.1 (a.castLE (Nat.succ_le_succ hi)) = B a)
    {R : ι → Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ}
    (hR : ∀ l u (a : Fin (i + 1)), i + 1 ≤ n + (a : ℕ) →
      (R l *ᵥ u) a = (slopeData (g l) J).slope u (rowDir a))
    (hS : ∀ l, IsSlopeForm (R l) B (slopeData 1 J).hessianMatrix)
    (hrise : ∀ l, v ∈ slopeCone (R l) B) : IsPairClass g i J := by
  have hH : ∀ g, (slopeData g J).hessianMatrix = (slopeData 1 J).hessianMatrix := fun _ ↦ by
    simp only [CriticalData.hessianMatrix, slopeData]
  have hl : ∀ g, (slopeData g J).label = J.label.1 := fun _ ↦ rfl
  have hC : ∀ g, (slopeData g J).cubic = J.cubic := fun _ ↦ rfl
  have hb : ∀ g, (slopeData g J).IsBirth i := fun g ↦
    isBirth_of_isAlignedBirthForm (hJ g) (by rw [hH]; exact h) hB (Nat.succ_le_succ hi)
      (by rw [hl]; exact hlabel) hv (mul_pos hz (by rw [hC]; exact hc))
  refine ⟨Or.inr ⟨i, i.lt_succ_self, hb 1⟩, fun l ↦ ⟨fun hj ↦ ?_, fun i' hi' ↦ ?_⟩⟩
  · have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hz
    refine (isMorseSlope_iff_of_isBirth (hJ (g l)) (hb (g l)) hj
      fun u a ↦ hR l u a (hj.trans (Nat.le_add_right n _))).2 ?_ hj
    rw [framingRows_of_isAlignedBirthForm (J := slopeData (g l) J) (by rw [hH]; exact h) hB hi hv
      hv0 (by rw [hl]; exact hlabel), hH]
    exact hS l
  · obtain rfl : i' = i := Nat.succ_injective hi'
    refine fun h' hn ↦ ?_
    -- the rows of the slopes, which agree with the given ones where there is a time
    set S : Matrix (Fin (i' + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun a c ↦ rowVectors (g l) J.label.2 c (rowDir a)
    have hS' : ∀ u a, (S *ᵥ u) a = (slopeData (g l) J).slope u (rowDir a) := fun u a ↦ by
      change _ = frameMap (rowVectors (g l) J.label.2) u (rowDir a)
      simp [S, frameMap_apply, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hlast : i' + 1 ≤ n + (Fin.last i' : ℕ) := by simp only [Fin.val_last]; omega
    have hv' : v ∈ slopeCone S B :=
      ⟨(hrise l).1, by rw [hS', ← hR l v _ hlast]; exact (hrise l).2.1, (hrise l).2.2⟩
    refine (isBirth_and_isFoldSlope_of_isAlignedBirthForm (hJ (g l)) (by rw [hH]; exact h) hB hi hn
      hv' (by rw [hC]; exact hc) (by rw [hl]; exact hlabel) hS' fun u hu hle h₀ ↦
      (hS l u hu (by rw [← hH]; exact hle)).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)).2 h' hn
    rcases le_or_gt (i' + 1) (n + (a : ℕ)) with ha | ha
    · rw [hS', hR l u a ha]
    · rw [h₀ a ha, mul_zero, mul_zero]

end TangleGeneral.Higher

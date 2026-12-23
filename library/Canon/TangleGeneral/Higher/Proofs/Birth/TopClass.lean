import Canon.TangleGeneral.Higher.Proofs.Birth.Class
import Canon.TangleGeneral.Higher.Proofs.Birth.TopMorse

/-!
# The class at the top index with any second derivative

At the top index data of a birth in the class, with a multiple of the square of the coordinate
along the axis added to the form, are Morse points of the top index or of the one below, as the
multiple is negative or positive and the axis is close to the last dual vector.  The slope is asked
only where the whole space is nonpositive, where it is that of the birth.

## Main results

* `TangleGeneral.Higher.IsPairClass.top_add_square`: **the class with any second derivative.**
-/

open Matrix Set CobordismGeneral
open CobordismGeneral.Generation (Coord)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J₀ J : CriticalData (n + 1) (FramedLabel (k + n) n)}

/-- **The class with a square added at the top index**: a positive one where `z`, which all labels
but the last kill, is close to the axis. -/
theorem IsPairClass.top_add_square (h₀ : IsPairClass g n J₀) (hlabel : J.label = J₀.label)
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r x : Coord (n + 1)} (hsymm : Hᵀ = H)
    (hker : H *ᵥ x = 0) (hneg : ∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → u ⬝ᵥ H *ᵥ u < 0) (hrx : 0 < r ⬝ᵥ x)
    {c : ℝ} (hc0 : c ≠ 0) (hJ₀ : ∀ u w, J₀.hessian u w = u ⬝ᵥ H *ᵥ w)
    (hJ : ∀ u w, J.hessian u w = u ⬝ᵥ (H + c • vecMulVec r r) *ᵥ w)
    (hcubic : ∀ (s : ℝ) u, J.cubic (s • u) = s ^ 3 * J.cubic u)
    (hlab : LinearIndependent ℝ J.label.1) {z : Coord (n + 1)}
    (hzlab : ∀ a : Fin n, J.label.1 a.castSucc ⬝ᵥ z = 0)
    (hclose : 0 < c → ∀ y, r ⬝ᵥ y ≠ 0 →
      let d := (r ⬝ᵥ x) • z - (r ⬝ᵥ z) • x
      (d ⬝ᵥ d) * (r ⬝ᵥ y) ^ 2 < ((r ⬝ᵥ x) * (r ⬝ᵥ z)) ^ 2 * (y ⬝ᵥ y)) :
    IsPairClass g n J := by
  have hmat : ∀ g', (slopeData g' J).hessianMatrix = H + c • vecMulVec r r := fun g' ↦ by
    ext a b
    refine (hJ (Pi.single a 1) (Pi.single b 1)).trans ?_
    simp [Matrix.mulVec_single]
  have hreg : ∀ g', (slopeData g' J).IsRegular := fun g' ↦
    ⟨fun u w ↦ by rw [hmat]; exact hJ u w, by
      rw [hmat, transpose_add, hsymm, transpose_smul, transpose_vecMulVec], hcubic⟩
  refine ⟨Or.inl ?_, fun a ↦ ⟨fun hj ↦ absurd hj (by omega), fun i hi ↦ ?_⟩⟩
  · rcases hc0.lt_or_gt with hc | hc
    · exact ⟨n + 1, le_rfl,
        CriticalData.isMorse_top_of_neg (hreg 1) (hmat 1) hsymm hker hneg hrx hc hlab⟩
    · exact ⟨n, n.le_succ, CriticalData.isMorse_top_of_pos (hreg 1) (hmat 1) hsymm hker hneg hrx hc
        hlab hzlab (hclose hc)⟩
  rw [show i = n from Nat.succ_injective hi]
  intro _ hn P hP
  obtain rfl : P = 1 := (sub_eq_zero.1 (eq_zero_of_trace_eq_zero
    (by simp [hP.transpose_eq]) (by simp [Matrix.sub_mul, Matrix.mul_sub, hP.mul_self])
    (by simp [trace_sub, hP.trace_eq]))).symm
  have hle : ∀ u, J.hessian u u ≤ 0 := fun u ↦ by
    have := hP.nonpos u
    rw [one_mulVec, ← (hreg (g a)).hessian_eq] at this
    exact this
  have hsq := CriticalData.hessian_eq_add_square (hreg (g a)) (hmat (g a))
  have hnp := CriticalData.nonpos_of_negative_off hsymm hker (fun e' ↦ by simp [e'] at hrx) hneg
  have hP₀ : IsNegativeProjection (slopeData (g a) J₀).hessianMatrix (n + 1) 1 := by
    rw [show (slopeData (g a) J₀).hessianMatrix = H from Matrix.ext fun p q ↦
      (hJ₀ (Pi.single p 1) (Pi.single q 1)).trans (by simp [Matrix.mulVec_single])]
    exact ⟨transpose_one, one_mul _, by simp, by simp, fun u ↦ by simpa using (hnp u).1,
      fun u ↦ by simp⟩
  have hl : (slopeData (g a) J).label = (slopeData (g a) J₀).label := congrArg Prod.fst hlabel
  have hS : ∀ u, (slopeData (g a) J).slope u = (slopeData (g a) J₀).slope u := fun u ↦ by
    simp only [slopeData, hlabel]
  refine ⟨fun u hu _ ht ↦ ?_, fun w _ hw hkerw ↦ ?_⟩
  · refine (((h₀.2 a).2 n rfl le_rfl hn 1 hP₀).1 u hu ?_ ?_).trans_eq ?_
    · exact (hJ₀ u u).trans_le (hnp u).1
    · simpa only [CriticalData.IsTimed, hl] using ht
    · simp only [CriticalData.morsePairing, hS, hl]
  · exfalso
    have hc : c < 0 := hc0.lt_or_gt.resolve_right fun hc ↦ by
      have h1 := hle x
      rw [show J.hessian _ _ = _ from hsq _ _, hker, dotProduct_zero, zero_add] at h1
      exact h1.not_gt (mul_pos hc (mul_pos hrx hrx))
    have h0 := (hsq w w).symm.trans (hkerw w)
    have hsq0 := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_self_nonneg (r ⬝ᵥ w))
    obtain ⟨q, hq⟩ := (hnp w).2 (le_antisymm (hnp w).1 (by linarith [hsq0]))
    have hr0 : r ⬝ᵥ w = 0 := mul_self_eq_zero.1
      ((mul_eq_zero.1 (le_antisymm hsq0 (by linarith [(hnp w).1]))).resolve_left hc.ne)
    rw [hq, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_left hrx.ne'] at hr0
    rw [hq, hr0, zero_smul, zero_dotProduct] at hw
    exact zero_ne_one hw

end TangleGeneral.Higher

end

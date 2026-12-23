import Canon.Lemmas.TangleGeneral.Shear.Factor
import Canon.TangleGeneral.Higher.Proofs.Meets.Normalise

/-!
# Meets of slope classes normalised by shears

A positive multiple of a matrix has the slope classes of the matrix.  The inverse of a matrix of
positive determinant is a positive multiple of a product of transvections, so when the meet of
some matrices is twisted onto the meet of their products with each transvection, the pairs of the
meet normalised at one of its matrices give pairs to the meet.

## Main results

* `TangleGeneral.Higher.slopeCondition_smul`: positive multiples.
* `TangleGeneral.Higher.isNormalisable_of_shears`: **normalised meets.**
-/

open CategoryTheory Simplicial Opposite
open Matrix (TransvectionStruct)
open CobordismGeneral
open TangleGeneral.Continuous (markedSub markedSub_le_joinMeet MarkCondition)
open TangleGeneral.Labels (baseMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {c : ℝ} {g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J : CriticalData (n + 1) (FramedLabel (k + n) n)}

/-- The slopes of a multiple of a matrix are multiples of its slopes. -/
theorem slope_slopeData_smul (u : Fin (n + 1) → ℝ) :
    (slopeData (c • g) J).slope u = c • (slopeData g J).slope u := by
  have h : rowVectors (c • g) J.label.2 = c • rowVectors g J.label.2 := by
    funext i a
    induction a using Fin.lastCases with
    | last => simp [rowVectors]
    | cast a => simp [rowVectors, Matrix.smul_mulVec]
  funext a
  simp [slopeData, h, frameMap, Finset.mul_sum, mul_left_comm]

/-- The slope conditions are kept when the slopes are multiplied by a positive number. -/
theorem HasSlope.of_slope_smul {i : ℕ} {J J' : CriticalData (n + 1)} (hc : 0 < c)
    (hh : J'.hessian = J.hessian) (hC : J'.cubic = J.cubic) (hl : J'.label = J.label)
    (hS : ∀ u, J'.slope u = c • J.slope u) (h : HasSlope i J) : HasSlope i J' := by
  obtain ⟨H, C, S, l⟩ := J
  obtain ⟨H', C', S', l'⟩ := J'
  dsimp only at hh hC hl hS
  subst hh hC hl
  have hpair : ∀ {i} (hi : i ≤ n + 1) P u,
      (⟨H', C', S', l'⟩ : CriticalData (n + 1)).morsePairing hi P u =
        c * (⟨H', C', S, l'⟩ : CriticalData (n + 1)).morsePairing hi P u := fun hi P u ↦ by
    simp only [CriticalData.morsePairing, hS, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  obtain ⟨hm, hb⟩ := h
  refine ⟨fun hj P hP u hu hneg ↦ ?_, fun a ha hle hn P hP ↦ ?_⟩
  · rw [hpair]
    exact mul_pos hc (hm hj P hP u hu hneg)
  · obtain ⟨hb₁, hb₂⟩ := hb a ha hle hn P hP
    refine ⟨fun u hu hneg ht ↦ ?_, fun v hv h₁ hker ↦ ?_⟩
    · rw [hpair]
      exact mul_pos hc (hb₁ u hu hneg ht)
    · show 0 < S' v _ * C' v
      rw [hS, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_pos hc (hb₂ v hv h₁ hker)

/-- A positive multiple of a matrix has the data of the matrix. -/
theorem IsSlopeStep.smul_matrix (hc : 0 < c) (h : IsSlopeStep g j J) :
    IsSlopeStep (c • g) j J := by
  -- stated for every matrix, so that the two matrices are never compared
  have e : ∀ g' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ, (slopeData g' J).hessian = J.hessian ∧
      (slopeData g' J).cubic = J.cubic ∧ (slopeData g' J).label = J.label.1 :=
    fun _ ↦ ⟨rfl, rfl, rfl⟩
  have hh := (e (c • g)).1.trans (e g).1.symm
  have hC := (e (c • g)).2.1.trans (e g).2.1.symm
  have hl := (e (c • g)).2.2.trans (e g).2.2.symm
  refine h.imp (fun h ↦ CriticalData.IsInFiltration.congr hh hl (fun v _ ↦ congrFun hC v) h)
    fun ⟨ha, hs⟩ ↦ ⟨CriticalData.IsAllowed.congr hh hl (fun v _ ↦ congrFun hC v) ha,
      hs.of_slope_smul hc hh hC hl slope_slopeData_smul⟩

/-- **A positive multiple of a matrix has its slope class.** -/
theorem slopeCondition_smul (hc : 0 < c) (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) :
    slopeCondition k n (c • g) j = slopeCondition k n g j := by
  have h : HasSlopeData (c • g) j = HasSlopeData g j := funext₃ fun U e w ↦ propext
    ⟨fun h f hf x hx hcrit ↦ by
        simpa [smul_smul, hc.ne'] using (h f hf x hx hcrit).smul_matrix (inv_pos.2 hc),
      fun h f hf x hx hcrit ↦ (h f hf x hx hcrit).smul_matrix hc⟩
  simp only [slopeCondition, h]

variable {m : ℕ} {C : Local.Diagram (k + (m + 2))} (hC : IsTangleTarget k C)

/-- **The pairs of normalised meets**: when each meet is twisted onto that of the products of its
matrices with each transvection, the meets normalised at one of their matrices give it pairs. -/
theorem isNormalisable_of_shears {l : ℕ}
    (ht : ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
      ∀ (v : Finset ℕ) (t : TransvectionStruct (Fin (k + (m + 1))) ℝ), Nonempty (TwistOver
        (markedSub (slopeMeet k (m + 1) g l v) (baseMap 0 k (m + 2)))
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i * t.toMatrix) l) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {v}))) :
    IsNormalisable hC l := by
  intro g hg v a _ T
  obtain ⟨c, hc, M, hM, hga⟩ := exists_pos_smul_mem_transvections
    (g := (g a)⁻¹) (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 (hg a))
  have e : ∀ i, slopeCondition k (m + 1) (g i * (g a)⁻¹) l =
      slopeCondition k (m + 1) (g i * M) l := fun i ↦ by
    rw [hga, Matrix.mul_smul, slopeCondition_smul hc]
  have key : ∀ (Gs Gs' : ℕ → MarkCondition k (m + 2) (Mark k (m + 1)))
      (hs : ∀ i, (Gs i).scale = (filtrationCondition k (m + 1) l).scale)
      (hs' : ∀ i, (Gs' i).scale = (filtrationCondition k (m + 1) l).scale), Gs = Gs' →
      HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l) (Gs := Gs)
          (baseMap 0 k (m + 2)) hs {v}) →
      HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l) (Gs := Gs')
          (baseMap 0 k (m + 2)) hs' {v}) := fun _ _ _ _ h ↦ by subst h; exact id
  refine fun h ↦ ?_
  replace h := key _ (fun i ↦ slopeCondition k (m + 1) (g i * M) l) _ (fun _ ↦ rfl) (funext e) h
  revert h
  clear key e hga hc c
  suffices H : M.det = 1 ∧ ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ,
      (∀ i, 0 < (g i).det) →
      HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i * M) l) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {v}) →
      HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i) l) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {v}) from H.2 g hg
  clear hg g
  induction hM using Submonoid.closure_induction with
  | mem M hM =>
    obtain ⟨t, rfl⟩ := hM
    exact ⟨t.det, fun g hg h ↦ (ht g hg v t).some.hasPairs_trans hC _ _ h⟩
  | one => exact ⟨Matrix.det_one, fun g _ h ↦ by simpa only [Matrix.mul_one] using h⟩
  | mul A B _ _ hA hB =>
    refine ⟨by rw [Matrix.det_mul, hA.1, hB.1, one_mul], fun g hg h ↦ hA.2 g hg (hB.2 _
      (fun i ↦ ?_) (by simpa only [Matrix.mul_assoc] using h))⟩
    rw [Matrix.det_mul, hA.1, mul_one]
    exact hg i

end TangleGeneral.Higher

end

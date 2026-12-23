import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.EndMember
import Canon.TangleGeneral.Higher.Proofs.Meets.SlopeMatrixRows
import Canon.TangleGeneral.Higher.Proofs.Meets.EndWalls

/-!
# Walls of the ends of the moves to the models of meets

A move of framings which ends over the plane at the framing of the map of a meet and, off the axis,
at its product, with the scale of the flat weights and a factor at least theirs, has as member at
the time one the image of a flat member, its form scaled up.  So it is between walls over the
standard intervals divided by the factors of the squeeze.  When its profile is the cubic of a pair
in the coordinate of the axis before the map, these walls fold it as well.

## Main results

* `TangleGeneral.Higher.IsDualEnds.isWalled_meetEnd`: **the end between walls.**
* `TangleGeneral.Higher.isWalledFold_pairProfile`: **the cubics of pairs folded by walls.**
-/

open Matrix Set Function HigherBord
open CobordismLow.Sites (pairProfile)
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The cubics of pairs are folded by walls**: beyond three on the axis they are beyond the
window and their critical values are within one. -/
theorem isWalledFold_pairProfile {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {side : ∀ i, Fin (K i + 1) → Bool} {M : BoxMember k n K} {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : 0 < c) (hprofile : ∀ X, M.profile X = pairProfile t (X / c))
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → ∀ j,
      (side r.castSucc j = true → 3 * c ≤ M.lo r.castSucc j) ∧
        (side r.castSucc j = false → M.hi r.castSucc j ≤ -(3 * c)))
    (hwin : -3 ≤ M.lo (Fin.last (k + n)) 0 ∧ M.hi (Fin.last (k + n)) (Fin.last _) ≤ 3)
    (hlast : ∀ j, (side (Fin.last (k + n)) j = true → 2 ≤ M.lo (Fin.last (k + n)) j) ∧
      (side (Fin.last (k + n)) j = false → M.hi (Fin.last (k + n)) j ≤ -2)) :
    IsWalledFold side M := by
  refine ⟨fun r hr j X ↦ ⟨fun e hX ↦ ?_, fun e hX ↦ ?_⟩, fun X hX j ↦ ?_⟩
  · have h3 : 3 ≤ X / c := by rw [le_div_iff₀ hc]; linarith [(haxis r hr j).1 e]
    refine le_trans ?_ (hprofile X).ge
    refine hwin.2.trans ?_
    rw [pairProfile]
    nlinarith [mul_nonneg ht.1 (sq_nonneg (X / c)), mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg
      (X / c)), sq_nonneg (X / c - 3), ht.1, ht.2]
  · have h3 : X / c ≤ -3 := by rw [div_le_iff₀ hc]; linarith [(haxis r hr j).2 e]
    refine le_trans (hprofile X).le ?_
    refine le_trans ?_ hwin.1
    rw [pairProfile]
    nlinarith [mul_nonneg ht.1 (sq_nonneg (X / c)), mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg
      (X / c)), sq_nonneg (X / c + 3), ht.1, ht.2]
  · have e : M.profile = fun X ↦ pairProfile t (c⁻¹ * X) := funext fun X ↦ by
      rw [hprofile, div_eq_inv_mul]
    rw [e, deriv_comp_mul_left, (CobordismLow.Sites.hasDerivAt_pairProfile _ _).deriv,
      smul_eq_mul, mul_eq_zero, inv_eq_zero] at hX
    have hcrit : (c⁻¹ * X) ^ 2 = 1 - 2 * t := by linarith [hX.resolve_left hc.ne']
    obtain ⟨h₁, h₂⟩ := abs_le.1 <|
      TangleGeneral.Generation.BirthPath.abs_pairProfile_le_one ht.1 hcrit
    rw [congrFun e X]
    exact ⟨fun s ↦ by linarith [(hlast j).1 s], fun s ↦ by linarith [(hlast j).2 s]⟩

variable {k n l : ℕ} {p : Fin (n + 1 + 1)} {ι : Type*} [Fintype ι]
  {R₀ : ι → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (n + 1))) ℝ} {a₀ : ι}
  {D : DualEnds k (n + 1) (p : ℕ) l} (h : IsDualEnds R₀ a₀ D)
  (hax : ((Fin.last (k + n) : Fin (k + (n + 1))) : ℕ) + 1 = k + (n + 1)) (hn : 0 < n + 1)
  (hR₀ : ∀ (a : Fin ((p : ℕ) + 1)) (r : Fin (k + (n + 1))), (p : ℕ) + 1 ≤ n + 1 + a →
    (r : ℕ) = k + (n + 1) + a - ((p : ℕ) + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  {F : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ}

/-- **The end between walls.** -/
theorem IsDualEnds.isWalled_meetEnd (hp : (p : ℕ) ≤ n)
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 F L z) (hδ : 0 < δ)
    (hR : R₀ a₀ = slopeMatrix p 1) {s : ExtSimplex l} (hcentre : D.centre s.1 = 0)
    (hframing : D.endFraming s.1 = meetEndFraming F L)
    (hproduct : ∀ r, r (Fin.last (k + n)) = 0 →
      r ⬝ᵥ D.endProduct s.1 *ᵥ r = r ⬝ᵥ meetEndProduct F L δ *ᵥ r)
    (hscale : D.endScale s.1 = (3 * ((n : ℝ) + 2))⁻¹)
    (hfactor : 6 * ((n : ℝ) + 2) ≤ D.endFactor s.1)
    (hprofile : ∀ X ∈ Icc (-(4 * axisEntry (meetLinear p F L δ)))
      (4 * axisEntry (meetLinear p F L δ)), |D.endProfile (X, s.1)| ≤ 61)
    {K : Fin (k + (n + 1 + 1)) → ℕ} {side : ∀ i, Fin (K i + 1) → Bool}
    {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (haxis : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 = k + (n + 1) →
      -4 ≤ squeezeScale p (meetLinear p F L δ) r * lo r.castSucc 0 ∧
        squeezeScale p (meetLinear p F L δ) r * hi r.castSucc (Fin.last _) ≤ 4)
    (hlast : -3 ≤ lo (Fin.last (k + (n + 1))) 0 ∧
      hi (Fin.last (k + (n + 1))) (Fin.last _) ≤ 3)
    (hother : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 < k + (n + 1) →
      -9 ≤ squeezeScale p (meetLinear p F L δ) r * lo r.castSucc 0 ∧
        squeezeScale p (meetLinear p F L δ) r * hi r.castSucc (Fin.last _) ≤ 9 ∧ ∀ j,
          (side r.castSucc j = true →
              8 ≤ squeezeScale p (meetLinear p F L δ) r * lo r.castSucc j) ∧
            (side r.castSucc j = false →
              squeezeScale p (meetLinear p F L δ) r * hi r.castSucc j ≤ -8)) :
    IsWalled p side (imageBudget p (meetLinear p F L δ))
      ((h.saddlePath hax hn hR₀).member (s, 1) lo hi) := by
  set A := meetLinear p F L δ with hA
  have hA' := isRowPositive_meetLinear h1 hδ
  obtain ⟨hspeed, hc₀, hacross, hprof, hform⟩ := h.saddlePath_end hax hn hR₀ s lo hi
  -- the axis of the framing
  have hw : slopeCoords p (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) ∘ rowAt p =
      Pi.single (Fin.last (p : ℕ)) 1 := funext fun a ↦ by
    induction a using Fin.lastCases with
    | last =>
      show (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) (slopeRow p _) = _
      rw [show (slopeRow p (rowAt p (Fin.last (p : ℕ))) : Fin (k + (n + 1))) = Fin.last (k + n)
        from Fin.ext (by simp [slopeRow, rowAt, rowCount_of_le hp]; omega)]
      simp
    | cast a =>
      show (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) (slopeRow p _) = _
      simp [slopeRow_castSucc_ne_last hp a, a.castSucc_ne_last]
  have he : D.endFraming s.1 *ᵥ Pi.single (Fin.last (p : ℕ)) 1 =
      A (Pi.single (Fin.last (k + n)) 1) := by
    have hoff : offRowPart p (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) = 0 :=
      funext fun r ↦ by
        rw [offRowPart_apply]
        split_ifs with hr
        · rfl
        · simp [show r ≠ Fin.last (k + n) from fun e ↦ hr (e ▸ isRow_last p)]
    simp [hframing, ← hw, meetEndFraming_mulVec F L hp, hA, meetLinear, hoff]
  refine (h.isSaddle_saddlePath hax hn hR₀ (p := p) rfl).isWalled_image hA' (s, 1) ?_ ?_
    (fun y hy ↦ ?_) (t := D.endFactor s.1 / (6 * ((n : ℝ) + 2)))
    ((one_le_div (by positivity)).2 hfactor) (fun y hy ↦ ?_) (fun X hX ↦ ?_) haxis hlast hother
  · simpa [hcentre, SaddlePath.member] using hc₀
  · refine hspeed.trans ?_
    rw [he]
    rfl
  · obtain ⟨-, hlast⟩ := (hacross _).1 hy
    rw [apply_axisShift_last hA'.axisEntry_pos.ne'] at hlast
    refine (hacross _).2 ⟨?_, ?_⟩
    · have e : A (axisShift A (rowPart p y)) = D.endFraming s.1 *ᵥ
          (slopeCoords p (axisShift A (rowPart p y)) ∘ rowAt p) := by
        simp [hframing, meetEndFraming_mulVec F L hp, hA, meetLinear, offRowPart_axisShift,
          offRowPart_rowPart]
      rw [e]
      exact h.plane_end s _
    · rw [apply_axisShift_last hA'.axisEntry_pos.ne', rowPart_apply, if_pos (isRow_last p)]
      exact hlast
  · have hlast := ((hacross _).1 hy).2
    rw [apply_axisShift_last hA'.axisEntry_pos.ne'] at hlast
    have e := meetEndForm_eq_flatHeight (L := L) (D := F) hp h1 hδ (fun _ ↦ 0) y s.1
    simp only [flatHeight, zero_add] at e
    refine (hform _).trans ?_
    rw [hframing, hscale, hR, hproduct _ (sub_meetEndFraming_mulVec_last hp h1 _)]
    have hsix : (6 : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
    have key : ∀ Z : ℝ, D.endFactor s.1 / 2 * Z =
        D.endFactor s.1 / (6 * ((n : ℝ) + 2)) * (6 * ((n : ℝ) + 2) / 2 * Z) := fun Z ↦ by
      field_simp
    exact (key _).trans (congrArg (_ * ·) e).symm
  · exact (congrArg abs (hprof X)).trans_le (hprofile X hX)

end TangleGeneral.Higher

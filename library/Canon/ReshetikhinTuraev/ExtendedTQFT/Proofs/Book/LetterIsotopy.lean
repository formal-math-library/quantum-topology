/-
The half twist of the pair of pants and the map of one letter of a braid word.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Turn

/-!
# The half twist and the map of a letter

The half twist which exchanges two legs of a pair of pants is, at the scale of the slots of a page,
isotopic to the map of one letter of a braid word.  The isotopy exchanges small discs about the two
slots by translations at all times and fixes the points outside the disc of radius `1`.

## Main results

* `PlanarBook.exists_isotopy_letterTurn`: the isotopy.
-/

open DefectTQFT.SurgeryHQFT.OpenBook
open Complex (I normSq)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.PlanarBook

/-- The letter of the half twist of two slots. -/
abbrev firstLetter : Fin (2 - 1) × Bool :=
  (0, true)

/-- The map of a letter fixes the points outside the disc of radius `1`. -/
theorem letterTurn_of_one_le {s : ℝ} {z : ℂ} (hz : 1 ≤ ‖z - 1 / 2‖) :
    letterTurn firstLetter s z = z := by
  have h₀ : ∀ c : ℂ, ‖c - 1 / 2‖ ≤ 1 / 2 → (1 / 8 : ℝ) ^ 2 ≤ normSq (z - c) := fun c hc => by
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (by norm_num) ?_ 2
    have h := norm_add_le (z - c) (c - 1 / 2)
    rw [sub_add_sub_cancel] at h
    linarith
  rw [letterTurn, rot_of_ge _ (by norm_num) (h₀ _ (by norm_num)),
    rot_of_ge _ (by norm_num) (h₀ _ (by norm_num)), rot_of_ge _ (by norm_num)]
  rw [centre, Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) hz |>.trans_eq ?_) 2
  simp

/-- **The half twist is isotopic to the map of a letter**, by an isotopy which exchanges small discs
about the two slots by translations and fixes the points outside the disc of radius `1`. -/
theorem exists_isotopy_letterTurn {h : ℂ → ℂ} (hh : BordismB.IsPlanarHalfTwist (-1) h) :
    ∃ K K' : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ K' ∧
      (∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z) ∧
      (∀ z, K (0, z) = letterTurn firstLetter 1 z) ∧
      (∀ z, K (1, z) = 1 / 2 + 2 * h ((z - 1 / 2) / 2)) ∧
      (∀ s z, 1 ≤ ‖z - 1 / 2‖ → K (s, z) = z) ∧
      ∀ s v, ‖v‖ ≤ 1 / 10 → K (s, v) = 1 + v ∧ K (s, 1 + v) = v := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfar, hnear⟩ := hh
  set P : ℝ × ℂ → ℂ := fun x => 1 / 2 + 2 * Φ (Real.smoothTransition x.1, (x.2 - 1 / 2) / 2)
  set Q : ℝ × ℂ → ℂ := fun x => 1 / 2 + 2 * Ψ (Real.smoothTransition x.1, (x.2 - 1 / 2) / 2)
  have hP : ContDiff ℝ ∞ P := contDiff_const.add (contDiff_const.mul (hΦ.comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((contDiff_snd.sub contDiff_const).div_const _))))
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.add (contDiff_const.mul (hΨ.comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((contDiff_snd.sub contDiff_const).div_const _))))
  have hPQ : ∀ s z, Q (s, P (s, z)) = z ∧ P (s, Q (s, z)) = z := fun s z => by
    have e : ∀ y : ℂ, (1 / 2 + 2 * y - 1 / 2) / 2 = y := fun y => by ring
    constructor
    · simp only [P, Q, e, (hinv _ _).1]
      ring
    · simp only [P, Q, e, (hinv _ _).2]
      ring
  have hexp : ∀ s : ℝ, Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * (Real.smoothTransition s : ℝ) * I) =
      Complex.exp (Braid.turnAngle true s * I) := fun s => by
    rw [Braid.turnAngle, cond_true]
    push_cast
    ring_nf
  -- the two discs follow the letter
  have hleft : ∀ s v, ‖v‖ ≤ 1 / 10 → P (s, v) = letterTurn firstLetter s v := fun s v hv => by
    have hn := letterTurn_near firstLetter (0 : Fin 2) s hv
    rw [Braid.halfTurn_left firstLetter rfl] at hn
    have h := (hnear (Real.smoothTransition s) (v / 2) (by rw [norm_div]; norm_num; linarith)).1
    rw [hexp] at h
    simp only [P, show (v - 1 / 2) / 2 = -1 / 4 + v / 2 by ring, h]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hn
    rw [hn]
    ring
  have hright : ∀ s v, ‖v‖ ≤ 1 / 10 →
      P (s, 1 + v) = letterTurn firstLetter s (1 + v) := fun s v hv => by
    have hn := letterTurn_near firstLetter (1 : Fin 2) s hv
    rw [Braid.halfTurn_right firstLetter rfl] at hn
    have h := (hnear (Real.smoothTransition s) (v / 2) (by rw [norm_div]; norm_num; linarith)).2
    rw [hexp] at h
    simp only [P, show (1 + v - 1 / 2) / 2 = 1 / 4 + v / 2 by ring, h]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_one, Nat.cast_one] at hn
    rw [hn]
    ring
  refine ⟨fun x => letterTurn firstLetter 1 (letterTurnInv firstLetter x.1 (P x)),
    fun x => Q (x.1, letterTurn firstLetter x.1 (letterTurnInv firstLetter 1 x.2)),
    contDiff_letterTurn _ contDiff_const (contDiff_turnInv [firstLetter] contDiff_fst hP),
    hQ.comp (contDiff_fst.prodMk (contDiff_letterTurn _ contDiff_fst
      (contDiff_turnInv [firstLetter] contDiff_const contDiff_snd))),
    fun s z => ⟨?_, ?_⟩, fun z => ?_, fun z => ?_, fun s z hz => ?_, fun s v hv => ⟨?_, ?_⟩⟩
  · simp only [letterTurnInv_letterTurn, letterTurn_letterTurnInv, (hPQ s z).1]
  · simp only [(hPQ s _).2, letterTurnInv_letterTurn, letterTurn_letterTurnInv]
  · have e : P (0, z) = z := by
      simp only [P, Real.smoothTransition.zero, h0]
      ring
    simp only [e]
    exact congrArg _ (turnInv_of_nonpos [firstLetter] le_rfl z)
  · simp only [letterTurn_letterTurnInv, P, Real.smoothTransition.one, h1]
  · have e : P (s, z) = z := by
      simp only [P]
      rw [hfar _ _ (by rw [norm_div]; norm_num at hz ⊢; linarith)]
      ring
    have e' := letterTurnInv_letterTurn firstLetter s z
    rw [letterTurn_of_one_le hz] at e'
    simp only [e, e', letterTurn_of_one_le hz]
  · have e := letterTurn_near firstLetter (0 : Fin 2) 1 hv
    rw [Braid.halfTurn_of_one_le firstLetter _ le_rfl, Braid.adjSwap_val_left _ rfl] at e
    simpa [hleft s v hv, letterTurnInv_letterTurn] using e
  · have e := letterTurn_near firstLetter (1 : Fin 2) 1 hv
    rw [Braid.halfTurn_of_one_le firstLetter _ le_rfl, Braid.adjSwap_val_right _ rfl] at e
    simpa [hright s v hv, letterTurnInv_letterTurn] using e

end FurtherProofs.PlanarBook

end

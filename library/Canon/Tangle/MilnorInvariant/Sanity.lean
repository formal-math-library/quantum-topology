/-
Tests for Milnor's invariants of string links.
-/
import Canon.Tangle.MilnorInvariant
import Canon.Tangle.Longitude.Sanity
import Canon.Lemmas.GroupTheory.MagnusCompare
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelCompare
import Canon.Lemmas.Tangle.LongitudeWordExamples
import Canon.Lemmas.Tangle.Morse

/-!
# Tests for `TangleB.IsStringLink.IsMilnorInvariant`

* A Morse string link whose strings have longitude words modulo every term of the lower central
  series has exactly one value at each sequence of indices; there is none for the empty sequence.
* With the framing zero, the invariants with all the indices equal to the string itself vanish.
* All the invariants of the trivial string link vanish.
* The full twist of two strings has the values `-1` at `(1, 0)` and `(0, 1)`, where the last index
  is that of the string, `-1` at `(0, 1, 0)`, `1` at `(1, 0, 0)` and `1` at `(0, 0, 1)`, strings
  numbered from zero: the invariants depend on the order of the indices and need not vanish when
  indices repeat.
-/

namespace TangleB

open FreeAlgebra
open scoped Real

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- There is no invariant for the empty sequence of indices. -/
theorem not_isMilnorInvariant_nil (hL : L.IsStringLink p) (j : Fin n) (μ : ℤ) :
    ¬hL.IsMilnorInvariant [] j μ :=
  fun h => h.1 rfl

/-- The framing is zero: `μ(j ⋯ j j) = 0`. -/
theorem IsMilnorInvariant.eq_zero_of_replicate {hL : L.IsStringLink p} {j : Fin n} {r : ℕ}
    {μ : ℤ} (h : hL.IsMilnorInvariant (List.replicate r j) j μ) : μ = 0 := by
  obtain ⟨hne, k, w, -, hw, rfl⟩ := h
  have hr : 0 < r := by
    rcases r with _ | r
    · exact absurd rfl hne
    · exact r.succ_pos
  have h0 := FreeGroup.wordCoeff_magnus_pow_eq_zero (R := ℤ) hw.1 hr
  rw [wordCoeffL_eq_wordCoeff] at h0
  exact h0

/-- A Morse string link that has words for its longitudes modulo every term of the lower central
series has exactly one value at each non-empty sequence of indices. -/
theorem existsUnique_isMilnorInvariant (hL : L.IsStringLink p) (hM : L.IsMorse)
    (hall : ∀ k l, ∃ w, hL.IsZeroFramedLongitudeWord k l w) {I : List (Fin n)} (hI : I ≠ [])
    (j : Fin n) : ∃! μ, hL.IsMilnorInvariant I j μ := by
  choose w hw using hall I.length
  exact ⟨_, (hw j).isMilnorInvariant_wordCoeff hI le_rfl, fun μ h => h.eq_wordCoeff hM le_rfl hw⟩

/-- The value at a sequence is the coefficient of one word for the longitude, if the string link
is a Morse one with longitude words modulo every term of the lower central series. -/
theorem isMilnorInvariant_iff_of_words (hL : L.IsStringLink p) (hM : L.IsMorse)
    {w : Fin n → FreeGroup (Fin n)} (hw : ∀ k l, hL.IsZeroFramedLongitudeWord k l (w l))
    {I : List (Fin n)} (hI : I ≠ []) (j : Fin n) (μ : ℤ) :
    hL.IsMilnorInvariant I j μ ↔
      wordCoeff ℤ I (FreeGroup.magnus ℤ (Fin n) (w j) :
        GradedCompletion (gradedPart ℤ (Fin n))) = μ := by
  refine ⟨fun h => ?_, fun h => ⟨hI, _, w j, le_rfl, hw _ j, h⟩⟩
  have h' : hL.IsMilnorInvariant I j (wordCoeff ℤ I (FreeGroup.magnus ℤ (Fin n) (w j) :
      GradedCompletion (gradedPart ℤ (Fin n)))) := ⟨hI, _, w j, le_rfl, hw _ j, rfl⟩
  exact (hL.existsUnique_isMilnorInvariant hM (fun k l => ⟨_, hw k l⟩) hI j).unique h' h

/-! ### The trivial string link -/

/-- All the invariants of the trivial string link vanish. -/
theorem isMilnorInvariant_verticalStrands_iff {h : ℝ} {hh : 0 < h} {hp : Function.Injective p}
    {hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1}
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) {I : List (Fin n)}
    (hI : I ≠ []) (j : Fin n) (μ : ℤ) : hL.IsMilnorInvariant I j μ ↔ μ = 0 := by
  classical
  rw [hL.isMilnorInvariant_iff_of_words (isMorse_verticalStrands 1 h one_pos hh p hp hpw)
    (w := fun _ => 1) (fun k l => hL.isZeroFramedLongitudeWord_one_verticalStrands k l) hI,
    _root_.map_one, Units.val_one]
  have h1 : wordCoeff ℤ I (1 : GradedCompletion (gradedPart ℤ (Fin n))) = 0 := by
    have h2 := wordCoeffL_one (R := ℤ) (FreeMonoid.ofList I)
    rw [wordCoeffL_eq_wordCoeff, if_neg (show FreeMonoid.ofList I ≠ 1 from hI)] at h2
    exact h2
  rw [h1, eq_comm]

/-- The trivial string link on any number of strings is an example. -/
theorem exists_isMilnorInvariant_verticalStrands {h : ℝ} (hh : 0 < h)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) {I : List (Fin n)}
    (hI : I ≠ []) (j : Fin n) :
    ∃ hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p,
      hL.IsMilnorInvariant I j 0 :=
  ⟨of_verticalStrands, (isMilnorInvariant_verticalStrands_iff _ hI j 0).2 rfl⟩

/-! ### The full twist -/

section Twist

variable {h : ℝ} {hh : 0 < h} {q : Fin 2 → ℝ}
  (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink q) (μ : ℤ)

include hL

private theorem isMilnorInvariant_twoHelix_iff {I : List (Fin 2)} (hI : I ≠ []) (j : Fin 2) :
    hL.IsMilnorInvariant I j μ ↔ wordCoeff ℤ I (FreeGroup.magnus ℤ (Fin 2)
        (FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹) :
        GradedCompletion (gradedPart ℤ (Fin 2))) = μ :=
  hL.isMilnorInvariant_iff_of_words (isMorse_twoHelix h hh _ Real.sin_two_pi)
    (fun k l => isZeroFramedLongitudeWord_mul_inv_twoHelix hL k l) hI j μ

/-- `μ(10) = -1` for the full twist. -/
theorem isMilnorInvariant_twoHelix_one_zero : hL.IsMilnorInvariant [1] 0 μ ↔ μ = -1 := by
  rw [isMilnorInvariant_twoHelix_iff hL μ (by simp),
    FreeGroup.wordCoeff_magnus_twistWord_one, eq_comm]

/-- `μ(01) = -1` for the full twist. -/
theorem isMilnorInvariant_twoHelix_zero_one : hL.IsMilnorInvariant [0] 1 μ ↔ μ = -1 := by
  rw [isMilnorInvariant_twoHelix_iff hL μ (by simp), FreeGroup.twistWord_one_eq,
    FreeGroup.wordCoeff_magnus_of_inv_self, eq_comm]

/-- `μ(010) = -1` for the full twist. -/
theorem isMilnorInvariant_twoHelix_zero_one_zero : hL.IsMilnorInvariant [0, 1] 0 μ ↔ μ = -1 := by
  rw [isMilnorInvariant_twoHelix_iff hL μ (by simp),
    FreeGroup.wordCoeff_magnus_twistWord_zero_one, eq_comm]

/-- `μ(100) = 1` for the full twist. -/
theorem isMilnorInvariant_twoHelix_one_zero_zero : hL.IsMilnorInvariant [1, 0] 0 μ ↔ μ = 1 := by
  rw [isMilnorInvariant_twoHelix_iff hL μ (by simp),
    FreeGroup.wordCoeff_magnus_twistWord_one_zero, eq_comm]

/-- `μ(001) = 1` for the full twist. -/
theorem isMilnorInvariant_twoHelix_zero_zero_one : hL.IsMilnorInvariant [0, 0] 1 μ ↔ μ = 1 := by
  rw [isMilnorInvariant_twoHelix_iff hL μ (by simp), FreeGroup.twistWord_one_eq,
    FreeGroup.wordCoeff_magnus_of_inv_self_self, eq_comm]

end Twist

/-- The full twist is an example with an invariant that is not zero, so the invariant tells it
from the trivial string link. -/
theorem exists_isMilnorInvariant_ne_zero {h : ℝ} (hh : 0 < h) :
    ∃ hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4],
      ¬hL.IsMilnorInvariant [1] 0 0 :=
  ⟨of_twoHelix, fun h' => by
    have := (isMilnorInvariant_twoHelix_one_zero of_twoHelix 0).1 h'
    omega⟩

end IsStringLink

end TangleB

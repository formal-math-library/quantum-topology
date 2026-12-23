/-
Tests for Garside's form of a braid word.
-/
import Canon.Published.Braid.PositiveWord
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.Positive
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Published.Braid.positiveWord`

* Garside's form: if the form of `w` is the pair of `r` and `T`, the braid of `w` is `Δ ^ r` times
  the braid of `T`.
* Words `R i` with `σ i R i = Δ` exist, so that every braid is a power of `Δ` times a positive
  braid.
* Values: a word without inverse generators, a word on three strands, and all words in the case of
  the central braid `Δ ^ 2`.
-/

namespace Published.Braid.PositiveWordSanity

open _root_.Braid

variable {n k : ℕ} {R : Fin (n - 1) → List (Fin (n - 1))}

/-- A power of the half twist moves past a positive word and flips its generators. -/
theorem garside_pow_mul (k : ℕ) (l : List (Fin (n - 1))) :
    garside n ^ k * (l.map BraidGroup.σ).prod =
      ((l.map Fin.rev^[k]).map BraidGroup.σ).prod * garside n ^ k := by
  have h1 : ∀ l : List (Fin (n - 1)), garside n * (l.map BraidGroup.σ).prod =
      ((l.map Fin.rev).map BraidGroup.σ).prod * garside n := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, garside_mul_σ, mul_assoc, ih, mul_assoc]
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    have h2 : l.map Fin.rev^[k + 1] = (l.map Fin.rev).map Fin.rev^[k] := by
      rw [List.map_map, Function.iterate_succ]
    rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, h2, mul_assoc]

/-- Garside's form of a braid word: its braid is the power of the half twist times the braid of the
positive word. -/
theorem mk_eq (hR : ∀ i, BraidGroup.σ i * ((R i).map BraidGroup.σ).prod = garside n ^ k)
    (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk w) = garside n ^ (positiveWord R hR w).1 *
      ((positiveWord R hR w).2.map BraidGroup.σ).prod := by
  induction w using List.reverseRecOn with
  | nil => exact (map_one (BraidGroup.mk n)).trans (by simp [positiveWord])
  | append_singleton w p ih =>
    obtain ⟨i, b⟩ := p
    rw [← FreeGroup.mul_mk, map_mul, ih]
    cases b with
    | true =>
      have h1 : BraidGroup.mk n (FreeGroup.mk [(i, true)]) = BraidGroup.σ i := rfl
      rw [h1, mul_assoc]
      simp [positiveWord]
    | false =>
      have h1 : BraidGroup.mk n (FreeGroup.mk [(i, false)]) = (BraidGroup.σ i)⁻¹ := rfl
      have h2 : (BraidGroup.σ i)⁻¹ = ((R i).map BraidGroup.σ).prod * (garside n ^ k)⁻¹ := by
        rw [← hR i]
        group
      have h3 : positiveWord R hR (w ++ [(i, false)]) = ((positiveWord R hR w).1 - k,
          ((positiveWord R hR w).2 ++ R i).map Fin.rev^[k]) := by
        simp [positiveWord]
      have h4 := garside_pow_mul k ((positiveWord R hR w).2 ++ R i)
      have h5 : ((positiveWord R hR w).2.map BraidGroup.σ).prod * (BraidGroup.σ i)⁻¹ =
          (garside n ^ k)⁻¹ *
            ((((positiveWord R hR w).2 ++ R i).map Fin.rev^[k]).map BraidGroup.σ).prod := by
        rw [h2, ← mul_assoc, ← List.prod_append, ← List.map_append, mul_inv_eq_iff_eq_mul,
          mul_assoc, ← h4, inv_mul_cancel_left]
      rw [h1, h3, mul_assoc, h5, ← mul_assoc, zpow_sub, zpow_natCast]

/-- Every generator is a left divisor of the half twist, with a positive word as quotient. -/
theorem exists_words (n : ℕ) : ∃ R : Fin (n - 1) → List (Fin (n - 1)),
    ∀ i, BraidGroup.σ i * ((R i).map BraidGroup.σ).prod = garside n ^ 1 := by
  have h : ∀ i : Fin (n - 1), ∃ l : List (Fin (n - 1)),
      BraidGroup.σ i * (l.map BraidGroup.σ).prod = garside n ^ 1 := by
    intro i
    obtain ⟨r, hr, hi⟩ := exists_garside_eq_σ_mul i
    obtain ⟨l, hl⟩ := mem_positiveSubmonoid_iff.1 hr
    refine ⟨l.toList, ?_⟩
    rw [FreeMonoid.lift_apply, map_list_prod, List.map_map] at hl
    have hσ : (l.toList.map BraidGroup.σ).prod = r := hl
    rw [hσ, ← hi, pow_one]
  choose R hR using h
  exact ⟨R, hR⟩

/-- Garside's theorem: every braid is a power of the half twist times a positive braid. -/
theorem exists_eq_zpow_mul (b : BraidGroup n) :
    ∃ (r : ℤ) (T : List (Fin (n - 1))), b = garside n ^ r * (T.map BraidGroup.σ).prod := by
  obtain ⟨R, hR⟩ := exists_words n
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n b
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨_, _, mk_eq hR w⟩

/-- A word without inverse generators stays as it is. -/
theorem positiveWord_positive
    (hR : ∀ i, BraidGroup.σ i * ((R i).map BraidGroup.σ).prod = garside n ^ k)
    (l : List (Fin (n - 1))) : positiveWord R hR (l.map fun i => (i, true)) = (0, l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    unfold positiveWord at ih ⊢
    rw [List.map_append, List.foldl_append, ih]
    rfl

/-- If the `R i` belong to the central braid `Δ ^ 2`, the positive word is the word `w` with `R i`
in the place of every inverse generator `σ i⁻¹`, and the exponent is `-2` for each of them. -/
theorem positiveWord_sq
    (hR : ∀ i, BraidGroup.σ i * ((R i).map BraidGroup.σ).prod = garside n ^ 2)
    (w : List (Fin (n - 1) × Bool)) :
    positiveWord R hR w = ((-2 : ℤ) * w.countP fun p => !p.2,
      w.flatMap fun p => if p.2 then [p.1] else R p.1) := by
  have h : ∀ l : List (Fin (n - 1)), l.map Fin.rev^[2] = l := fun l => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun i _ => Fin.rev_rev i
  unfold positiveWord
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w p ih =>
    rw [List.foldl_append, ih, List.flatMap_append, List.foldl_cons, List.foldl_nil, h]
    obtain ⟨i, _ | _⟩ := p
    · simp
      ring
    · simp

/-- On three strands `σ 0 σ 1 σ 0` and `σ 1 σ 0 σ 1` are the half twist. -/
theorem three_words : ∀ i : Fin (3 - 1), BraidGroup.σ i *
    (((![[1, 0], [0, 1]] : Fin (3 - 1) → List (Fin (3 - 1))) i).map BraidGroup.σ).prod =
      garside 3 ^ 1 := by
  have h : garside 3 = (BraidGroup.σ 1 : BraidGroup 3) * BraidGroup.σ 0 * BraidGroup.σ 1 := rfl
  have h' := BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simpa [h, mul_assoc] using h'
  · simp [h, mul_assoc]

/-- Example: on three strands, with `σ 0⁻¹ = σ 1 σ 0 Δ⁻¹` and `σ 1⁻¹ = σ 0 σ 1 Δ⁻¹`, the word
`σ 0 σ 1⁻¹ σ 0 σ 0⁻¹` has the form `Δ ^ (-2)` times `σ 0 σ 0 σ 1 σ 1 σ 0 σ 1`. -/
theorem positiveWord_three :
    positiveWord (n := 3) ![[1, 0], [0, 1]] three_words
      [(0, true), (1, false), (0, true), (0, false)] = (-2, [0, 0, 1, 1, 0, 1]) := by
  decide

/-- On three strands `σ 0 σ 1 σ 0` and `σ 1 σ 0 σ 1`, each followed by `σ 1 σ 0 σ 1`, are the full
twist. -/
theorem three_words_sq : ∀ i : Fin (3 - 1), BraidGroup.σ i *
    (((![[1, 0, 1, 0, 1], [0, 1, 1, 0, 1]] : Fin (3 - 1) → List (Fin (3 - 1))) i).map
      BraidGroup.σ).prod = garside 3 ^ 2 := by
  have h : garside 3 = (BraidGroup.σ 1 : BraidGroup 3) * BraidGroup.σ 0 * BraidGroup.σ 1 := rfl
  have h' := BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [pow_two]
    nth_rw 1 [h]
    rw [← h', h]
    simp [mul_assoc]
  · simp [h, pow_two, mul_assoc]

/-- Example: on three strands, with `σ 1⁻¹ = σ 0 σ 1 σ 1 σ 0 σ 1 Δ ^ (-2)`, the word `σ 1⁻¹ σ 0` has
the form `Δ ^ (-2)` times `σ 0 σ 1 σ 1 σ 0 σ 1 σ 0`. -/
theorem positiveWord_three_sq :
    positiveWord (n := 3) ![[1, 0, 1, 0, 1], [0, 1, 1, 0, 1]] three_words_sq
      [(1, false), (0, true)] = (-2, [0, 1, 1, 0, 1, 0]) := by
  decide

end Published.Braid.PositiveWordSanity

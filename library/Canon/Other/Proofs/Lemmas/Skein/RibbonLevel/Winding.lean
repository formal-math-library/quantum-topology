import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPath

/-!
# Framings that wind

While the order of the points of a level stands, the word of a path consists of curls alone: a
point gets as many as its framing passes the cut, which is read from the angle followed along the
path.

## Main results

* `Canon.Skein.RibbonLevel.IsLevelWord.wordIsotopic_curlsWord`: the word is that of the curls.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {e : ι → TangleEnd κ} {γ : ℝ → Level ι} {p q : ℝ}

/-- In a small move a followed angle changes as the framing turns. -/
theorem sub_frameArg_eq {o : Level ι} {A : ℝ → ℝ} {i : ι} (hpq : p ≤ q)
    (hc : ∀ s ∈ Icc p q, IsClose o (γ s)) (hA : ContinuousOn A (Icc p q))
    (hlift : ∀ s ∈ Icc p q, ∃ n : ℤ, A s = frameArg (e i) (γ s i).2 + 2 * π * n) :
    A q - A p = frameArg (e i) (γ q i).2 - frameArg (e i) (γ p i).2 -
      2 * π * turns e (γ p) (γ q) i := by
  have hp := left_mem_Icc.2 hpq
  -- every change of the angle is within a right angle of whole turns
  have hnear : ∀ s ∈ Icc p q, ∃ n : ℤ, |A s - A p - 2 * π * n| < π / 2 ∧
      A s - A p - 2 * π * n =
        frameArg (e i) (γ s i).2 - frameArg (e i) (γ p i).2 - 2 * π * turns e (γ p) (γ s) i := by
    intro s hs
    obtain ⟨n, hn⟩ := hlift s hs
    obtain ⟨n₀, hn₀⟩ := hlift p hp
    refine ⟨n - n₀ + turns e (γ p) (γ s) i, ?_, ?_⟩
    · convert abs_frameArg_sub_lt e (hc p hp i).1 (hc s hs i).1 using 2
      rw [hn, hn₀]; push_cast; ring
    · rw [hn, hn₀]; push_cast; ring
  obtain ⟨n, hn, heq⟩ := hnear q (right_mem_Icc.2 hpq)
  have hcont : ContinuousOn (fun s => A s - A p) (Icc p q) := hA.sub continuousOn_const
  -- it cannot pass a half turn, so there is no whole turn
  suffices n = 0 by simpa [this] using heq
  have hne : ∀ s ∈ Icc p q, A s - A p ≠ π ∧ A s - A p ≠ -π := by
    intro s hs
    obtain ⟨m, hm, -⟩ := hnear s hs
    rw [abs_lt] at hm
    constructor <;> intro h <;> rw [h] at hm
    · have h₁ : ((m : ℤ) : ℝ) < 1 := by nlinarith [pi_pos]
      have h₂ : (0 : ℝ) < m := by nlinarith [pi_pos]
      have : m < 1 := by exact_mod_cast h₁
      have : 0 < m := by exact_mod_cast h₂
      omega
    · have h₁ : ((m : ℤ) : ℝ) < 0 := by nlinarith [pi_pos]
      have h₂ : (-1 : ℝ) < m := by nlinarith [pi_pos]
      have : m < 0 := by exact_mod_cast h₁
      have : (-1 : ℤ) < m := by exact_mod_cast h₂
      omega
  rcases lt_trichotomy n 0 with h | h | h
  · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_lt] at hn
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hpq hcont
      (show -π ∈ Icc (A q - A p) (A p - A p) from
        ⟨by nlinarith [pi_pos], by linarith [pi_pos]⟩)
    exact absurd hs' (hne s hs).2
  · exact h
  · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [abs_lt] at hn
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hpq hcont
      (show π ∈ Icc (A p - A p) (A q - A p) from
        ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩)
    exact absurd hs' (hne s hs).1

variable [Fintype ι]

/-- A path along which the order stands has the word of the curls counted by angles `A` followed
along it. -/
theorem IsLevelWord.wordIsotopic_curlsWord {w : List (Slice κ Coupon)}
    (h : IsLevelWord e γ p q w) (hlist : ∀ s ∈ Icc p q, listing (γ s) = listing (γ p))
    {A : ι → ℝ → ℝ} (hA : ∀ i, ContinuousOn (A i) (Icc p q))
    (hlift : ∀ i, ∀ s ∈ Icc p q, ∃ n : ℤ, A i s = frameArg (e i) (γ s i).2 + 2 * π * n)
    {m : ι → ℤ} (hm : ∀ i, A i q - A i p =
      frameArg (e i) (γ q i).2 - frameArg (e i) (γ p i).2 - 2 * π * m i) :
    WordIsotopic (levelEnds e (γ p)) (levelEnds e (γ q)) w (curlsWord e m (listing (γ p))) := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  have hmem := mem_Icc_of_monotone_below h0 hn fun k hk => (ht k hk).1
  have hends : ∀ s ∈ Icc p q, levelEnds e (γ s) = (listing (γ p)).map e := fun s hs => by
    rw [levelEnds, hlist s hs]
  suffices ∀ j ≤ n, ∃ m' : ι → ℤ, (∀ i, A i (t j) - A i p =
      frameArg (e i) (γ (t j) i).2 - frameArg (e i) (γ p i).2 - 2 * π * m' i) ∧
      WordIsotopic ((listing (γ p)).map e) ((listing (γ p)).map e)
        (chainWord (Coupon := Coupon) e γ t j) (curlsWord e m' (listing (γ p))) by
    obtain ⟨m', hm', hw⟩ := this n le_rfl
    have hpq : p ≤ q := h0 ▸ (hmem 0 n.zero_le).2
    rw [hn] at hm'
    have : m' = m := funext fun i => by
      have h := (hm' i).symm.trans (hm i)
      have : (m' i : ℝ) = m i := by nlinarith [pi_pos]
      exact_mod_cast this
    exact (this ▸ hw).cast (hends p ⟨le_rfl, hpq⟩).symm (hends q ⟨hpq, le_rfl⟩).symm
  intro j hj
  induction j with
  | zero =>
    refine ⟨0, fun i => by simp [h0], .of_eq ?_ (curlsWord_eq_nil e fun _ _ => rfl).symm⟩
    rfl
  | succ j ih =>
    obtain ⟨m', hm', hw⟩ := ih (by omega)
    obtain ⟨hle, o, -, hc⟩ := ht j hj
    have hsub : Icc (t j) (t (j + 1)) ⊆ Icc p q :=
      Icc_subset_Icc (hmem j (by omega)).1 (hmem (j + 1) hj).2
    refine ⟨fun i => m' i + turns e (γ (t j)) (γ (t (j + 1))) i, fun i => ?_, ?_⟩
    · have := sub_frameArg_eq hle hc ((hA i).mono hsub) fun s hs => hlift i s (hsub hs)
      have := hm' i
      push_cast
      linarith
    · let := Classical.decEq ι
      have hstep : stepWord (Coupon := Coupon) e (γ (t j)) (γ (t (j + 1))) =
          curlsWord e (turns e (γ (t j)) (γ (t (j + 1)))) (listing (γ p)) := by
        rw [stepWord, hlist _ (hmem j (by omega)), hlist _ (hmem (j + 1) hj), layeredWord_self,
          List.nil_append]
      rw [chainWord, hstep]
      exact (hw.appendRight (isPath_curlsWord e _ _)).trans
        (wordIsotopic_curlsWord_add e _ _ _)

end Canon.Skein.RibbonLevel

end

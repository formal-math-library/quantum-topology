import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# The sign of a square root along a path

For a choice `r` of a square root at each point and a path that avoids `0`, a continuous square
root along the path which starts at the chosen root ends at the chosen root or at its negative.
This sign is multiplicative under cutting the path, does not change under increasing changes of
parameter, and a change of the choice at the ends changes it by the signs of the change there.
-/

open Set

noncomputable section

namespace Canon.RootSign

/-- A continuous square root along a path. -/
def IsRoot (γ : ℝ → ℂ) (a b : ℝ) (ρ : ℝ → ℂ) : Prop :=
  ContinuousOn ρ (Icc a b) ∧ ∀ t ∈ Icc a b, ρ t ^ 2 = γ t

open Classical in
/-- `1` if a continuous root along the path leads from the chosen root to the chosen root, else
`-1`. -/
def rootSign (r : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℚ :=
  if ∃ ρ, IsRoot γ a b ρ ∧ ρ a = r (γ a) ∧ ρ b = r (γ b) then 1 else -1

open Classical in
/-- `1` where two choices of roots agree, else `-1`. -/
def compareRoot (r r' : ℂ → ℂ) (z : ℂ) : ℚ :=
  if r z = r' z then 1 else -1

variable {γ γ' : ℝ → ℂ} {r r' : ℂ → ℂ} {a b c d : ℝ} {ρ σ : ℝ → ℂ}

/-- A real vector space is simply connected. -/
theorem isSimplyConnected_univ_vector (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] : IsSimplyConnected (univ : Set E) :=
  have := (convex_univ (𝕜 := ℝ) (E := E)).contractibleSpace univ_nonempty
  SimplyConnectedSpace.ofContractible _

/-- There is a continuous square root along a path that avoids `0`, with either value at the
start. -/
theorem exists_isRoot (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (h0 : ∀ t ∈ Icc a b, γ t ≠ 0) {w : ℂ} (hw : w ^ 2 = γ a) :
    ∃ ρ, IsRoot γ a b ρ ∧ ρ a = w := by
  let g : ℝ → ℂ := fun t => γ (projIcc a b hab t)
  have hg : Continuous g :=
    hγ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc a b hab t).2
  obtain ⟨f, hf, hf2⟩ := Complex.exists_continuousOn_pow_eq (X := ℝ) (U := univ)
    (isSimplyConnected_univ_vector ℝ) isOpen_univ hg.continuousOn
    (by rintro ⟨t, -, ht⟩; exact h0 _ (projIcc a b hab t).2 ht) two_ne_zero
  have key : ∀ t ∈ Icc a b, f t ^ 2 = γ t := fun t ht => by
    rw [hf2, show g t = γ t from congrArg γ (congrArg Subtype.val (projIcc_of_mem hab ht))]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((key a (left_mem_Icc.2 hab)).trans hw.symm) with h | h
  · exact ⟨f, ⟨hf.mono (subset_univ _), key⟩, h⟩
  · exact ⟨fun t => -f t, ⟨(hf.mono (subset_univ _)).neg, fun t ht => by rw [neg_sq, key t ht]⟩,
      by simp [h]⟩

/-- Two roots with the same start agree. -/
theorem IsRoot.eqOn (h : IsRoot γ a b ρ) (h' : IsRoot γ a b σ) (hab : a ≤ b)
    (h0 : ∀ t ∈ Icc a b, γ t ≠ 0) (ha : ρ a = σ a) : EqOn ρ σ (Icc a b) := by
  rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq h.1 h'.1
    (fun t ht => (h.2 t ht).trans (h'.2 t ht).symm)
    (fun {t} ht e => h0 t ht (by rw [← h'.2 t ht, e]; simp)) with he | he
  · exact he
  · have h1 : ρ a = -σ a := he (left_mem_Icc.2 hab)
    have h2 : σ a = 0 := CharZero.eq_neg_self_iff.1 (ha.symm.trans h1)
    exact absurd (by rw [← h'.2 a (left_mem_Icc.2 hab), h2]; simp) (h0 a (left_mem_Icc.2 hab))

/-- The sign is read off from any root that starts at the chosen one. -/
theorem rootSign_eq (h : IsRoot γ a b ρ) (hab : a ≤ b) (h0 : ∀ t ∈ Icc a b, γ t ≠ 0)
    (ha : ρ a = r (γ a)) : rootSign r γ a b = if ρ b = r (γ b) then 1 else -1 := by
  unfold rootSign
  classical
  refine if_congr ⟨fun ⟨σ, hσ, hσa, hσb⟩ => ?_, fun hb => ⟨ρ, h, ha, hb⟩⟩ rfl rfl
  rw [h.eqOn hσ hab h0 (ha.trans hσa.symm) (right_mem_Icc.2 hab), hσb]

/-- Whatever the root along the path, the sign compares it with the chosen ones at the ends. -/
theorem rootSign_eq_mul (h : IsRoot γ a b ρ) (hab : a ≤ b) (h0 : ∀ t ∈ Icc a b, γ t ≠ 0)
    (hr : ∀ z, r z ^ 2 = z) :
    rootSign r γ a b = (if ρ a = r (γ a) then 1 else -1) * (if ρ b = r (γ b) then 1 else -1) := by
  have hne : ∀ t ∈ Icc a b, r (γ t) ≠ -r (γ t) := fun t ht e => h0 t ht (by
    rw [← hr (γ t), CharZero.eq_neg_self_iff.1 e]; simp)
  have hcases : ∀ t ∈ Icc a b, ρ t = r (γ t) ∨ ρ t = -r (γ t) := fun t ht =>
    sq_eq_sq_iff_eq_or_eq_neg.1 ((h.2 t ht).trans (hr _).symm)
  by_cases ha : ρ a = r (γ a)
  · rw [rootSign_eq h hab h0 ha, if_pos ha, one_mul]
  · have hb' := right_mem_Icc.2 hab
    have hn : IsRoot γ a b fun t => -ρ t := ⟨h.1.neg, fun t ht => by rw [neg_sq, h.2 t ht]⟩
    rw [rootSign_eq hn hab h0 (by rw [(hcases a (left_mem_Icc.2 hab)).resolve_left ha, neg_neg]),
      if_neg ha]
    rcases hcases b hb' with e | e <;> simp [e, (hne b hb').symm]

theorem rootSign_self (hr : r (γ a) ^ 2 = γ a) : rootSign r γ a a = 1 :=
  if_pos ⟨fun _ => r (γ a), ⟨continuousOn_const, fun t ht => by
    rw [Icc_self, mem_singleton_iff] at ht; rw [ht, hr]⟩, rfl, rfl⟩

/-- The sign is multiplicative under cutting. -/
theorem rootSign_mul (hab : a ≤ b) (hbc : b ≤ c) (hγ : ContinuousOn γ (Icc a c))
    (h0 : ∀ t ∈ Icc a c, γ t ≠ 0) (hr : ∀ z, r z ^ 2 = z) :
    rootSign r γ a c = rootSign r γ a b * rootSign r γ b c := by
  obtain ⟨ρ, hρ, -⟩ := exists_isRoot (hab.trans hbc) hγ h0 (hr (γ a))
  have h₁ : IsRoot γ a b ρ := ⟨hρ.1.mono (Icc_subset_Icc le_rfl hbc), fun t ht =>
    hρ.2 t (Icc_subset_Icc le_rfl hbc ht)⟩
  have h₂ : IsRoot γ b c ρ := ⟨hρ.1.mono (Icc_subset_Icc hab le_rfl), fun t ht =>
    hρ.2 t (Icc_subset_Icc hab le_rfl ht)⟩
  rw [rootSign_eq_mul hρ (hab.trans hbc) h0 hr,
    rootSign_eq_mul h₁ hab (fun t ht => h0 t (Icc_subset_Icc le_rfl hbc ht)) hr,
    rootSign_eq_mul h₂ hbc (fun t ht => h0 t (Icc_subset_Icc hab le_rfl ht)) hr]
  split_ifs <;> norm_num

/-- Changing the choice changes the sign by the comparisons at the ends. -/
theorem rootSign_change (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (h0 : ∀ t ∈ Icc a b, γ t ≠ 0) (hr : ∀ z, r z ^ 2 = z) (hr' : ∀ z, r' z ^ 2 = z) :
    rootSign r' γ a b = compareRoot r r' (γ a) * compareRoot r r' (γ b) * rootSign r γ a b := by
  obtain ⟨ρ, hρ, -⟩ := exists_isRoot hab hγ h0 (hr (γ a))
  have key : ∀ t ∈ Icc a b, (if ρ t = r' (γ t) then 1 else -1 : ℚ) =
      compareRoot r r' (γ t) * (if ρ t = r (γ t) then 1 else -1) := fun t ht => by
    have hne : r (γ t) ≠ -r (γ t) := fun e => h0 t ht (by
      rw [← hr (γ t), CharZero.eq_neg_self_iff.1 e]; simp)
    unfold compareRoot
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hρ.2 t ht).trans (hr _).symm) with e | e <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hr' (γ t)).trans (hr _).symm) with e' | e' <;>
      simp [e, e', hne, hne.symm]
  rw [rootSign_eq_mul hρ hab h0 hr', rootSign_eq_mul hρ hab h0 hr, key a (left_mem_Icc.2 hab),
    key b (right_mem_Icc.2 hab)]
  ring

/-- The sign does not change under a change of parameter that preserves the order. -/
theorem rootSign_comp {φ : ℝ → ℝ} (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d))
    (hm : MapsTo φ (Icc c d) (Icc (φ c) (φ d))) (hγ : ContinuousOn γ (Icc (φ c) (φ d)))
    (h0 : ∀ t ∈ Icc (φ c) (φ d), γ t ≠ 0) (hr : ∀ z, r z ^ 2 = z)
    (he : ∀ u ∈ Icc c d, γ' u = γ (φ u)) :
    rootSign r γ' c d = rootSign r γ (φ c) (φ d) := by
  have hle : φ c ≤ φ d := (hm (left_mem_Icc.2 hcd)).2
  obtain ⟨ρ, hρ, -⟩ := exists_isRoot hle hγ h0 (hr (γ (φ c)))
  have h' : IsRoot γ' c d fun u => ρ (φ u) := ⟨hρ.1.comp hφ hm, fun u hu => by
    rw [hρ.2 _ (hm hu), he u hu]⟩
  rw [rootSign_eq_mul h' hcd (fun u hu => by rw [he u hu]; exact h0 _ (hm hu)) hr,
    rootSign_eq_mul hρ hle h0 hr, he c (left_mem_Icc.2 hcd), he d (right_mem_Icc.2 hcd)]

end Canon.RootSign

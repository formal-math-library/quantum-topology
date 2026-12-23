import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interval systems

Bookkeeping for the partial translations of an interval `[0, L)`: the triples `(a, b, s)` for
which the translation by `s` onto `[a, b)` stays inside `[0, L)`, and families of ring elements
indexed by such triples that multiply and add like these partial translations.

## Main results

* `PartialTranslation.Adm`: the admissible triples.
* `PartialTranslation.IsIntervalSystem`: a family that behaves like the partial translations.
* `PartialTranslation.IsIntervalSystem.functional_eq`: a functional that is tracial on an
  interval system and bounded on intervals by the square root of the length is determined by its
  value on the whole interval.
-/

open scoped Topology
open Filter

namespace PartialTranslation

/-- A triple `(a, b, s)` is admissible for `[0, L)` when the partial translation by `s` onto
`[a, b)` has its range `[a, b)` and its domain `[a - s, b - s)` inside `[0, L)`. -/
def Adm (L a b s : ℝ) : Prop := 0 ≤ a ∧ b ≤ L ∧ s ≤ a ∧ b ≤ L + s

/-- The triple of a product of admissible partial translations is admissible. -/
theorem Adm.mul {L a b s a' b' s' : ℝ} (h : Adm L a b s) (h' : Adm L a' b' s') :
    Adm L (max a (a' + s)) (min b (b' + s)) (s + s') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  exact ⟨le_max_of_le_left h1, min_le_of_left_le h2, le_max_of_le_right (by linarith),
    min_le_of_right_le (by linarith)⟩

/-- The triple of the adjoint of an admissible partial translation is admissible. -/
theorem Adm.star {L a b s : ℝ} (h : Adm L a b s) : Adm L (a - s) (b - s) (-s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Shrinking the interval of an admissible triple keeps it admissible. -/
theorem Adm.sub {L a b s a' b' : ℝ} (h : Adm L a b s) (ha : a ≤ a') (hb : b' ≤ b) :
    Adm L a' b' s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A triple admissible for `[0, t)` is admissible for `[0, 1)` when `t ≤ 1`. -/
theorem Adm.of_le {t a b s : ℝ} (h : Adm t a b s) (ht : t ≤ 1) : Adm 1 a b s :=
  ⟨h.1, h.2.1.trans ht, h.2.2.1, by linarith [h.2.2.2]⟩

/-- The whole interval `[0, t)` is admissible. -/
theorem adm_whole (t : ℝ) : Adm t 0 t 0 := ⟨le_rfl, le_rfl, le_rfl, by linarith⟩

/-- The interval `[L / (n + 2), L / (n + 1))` is admissible. -/
theorem adm_div {L : ℝ} (hL : 0 < L) (n : ℕ) : Adm L (L / (n + 2)) (L / (n + 1)) 0 := by
  have h1 : 0 ≤ L / ((n : ℝ) + 2) := by positivity
  have h2 : L / ((n : ℝ) + 1) ≤ L :=
    div_le_self hL.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨h1, h2, h1, by linarith⟩

/-- A function on `[0, L]` that is additive and bounded by a multiple of the square root is
linear. -/
theorem eq_mul_of_additive_of_sq_le {g : ℝ → ℂ} {L C : ℝ} (hL : 0 < L)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ L → g (x + y) = g x + g y)
    (hbound : ∀ x, 0 ≤ x → x ≤ L → ‖g x‖ ^ 2 ≤ C * x) {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    g x = ((x / L : ℝ) : ℂ) * g L := by
  have hg0 : g 0 = 0 := by
    have h := hadd 0 0 le_rfl le_rfl (by linarith)
    rw [add_zero] at h
    exact add_eq_left.mp h.symm
  have hmul : ∀ n : ℕ, ∀ k : ℕ, k ≤ n + 1 →
      g (k * (L / (n + 1))) = k * g (L / (n + 1)) := by
    intro n k
    induction k with
    | zero =>
      intro _
      simp [hg0]
    | succ k ih =>
      intro hk
      have hpos : 0 ≤ L / ((n : ℝ) + 1) := by positivity
      have h1 : ((k + 1 : ℕ) : ℝ) * (L / (n + 1)) = k * (L / (n + 1)) + L / (n + 1) := by
        push_cast
        ring
      have h2 : (k : ℝ) * (L / (n + 1)) + L / (n + 1) ≤ L := by
        rw [← h1]
        have h3 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * (L / (n + 1)) ≤ ((n : ℝ) + 1) * (L / (n + 1)) :=
              mul_le_mul_of_nonneg_right h3 hpos
          _ = L := by field_simp
      rw [h1, hadd _ _ (by positivity) hpos h2, ih (by omega)]
      push_cast
      ring
  have hLn : ∀ n : ℕ, g L = ((n : ℂ) + 1) * g (L / (n + 1)) := by
    intro n
    have h := hmul n (n + 1) le_rfl
    have h1 : ((n + 1 : ℕ) : ℝ) * (L / (n + 1)) = L := by
      push_cast
      field_simp
    rw [h1] at h
    rw [h]
    push_cast
    ring
  have hest : ∀ n : ℕ, ‖g x - ((x / L : ℝ) : ℂ) * g L‖
      ≤ Real.sqrt (|C| * L * (1 / ((n : ℝ) + 1))) + ‖g L‖ * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊x * ((n : ℝ) + 1) / L⌋₊ := ⟨_, rfl⟩
    have hk1 : (k : ℝ) ≤ x * ((n : ℝ) + 1) / L := by
      rw [hk]
      exact Nat.floor_le (by positivity)
    have hk2 : x * ((n : ℝ) + 1) / L < k + 1 := by
      rw [hk]
      exact Nat.lt_floor_add_one _
    have hk3 : (k : ℝ) * (L / (n + 1)) ≤ x := by
      calc (k : ℝ) * (L / (n + 1)) ≤ x * ((n : ℝ) + 1) / L * (L / (n + 1)) :=
            mul_le_mul_of_nonneg_right hk1 (by positivity)
        _ = x := by field_simp
    have hk4 : x ≤ ((k : ℝ) + 1) * (L / (n + 1)) := by
      calc x = x * ((n : ℝ) + 1) / L * (L / (n + 1)) := by field_simp
        _ ≤ ((k : ℝ) + 1) * (L / (n + 1)) := mul_le_mul_of_nonneg_right hk2.le (by positivity)
    have hkn : k ≤ n + 1 := by
      have h3 : (k : ℝ) ≤ (n : ℝ) + 1 := by
        calc (k : ℝ) ≤ x * ((n : ℝ) + 1) / L := hk1
          _ ≤ L * ((n : ℝ) + 1) / L := by gcongr
          _ = (n : ℝ) + 1 := by field_simp
      exact_mod_cast h3
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = x - k * (L / (n + 1)) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
    have hδ1 : δ ≤ L / (n + 1) := by rw [hδ]; linarith
    have hδL : δ ≤ L := by
      have h3 : L / ((n : ℝ) + 1) ≤ L :=
        div_le_self hL.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hx : x = k * (L / (n + 1)) + δ := by rw [hδ]; ring
    have hgx : g x = k * g (L / (n + 1)) + g δ := by
      have h3 : g x = g (k * (L / (n + 1)) + δ) := by rw [← hx]
      rw [h3, hadd _ _ (by positivity) hδ0 (by linarith), hmul n k hkn]
    have hdiff : g x - ((x / L : ℝ) : ℂ) * g L = g δ - ((δ / L : ℝ) : ℂ) * g L := by
      have h3 : ((x / L : ℝ) : ℂ) = (k : ℂ) / ((n : ℂ) + 1) + ((δ / L : ℝ) : ℂ) := by
        have h4 : x / L = (k : ℝ) / ((n : ℝ) + 1) + δ / L := by
          rw [hx]
          field_simp
        rw [h4]
        push_cast
        ring
      have hn' : ((n : ℂ) + 1) ≠ 0 := by
        have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this]
        exact_mod_cast hn.ne'
      rw [hgx, h3, add_mul]
      have h5 : (k : ℂ) / ((n : ℂ) + 1) * g L = k * g (L / (n + 1)) := by
        rw [hLn n]
        field_simp
      rw [h5]
      ring
    rw [hdiff]
    have hA : ‖g δ‖ ≤ Real.sqrt (|C| * L * (1 / ((n : ℝ) + 1))) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ‖g δ‖ ^ 2 ≤ C * δ := hbound δ hδ0 hδL
        _ ≤ |C| * δ := mul_le_mul_of_nonneg_right (le_abs_self C) hδ0
        _ ≤ |C| * (L / (n + 1)) := mul_le_mul_of_nonneg_left hδ1 (abs_nonneg C)
        _ = |C| * L * (1 / ((n : ℝ) + 1)) := by ring
    have hB : ‖((δ / L : ℝ) : ℂ) * g L‖ ≤ ‖g L‖ * (1 / ((n : ℝ) + 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [div_le_div_iff₀ hL hn]
      calc δ * ((n : ℝ) + 1) ≤ L / (n + 1) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hδ1 hn.le
        _ = 1 * L := by field_simp
    exact (norm_sub_le _ _).trans (add_le_add hA hB)
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (|C| * L * (1 / ((n : ℝ) + 1)))
      + ‖g L‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := ((h1.const_mul (|C| * L)).sqrt).add (h1.const_mul ‖g L‖)
    simpa using h2
  have h0 : ‖g x - ((x / L : ℝ) : ℂ) * g L‖ ≤ 0 := ge_of_tendsto' hlim hest
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- An *interval system* of length `L` in a ring: elements `P a b s`, for the triples admissible
for `[0, L)`, that multiply and add like the partial translations by `s` onto `[a, b)`. -/
structure IsIntervalSystem {A : Type*} [Ring A] (L : ℝ) (P : ℝ → ℝ → ℝ → A) : Prop where
  /-- The element of an empty interval vanishes. -/
  eq_zero : ∀ a b s, Adm L a b s → b ≤ a → P a b s = 0
  /-- The elements of adjacent intervals add up. -/
  add : ∀ a b c s, Adm L a c s → a ≤ b → b ≤ c → P a b s + P b c s = P a c s
  /-- The product of two elements of the system. -/
  mul : ∀ a b s a' b' s', Adm L a b s → Adm L a' b' s' →
    P a b s * P a' b' s' = P (max a (a' + s)) (min b (b' + s)) (s + s')

section Basic

variable {A : Type*} [Ring A] {L : ℝ} {P : ℝ → ℝ → ℝ → A}

/-- The elements of an interval system attached to intervals, with no translation, are
idempotent. -/
theorem IsIntervalSystem.mul_self (hP : IsIntervalSystem L P) {a b : ℝ} (h : Adm L a b 0) :
    P a b 0 * P a b 0 = P a b 0 := by
  rw [hP.mul _ _ _ _ _ _ h h, add_zero, add_zero, add_zero, max_self, min_self]

/-- The elements of an interval system attached to the disjoint intervals
`[L / (n + 2), L / (n + 1))` are mutually orthogonal. -/
theorem IsIntervalSystem.mul_eq_zero_of_ne (hL : 0 < L) (hP : IsIntervalSystem L P) {m n : ℕ}
    (hmn : m ≠ n) : P (L / (m + 2)) (L / (m + 1)) 0 * P (L / (n + 2)) (L / (n + 1)) 0 = 0 := by
  rw [hP.mul _ _ _ _ _ _ (adm_div hL m) (adm_div hL n)]
  refine hP.eq_zero _ _ _ ((adm_div hL m).mul (adm_div hL n)) ?_
  rw [add_zero, add_zero]
  rcases lt_or_gt_of_ne hmn with h | h
  · refine (min_le_right _ _).trans (le_trans ?_ (le_max_left _ _))
    have h0 : m + 2 ≤ n + 1 := by omega
    have h1 : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by exact_mod_cast h0
    exact div_le_div_of_nonneg_left hL.le (by positivity) h1
  · refine (min_le_left _ _).trans (le_trans ?_ (le_max_right _ _))
    have h0 : n + 2 ≤ m + 1 := by omega
    have h1 : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast h0
    exact div_le_div_of_nonneg_left hL.le (by positivity) h1

end Basic

section Unique

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : ℝ} {P : ℝ → ℝ → ℝ → A}

/-- A functional that is tracial on an interval system vanishes on the translations of short
intervals. -/
theorem IsIntervalSystem.functional_eq_zero_of_short (hP : IsIntervalSystem L P) (ψ : A →ₗ[ℂ] ℂ)
    (hψ : ∀ a b s a' b' s', Adm L a b s → Adm L a' b' s' →
      ψ (P a b s * P a' b' s') = ψ (P a' b' s' * P a b s))
    {a b s : ℝ} (h : Adm L a b s) (hshort : b - a ≤ |s|) : ψ (P a b s) = 0 := by
  have hadm0 : Adm L a b 0 := ⟨h.1, h.2.1, h.1, by linarith [h.2.1]⟩
  have e1 : P a b 0 * P a b s = P a b s := by
    rw [hP.mul _ _ _ _ _ _ hadm0 h, add_zero, add_zero, max_self, min_self, zero_add]
  have hadm1 : Adm L (max a (a + s)) (min b (b + s)) s := by
    have h1 := h.mul hadm0
    rwa [add_zero] at h1
  have e2 : P a b s * P a b 0 = P (max a (a + s)) (min b (b + s)) s := by
    rw [hP.mul _ _ _ _ _ _ h hadm0, add_zero]
  have e3 : P (max a (a + s)) (min b (b + s)) s = 0 := by
    refine hP.eq_zero _ _ _ hadm1 ?_
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs] at hshort
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_max_right _ _))
    · rw [abs_of_nonpos hs] at hshort
      exact (min_le_right _ _).trans (le_trans (by linarith) (le_max_left _ _))
  rw [← e1, hψ _ _ _ _ _ _ hadm0 h, e2, e3, map_zero]

/-- A functional that is tracial on an interval system vanishes on the nontrivial
translations. -/
theorem IsIntervalSystem.functional_eq_zero (hP : IsIntervalSystem L P) (ψ : A →ₗ[ℂ] ℂ)
    (hψ : ∀ a b s a' b' s', Adm L a b s → Adm L a' b' s' →
      ψ (P a b s * P a' b' s') = ψ (P a' b' s' * P a b s))
    {a b s : ℝ} (h : Adm L a b s) (hs : s ≠ 0) : ψ (P a b s) = 0 := by
  have hpos : 0 < |s| := abs_pos.mpr hs
  have key : ∀ n : ℕ, ∀ a b : ℝ, Adm L a b s → b - a ≤ n * |s| → ψ (P a b s) = 0 := by
    intro n
    induction n with
    | zero =>
      intro a b h hn
      refine hP.functional_eq_zero_of_short ψ hψ h ?_
      rw [Nat.cast_zero, zero_mul] at hn
      linarith
    | succ n ih =>
      intro a b h hn
      by_cases hshort : b - a ≤ |s|
      · exact hP.functional_eq_zero_of_short ψ hψ h hshort
      · have h1 : a ≤ a + |s| := by linarith
        have h2 : a + |s| ≤ b := by linarith
        rw [← hP.add a (a + |s|) b s h h1 h2, map_add,
          hP.functional_eq_zero_of_short ψ hψ (h.sub le_rfl h2) (by linarith),
          ih (a + |s|) b (h.sub h1 le_rfl) ?_, add_zero]
        push_cast at hn
        linarith
  refine key ⌈(b - a) / |s|⌉₊ a b h ?_
  have h1 : (b - a) / |s| ≤ ⌈(b - a) / |s|⌉₊ := Nat.le_ceil _
  rwa [div_le_iff₀ hpos] at h1

/-- A functional that is tracial on an interval system takes the same value on the elements of
two intervals that are translates of each other. -/
theorem IsIntervalSystem.functional_translate (hP : IsIntervalSystem L P) (ψ : A →ₗ[ℂ] ℂ)
    (hψ : ∀ a b s a' b' s', Adm L a b s → Adm L a' b' s' →
      ψ (P a b s * P a' b' s') = ψ (P a' b' s' * P a b s))
    {a b σ : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (ha' : 0 ≤ a + σ) (hb' : b + σ ≤ L) :
    ψ (P (a + σ) (b + σ) 0) = ψ (P a b 0) := by
  have hQ : Adm L (a + σ) (b + σ) σ := ⟨ha', hb', by linarith, by linarith⟩
  have hQ' : Adm L a b (-σ) := ⟨ha, hb, by linarith, by linarith⟩
  have e1 : P (a + σ) (b + σ) σ * P a b (-σ) = P (a + σ) (b + σ) 0 := by
    rw [hP.mul _ _ _ _ _ _ hQ hQ', max_self, min_self, add_neg_cancel]
  have e2 : P a b (-σ) * P (a + σ) (b + σ) σ = P a b 0 := by
    rw [hP.mul _ _ _ _ _ _ hQ' hQ, add_neg_cancel_right, add_neg_cancel_right, max_self,
      min_self, neg_add_cancel]
  rw [← e1, hψ _ _ _ _ _ _ hQ hQ', e2]

/-- **Uniqueness of the tracial functional of an interval system.** A functional that is
tracial on an interval system of length `L` and bounded on its intervals by a multiple of the
square root of the length is determined by its value on the whole interval. -/
theorem IsIntervalSystem.functional_eq (hL : 0 < L) (hP : IsIntervalSystem L P) (ψ : A →ₗ[ℂ] ℂ)
    (hψ : ∀ a b s a' b' s', Adm L a b s → Adm L a' b' s' →
      ψ (P a b s * P a' b' s') = ψ (P a' b' s' * P a b s))
    {C : ℝ} (hC : ∀ a b, Adm L a b 0 → a ≤ b → ‖ψ (P a b 0)‖ ^ 2 ≤ C * (b - a))
    {a b s : ℝ} (h : Adm L a b s) :
    ψ (P a b s) = if s = 0 then ((max (b - a) 0 / L : ℝ) : ℂ) * ψ (P 0 L 0) else 0 := by
  by_cases hs : s = 0
  swap
  · rw [if_neg hs]
    exact hP.functional_eq_zero ψ hψ h hs
  subst hs
  rw [if_pos rfl]
  rcases le_total b a with hba | hab
  · rw [hP.eq_zero a b 0 h hba, map_zero, max_eq_right (by linarith), zero_div,
      Complex.ofReal_zero, zero_mul]
  have hadd : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ L →
      ψ (P 0 (x + y) 0) = ψ (P 0 x 0) + ψ (P 0 y 0) := by
    intro x y hx hy hxy
    have h1 : Adm L 0 (x + y) 0 := ⟨le_rfl, hxy, le_rfl, by linarith⟩
    rw [← hP.add 0 x (x + y) 0 h1 hx (by linarith), map_add]
    have h2 := hP.functional_translate ψ hψ (a := 0) (b := y) (σ := x) le_rfl (by linarith)
      (by linarith) (by linarith)
    rw [zero_add, add_comm y x] at h2
    rw [h2]
  have hbound : ∀ x, 0 ≤ x → x ≤ L → ‖ψ (P 0 x 0)‖ ^ 2 ≤ C * x := by
    intro x hx hxL
    have h1 := hC 0 x ⟨le_rfl, hxL, le_rfl, by linarith⟩ hx
    rwa [sub_zero] at h1
  have hlin := eq_mul_of_additive_of_sq_le (g := fun x => ψ (P 0 x 0)) hL hadd hbound
    (x := b - a) (by linarith) (by linarith [h.1, h.2.1])
  have h3 := hP.functional_translate ψ hψ (a := 0) (b := b - a) (σ := a) le_rfl
    (by linarith [h.1, h.2.1]) (by linarith [h.1]) (by linarith [h.2.1])
  rw [zero_add, sub_add_cancel] at h3
  rw [h3, max_eq_left (by linarith)]
  exact hlin

end Unique

end PartialTranslation

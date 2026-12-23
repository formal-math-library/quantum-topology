/-
Tests for semimodules over the semigroup of a torus knot.
-/
import Canon.Published2.TorusLinkHomology.Semimodule
import Canon.TorusLinkHomology.DyckPath.Sanity
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for semimodules over the semigroup of a torus knot

The labels below the diagonal are the gaps of the semigroup; the diagrams of the semimodules are the
Young diagrams below the diagonal, each of one semimodule, so every rational Dyck path belongs to
one semimodule; the smallest and the greatest semimodule, and a semimodule over `5` and `6`.
-/

namespace Published2.TorusLinkHomology.SemimoduleSanity

open Set

variable {k n : ℕ} {Δ : Set ℕ}

private theorem mem_closure_iff {x : ℕ} :
    x ∈ AddSubmonoid.closure ({k, n} : Set ℕ) ↔ ∃ a b : ℕ, a * k + b * n = x := by
  simp [AddSubmonoid.mem_closure_pair]

/-- It is enough to add the two generators. -/
theorem isSemimodule_iff : IsSemimodule k n Δ ↔ 0 ∈ Δ ∧ ∀ x ∈ Δ, x + k ∈ Δ ∧ x + n ∈ Δ := by
  refine and_congr_right fun h₀ => ⟨fun h x hx => ⟨h x hx k (AddSubmonoid.subset_closure (by simp)),
    h x hx n (AddSubmonoid.subset_closure (by simp))⟩, fun h x hx g hg => ?_⟩
  induction hg using AddSubmonoid.closure_induction generalizing x with
  | mem g hg =>
    rcases hg with rfl | rfl
    exacts [(h x hx).1, (h x hx).2]
  | zero => exact hx
  | add a b _ _ ha hb => exact add_assoc x a b ▸ hb _ (ha _ hx)

/-! ### The labels -/

/-- The labels of the rectangle that are natural numbers are gaps of the semigroup. -/
private theorem notMem_closure (h : k.Coprime n) {c : ℕ × ℕ} (hc : c ∈ Icc (1, 1) (n, k)) {l : ℕ}
    (hl : (l : ℤ) = k * n - k * c.1 - n * c.2) : l ∉ AddSubmonoid.closure ({k, n} : Set ℕ) := by
  rw [mem_closure_iff]
  rintro ⟨a, b, rfl⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hc
  simp only at h₁ h₂ h₃ h₄
  have e : k * n = k * (c.1 + a) + n * (c.2 + b) := by
    zify
    push_cast at hl
    linarith
  have d₁ : n ∣ c.1 + a := h.symm.dvd_of_dvd_mul_left
    ((Nat.dvd_add_left (dvd_mul_right n (c.2 + b))).1 (e ▸ dvd_mul_left n k))
  have d₂ : k ∣ c.2 + b := h.dvd_of_dvd_mul_left
    ((Nat.dvd_add_right (dvd_mul_right k (c.1 + a))).1 (e ▸ dvd_mul_right k n))
  have l₁ := Nat.mul_le_mul_left k (Nat.le_of_dvd (by omega) d₁)
  have l₂ := Nat.mul_le_mul_left n (Nat.le_of_dvd (by omega) d₂)
  have : 0 < k * n := Nat.mul_pos (by omega) (by omega)
  rw [mul_comm n k] at l₂
  omega

private theorem exists_label (h : k.Coprime n) {l : ℕ}
    (hl : l ∉ AddSubmonoid.closure ({k, n} : Set ℕ)) :
    ∃ c ∈ Icc (1, 1) (n, k), (l : ℤ) = k * n - k * c.1 - n * c.2 := by
  rw [mem_closure_iff] at hl
  have hn : n ≠ 0 := fun hn => hl ⟨l, 0, by simp_all⟩
  have hn' : (0 : ℤ) < n := by omega
  have hb : (k : ℤ) * k.gcdA n + n * k.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h, Nat.cast_one]
  obtain ⟨x, hx, hx', q, hq⟩ : ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ ∃ q : ℤ, -(l * k.gcdA n) = n * q + x := by
    have h₁ := Int.emod_nonneg (-(l * k.gcdA n) - 1) hn'.ne'
    have h₂ := Int.emod_lt_of_pos (-(l * k.gcdA n) - 1) hn'
    have h₃ := Int.mul_ediv_add_emod (-(l * k.gcdA n) - 1) n
    refine ⟨((-(l * k.gcdA n) - 1) % n).toNat + 1, by omega, by omega, (-(l * k.gcdA n) - 1) / n, ?_⟩
    rw [Nat.cast_add, Int.toNat_of_nonneg h₁, Nat.cast_one]
    linarith
  have e : (l : ℤ) = k * n - k * x - n * (k - (l * k.gcdB n - k * q)) := by
    linear_combination -(l : ℤ) * hb - (k : ℤ) * hq
  set y : ℤ := k - (l * k.gcdB n - k * q)
  have hy : 0 < y := by
    by_contra! h'
    refine hl ⟨n - x, (-y).toNat, ?_⟩
    zify [hx']
    rw [Int.toNat_of_nonneg (by omega)]
    linarith
  have hy' : y ≤ k := by
    by_contra! h'
    have h₁ : (n : ℤ) * (k - y) < 0 := mul_neg_of_pos_of_neg hn' (by omega)
    have h₂ : (0 : ℤ) ≤ k * x := by positivity
    linarith
  exact ⟨(x, y.toNat), ⟨⟨hx, by simp; omega⟩, hx', by simp; omega⟩, by
    rw [Int.toNat_of_nonneg hy.le]; exact e⟩

private theorem label_injOn (h : k.Coprime n) {c d : ℕ × ℕ} (hc : c ∈ Icc (1, 1) (n, k))
    (hd : d ∈ Icc (1, 1) (n, k)) (e : (k * n - k * c.1 - n * c.2 : ℤ) = k * n - k * d.1 - n * d.2) :
    c = d := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hc
  obtain ⟨⟨h₅, h₆⟩, h₇, h₈⟩ := hd
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have d₁ : (n : ℤ) ∣ c.1 - d.1 :=
    Int.dvd_of_dvd_mul_right_of_gcd_one (b := k) ⟨d.2 - c.2, by linarith⟩ (by
      rw [Int.gcd_natCast_natCast]; exact h.symm)
  have e₁ : (c.1 : ℤ) - d.1 = 0 := Int.eq_zero_of_abs_lt_dvd d₁ (by rw [abs_lt]; omega)
  have e₂ : (n : ℤ) * (c.2 - d.2) = 0 := by linear_combination -e - (k : ℤ) * e₁
  have e₃ := (mul_eq_zero.1 e₂).resolve_left (by omega)
  exact Prod.ext (by omega) (by omega)

/-- **The boxes below the diagonal carry the gaps**: for coprime `k` and `n` every natural number
outside `Γ` is the label of exactly one box of the rectangle, and no element of `Γ` is a label. -/
theorem notMem_closure_iff (h : k.Coprime n) (l : ℕ) :
    l ∉ AddSubmonoid.closure ({k, n} : Set ℕ) ↔
      ∃! c, c ∈ Icc (1, 1) (n, k) ∧ (l : ℤ) = k * n - k * c.1 - n * c.2 := by
  constructor
  · intro hl
    obtain ⟨c, hc, hc'⟩ := exists_label h hl
    exact ⟨c, ⟨hc, hc'⟩, fun d hd => label_injOn h hd.1 hc (hd.2.symm.trans hc')⟩
  · rintro ⟨c, ⟨hc, hc'⟩, -⟩
    exact notMem_closure h hc hc'

/-! ### The diagrams -/

/-- For coprime `k` and `n` the diagram consists of all boxes whose labels lie in `Δ`. -/
theorem semimoduleDiagram_eq (h : k.Coprime n) : semimoduleDiagram k n Δ =
    {c | c ∈ Icc (1, 1) (n, k) ∧ ∃ l ∈ Δ, (l : ℤ) = k * n - k * c.1 - n * c.2} := by
  ext c
  exact and_congr_right fun hc => exists_congr fun l =>
    and_congr_right fun _ => and_iff_right_of_imp (notMem_closure h hc)

/-- The diagram of a semimodule is a Young diagram: with a box it contains the boxes to the left and
below. -/
theorem mem_semimoduleDiagram_of_le (h : k.Coprime n) (hΔ : IsSemimodule k n Δ) {c d : ℕ × ℕ}
    (hc : c ∈ semimoduleDiagram k n Δ) (hd : d ∈ Icc (1, 1) c) : d ∈ semimoduleDiagram k n Δ := by
  rw [semimoduleDiagram_eq h] at hc ⊢
  obtain ⟨hc, l, hl, hl'⟩ := hc
  refine ⟨⟨hd.1, hd.2.trans hc.2⟩, l + ((c.1 - d.1) * k + (c.2 - d.2) * n), hΔ.2 _ hl _
    (mem_closure_iff.2 ⟨_, _, rfl⟩), ?_⟩
  obtain ⟨-, h₁, h₂⟩ := hd
  push_cast [h₁, h₂]
  linear_combination hl'

/-- **Semimodules and diagrams**: every Young diagram below the diagonal is the diagram of exactly
one semimodule. -/
theorem existsUnique_isSemimodule (h : k.Coprime n) {D : Set (ℕ × ℕ)}
    (hD : ∀ c ∈ D, c ∈ Icc (1, 1) (n, k) ∧ k * c.1 + n * c.2 ≤ k * n)
    (hD' : ∀ c ∈ D, ∀ d ∈ Icc (1, 1) c, d ∈ D) :
    ∃! Δ, IsSemimodule k n Δ ∧ semimoduleDiagram k n Δ = D := by
  refine ⟨{l | l ∈ AddSubmonoid.closure {k, n} ∨
    ∃ c ∈ D, (l : ℤ) = k * n - k * c.1 - n * c.2}, ⟨isSemimodule_iff.2 ⟨.inl (zero_mem _), ?_⟩, ?_⟩, ?_⟩
  · rintro l (hl | ⟨c, hc, hl⟩)
    · exact ⟨.inl (add_mem hl (AddSubmonoid.subset_closure (by simp))),
        .inl (add_mem hl (AddSubmonoid.subset_closure (by simp)))⟩
    · obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, -⟩ := hD c hc
      simp only at h₁ h₂ h₃ h₄
      constructor
      · rcases h₁.eq_or_lt with h₅ | h₅
        · refine .inl (mem_closure_iff.2 ⟨0, k - c.2, ?_⟩)
          zify [h₄]
          rw [hl, ← h₅]
          ring
        · refine .inr ⟨(c.1 - 1, c.2), hD' c hc _ ⟨⟨by simp; omega, h₂⟩, by simp, le_rfl⟩, ?_⟩
          push_cast [h₁]
          linear_combination hl
      · rcases h₂.eq_or_lt with h₅ | h₅
        · refine .inl (mem_closure_iff.2 ⟨n - c.1, 0, ?_⟩)
          zify [h₃]
          rw [hl, ← h₅]
          ring
        · refine .inr ⟨(c.1, c.2 - 1), hD' c hc _ ⟨⟨h₁, by simp; omega⟩, le_rfl, by simp⟩, ?_⟩
          push_cast [h₂]
          linear_combination hl
  · rw [semimoduleDiagram_eq h]
    ext c
    constructor
    · rintro ⟨hc, l, hl | ⟨d, hd, hl⟩, hl'⟩
      · exact absurd hl (notMem_closure h hc hl')
      · rwa [label_injOn h hc (hD d hd).1 (hl'.symm.trans hl)]
    · intro hc
      refine ⟨(hD c hc).1, k * n - (k * c.1 + n * c.2), .inr ⟨c, hc, ?_⟩, ?_⟩ <;>
      · push_cast [(hD c hc).2]
        ring
  · rintro Δ ⟨hΔ, rfl⟩
    ext l
    constructor
    · intro hl
      by_cases hl' : l ∈ AddSubmonoid.closure ({k, n} : Set ℕ)
      · exact .inl hl'
      · obtain ⟨c, hc, hc'⟩ := exists_label h hl'
        exact .inr ⟨c, ⟨hc, l, hl, hl', hc'⟩, hc'⟩
    · rintro (hl | ⟨c, ⟨hc, l', hl', -, h₁⟩, h₂⟩)
      · exact zero_add l ▸ hΔ.2 0 hΔ.1 l hl
      · rwa [show l = l' by exact_mod_cast h₂.trans h₁.symm]

open RationalDyck in
/-- **Semimodules and Dyck paths**: every `(n, k)`-Dyck path cuts the diagram of exactly one
semimodule off the box, the box `(x, y)` being the unit square in column `x` and in row `y` from
above. -/
theorem existsUnique_isSemimodule_of_mem_dyckPaths (h : k.Coprime n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths n k) : ∃! Δ, IsSemimodule k n Δ ∧ semimoduleDiagram k n Δ =
      {c | c ∈ Icc (1, 1) (n, k) ∧
        ∀ i, (vertex π i).1 + 1 = c.1 → (vertex π i).2 + c.2 ≤ k} := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff n k π).1 hπ
  -- the horizontal step over a column
  have hstep : ∀ x, 1 ≤ x → x ≤ n → ∃ j, π[j]? = some (1, 0) ∧ (vertex π j).1 + 1 = x := by
    intro x h₁ h₂
    obtain ⟨i, hi⟩ := exists_vertex_fst_eq hs (a := x - 1) (by rw [hsum]; simp only; omega)
    obtain ⟨j, -, hj, hj'⟩ := exists_right_step hs (i := i) (by rw [hsum]; simp only; omega)
    exact ⟨j, hj, by omega⟩
  refine existsUnique_isSemimodule h ?_ ?_
  · rintro c ⟨hc, hc'⟩
    refine ⟨hc, ?_⟩
    obtain ⟨j, hj, hj'⟩ := hstep c.1 hc.1.1 hc.2.1
    have h₁ := hlev (j + 1)
    rw [vertex_succ_of_right hj, hj', level] at h₁
    have h₂ := Nat.mul_le_mul_left n (hc' j hj')
    zify at h₂ ⊢
    simp only at h₁
    linarith
  · rintro c ⟨hc, hc'⟩ d hd
    refine ⟨⟨hd.1, hd.2.trans hc.2⟩, fun i hi => ?_⟩
    obtain ⟨j, hj, hj'⟩ := hstep c.1 hc.1.1 hc.2.1
    have h₁ := hc' j hj'
    have h₂ := hd.2.2
    have h₃ := hd.2.1
    rcases h₃.eq_or_lt with h₄ | h₄
    · have := hc' i (hi.trans h₄)
      omega
    · have h₅ : i ≤ j := by
        by_contra! h₅
        have := (vertex_mono π h₅.le).1
        omega
      have := (vertex_mono π h₅).2
      omega

/-! ### Examples -/

/-- The smallest semimodule is `Γ` itself, with the empty diagram. -/
theorem closure_example : IsSemimodule k n (AddSubmonoid.closure ({k, n} : Set ℕ)) ∧
    semimoduleDiagram k n (AddSubmonoid.closure ({k, n} : Set ℕ)) = ∅ :=
  ⟨⟨zero_mem _, fun _ hx _ hg => add_mem hx hg⟩,
    eq_empty_of_forall_notMem fun _ ⟨_, _, hl, hl', _⟩ => hl' hl⟩

/-- The greatest semimodule consists of all natural numbers; for coprime `k` and `n` its diagram
fills the triangle below the diagonal. -/
theorem univ_example (h : k.Coprime n) : IsSemimodule k n univ ∧
    semimoduleDiagram k n univ = {c | c ∈ Icc (1, 1) (n, k) ∧ k * c.1 + n * c.2 ≤ k * n} := by
  refine ⟨⟨trivial, fun _ _ _ _ => trivial⟩, ?_⟩
  rw [semimoduleDiagram_eq h]
  ext c
  refine and_congr_right fun _ => ⟨?_, fun hc => ⟨k * n - (k * c.1 + n * c.2), trivial, ?_⟩⟩
  · rintro ⟨l, -, hl⟩
    zify
    linarith
  · push_cast [hc]
    ring

/-- The semimodule `{0, 1, 2, 5, 6, …}` over the semigroup generated by `5` and `6`: its diagram has
columns of the heights `3`, `2`, `2` and `1`. -/
theorem five_six_example : IsSemimodule 6 5 {l | l ≠ 3 ∧ l ≠ 4} ∧
    semimoduleDiagram 6 5 {l | l ≠ 3 ∧ l ≠ 4} =
      {(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1)} := by
  refine ⟨isSemimodule_iff.2 ⟨by simp, fun l _ => ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [mem_ofPred_eq]; omega
  · simp only [mem_ofPred_eq]; omega
  · rw [semimoduleDiagram_eq (by decide)]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, l, ⟨h₅, h₆⟩, h₇⟩
      simp only at h₁ h₂ h₃ h₄ h₇
      have h₈ : l + 6 * x + 5 * y = 30 := by omega
      clear h₇
      interval_cases x <;> interval_cases y <;> first | simp; done | omega
    · intro hc
      simp only [mem_insert_iff, Prod.mk.injEq, mem_singleton_iff] at hc
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, 30 - (6 * x + 5 * y), ⟨?_, ?_⟩, ?_⟩ <;>
        dsimp <;> omega

/-- The numbers from `3` on are no semimodule over `2` and `3`, since `0` is missing, and the set
`{0, 2, 3}` is none either, since `2 + 2` is missing. -/
theorem not_isSemimodule_example :
    ¬ IsSemimodule 2 3 {l | 3 ≤ l} ∧ ¬ IsSemimodule 2 3 {0, 2, 3} := by
  constructor
  · rintro ⟨h, -⟩
    simp at h
  · rw [isSemimodule_iff]
    rintro ⟨-, h⟩
    simpa using (h 2 (by simp)).1

end Published2.TorusLinkHomology.SemimoduleSanity

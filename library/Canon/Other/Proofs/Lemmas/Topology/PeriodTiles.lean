import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Intervals that tile a period

Finitely many closed intervals whose integer translates cover the line, with interiors that meet
no other translate, have increases of a function that grows by `c` in each period adding up to
`c`.
-/

open Filter Set
open scoped Topology

namespace Canon.PeriodTiles

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

/-- A point covered on the right of `x` by translates is the start of one that extends to its
right, unless it is interior to one. -/
private lemma exists_translate_above (ha : ∀ i, a i ∈ Ico (0 : ℝ) 1) (hb : ∀ i, b i ≤ a i + 1)
    (hcover : ∀ x : ℝ, ∃ i, ∃ k : ℤ, x ∈ Icc (a i + k) (b i + k)) (x : ℝ) :
    (∃ i, ∃ k : ℤ, a i + k ≤ x ∧ x < b i + k) ∧ ∃ i, ∃ k : ℤ, a i + k < x ∧ x ≤ b i + k := by
  have hfin : ∀ i (k : ℤ) (y : ℝ), |y - x| < 1 → y ∈ Icc (a i + k) (b i + k) →
      k ∈ Icc (⌊x⌋ - 3) (⌊x⌋ + 3) := fun i k y hy h => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    have := Int.floor_le x
    have := Int.lt_floor_add_one x
    have e1 : (k : ℝ) < ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith [(ha i).1, h.1]
    have e2 : ((⌊x⌋ - 3 : ℤ) : ℝ) < k := by push_cast; linarith [(ha i).2, h.2, hb i]
    exact ⟨(Int.cast_lt.1 e2).le, (Int.cast_lt.1 e1).le⟩
  have key : ∀ l : Filter ℝ, l ≤ 𝓝 x → l.NeBot → ∃ i, ∃ k : ℤ,
      (∃ᶠ y in l, y ∈ Icc (a i + k) (b i + k)) ∧ x ∈ Icc (a i + k) (b i + k) := by
    intro l hl hne
    have h : ∃ᶠ y in l, ∃ q : ι × Finset.Icc (⌊x⌋ - 3) (⌊x⌋ + 3),
        y ∈ Icc (a q.1 + ((q.2 : ℤ) : ℝ)) (b q.1 + ((q.2 : ℤ) : ℝ)) := by
      refine Eventually.frequently (mem_of_superset (hl
        (Metric.ball_mem_nhds x one_pos)) fun y hy => ?_)
      obtain ⟨i, k, hk⟩ := hcover y
      show ∃ q : ι × Finset.Icc (⌊x⌋ - 3) (⌊x⌋ + 3), _
      exact ⟨⟨i, k, Finset.mem_Icc.2 (hfin i k y (by simpa [Real.dist_eq] using hy) hk)⟩, hk⟩
    obtain ⟨⟨i, k, _⟩, hik⟩ := frequently_exists.1 h
    exact ⟨i, k, hik, isClosed_Icc.mem_of_frequently_of_tendsto hik (tendsto_id'.2 hl)⟩
  constructor
  · obtain ⟨i, k, hy, hx⟩ := key (𝓝[>] x) nhdsWithin_le_nhds inferInstance
    obtain ⟨y, hy, hxy⟩ := (hy.and_eventually self_mem_nhdsWithin).exists
    exact ⟨i, k, hx.1, (show x < y from hxy).trans_le hy.2⟩
  · obtain ⟨i, k, hy, hx⟩ := key (𝓝[<] x) nhdsWithin_le_nhds inferInstance
    obtain ⟨y, hy, hxy⟩ := (hy.and_eventually self_mem_nhdsWithin).exists
    exact ⟨i, k, hy.1.trans_lt (show y < x from hxy), hx.2⟩

/-- **Tiles of a period.** The increases over the intervals add up to the increase over a
period. -/
theorem sum_sub_eq {θ : ℝ → ℝ} {c : ℝ} (hθ : ∀ t, θ (t + 1) = θ t + c)
    (hab : ∀ i, a i < b i) (ha : ∀ i, a i ∈ Ico (0 : ℝ) 1)
    (hcover : ∀ x : ℝ, ∃ i, ∃ k : ℤ, x ∈ Icc (a i + k) (b i + k))
    (hdisj : ∀ i j (k : ℤ) x, x ∈ Ioo (a i) (b i) → x ∈ Icc (a j + k) (b j + k) →
      i = j ∧ k = 0) : ∑ i, (θ (b i) - θ (a i)) = c := by
  classical
  have hb : ∀ i, b i ≤ a i + 1 := fun i => by
    by_contra h
    push Not at h
    have := (hdisj i i 1 ((a i + 1 + b i) / 2) ⟨by linarith, by linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩).2
    exact one_ne_zero this
  -- the tile that follows a given one
  have hsucc : ∀ i, ∃ j, ∃ k : ℤ, b i = a j + k := fun i => by
    obtain ⟨j, k, h1, h2⟩ := (exists_translate_above ha hb hcover (b i)).1
    refine ⟨j, k, ?_⟩
    by_contra hne
    have h3 : a j + k < b i := lt_of_le_of_ne h1 (Ne.symm hne)
    obtain ⟨rfl, rfl⟩ := hdisj i j k ((max (a i) (a j + k) + b i) / 2)
      ⟨by linarith [le_max_left (a i) (a j + k), max_lt (hab i) h3],
        by linarith [max_lt (hab i) h3]⟩
      ⟨by linarith [le_max_right (a i) (a j + k)],
        by linarith [max_lt (hab i) h3]⟩
    simp at h2
  choose σ k hσ using hsucc
  have hk : ∀ i, k i = if 1 ≤ b i then 1 else 0 := fun i => by
    have e1 : k i < 2 := by
      have : (k i : ℝ) < ((2 : ℤ) : ℝ) := by
        push_cast; linarith [hσ i, (ha (σ i)).1, (ha i).2, hb i]
      exact Int.cast_lt.1 this
    have e2 : -1 < k i := by
      have : ((-1 : ℤ) : ℝ) < (k i : ℝ) := by
        push_cast; linarith [hσ i, (ha (σ i)).2, (ha i).1, hab i]
      exact Int.cast_lt.1 this
    split_ifs with h <;> obtain h0 | h0 : k i = 0 ∨ k i = 1 := by omega
    · have := hσ i; rw [h0] at this; push_cast at this; linarith [(ha (σ i)).2]
    · exact h0
    · exact h0
    · have := hσ i; rw [h0] at this; push_cast at this; linarith [(ha (σ i)).1]
  have hinj : Function.Injective σ := fun i j e => by
    have h : b i - k i = b j - k j := by rw [hσ i, hσ j, e]; ring
    rcases le_total (b i - a i) (b j - a j) with hle | hle
    · exact (hdisj i j (k i - k j) ((a i + b i) / 2) ⟨by linarith [hab i], by linarith [hab i]⟩
        ⟨by push_cast; linarith [hab i], by push_cast; linarith [hab i]⟩).1
    · exact ((hdisj j i (k j - k i) ((a j + b j) / 2) ⟨by linarith [hab j], by linarith [hab j]⟩
        ⟨by push_cast; linarith [hab j], by push_cast; linarith [hab j]⟩).1).symm
  have hθk : ∀ (t : ℝ) (m : ℤ), m = 0 ∨ m = 1 → θ (t + m) = θ t + m * c := by
    rintro t m (rfl | rfl) <;> simp [hθ]
  have hstep : ∀ i, θ (b i) = θ (a (σ i)) + k i * c := fun i => by
    rw [hσ i, hθk]
    rw [hk i]; split_ifs <;> simp
  -- exactly one tile contains `1` in its right part
  obtain ⟨i₀, k₀, h1, h2⟩ := (exists_translate_above ha hb hcover 1).2
  obtain rfl : k₀ = 0 := by
    have e1 : (k₀ : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(ha i₀).1]
    have e2 : ((-1 : ℤ) : ℝ) < (k₀ : ℝ) := by push_cast; linarith [(ha i₀).2, hb i₀]
    have := Int.cast_lt.1 e1
    have := Int.cast_lt.1 e2
    omega
  push_cast [add_zero] at h1 h2
  have hone : ∀ i, 1 ≤ b i → i = i₀ := fun i hi => by
    have hm : max (a i) (a i₀) < 1 := max_lt (ha i).2 h1
    exact (hdisj i i₀ 0 ((max (a i) (a i₀) + 1) / 2)
      ⟨by linarith [le_max_left (a i) (a i₀)], by linarith⟩
      ⟨by push_cast; linarith [le_max_right (a i) (a i₀)], by push_cast; linarith⟩).1
  have hsum : ∑ i, (k i : ℝ) = 1 := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hk, if_neg fun h => hi (hone i h)]; simp)
      (by simp), hk, if_pos h2]
    simp
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, one_mul,
    Function.Bijective.sum_comp ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩ (fun i => θ (a i))]
  ring

end Canon.PeriodTiles

/-
Tests of the sequences of finite volumes.
-/
import Canon.Published.LatticeDynamics.VolumeSequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Tests of the sequences of finite volumes

The volumes tend to the whole lattice, and the volume `0` is empty. Around every site the volumes
contain balls whose radius grows linearly, so a lattice with balls of exponential size has no
sequence of finite volumes. The intervals `{1 - n, …, n - 1}` of the integers are such a sequence.
-/

namespace Published.LatticeDynamics.VolumeSequence

open Filter

variable {Γ : Type*} [PseudoMetricSpace Γ]

/-- The volumes tend to the whole lattice: every finite set of sites lies in all late volumes. -/
theorem tendsto_volume (S : VolumeSequence Γ) : Tendsto S.volume atTop atTop :=
  tendsto_atTop_finset_of_monotone S.monotone_volume S.exists_mem_volume

/-- The volume `0` is empty. -/
theorem volume_zero (S : VolumeSequence Γ) : S.volume 0 = ∅ := by
  obtain ⟨-, b, p, -, -, hp, -, h⟩ := S.exists_growth
  have h0 := h 0
  rw [Nat.floor_zero, NNReal.coe_zero, Real.zero_rpow hp.ne', mul_zero] at h0
  exact Finset.card_eq_zero.1 (Nat.le_zero.1 (by exact_mod_cast h0))

/-- When distinct sites have a distance of at least `δ`, the conditions on the growth need only be
checked for natural numbers. -/
theorem exists_volume_eq_iff {δ : ℝ} (hδ : 0 < δ) (hdist : Pairwise fun x y : Γ => δ ≤ dist x y)
    (Λ : ℕ → Finset Γ) : (∃ S : VolumeSequence Γ, S.volume = Λ) ↔
      Monotone Λ ∧ (∀ x, ∃ n, x ∈ Λ n) ∧
        (∃ b : ℝ, 0 < b ∧ ∀ m n : ℕ, ∀ x ∈ Λ m, ∀ y ∉ Λ n, b * (n - m) ≤ dist x y) ∧
          ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ n : ℕ, (Λ n).card ≤ b * (n : ℝ) ^ p := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨b₁, b₂, p, h₁, h₂, hp, h, h'⟩ := S.exists_growth
    exact ⟨S.monotone_volume, S.exists_mem_volume, ⟨b₁, h₁, fun m n x hx y hy => by
        simpa using h m n x (by simpa using hx) y (by simpa using hy)⟩,
      b₂, p, h₂, hp, fun n => by simpa using h' n⟩
  · rintro ⟨hmono, hex, ⟨b₁, h₁, h⟩, b₂, p, h₂, hp, h'⟩
    refine ⟨⟨Λ, hmono, hex, min δ (b₁ / 2), b₂, p, by positivity, h₂, hp, fun m n x hx y hy => ?_,
      fun n => (h' _).trans (by gcongr; exact Nat.floor_le n.2)⟩, rfl⟩
    have hm : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le m.2
    have hn : (n : ℝ) < ⌊n⌋₊ + 1 := Nat.lt_floor_add_one (n : ℝ)
    have hb : 0 < min δ (b₁ / 2) := by positivity
    rcases lt_trichotomy ⌊n⌋₊ ⌊m⌋₊ with hk | hk | hk
    · have h3 : (⌊n⌋₊ + 1 : ℝ) ≤ ⌊m⌋₊ := by exact_mod_cast hk
      exact (mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)).trans dist_nonneg
    · have h3 := hdist (ne_of_mem_of_not_mem hx (hk ▸ hy))
      rw [hk] at hn
      nlinarith [min_le_left δ (b₁ / 2)]
    · have h3 : (⌊m⌋₊ + 1 : ℝ) ≤ ⌊n⌋₊ := by exact_mod_cast hk
      refine le_trans ?_ (h _ _ x hx y hy)
      nlinarith [min_le_right δ (b₁ / 2)]

/-- The intervals `{1 - n, …, n - 1}` form a sequence of finite volumes of the integers. -/
theorem exists_volume_eq_Ioo :
    ∃ S : VolumeSequence ℤ, S.volume = fun n : ℕ => Finset.Ioo (-n : ℤ) n := by
  refine (exists_volume_eq_iff one_pos (fun x y h => ?_) _).2 ⟨fun m n h => ?_, fun x => ?_,
    ⟨1, one_pos, fun m n x hx y hy => ?_⟩, 2, 1, two_pos, one_pos, fun n => ?_⟩
  · change 1 ≤ dist x y
    rw [Int.dist_eq']
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  · exact Finset.Ioo_subset_Ioo (by lia) (by lia)
  · exact ⟨x.natAbs + 1, by simp only [Finset.mem_Ioo]; lia⟩
  · rw [one_mul, Int.dist_eq']
    simp only [Finset.mem_Ioo] at hx hy
    have : (n : ℤ) - m ≤ |x - y| := by
      rcases abs_cases (x - y) with h | h <;> lia
    exact_mod_cast this
  · have : (Finset.Ioo (-n : ℤ) n).card ≤ 2 * n := by
      rw [Int.card_Ioo]
      lia
    rw [Real.rpow_one]
    exact_mod_cast this

/-- The volumes contain balls around every site, and the radius of these balls grows linearly. -/
theorem exists_ball_subset (S : VolumeSequence Γ) (x : Γ) :
    ∃ b : ℝ, 0 < b ∧ ∃ m : ℕ, ∀ n : ℕ, ∀ y, dist x y < b * (n - m) → y ∈ S.volume n := by
  obtain ⟨b, -, -, hb, -, -, h, -⟩ := S.exists_growth
  obtain ⟨m, hm⟩ := S.exists_mem_volume x
  refine ⟨b, hb, m, fun n y hy => by_contra fun hn => ?_⟩
  simpa [hy.not_ge] using h m n x (by simpa using hm) y (by simpa using hn)

/-- A lattice whose balls of radius `n` around some site have at least `2 ^ n` sites has no sequence
of finite volumes. -/
theorem isEmpty_of_exponential (x : Γ)
    (h : ∀ n : ℕ, ∃ s : Finset Γ, 2 ^ n ≤ s.card ∧ ∀ y ∈ s, dist x y ≤ n) :
    IsEmpty (VolumeSequence Γ) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨b, hb, m, hball⟩ := S.exists_ball_subset x
  obtain ⟨-, d, p, -, -, -, -, hcard⟩ := S.exists_growth
  obtain ⟨c, hc⟩ := exists_nat_gt (1 / b)
  have hc0 : 0 < (c : ℝ) := (by positivity : 0 < 1 / b).trans hc
  have hbc : 1 < b * c := (div_lt_iff₀' hb).1 hc
  let t (n : ℕ) : ℝ := (m + c * (n + 1) : ℕ)
  have hle (n : ℕ) : (2 : ℝ) ^ n ≤ d * t n ^ p := by
    obtain ⟨s, hs, hd⟩ := h n
    have h1 : s ⊆ S.volume (m + c * (n + 1)) := fun y hy => hball _ y ((hd y hy).trans_lt (by
      push_cast
      nlinarith [n.cast_nonneg (α := ℝ)]))
    have h2 := hcard (m + c * (n + 1) : ℕ)
    rw [Nat.floor_natCast, NNReal.coe_natCast] at h2
    exact le_trans (by exact_mod_cast hs.trans (Finset.card_le_card h1)) h2
  have ht : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => (show n ≤ m + c * (n + 1) by
      nlinarith [Nat.cast_pos.1 hc0])) tendsto_id)
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (Real.log 2 / c)
    (by positivity)).const_mul (d * Real.exp (Real.log 2 * (m / c + 1)))).comp ht
  rw [mul_zero] at h2
  refine absurd (ge_of_tendsto' (b := (1 : ℝ)) h2 fun n => ?_) (by norm_num)
  have h3 : Real.exp (Real.log 2 * (m / c + 1)) * Real.exp (-(Real.log 2 / c) * t n) * 2 ^ n =
      1 := by
    rw [← Real.exp_log (pow_pos two_pos n), Real.log_pow, ← Real.exp_add, ← Real.exp_add,
      Real.exp_eq_one_iff]
    simp only [t]
    push_cast
    field_simp
    ring
  refine h3.symm.trans_le ((mul_le_mul_of_nonneg_left (hle n) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm, mul_comm _ d, mul_comm _ (t n ^ p)]
  rfl

end Published.LatticeDynamics.VolumeSequence

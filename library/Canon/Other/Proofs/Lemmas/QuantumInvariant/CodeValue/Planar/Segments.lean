import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side

/-!
# The segments of the upper curves between the crossings

From each crossing the upper curve runs, for less than one period or exactly one, to the next
crossing without meeting a lower curve; between neighbours in the list of a lower curve this curve
meets no upper one.

## Main definitions

* `Canon.CrossingCode.segmentEnd c tB p`: the time at which the segment from `p` ends.

## Main results

* `Canon.Kuperberg.IsCrossingCode.notMem_range_of_segment`;
* `Canon.Kuperberg.IsCrossingCode.eq_of_mem_segments`;
* `Canon.Kuperberg.IsCrossingCode.notMem_range_of_lowerGap`.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace List

variable {α : Type*} [DecidableEq α]

/-- On a list of increasing times in one period, the cyclic successor of an entry is the first
time after it. -/
theorem formPerm_time_gap {l : List α} {f : α → ℝ} (hl : l.Pairwise fun x y => f x < f y)
    (hf : ∀ x ∈ l, f x ∈ Ico (0 : ℝ) 1) {p : α} (hp : p ∈ l) :
    l.formPerm p ∈ l ∧
      f p < f (l.formPerm p) + (if f p < f (l.formPerm p) then 0 else 1) ∧
      f (l.formPerm p) + (if f p < f (l.formPerm p) then 0 else 1) ≤ f p + 1 ∧
      ∀ q ∈ l, ∀ z : ℤ, f q + z ∉
        Ioo (f p) (f (l.formPerm p) + if f p < f (l.formPerm p) then 0 else 1) := by
  have hnd : l.Nodup := hl.imp fun hlt he => hlt.ne (congrArg f he)
  have hmem : l.formPerm p ∈ l := formPerm_apply_mem_of_mem hp
  obtain ⟨hp0, hp1⟩ := hf p hp
  obtain ⟨hs0, hs1⟩ := hf _ hmem
  obtain ⟨k, hk, rfl⟩ := getElem_of_mem hp
  have hmono : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → f l[i] < f l[j] :=
    fun i j hi hj h => pairwise_iff_getElem.1 hl i j hi hj h
  rcases Nat.lt_or_ge (k + 1) l.length with hlast | hlast
  · have hs : l.formPerm l[k] = l[k + 1] := formPerm_apply_lt_getElem _ hnd k hlast
    rw [hs] at hs0 hs1 hmem ⊢
    have hlt := hmono k (k + 1) hk hlast k.lt_succ_self
    rw [if_pos hlt, add_zero]
    refine ⟨hmem, hlt, by linarith, fun q hq z hz => ?_⟩
    obtain ⟨m, hm, rfl⟩ := getElem_of_mem hq
    obtain ⟨hq0, hq1⟩ := hf _ hq
    obtain ⟨hz0, hz1⟩ : (-1 : ℝ) < z ∧ (z : ℝ) < 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain rfl : z = 0 := by norm_cast at hz0 hz1; omega
    simp only [Int.cast_zero, add_zero, mem_Ioo] at hz
    rcases Nat.lt_or_ge k m with h | h
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
      · simp only [Nat.succ_eq_add_one] at h'
        subst h'
        exact lt_irrefl _ hz.2
      · exact (hmono _ m hlast hm h').not_gt hz.2
    · rcases h.eq_or_lt with h' | h'
      · subst h'
        exact lt_irrefl _ hz.1
      · exact (hmono m k hm hk h').not_gt hz.1
  · have hk' : k = l.length - 1 := by omega
    have hs : l.formPerm l[k] = l[0] := by
      rw [formPerm_apply_getElem _ hnd]
      simp [show k + 1 = l.length by omega]
    rw [hs] at hs0 hs1 hmem ⊢
    have hle : f l[0] ≤ f l[k] := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact le_rfl
      · exact (hmono 0 k (by omega) hk h).le
    rw [if_neg hle.not_gt]
    refine ⟨hmem, by linarith, by linarith, fun q hq z hz => ?_⟩
    obtain ⟨m, hm, rfl⟩ := getElem_of_mem hq
    obtain ⟨hq0, hq1⟩ := hf _ hq
    obtain ⟨hz0, hz1⟩ : (-1 : ℝ) < z ∧ (z : ℝ) < 2 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rcases (show z = 0 ∨ z = 1 by norm_cast at hz0 hz1; omega) with rfl | rfl
    · simp only [Int.cast_zero, add_zero, mem_Ioo] at hz
      rcases (show m ≤ k by omega).eq_or_lt with h | h
      · subst h; exact lt_irrefl _ hz.1
      · exact (hmono m k hm hk h).not_gt hz.1
    · simp only [Int.cast_one, mem_Ioo] at hz
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exact lt_irrefl _ hz.2
      · linarith [hmono 0 m (by omega) hm h, hz.2]

end List

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {m m' n : ℕ}

/-- The time at which the segment that starts at a crossing reaches the next one. -/
def CrossingCode.segmentEnd (c : CrossingCode m' m n) (tB : Fin n → ℝ) (p : Fin n) : ℝ :=
  tB (c.nextUpper p) + if tB p < tB (c.nextUpper p) then 0 else 1

/-- A curve takes at a time the value at its fractional part. -/
theorem SimpleClosedCurve.apply_intFract (γ : SimpleClosedCurve (𝓡 2) F) (u : ℝ) :
    γ (Int.fract u) = γ u := by
  simpa [Int.self_sub_floor] using γ.periodic.sub_int_mul_eq (x := u) ⌊u⌋

namespace Kuperberg.IsCrossingCode

variable [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F}
  {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}
  {c : CrossingCode m' m n} {tA tB : Fin n → ℝ}
  (h : IsCrossingCode o a b c.upper c.lower c.isPositive tA tB)
include h

/-- The segment of a crossing and the data of its circle. -/
theorem segment_spec {i : Fin m'} {p : Fin n} (hp : p ∈ c.upper i) :
    c.nextUpper p ∈ c.upper i ∧ tB p < c.segmentEnd tB p ∧ c.segmentEnd tB p ≤ tB p + 1 ∧
      ∀ q ∈ c.upper i, ∀ z : ℤ, tB q + z ∉ Ioo (tB p) (c.segmentEnd tB p) := by
  rw [CrossingCode.segmentEnd, h.isSimple.nextUpper_apply hp]
  exact List.formPerm_time_gap (h.pairwise_upper i) (fun q _ => (h.mem_Ico q).2) hp

/-- The inside of a segment meets no lower curve. -/
theorem notMem_range_of_segment {i : Fin m'} {p : Fin n} (hp : p ∈ c.upper i) {u : ℝ}
    (hu : u ∈ Ioo (tB p) (c.segmentEnd tB p)) (j : Fin m) : b i u ∉ (a j).range := by
  rintro ⟨w, hw⟩
  obtain ⟨q, ⟨hq, -, hqt, -⟩, -⟩ := h.existsUnique_crossing i j (Int.fract u)
    ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩ (Int.fract w)
    ⟨Int.fract_nonneg w, Int.fract_lt_one w⟩ (by
      rw [SimpleClosedCurve.apply_intFract, SimpleClosedCurve.apply_intFract]
      exact hw.symm)
  refine (h.segment_spec hp).2.2.2 q hq ⌊u⌋ ?_
  rwa [hqt, Int.fract_add_floor]

/-- The insides of the segments of one circle are disjoint. -/
theorem eq_of_mem_segments {i : Fin m'} {p q : Fin n} (hp : p ∈ c.upper i) (hq : q ∈ c.upper i)
    {u : ℝ} {z : ℤ} (hu : u ∈ Ioo (tB p) (c.segmentEnd tB p))
    (hu' : u + z ∈ Ioo (tB q) (c.segmentEnd tB q)) : p = q ∧ z = 0 := by
  have h1 : tB q - z ≤ tB p := by
    by_contra hlt
    refine (h.segment_spec hp).2.2.2 q hq (-z) ⟨?_, ?_⟩ <;> push_cast <;>
      linarith [hu.1, hu.2, hu'.1, hu'.2]
  have h2 : tB p + z ≤ tB q := by
    by_contra hlt
    exact (h.segment_spec hq).2.2.2 p hp z ⟨by linarith, by linarith [hu.1, hu'.2]⟩
  obtain ⟨hp0, hp1⟩ := (h.mem_Ico p).2
  obtain ⟨hq0, hq1⟩ := (h.mem_Ico q).2
  obtain ⟨hz0, hz1⟩ : (-1 : ℝ) < z ∧ (z : ℝ) < 1 := ⟨by linarith, by linarith⟩
  obtain rfl : z = 0 := by norm_cast at hz0 hz1; omega
  simp only [Int.cast_zero, add_zero, sub_zero] at h1 h2
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy k l with h' | h' | h'
  · exact absurd (List.pairwise_iff_getElem.1 (h.pairwise_upper i) k l hk hl h') h1.not_gt
  · subst h'; rfl
  · exact absurd (List.pairwise_iff_getElem.1 (h.pairwise_upper i) l k hl hk h') h2.not_gt

/-- Between neighbours in its list a lower curve meets no upper one. -/
theorem notMem_range_of_lowerGap {j : Fin m} {k : ℕ} (hk : k + 1 < (c.lower j).length) {t : ℝ}
    (ht : t ∈ Ioo (tA (c.lower j)[k]) (tA (c.lower j)[k + 1])) (i : Fin m') :
    a j t ∉ (b i).range := by
  rintro ⟨w, hw⟩
  have ht01 : t ∈ Ico (0 : ℝ) 1 :=
    ⟨(h.mem_Ico _).1.1.trans ht.1.le, ht.2.trans (h.mem_Ico _).1.2⟩
  obtain ⟨q, ⟨-, hq, -, hqt⟩, -⟩ := h.existsUnique_crossing i j (Int.fract w)
    ⟨Int.fract_nonneg w, Int.fract_lt_one w⟩ t ht01 (by
      rw [SimpleClosedCurve.apply_intFract]
      exact hw)
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
  have hmono : ∀ i₁ j₁ (hi : i₁ < (c.lower j).length) (hj : j₁ < (c.lower j).length), i₁ < j₁ →
      tA (c.lower j)[i₁] < tA (c.lower j)[j₁] :=
    fun i₁ j₁ hi hj h' => List.pairwise_iff_getElem.1 (h.pairwise_lower j) i₁ j₁ hi hj h'
  rw [← hqt] at ht
  rcases Nat.lt_or_ge k r with h' | h'
  · rcases (Nat.succ_le_of_lt h').eq_or_lt with h'' | h''
    · simp only [Nat.succ_eq_add_one] at h''
      subst h''
      exact lt_irrefl _ ht.2
    · exact (hmono _ r hk hr h'').not_gt ht.2
  · rcases h'.eq_or_lt with h'' | h''
    · subst h''
      exact lt_irrefl _ ht.1
    · exact (hmono r k hr _ h'').not_gt ht.1

end Kuperberg.IsCrossingCode

end Canon

/-
Tests for spoke graphs as principal graphs.
-/
import Canon.Lemmas.Links3.PrincipalGraph.PointedSpokeGraph
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.IndexBelowFive
import Canon.PrincipalGraph.Norm.Sanity
import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight
import Canon.Published3.PrincipalGraph.Spoke
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for spoke graphs as principal graphs

* `333` is the first graph of the Haagerup pair, `733` that of the extended Haagerup pair; `3311`
  and `2221` are the graphs of these names.
* `3333`, `4442` and the graph of `3^(ℤ/4ℤ)` have the squared norm `3 + √5`.
-/

namespace Published3.SpokeSanity

open PointedGraph Polynomial

variable {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {i : ι}

/-- A numbering of the vertices that keeps edges and the base vertex. -/
theorem isomorphic_of_numbering {N : ℕ} {G : PointedGraph (Fin N)}
    (f : Option (Σ i, Fin (a i)) → Fin N) (hf : Function.Bijective f)
    (h : f (pointedSpokeGraph a i).base = G.base ∧
      ∀ v w, G.adj (f v) (f w) = (pointedSpokeGraph a i).adj v w) :
    (pointedSpokeGraph a i).Isomorphic G :=
  ⟨Equiv.ofBijective f hf, h⟩

/-- The spoke graph `333` is the first graph of the Haagerup pair. -/
theorem isomorphic_haagerup : (pointedSpokeGraph ![3, 3, 3] 0).Isomorphic haagerup :=
  isomorphic_of_numbering (fun v => v.elim 3 fun p =>
    Fin.ofNat 10 (![fun k => 2 - k, fun k => 4 + k, fun k => 7 + k] p.1 p.2.val))
    (by decide +kernel) (by decide +kernel)

/-- The spoke graph `733` is the first graph of the extended Haagerup pair. -/
theorem isomorphic_extendedHaagerup :
    (pointedSpokeGraph ![7, 3, 3] 0).Isomorphic extendedHaagerup :=
  isomorphic_of_numbering (fun v => v.elim 7 fun p =>
    Fin.ofNat 14 (![fun k => 6 - k, fun k => 8 + k, fun k => 11 + k] p.1 p.2.val))
    (by decide +kernel) (by decide +kernel)

/-- The spoke graph `3311` is the graph of Goodman, de la Harpe and Jones. -/
theorem isomorphic_ghj3311 : (pointedSpokeGraph ![3, 3, 1, 1] 0).Isomorphic ghj3311 :=
  isomorphic_of_numbering (fun v => v.elim 3 fun p =>
    Fin.ofNat 9 (![fun k => 2 - k, fun k => 4 + k, fun _ => 7, fun _ => 8] p.1 p.2.val))
    (by decide +kernel) (by decide +kernel)

/-- The spoke graph `2221` is the graph of Izumi of this name. -/
theorem isomorphic_izumi2221 : (pointedSpokeGraph ![2, 2, 2, 1] 0).Isomorphic izumi2221 :=
  isomorphic_of_numbering (fun v => v.elim 2 fun p =>
    Fin.ofNat 8 (![fun k => 1 - k, fun k => 3 + k, fun k => 5 + k, fun _ => 7] p.1 p.2.val))
    (by decide +kernel) (by decide +kernel)

/-- In `4442` the centre has four neighbours and every other vertex at most two; the four ends have
one, and the base vertex is an end of a longest arm. -/
theorem degree_4442 :
    (∀ v, ∑ w, (pointedSpokeGraph ![4, 4, 4, 2] 0).adj v w =
      v.elim 4 fun p => if p.2.val + 1 = ![4, 4, 4, 2] p.1 then 1 else 2) ∧
      (pointedSpokeGraph ![4, 4, 4, 2] 0).base = some ⟨0, ⟨3, by decide⟩⟩ := by
  decide +kernel

/-- The numbers of neighbours in the graph of `3^(ℤ/4ℤ)`, and the neighbours of its vertex `8`. -/
theorem degree_izumiCyclicGraph :
    (∀ v, ∑ w, izumiCyclicGraph.adj v w = ![1, 2, 2, 4, 2, 2, 1, 1, 3, 1, 1] v) ∧
      (∀ w, izumiCyclicGraph.adj 8 w = if w = 3 ∨ w = 9 ∨ w = 10 then 1 else 0) ∧
      izumiCyclicGraph.base = 0 := by
  decide +kernel

/-- The weights around the centre are those of the first vertices of the arms. -/
theorem sum_centre [Fintype ι] (ha : ∀ i, 0 < a i) (C : ℝ) (f : ι → ℕ → ℝ) :
    ∑ w, ((pointedSpokeGraph a i).adj none w : ℝ) * w.elim C (fun p => f p.1 p.2) =
      ∑ j, f j 0 := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [pointedSpokeGraph_adj, Nat.cast_zero, zero_mul, zero_add, Option.elim, Nat.cast_ite,
    Nat.cast_one, ite_mul, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single ⟨0, ha i⟩] <;> simp +contextual [Fin.ext_iff]

/-- The weights around the vertex `k` of an arm are those of the vertices before and after it. -/
theorem sum_arm [Fintype ι] (C : ℝ) (f : ι → ℕ → ℝ) (j : ι) (k : Fin (a j)) :
    ∑ w, ((pointedSpokeGraph a i).adj (some ⟨j, k⟩) w : ℝ) * w.elim C (fun p => f p.1 p.2) =
      (if k.val = 0 then C else f j (k - 1)) + if k + 1 < a j then f j (k + 1) else 0 := by
  obtain ⟨k, hk⟩ := k
  rw [Fintype.sum_option, Fintype.sum_sigma, Finset.sum_eq_single j]
  · have h1 : ∀ l : Fin (a j),
        ((pointedSpokeGraph a i).adj (some ⟨j, ⟨k, hk⟩⟩) (some ⟨j, l⟩) : ℝ) * f j l =
          (if l.val = k + 1 then f j (k + 1) else 0) +
            if l.val + 1 = k then f j (k - 1) else 0 := fun l => by
      rw [pointedSpokeGraph_adj]
      by_cases h : l.val = k + 1
      · simp [h, show ¬ k + 1 + 1 = k by lia]
      · by_cases h' : l.val + 1 = k
        · simp [← h', show ¬ l.val = l.val + 1 + 1 by lia]
        · simp [h, h', Ne.symm h]
    simp only [Option.elim, h1, Finset.sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun l => if l = k + 1 then f j (k + 1) else 0),
      Fin.sum_univ_eq_sum_range (fun l => if l + 1 = k then f j (k - 1) else 0)]
    rcases k with _ | k
    · simp [pointedSpokeGraph_adj]
    · simp [pointedSpokeGraph_adj, Nat.lt_of_succ_lt hk, add_comm]
  · intro l _ hl
    exact Finset.sum_eq_zero fun m _ => by
      simp [pointedSpokeGraph_adj, hl.symm]
  · simp

/-- If all arms of a spoke graph have an edge, the Perron–Frobenius weights along every arm are
multiples of the Chebyshev polynomials `S`, counted from its end. -/
theorem isPerronFrobeniusWeight [Fintype ι] (ha : ∀ j, 0 < a j) {d C : ℝ} {c : ι → ℝ}
    (h0 : c i = 1) (hc : ∀ j, 0 < c j) (hpos : ∀ j, ∀ k ≤ a j, 0 < (Chebyshev.S ℝ k).eval d)
    (hC : ∀ j, c j * (Chebyshev.S ℝ (a j)).eval d = C)
    (hsum : ∑ j, c j * (Chebyshev.S ℝ (a j - 1)).eval d = d * C) :
    IsPerronFrobeniusWeight (pointedSpokeGraph a i) d fun v =>
      v.elim C fun p => c p.1 * (Chebyshev.S ℝ (a p.1 - 1 - p.2)).eval d := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (pointedSpokeGraph a i).base = some ⟨i, ⟨a i - 1, Nat.sub_one_lt (ha i).ne'⟩⟩ :=
      dif_neg (ha i).ne'
    rw [h]
    simp [Nat.cast_sub (Nat.succ_le_of_lt (ha i)), h0]
  · rintro (_ | ⟨j, k, hk⟩)
    · exact hC i ▸ mul_pos (hc i) (hpos i _ le_rfl)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hk
      have h := hpos j m (by lia)
      rw [show (m : ℤ) = a j - 1 - k by lia] at h
      exact mul_pos (hc j) h
  · rintro (_ | ⟨j, k, hk⟩)
    · rw [sum_centre ha C fun j k => c j * (Chebyshev.S ℝ (a j - 1 - k)).eval d]
      simpa using hsum
    · rw [sum_arm C fun j k => c j * (Chebyshev.S ℝ (a j - 1 - k)).eval d]
      have h1 : (if k = 0 then C else c j * (Chebyshev.S ℝ (a j - 1 - (k - 1 : ℕ))).eval d) =
          c j * (Chebyshev.S ℝ (a j - k)).eval d := by
        rcases k with _ | k
        · simpa using (hC j).symm
        · simp [sub_sub, add_comm]
      have h2 : (if k + 1 < a j then c j * (Chebyshev.S ℝ (a j - 1 - (k + 1 : ℕ))).eval d else 0) =
          c j * (Chebyshev.S ℝ (a j - k - 2)).eval d := by
        split_ifs with h
        · congr 3
          push_cast
          ring
        · rw [show (a j : ℤ) - k - 2 = -1 by lia]
          simp
      have h3 := congrArg (eval d) (Chebyshev.S_eq ℝ (a j - k))
      simp only [eval_sub, eval_mul, eval_X] at h3
      simp only [h1, h2, h3, Option.elim]
      rw [sub_right_comm]
      ring

/-- The first Chebyshev polynomials at the square root of `3 + √5`. -/
theorem eval_S {d : ℝ} (hd : d = √(3 + √5)) :
    (Chebyshev.S ℝ 2).eval d = d ^ 2 - 1 ∧ (Chebyshev.S ℝ 3).eval d = d * (d ^ 2 - 2) ∧
      (Chebyshev.S ℝ 4).eval d = 3 * (d ^ 2 - 1) ∧ d ^ 4 = 6 * d ^ 2 - 4 ∧
      ∀ k ≤ 4, 0 < (Chebyshev.S ℝ (k : ℕ)).eval d := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < d := hd ▸ Real.sqrt_pos.2 (by positivity)
  have h2 : d ^ 2 = 3 + √5 := hd ▸ Real.sq_sqrt (by positivity)
  have h3 : 2 < d ^ 2 := by linarith [Real.sqrt_nonneg 5]
  have h4 : d ^ 4 = 6 * d ^ 2 - 4 := by linear_combination (d ^ 2 + √5 - 3) * h2 + h5
  have s3 := Chebyshev.S_add_two ℝ 1
  have s4 := Chebyshev.S_add_two ℝ 2
  norm_num [Chebyshev.S_two] at s3 s4
  have e2 : (Chebyshev.S ℝ 2).eval d = d ^ 2 - 1 := by simp [Chebyshev.S_two]
  have e3 : (Chebyshev.S ℝ 3).eval d = d * (d ^ 2 - 2) := by
    simp [s3]
    ring
  have e4 : (Chebyshev.S ℝ 4).eval d = 3 * (d ^ 2 - 1) := by
    simp [s4, s3]
    linear_combination h4
  refine ⟨e2, e3, e4, h4, fun k hk => ?_⟩
  interval_cases k
  · simp
  · simpa using h0
  · exact e2.symm ▸ by linarith
  · exact e3.symm ▸ mul_pos h0 (by linarith)
  · exact e4.symm ▸ by linarith

/-- The norm of `3333` is the square root of `3 + √5`. -/
theorem graphNorm_3333 :
    (pointedSpokeGraph ![3, 3, 3, 3] 0).graphNorm = ENNReal.ofReal √(3 + √5) := by
  obtain ⟨s2, s3, s4, h4, h⟩ := eval_S rfl
  have ha : ∀ i, ![3, 3, 3, 3] i ≤ 4 := by decide
  have hw := isPerronFrobeniusWeight (a := ![3, 3, 3, 3]) (i := 0) (c := fun _ => 1) (by decide)
    rfl (fun _ => one_pos) (fun i k hk => h k (hk.trans (ha i)))
    (C := √(3 + √5) * (√(3 + √5) ^ 2 - 2)) (by simp [Fin.forall_fin_succ, s3])
    (by norm_num [Fin.sum_univ_succ, s2]; linear_combination -h4)
  exact graphNorm_eq_of_pos_eigenvector _ _ hw.2.1 hw.2.2

/-- The norm of `4442` is the square root of `3 + √5`. -/
theorem graphNorm_4442 :
    (pointedSpokeGraph ![4, 4, 4, 2] 0).graphNorm = ENNReal.ofReal √(3 + √5) := by
  obtain ⟨s2, s3, s4, h4, h⟩ := eval_S rfl
  have ha : ∀ i, ![4, 4, 4, 2] i ≤ 4 := by decide
  have hw := isPerronFrobeniusWeight (a := ![4, 4, 4, 2]) (i := 0) (c := ![1, 1, 1, 3])
    (by decide) rfl (fun i => by fin_cases i <;> norm_num) (fun i k hk => h k (hk.trans (ha i)))
    (C := 3 * (√(3 + √5) ^ 2 - 1)) (by simp [Fin.forall_fin_succ, s2, s4])
    (by norm_num [Fin.sum_univ_succ, s3]; ring)
  exact graphNorm_eq_of_pos_eigenvector _ _ hw.2.1 hw.2.2

/-- The Perron–Frobenius weights of the graph of `3^(ℤ/4ℤ)`, of squared norm `3 + √5`. -/
theorem isPerronFrobeniusWeight_izumiCyclicGraph {d : ℝ} (hd : d = √(3 + √5)) :
    IsPerronFrobeniusWeight izumiCyclicGraph d ![1, d, d ^ 2 - 1, d * (d ^ 2 - 2), d ^ 2 - 1, d, 1,
      d ^ 2 - 2, d ^ 2, d, d] := by
  obtain ⟨s2, s3, s4, h4, h⟩ := eval_S hd
  have h1 : 0 < d := by simpa using h 1 (by decide)
  have h2 : 0 < d ^ 2 - 2 := pos_of_mul_pos_right (s3 ▸ h 3 (by decide)) h1.le
  have h3 : 1 < |d| := by
    rw [abs_of_pos h1]
    nlinarith
  refine ⟨rfl, fun v => ?_, fun v => ?_⟩
  · fin_cases v <;> simp [h3] <;> first | positivity | nlinarith
  · fin_cases v <;>
      simp [Fin.sum_univ_succ, izumiCyclicGraph, ofSimpleGraph, SimpleGraph.adjMatrix_apply] <;>
      first | ring1 | linear_combination -h4

end Published3.SpokeSanity

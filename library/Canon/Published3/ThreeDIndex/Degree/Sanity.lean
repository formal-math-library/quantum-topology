/-
Tests of the degrees in the 3D index.
-/
import Canon.Published3.ThreeDIndex.Degree
import Canon.Lemmas.KnotResurgence.TetrahedronIndex
import Canon.Lemmas.ThreeDIndex.Curves
import Mathlib.Tactic

/-!
# Tests: degrees in the 3D index

* The formula of Garoufalidis, Hodgson, Rubinstein and Segerman for the degree of `I_Δ(m, e)`, and
  the degree of the symmetric form `J_Δ(a, b, c)`.
* The degree of a summand is a sum over the edges and the tetrahedra.
* The index converges exactly when only finitely many summands have a degree below any given bound.
* For the figure-eight knot and the empty multicurve the degree of the summand at the weight `k` is
  `2 k ^ 2 + |k|`, and parallel meridians raise the degree.
-/

noncomputable section

open Finset HahnSeries ThreeDIndex TuraevViro

namespace Published3.DegreeSanity

/-! ### The tetrahedron index -/

theorem order_symmetricIndex (a b c : ℤ) : (symmetricIndex a b c).order = lowestExponent a b c := by
  have h : (symmetricIndex a b c).coeff (lowestExponent a b c) ≠ 0 := by
    rw [coeff_symmetricIndex_lowestExponent]
    exact Units.ne_zero _
  refine le_antisymm (order_le_of_coeff_ne_zero h) (not_lt.1 fun h1 => ?_)
  exact coeff_order_eq_zero.not.2 (ne_zero_of_coeff_ne_zero h) (coeff_symmetricIndex_eq_zero h1)

theorem tetrahedronIndex_eq (m e : ℤ) : tetrahedronIndex m e = symmetricIndex e 0 (-m) := by
  simp [symmetricIndex, negVarPow]

/-- The lowest coefficient of the tetrahedron index is `1` or `-1`. It belongs to the power of
`q ^ (1 / 2)` whose exponent is twice the degree. -/
theorem coeff_two_mul_tetrahedronDegree (m e : ℤ) : ∃ d : ℤ, d = 2 * tetrahedronDegree m e ∧
    ((tetrahedronIndex m e).coeff d = 1 ∨ (tetrahedronIndex m e).coeff d = -1) ∧
      ∀ n < d, (tetrahedronIndex m e).coeff n = 0 := by
  refine ⟨lowestExponent e 0 (-m), ?_, ?_, fun n => ?_⟩
  · rw [tetrahedronDegree, tetrahedronIndex_eq, order_symmetricIndex, mul_div_cancel₀ _ two_ne_zero]
  · rw [tetrahedronIndex_eq, coeff_symmetricIndex_lowestExponent]
    exact (Int.units_eq_one_or _).imp (congrArg Units.val) (congrArg Units.val)
  · rw [tetrahedronIndex_eq]
    exact coeff_symmetricIndex_eq_zero

theorem tetrahedronIndex_ne_zero (m e : ℤ) : tetrahedronIndex m e ≠ 0 := fun h => by
  obtain ⟨d, -, hd, -⟩ := coeff_two_mul_tetrahedronDegree m e
  simp [h] at hd

/-- The degree of the symmetric form. -/
theorem order_symmetricIndex_div_two (a b c : ℤ) :
    ((symmetricIndex a b c).order / 2 : ℚ) = tetrahedronDegree (b - c) (a - b) - b / 2 := by
  have h : negVarPow (-b) ≠ 0 := single_ne_zero (Units.ne_zero _)
  rw [symmetricIndex, order_mul h (tetrahedronIndex_ne_zero _ _), negVarPow,
    order_single (Units.ne_zero _), tetrahedronDegree]
  push_cast
  ring

/-- **The formula for the degree** of `I_Δ(m, e)`. -/
theorem tetrahedronDegree_eq (m e : ℤ) :
    tetrahedronDegree m e = 1 / 2 * (max m 0 * max (m + e) 0 + max (-m) 0 * max e 0 +
      max (-e) 0 * max (-e - m) 0 + max 0 (max m (-e)) : ℤ) := by
  have h : (tetrahedronIndex m e).order = max m 0 * max (m + e) 0 + max (-m) 0 * max e 0 +
      max (-e) 0 * max (-e - m) 0 + max 0 (max m (-e)) := by
    rw [tetrahedronIndex_eq, order_symmetricIndex, lowestExponent]
    have h : (m ≤ 0 ∧ 0 ≤ e) ∨ (e ≤ 0 ∧ m + e ≤ 0) ∨ (0 ≤ m ∧ 0 ≤ m + e) := by omega
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [show min e (min 0 (-m)) = 0 by omega, show max m 0 = 0 by omega,
        show max (-m) 0 = -m by omega, show max e 0 = e by omega, show max (-e) 0 = 0 by omega,
        show max 0 (max m (-e)) = 0 by omega]
      ring
    · rw [show min e (min 0 (-m)) = e by omega, show max (m + e) 0 = 0 by omega,
        show max e 0 = 0 by omega, show max (-e) 0 = -e by omega,
        show max (-e - m) 0 = -e - m by omega, show max 0 (max m (-e)) = -e by omega]
      ring
    · rw [show min e (min 0 (-m)) = -m by omega, show max m 0 = m by omega,
        show max (m + e) 0 = m + e by omega, show max (-m) 0 = 0 by omega,
        show max (-e - m) 0 = 0 by omega, show max 0 (max m (-e)) = m by omega]
      ring
  rw [tetrahedronDegree, h]
  ring

/-- `I_Δ(0, 0)` and `I_Δ(0, 1)` start with a constant, `I_Δ(1, 0)` with a multiple of `q` and
`I_Δ(0, -1)` with one of `q`. -/
theorem tetrahedronDegree_values : tetrahedronDegree 0 0 = 0 ∧ tetrahedronDegree 0 1 = 0 ∧
    tetrahedronDegree 1 0 = 1 ∧ tetrahedronDegree 0 (-1) = 1 := by
  simp [tetrahedronDegree_eq]

/-! ### The summands -/

theorem order_prod {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℤ) (h : ∀ i, f i ≠ 0) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, order_mul (h i) (prod_ne_zero_iff.2 fun j _ => h j), ih]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

theorem symmetricIndex_ne_zero (a b c : ℤ) : symmetricIndex a b c ≠ 0 :=
  mul_ne_zero (single_ne_zero (Units.ne_zero _)) (tetrahedronIndex_ne_zero _ _)

/-- The degree of a summand is the sum of the edge weights and of the degrees of the tetrahedron
indices in symmetric form, at the turning numbers of the multicurve plus the weighted incidence
numbers of the edges. -/
theorem summandDegree_eq (ϖ : T.NormalMulticurve) {e₀ : T.Edge} (k : {k : T.Edge → ℤ // k e₀ = 0})
    (w : T.Tet → Fin 3 → ℤ)
    (hw : ∀ t j, w t j = ϖ.turningNumber t j + ∑ e, k.1 e * T.edgeCount e t j) :
    summandDegree ϖ k = ∑ e, (k.1 e : ℚ) +
      ∑ t, (tetrahedronDegree (w t 1 - w t 2) (w t 0 - w t 1) - w t 1 / 2) := by
  have h : negVarPow (2 * ∑ e, k.1 e) ≠ 0 := single_ne_zero (Units.ne_zero _)
  obtain rfl : w = T.weightedRow k.1 ϖ.turningNumber := funext fun t => funext (hw t)
  rw [summandDegree, GluedTetrahedra.indexSummand,
    order_mul h (prod_ne_zero_iff.2 fun t _ => symmetricIndex_ne_zero _ _ _),
    order_prod _ _ fun t => symmetricIndex_ne_zero _ _ _, negVarPow, order_single (Units.ne_zero _)]
  push_cast
  rw [add_div, mul_div_cancel_left₀ _ two_ne_zero, Finset.sum_div]
  exact congrArg _ (sum_congr rfl fun t _ => order_symmetricIndex_div_two _ _ _)

/-- A family of Laurent series which are not zero is summable exactly when only finitely many of
them have a degree below any given bound. -/
theorem exists_summableFamily_iff {κ : Type*} {f : κ → LaurentSeries ℤ} (hf : ∀ k, f k ≠ 0) :
    (∃ s : SummableFamily ℤ ℤ κ, ∀ k, s k = f k) ↔ ∀ n : ℤ, {k | (f k).order ≤ n}.Finite := by
  constructor
  · rintro ⟨s, hs⟩ n
    obtain ⟨B, hB⟩ : BddBelow (⋃ k, (s k).support) := by
      rcases (⋃ k, (s k).support).eq_empty_or_nonempty with h0 | h0
      · rw [h0]
        exact bddBelow_empty
      · exact ⟨_, fun d hd => s.isPWO_iUnion_support.isWF.min_le h0 hd⟩
    refine ((Set.finite_Icc B n).biUnion fun d _ => s.finite_co_support d).subset fun k hk => ?_
    have h1 : (s k).coeff (f k).order ≠ 0 := by
      rw [hs]
      exact coeff_order_eq_zero.not.2 (hf k)
    exact Set.mem_biUnion ⟨hB (Set.mem_iUnion.2 ⟨k, h1⟩), hk⟩ h1
  · intro h
    obtain ⟨B, hB⟩ := ((h 0).image fun k => (f k).order).bddBelow
    refine ⟨⟨f, (BddBelow.isWF ⟨min B 0, ?_⟩).isPWO, fun d => (h d).subset fun k hk =>
      order_le_of_coeff_ne_zero hk⟩, fun k => rfl⟩
    rintro d ⟨_, ⟨k, rfl⟩, hd⟩
    have h1 : (f k).order ≤ d := order_le_of_coeff_ne_zero hd
    rcases le_total (f k).order 0 with h0 | h0
    · exact (min_le_left _ _).trans ((hB ⟨k, h0, rfl⟩).trans h1)
    · exact (min_le_right _ _).trans (h0.trans h1)

/-- **Convergence of the 3D index**: the summands over the weights that vanish at an omitted edge
are summable exactly when only finitely many weights have a degree below any given bound. -/
theorem summable_iff (ϖ : T.NormalMulticurve) (e₀ : T.Edge) :
    (∃ s : SummableFamily ℤ ℤ {k : T.Edge → ℤ // k e₀ = 0},
      ∀ k, s k = T.indexSummand ϖ.turningNumber k.1) ↔
      ∀ r : ℚ, {k : {k : T.Edge → ℤ // k e₀ = 0} | summandDegree ϖ k ≤ r}.Finite := by
  have h (k : T.Edge → ℤ) : T.indexSummand ϖ.turningNumber k ≠ 0 := by
    rw [GluedTetrahedra.indexSummand]
    exact mul_ne_zero (by simp [negVarPow])
      (prod_ne_zero_iff.2 fun t _ => symmetricIndex_ne_zero _ _ _)
  have h1 (k : {k : T.Edge → ℤ // k e₀ = 0}) (r : ℚ) :
      summandDegree ϖ k ≤ r ↔ (T.indexSummand ϖ.turningNumber k).order ≤ ⌊r * 2⌋ := by
    rw [summandDegree, div_le_iff₀ two_pos, Int.le_floor]
  simp only [exists_summableFamily_iff fun k : {k : T.Edge → ℤ // k e₀ = 0} => h k.1, h1]
  refine ⟨fun h r => h _, fun h n => ?_⟩
  have h2 := h (n / 2)
  rwa [div_mul_cancel₀ _ two_ne_zero, Int.floor_intCast] at h2

open IdealExamples GluedTetrahedra

theorem edgeCount_figureEight (t : Bool) (j : Fin 3) :
    figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j =
      (if t then ![1, 0, 2] else ![2, 1, 0]) j := by
  classical
  have h : ∀ (t : Bool) (j : Fin 3), #{s : TetEdge | onFirstEdge (t, s) = true ∧
      s.parameterIndex = j} = (if t then ![1, 0, 2] else ![2, 1, 0]) j := by decide +kernel
  rw [← h, GluedTetrahedra.edgeCount]
  congr! 3
  exact edge_figureEight_eq_iff _ _ _ _

open Classical in
/-- For the complement of the figure-eight knot and the empty multicurve the summands at the weights
`k` on one of the two edges have the degrees `2 k ^ 2 + |k|`. -/
theorem summandDegree_figureEight (ϖ : figureEight.NormalMulticurve)
    (hϖ : ∀ t a c, ϖ.arcs t a c = []) {e₀ : figureEight.Edge}
    (he : e₀ ≠ figureEight.edge false ⟨{0, 1}, rfl⟩) (k : ℤ) :
    summandDegree ϖ
      ⟨fun e => if e = figureEight.edge false ⟨{0, 1}, rfl⟩ then k else 0, if_neg he⟩ =
        2 * k ^ 2 + |k| := by
  have h0 : ∑ e, ((if e = figureEight.edge false ⟨{0, 1}, rfl⟩ then k else 0 : ℤ) : ℚ) = k := by
    rw [← Int.cast_sum, sum_ite_eq', if_pos (mem_univ _)]
  rw [summandDegree_eq ϖ _ (fun t => if t then ![k, 0, k * 2] else ![k * 2, k, 0]) fun t j => ?_,
    Fintype.sum_bool, h0]
  · simp only [if_true, Bool.false_eq_true, if_false, Matrix.cons_val, tetrahedronDegree_eq]
    rcases le_total 0 k with h | h
    · rw [abs_of_nonneg h, show max (0 - k * 2) 0 = 0 by omega, show max (k - 0) 0 = k by omega,
        show max (-(0 - k * 2)) 0 = k * 2 by omega, show max (-(k - 0)) 0 = 0 by omega,
        show max 0 (max (0 - k * 2) (-(k - 0))) = 0 by omega,
        show max (k * 2 - k) 0 = k by omega, show max (k - 0 + (k * 2 - k)) 0 = 2 * k by omega,
        show max (-(k * 2 - k)) 0 = 0 by omega,
        show max 0 (max (k - 0) (-(k * 2 - k))) = k by omega]
      push_cast
      ring
    · rw [abs_of_nonpos h, show max (k - 0) 0 = 0 by omega,
        show max (-(0 - k * 2)) 0 = 0 by omega, show max (-(k - 0)) 0 = -k by omega,
        show max (0 - k * 2 + (k - 0)) 0 = -k by omega,
        show max (-(k - 0) - (0 - k * 2)) 0 = 0 by omega,
        show max 0 (max (0 - k * 2) (-(k - 0))) = -2 * k by omega,
        show max (0 - k * 2) 0 = -2 * k by omega,
        show max (k * 2 - k) 0 = 0 by omega, show max (-(k * 2 - k)) 0 = -k by omega,
        show max (-(k * 2 - k) - (k - 0)) 0 = -2 * k by omega,
        show max 0 (max (k - 0) (-(k * 2 - k))) = -k by omega]
      push_cast
      ring
  · simp only [NormalMulticurve.turningNumber, NormalMulticurve.cornerTurning, hϖ, signedCount,
      ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, edgeCount_figureEight]
    cases t <;> fin_cases j <;> simp

open IndexExamples in
/-- Parallel meridians of the figure-eight knot raise the degree of the summand at the weights `0`:
it is `0` for none of them, `1` for one, in either direction, and `3` for two. -/
theorem summandDegree_meridians (e₀ : figureEight.Edge) :
    let zero : {k : figureEight.Edge → ℤ // k e₀ = 0} := ⟨0, rfl⟩
    summandDegree emptyCurve zero = 0 ∧ summandDegree meridian zero = 1 ∧
      summandDegree meridianReverse zero = 1 ∧ summandDegree doubleMeridian zero = 3 := by
  have h (ϖ : figureEight.NormalMulticurve) (n : ℤ)
      (hϖ : ∀ t j, ϖ.turningNumber t j = (if t then ![0, -n, 0] else ![n, 0, 0]) j) :
      summandDegree ϖ (⟨0, rfl⟩ : {k : figureEight.Edge → ℤ // k e₀ = 0}) =
        tetrahedronDegree (-n) n + n / 2 + tetrahedronDegree 0 n := by
    rw [summandDegree_eq ϖ _ (fun t => if t then ![0, -n, 0] else ![n, 0, 0]) fun t j => ?_,
      Fintype.sum_bool]
    · simp
      ring
    · simp [hϖ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h _ 0]
    · simp [tetrahedronDegree_eq]
    · unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
      decide +kernel
  · rw [h _ 1]
    · norm_num [tetrahedronDegree_eq]
    · unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
      decide +kernel
  · rw [h _ (-1)]
    · norm_num [tetrahedronDegree_eq]
    · unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
      decide +kernel
  · rw [h _ 2]
    · norm_num [tetrahedronDegree_eq]
    · unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
      decide +kernel

end Published3.DegreeSanity

end

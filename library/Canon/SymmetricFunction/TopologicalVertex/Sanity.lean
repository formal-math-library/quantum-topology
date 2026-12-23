/-
Tests for the topological vertex.
-/
import Canon.SymmetricFunction.TopologicalVertex
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.Lemmas.TopologicalVertex.BoxAndRow
import Canon.Lemmas.TopologicalVertex.Expansion
import Canon.Lemmas.TopologicalVertex.GeneratingFunction
import Canon.Lemmas.TopologicalVertex.HopfLink
import Canon.SymmetricFunction.LittlewoodRichardson
import Canon.Combinatorics.Young.Kappa.Sanity
import Canon.SymmetricFunction.PowerSumSpecialization.Sanity
import Canon.SymmetricFunction.Skew.Sanity

/-!
# Tests for the evaluations at `q^(ν+ρ)`, the Hopf link invariants and the vertex

Below `x = q^(1/2)`.

* the power sums at `q^ρ` and at `q^((1)+ρ)`, in closed form and as series;
* the embedding with `x ↦ t⁻¹` carries the rational evaluation and vertex to those in series;
* only finitely many partitions contribute to the vertex;
* values: the vertex with empty arguments, with one box, with two boxes on one leg or on two
  legs, in each position, and the invariants of the unknot and of the Hopf link in one and two boxes;
* the row and the column of two boxes, which transposition exchanges, on the unknot and on the
  last leg;
* the properties of the vertex in the literature: cyclic symmetry, the vertex with two legs and
  with one leg, and the formula in the invariants of the Hopf link.
-/

noncomputable section

namespace TopologicalVertex.Sanity

open SymmetricFunction SymmetricFunction.Sanity YoungDiagram

/-- A power sum goes to the sum of powers. -/
theorem shiftedEval_powerSum (ν : YoungDiagram) (k : ℕ) :
    shiftedEval ν (powerSum ℚ (k + 1)) = shiftedPowerSum ν (k + 1) :=
  SpecializationSanity.specializePowerSum_powerSum _ k

/-- At `q^ρ` the power sum of degree `k` is `x^k / (x^(2k) - 1)`. -/
theorem shiftedEval_powerSum_bot (k : ℕ) :
    shiftedEval ⊥ (powerSum ℚ (k + 1)) =
      RatFunc.X ^ (k + 1) / (RatFunc.X ^ (2 * (k + 1)) - 1) := by
  have h : (⊥ : YoungDiagram).colLen 0 = 0 :=
    SymmetricFunction.Sanity.colLen_eq fun i => by simp
  rw [shiftedEval_powerSum, shiftedPowerSum, h, Finset.sum_range_zero, add_zero]

/-- One box replaces the first term `x⁻¹` by `x`. -/
theorem shiftedEval_powerSum_box (k : ℕ) :
    shiftedEval (ofRowLens [1] (by decide)) (powerSum ℚ (k + 1)) =
      shiftedEval ⊥ (powerSum ℚ (k + 1)) + RatFunc.X ^ (k + 1) - (RatFunc.X ^ (k + 1))⁻¹ := by
  have hc : (ofRowLens [1] (by decide)).colLen 0 = 1 :=
    SymmetricFunction.Sanity.colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens]
  rw [shiftedEval_powerSum_bot, shiftedEval_powerSum, shiftedPowerSum, hc, Finset.sum_range_one,
    SkewSanity.rowLen_box, if_pos rfl]
  have e1 : ((k + 1 : ℕ) : ℤ) * (2 * ((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have e2 : ((k + 1 : ℕ) : ℤ) * (-2 * ((0 : ℕ) : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e1, e2, zpow_natCast, zpow_neg, zpow_natCast]
  ring

/-- In series a power sum counts the terms of each degree: the terms at `q^ρ` are `t, t³, …`. -/
theorem coeff_shiftedEvalSeries_bot (k : ℕ) (i : ℕ) :
    (shiftedEvalSeries ⊥ (powerSum ℚ (k + 1))).coeff (((k + 1 : ℕ) : ℤ) * (2 * i + 1)) = 1 ∧
      (shiftedEvalSeries ⊥ (powerSum ℚ (k + 1))).coeff 0 = 0 := by
  classical
  rw [shiftedEvalSeries, SpecializationSanity.specializePowerSum_powerSum,
    coeff_shiftedPowerSumSeries _ k.succ_pos, coeff_shiftedPowerSumSeries _ k.succ_pos]
  refine ⟨if_pos ⟨i, by rw [shiftedExponent_bot]⟩, if_neg ?_⟩
  rintro ⟨j, hj⟩
  rw [shiftedExponent_bot] at hj
  rcases mul_eq_zero.1 hj with h | h <;> omega

/-- The two evaluations correspond under `x ↦ t⁻¹`. -/
theorem shiftedEval_correspond (ν : YoungDiagram) (f : MvPolynomial ℕ ℚ) :
    expansion (shiftedEval ν f) = shiftedEvalSeries ν f :=
  expansion_shiftedEval ν f

/-- The two vertices correspond under `x ↦ t⁻¹`, and equality of one is equality of the other. -/
theorem vertex_correspond (a b c a' b' c' : YoungDiagram) :
    expansion (vertex a b c) = vertexSeries a b c ∧
      (vertex a b c = vertex a' b' c' ↔ vertexSeries a b c = vertexSeries a' b' c') := by
  refine ⟨expansion_vertex a b c, ?_⟩
  rw [← expansion_vertex, ← expansion_vertex]
  exact expansion.injective.eq_iff.symm

/-- Only finitely many partitions contribute to the sum in the vertex. -/
theorem finite_vertex_terms (lam μ ν : YoungDiagram) :
    {η : YoungDiagram | shiftedEval ν (skewSchur ℚ lam η) *
      shiftedEval ν.transpose (skewSchur ℚ μ η) ≠ 0}.Finite := by
  refine Set.Finite.subset (Set.Finite.preimage (f := YoungDiagram.cells)
    (fun a _ b _ h => YoungDiagram.ext h) μ.cells.powerset.finite_toSet) fun η hη => ?_
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset, cells_subset_iff]
  by_contra hle
  exact hη (by rw [SkewSanity.skewSchur_of_not_le hle, map_zero, mul_zero])

/-- The partitions contained in a box. -/
theorem eq_of_le_box {η : YoungDiagram} (h : η ≤ ofRowLens [1] (by decide)) :
    η = ⊥ ∨ η = ofRowLens [1] (by decide) := by
  have hsub : η.cells ⊆ {((0, 0) : ℕ × ℕ)} := fun c hc => by
    have := h hc
    rcases c with ⟨_ | i, _ | j⟩ <;> simp_all [mem_ofRowLens]
  rcases Finset.subset_singleton_iff.1 hsub with h0 | h1
  · exact Or.inl (YoungDiagram.ext h0)
  · refine Or.inr (YoungDiagram.ext (h1.trans ?_))
    decide

/-- The vertex with an empty middle leg. -/
theorem vertex_bot_middle (lam ν : YoungDiagram) :
    vertex lam ⊥ ν = RatFunc.X ^ (lam.kappa + ν.kappa) * shiftedEval ⊥ (schur ℚ ν.transpose) *
      shiftedEval ν (schur ℚ lam.transpose) := by
  rw [vertex, finsum_eq_single _ ⊥]
  · rw [SkewSanity.skewSchur_bot, SkewSanity.skewSchur_self, map_one, mul_one]
  · intro η hη
    rw [SkewSanity.skewSchur_of_not_le (μ := ⊥) (fun h => hη (le_bot_iff.1 h)), map_zero, mul_zero]

/-- The transpose of the empty diagram. -/
theorem transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext c
  simp

/-- The transpose of a row of two boxes. -/
theorem transpose_row_two :
    (ofRowLens [2] (by decide)).transpose = ofRowLens [1, 1] (by decide) := by
  refine YoungDiagram.ext ?_
  decide

/-- The transpose of a box. -/
theorem transpose_box : (ofRowLens [1] (by decide)).transpose = ofRowLens [1] (by decide) := by
  refine YoungDiagram.ext ?_
  decide

/-- The vertex with three empty legs is `1`. -/
theorem vertex_bot : vertex ⊥ ⊥ ⊥ = 1 := by
  rw [vertex_bot_middle, transpose_bot, schur_bot, map_one, KappaSanity.kappa_values.1]
  simp

/-- The invariant of the unknot in one box is `x / (x² - 1)`. -/
theorem unknotW_box :
    unknotW (ofRowLens [1] (by decide)) = RatFunc.X / (RatFunc.X ^ 2 - 1) := by
  have h := shiftedEval_powerSum_bot 0
  have hp : powerSum ℚ (0 + 1) = MvPolynomial.X 0 := by
    simpa [Finset.sum_range_succ, complete] using (powerSum_newton ℚ 0).symm
  rw [hp] at h
  rw [unknotW, schur_row 0, h, Nat.zero_add, pow_one, mul_one]

/-- The vertex with one box, on any leg, is the invariant of the unknot in one box. -/
theorem vertex_box :
    vertex (ofRowLens [1] (by decide)) ⊥ ⊥ = unknotW (ofRowLens [1] (by decide)) ∧
      vertex ⊥ ⊥ (ofRowLens [1] (by decide)) = unknotW (ofRowLens [1] (by decide)) := by
  constructor <;>
  · rw [vertex_bot_middle, transpose_bot, transpose_box, schur_bot, map_one,
      KappaSanity.kappa_values.1, KappaSanity.kappa_values.2.1]
    simp [unknotW]

/-- Two boxes in a row on the first leg: the framing factor `x²` times the column at `q^ρ`. -/
theorem vertex_row_two_first :
    vertex (ofRowLens [2] (by decide)) ⊥ ⊥ =
      RatFunc.X ^ (2 : ℤ) * unknotW (ofRowLens [1, 1] (by decide)) := by
  have hk : (ofRowLens [2] (by decide)).kappa = 2 := by
    rw [KappaSanity.kappa_eq_two_mul_contentSum]
    decide
  rw [vertex_bot_middle, transpose_bot, transpose_row_two, schur_bot, map_one, hk,
    KappaSanity.kappa_values.1]
  simp [unknotW]

/-- Two boxes in a row on the middle leg: the row at `q^ρ`, with no framing factor. -/
theorem vertex_row_two_middle :
    vertex ⊥ (ofRowLens [2] (by decide)) ⊥ = unknotW (ofRowLens [2] (by decide)) := by
  rw [vertex, finsum_eq_single _ ⊥]
  · rw [transpose_bot, schur_bot, map_one, SkewSanity.skewSchur_bot, SkewSanity.skewSchur_bot,
      schur_bot, map_one, KappaSanity.kappa_values.1]
    simp [unknotW]
  · intro η hη
    rw [SkewSanity.skewSchur_of_not_le (μ := (⊥ : YoungDiagram).transpose), map_zero, zero_mul]
    rw [transpose_bot]
    exact fun h => hη (le_bot_iff.1 h)

/-- A box on each of the first two legs: the term of the box removed from both adds `1`. -/
theorem vertex_box_box :
    vertex (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) ⊥ =
      unknotW (ofRowLens [1] (by decide)) * unknotW (ofRowLens [1] (by decide)) + 1 := by
  classical
  have hne : (⊥ : YoungDiagram) ≠ ofRowLens [1] (by decide) := fun h => by
    have := congrArg (fun d : YoungDiagram => d.cells.card) h
    revert this
    decide
  rw [vertex, transpose_bot, transpose_box, schur_bot, map_one, KappaSanity.kappa_values.1,
    KappaSanity.kappa_values.2.1, finsum_eq_sum_of_support_subset _
      (s := {⊥, ofRowLens [1] (by decide)}) (fun η hη => ?_), Finset.sum_pair hne]
  · rw [SkewSanity.skewSchur_bot, SkewSanity.skewSchur_self, map_one]
    simp [unknotW]
  · by_contra hout
    have hle : ¬ η ≤ ofRowLens [1] (by decide) := fun hle => by
      rcases eq_of_le_box hle with h | h <;> simp [h] at hout
    refine hη ?_
    simp [SkewSanity.skewSchur_of_not_le hle]

/-- A box on the middle and on the last leg: the box on the last leg shifts the middle one. -/
theorem vertex_box_box_shifted :
    vertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) =
      hopfLinkW (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) := by
  rw [vertex, finsum_eq_single _ ⊥]
  · rw [transpose_bot, transpose_box, SkewSanity.skewSchur_bot, SkewSanity.skewSchur_bot,
      schur_bot, map_one, KappaSanity.kappa_values.1, KappaSanity.kappa_values.2.1, hopfLinkW]
    simp
  · intro η hη
    rw [transpose_bot, SkewSanity.skewSchur_of_not_le (μ := ⊥) (fun h => hη (le_bot_iff.1 h)),
      map_zero, zero_mul]

/-- In series, a box on each of the first two legs gives the square of the evaluation at `q^ρ`
plus `1`. -/
theorem vertexSeries_box_box :
    vertexSeries (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) ⊥ =
      shiftedEvalSeries ⊥ (schur ℚ (ofRowLens [1] (by decide))) *
        shiftedEvalSeries ⊥ (schur ℚ (ofRowLens [1] (by decide))) + 1 := by
  rw [← expansion_vertex, vertex_box_box, map_add, map_mul, map_one, unknotW,
    expansion_shiftedEval]

/-- In series, two boxes in a row on the middle leg carry no framing factor. -/
theorem vertexSeries_row_two_middle :
    vertexSeries ⊥ (ofRowLens [2] (by decide)) ⊥ =
      shiftedEvalSeries ⊥ (schur ℚ (ofRowLens [2] (by decide))) := by
  rw [← expansion_vertex, vertex_row_two_middle, unknotW, expansion_shiftedEval]

/-- The Hopf link in two boxes is `W₁² + 1`, with `W₁` the unknot in one box. -/
theorem hopfLinkW_box_box :
    hopfLinkW (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) =
      unknotW (ofRowLens [1] (by decide)) * unknotW (ofRowLens [1] (by decide)) + 1 := by
  have hp : powerSum ℚ (0 + 1) = MvPolynomial.X 0 := by
    simpa [Finset.sum_range_succ, complete] using (powerSum_newton ℚ 0).symm
  have hb := shiftedEval_powerSum_bot 0
  have hx := shiftedEval_powerSum_box 0
  rw [hp] at hb hx
  rw [hb] at hx
  rw [hopfLinkW, unknotW, schur_row 0, hb, hx]
  simp only [Nat.zero_add, pow_one, mul_one]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 - 1 ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
      ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1)
  field_simp
  ring

/-- With one leg empty the Hopf link gives the unknot. -/
theorem hopfLinkW_bot (μ : YoungDiagram) :
    hopfLinkW μ ⊥ = unknotW μ ∧ hopfLinkW ⊥ μ = unknotW μ := by
  constructor <;> simp [hopfLinkW, unknotW, schur_bot]

/-- A row of two boxes on the first component shifts the first term at `q^ρ` from `x⁻¹` to `x³`,
and the unknot in this row does not vanish. -/
theorem hopfLinkW_row_two_box :
    hopfLinkW (ofRowLens [2] (by decide)) (ofRowLens [1] (by decide)) =
        unknotW (ofRowLens [2] (by decide)) *
          (RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X ^ 3 - RatFunc.X⁻¹) ∧
      unknotW (ofRowLens [2] (by decide)) ≠ 0 := by
  have hp : powerSum ℚ (0 + 1) = MvPolynomial.X 0 := by
    simpa [Finset.sum_range_succ, complete] using (powerSum_newton ℚ 0).symm
  have hsep : ∀ a b : Polynomial ℚ, a.eval 2 ≠ b.eval 2 →
      algebraMap (Polynomial ℚ) (RatFunc ℚ) a ≠ algebraMap (Polynomial ℚ) (RatFunc ℚ) b :=
    fun a b hab e => hab (congrArg (Polynomial.eval 2) (RatFunc.algebraMap_injective ℚ e))
  constructor
  · have hc : (ofRowLens [2] (by decide)).colLen 0 = 1 :=
      SymmetricFunction.Sanity.colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens]
    have hr : (ofRowLens [2] (by decide)).rowLen 0 = 2 :=
      SymmetricFunction.Sanity.rowLen_eq fun j => by simp [mem_ofRowLens]
    have h := shiftedEval_powerSum (ofRowLens [2] (by decide)) 0
    rw [hp] at h
    rw [hopfLinkW, unknotW, schur_row 0, h, shiftedPowerSum, hc, Finset.sum_range_one, hr]
    norm_num
    left
    ring
  · have h1 := shiftedEval_powerSum_bot 0
    have h2 := shiftedEval_powerSum_bot 1
    have hn := congrArg (shiftedEval ⊥) (powerSum_newton ℚ 1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
      map_natCast] at hn
    rw [h1, h2] at hn
    norm_num [complete] at hn
    have h0 := h1
    rw [hp] at h0
    norm_num at h0
    rw [h0] at hn
    intro hz
    rw [unknotW, schur_row 1] at hz
    rw [hz, mul_zero] at hn
    have d2 : (RatFunc.X : RatFunc ℚ) ^ 2 - 1 ≠ 0 := by
      rw [sub_ne_zero, ← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
      exact hsep _ _ (by norm_num)
    have d4 : (RatFunc.X : RatFunc ℚ) ^ 4 - 1 ≠ 0 := by
      rw [sub_ne_zero, ← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
      exact hsep _ _ (by norm_num)
    refine hsep (2 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 4) 0 (by norm_num) ?_
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, RatFunc.algebraMap_X]
    field_simp at hn
    linear_combination -hn

/-- The unknot in a row of two boxes is `x⁴/((x² - 1)(x⁴ - 1)) = q^(1/2)/([1][2])`, and in a
column it is smaller by the factor `q`. -/
theorem unknotW_two_boxes :
    unknotW (ofRowLens [2] (by decide)) =
        RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) ∧
      unknotW (ofRowLens [1, 1] (by decide)) =
        RatFunc.X ^ 2 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) := by
  obtain ⟨hr, hc⟩ := TwoBoxes.two_mul_specializePowerSum (shiftedPowerSum ⊥)
  have hb : (⊥ : YoungDiagram).colLen 0 = 0 :=
    SymmetricFunction.Sanity.colLen_eq fun i => by simp
  have d2 := TwoBoxes.ratFunc_pow_sub_one_ne_zero 2 two_pos
  have d4 := TwoBoxes.ratFunc_pow_sub_one_ne_zero 4 (by norm_num)
  simp only [shiftedPowerSum, hb, Finset.sum_range_zero, add_zero, pow_one, mul_one] at hr hc
  constructor <;> apply mul_left_cancel₀ (two_ne_zero (α := RatFunc ℚ)) <;>
    simp only [unknotW, shiftedEval]
  · rw [hr]; norm_num; field_simp; ring
  · rw [hc]; norm_num; field_simp; ring

/-- Two boxes on the last leg alone give the unknot in the same diagram: the framing factor of
this leg undoes the transposition. -/
theorem vertex_two_boxes_last :
    vertex ⊥ ⊥ (ofRowLens [2] (by decide)) =
        RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) ∧
      vertex ⊥ ⊥ (ofRowLens [1, 1] (by decide)) =
        RatFunc.X ^ 2 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) := by
  obtain ⟨hr, hc⟩ := unknotW_two_boxes
  rw [unknotW] at hr hc
  constructor <;>
    simp only [vertex_bot_middle, transpose_bot, schur_bot, map_one, mul_one,
      KappaSanity.kappa_values.1, TwoBoxes.row_values.2.2, TwoBoxes.column_values.2.2.2,
      TwoBoxes.transpose_values.1, TwoBoxes.transpose_values.2, hr, hc]
  · rw [zero_add, zpow_ofNat]; field_simp
  · rw [zero_add, zpow_neg, zpow_ofNat]; field_simp [RatFunc.X_ne_zero]

/-- In series, two boxes on the last leg alone give the evaluation of the same diagram at `q^ρ`. -/
theorem vertexSeries_two_boxes_last :
    vertexSeries ⊥ ⊥ (ofRowLens [2] (by decide)) =
        shiftedEvalSeries ⊥ (schur ℚ (ofRowLens [2] (by decide))) ∧
      vertexSeries ⊥ ⊥ (ofRowLens [1, 1] (by decide)) =
        shiftedEvalSeries ⊥ (schur ℚ (ofRowLens [1, 1] (by decide))) := by
  constructor <;> rw [← expansion_vertex, ← expansion_shiftedEval] <;> congr 1
  · exact vertex_two_boxes_last.1.trans unknotW_two_boxes.1.symm
  · exact vertex_two_boxes_last.2.trans unknotW_two_boxes.2.symm

/-- In `t` the value of the power sum of degree `k` at `q^(ν+ρ)` counts, in each degree, the
rows `i` with `q^(k(ν_i - i + 1/2))` of that degree, `q = t⁻²`. -/
theorem coeff_expansion_shiftedEval (ν : YoungDiagram) (k : ℕ) (n : ℤ) :
    (expansion (shiftedEval ν (powerSum ℚ (k + 1)))).coeff n =
      (Nat.card {i : ℕ // ((k + 1 : ℕ) : ℤ) * (2 * i + 1 - 2 * ν.rowLen i) = n} : ℚ) := by
  rw [expansion_shiftedEval, shiftedEvalSeries, SpecializationSanity.specializePowerSum_powerSum]
  rfl

/-- The vertex does not change under a rotation of its legs, rationally and in series. -/
theorem vertex_cyclic (lam μ ν : YoungDiagram) :
    vertex lam μ ν = vertex μ ν lam ∧ vertexSeries lam μ ν = vertexSeries μ ν lam :=
  ⟨expansion.injective (by rw [expansion_vertex, expansion_vertex, vertexSeries_shift]),
    vertexSeries_shift lam μ ν⟩

/-- The vertex with two legs is a framed invariant of the Hopf link:
`C(∅,μ,ν) = q^(κ_ν/2) W_(ν' μ)` and `C(λ,μ,∅) = q^(κ_μ/2) W_(μ' λ)`. -/
theorem vertex_two_legs (lam μ ν : YoungDiagram) :
    vertex ⊥ μ ν = RatFunc.X ^ ν.kappa * hopfLinkW ν.transpose μ ∧
      vertex lam μ ⊥ = RatFunc.X ^ μ.kappa * hopfLinkW μ.transpose lam := by
  have key : ∀ a b : YoungDiagram,
      vertex ⊥ a b = RatFunc.X ^ b.kappa * hopfLinkW b.transpose a := fun a b => by
    rw [vertex_empty_left, hopfLinkW, mul_assoc]
  exact ⟨key μ ν, by rw [← (vertex_cyclic ⊥ lam μ).1]; exact key lam μ⟩

/-- The vertex with one leg, in any position, is the invariant of the unknot of that leg. -/
theorem vertex_one_leg (lam : YoungDiagram) :
    vertex lam ⊥ ⊥ = unknotW lam ∧ vertex ⊥ lam ⊥ = unknotW lam ∧
      vertex ⊥ ⊥ lam = unknotW lam := by
  have h : vertex ⊥ lam ⊥ = unknotW lam := by
    rw [vertex_empty_left, kappa_empty, transpose_empty, schur_empty, map_one, zpow_zero, one_mul,
      one_mul, unknotW]
  exact ⟨((vertex_cyclic ⊥ lam ⊥).1).symm.trans h, h,
    by rw [(vertex_cyclic ⊥ ⊥ lam).1, h]⟩

/-- With three legs the vertex is the Littlewood–Richardson sum of products of two invariants of
the Hopf link over that of the unknot. -/
theorem vertex_hopfLink_formula (lam μ ν : YoungDiagram) :
    vertex lam μ ν = RatFunc.X ^ (μ.kappa + ν.kappa) *
      ∑ᶠ x : YoungDiagram × YoungDiagram × YoungDiagram,
        ((lrCoeff x.1 x.2.1 lam * lrCoeff x.1 x.2.2 ν.transpose : ℤ) : RatFunc ℚ) *
          hopfLinkW μ.transpose x.2.1 * hopfLinkW μ x.2.2 / unknotW μ :=
  vertex_eq_finsum_of_cyclic (fun a b c => (vertex_cyclic a b c).1) lam μ ν

/-- A box on the middle and a row on the last leg: `C(∅,(1),(2)) = q W_((1,1)(1))`, in closed
form; the box is evaluated at the transposed last leg. -/
theorem vertex_box_row_value :
    vertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) =
      RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) *
        (RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X - (RatFunc.X ^ 3)⁻¹) :=
  vertex_box_row.2

/-- The same value in series. -/
theorem vertexSeries_box_row_value :
    vertexSeries ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) =
      HahnSeries.single (-2 : ℤ) 1 *
        shiftedEvalSeries ⊥ (schur ℚ (ofRowLens [1, 1] (by decide))) *
          shiftedEvalSeries (ofRowLens [1, 1] (by decide)) (schur ℚ (ofRowLens [1] (by decide))) := by
  have h : (RatFunc.X : RatFunc ℚ) ^ 2 = RatFunc.X ^ (2 : ℤ) := by norm_num
  rw [vertexSeries_box_row.1, h, hopfLinkW, map_mul, map_mul, expansion_X_zpow,
    expansion_shiftedEval, expansion_shiftedEval, mul_assoc]

/-- It is not the value of the box at the untransposed last leg. -/
theorem vertexSeries_box_row_ne :
    vertexSeries ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) ≠
      expansion (RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) *
        (RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X ^ 3 - RatFunc.X⁻¹)) :=
  vertexSeries_box_row.2.1

end TopologicalVertex.Sanity
end

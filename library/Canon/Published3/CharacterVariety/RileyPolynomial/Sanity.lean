/-
Tests of the Riley polynomial.
-/
import Canon.Lemmas.Links3.CharacterVariety.RileyForm
import Canon.Published2.FigureEightGroup
import Canon.Published3.CharacterVariety.RileyPolynomial
import Canon.Published3.Knot.TwoBridgeGroup.Sanity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the Riley polynomial

* The polynomial of the unknot is constant, that of the trefoil is `τ + μ² + μ⁻² - 1`, and that of
  the figure-eight knot is `Published2.FigureEightGroup.rileyPolynomial`.
* For the word `w` of a two-bridge knot, `w a - b w` is the multiple of `a - b` by the value of the
  polynomial, so that Riley's matrices represent the group exactly at the roots.
* The polynomial of `b(p, m)` is the polynomial of Le and Tran, an alternating sum of traces.
-/

namespace Published3.RileyPolynomialSanity

open Matrix Polynomial Published2.RileyForm TwoBridgeGroupSanity
open FreeGroup (of)

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### Values -/

private theorem rileyPolynomial_eq (w : FreeGroup (Fin 2)) (μ : Rˣ) : rileyPolynomial w μ =
    wordMatrix (Units.map (C : R →+* R[X]).toMonoidHom μ) X w 0 0 +
      C (((μ⁻¹ : Rˣ) : R) - μ) * wordMatrix (Units.map (C : R →+* R[X]).toMonoidHom μ) X w 0 1 :=
  rfl

/-- The matrix of a word for the images of the parameters under a homomorphism of rings. -/
theorem map_wordMatrix (φ : R →+* S) (μ : Rˣ) (τ : R) (w : FreeGroup (Fin 2)) (i j : Fin 2) :
    φ (wordMatrix μ τ w i j) = wordMatrix (Units.map φ.toMonoidHom μ) (φ τ) w i j := by
  have h : (SpecialLinearGroup.map φ).comp (wordMatrix μ τ) =
      wordMatrix (Units.map φ.toMonoidHom μ) (φ τ) := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    rw [MonoidHom.comp_apply]
    apply Subtype.ext
    fin_cases k
    · refine (congrArg φ.mapMatrix (coe_wordMatrix_zero μ τ)).trans
        (Eq.trans ?_ (coe_wordMatrix_zero _ _).symm)
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · refine (congrArg φ.mapMatrix (coe_wordMatrix_one μ τ)).trans
        (Eq.trans ?_ (coe_wordMatrix_one _ _).symm)
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  exact congrArg (fun M : SpecialLinearGroup (Fin 2) S => M i j) (DFunLike.congr_fun h w)

/-- The value of the polynomial at `τ`. -/
theorem eval_rileyPolynomial (w : FreeGroup (Fin 2)) (μ : Rˣ) (τ : R) :
    (rileyPolynomial w μ).eval τ =
      wordMatrix μ τ w 0 0 + (((μ⁻¹ : Rˣ) : R) - μ) * wordMatrix μ τ w 0 1 := by
  have h := map_wordMatrix (evalRingHom τ) (Units.map (C : R →+* R[X]).toMonoidHom μ) X w
  have hμ : Units.map (evalRingHom τ).toMonoidHom (Units.map (C : R →+* R[X]).toMonoidHom μ) = μ :=
    Units.ext (eval_C)
  simp only [coe_evalRingHom, eval_X, hμ] at h
  rw [rileyPolynomial_eq, eval_add, eval_mul, eval_C, h, h]

/-! ### Representations -/

theorem turn_mul (v w : FreeGroup (Fin 2)) : turn (v * w) = turn w * turn v := by
  simp [turn]

theorem turn_inv (w : FreeGroup (Fin 2)) : turn w⁻¹ = (turn w)⁻¹ := by
  simp [turn]

/-- Reading a word from right to left with the letters exchanged transposes its matrix, up to the
factor `τ` off the diagonal. -/
theorem wordMatrix_turn (μ : Rˣ) (τ : R) (w : FreeGroup (Fin 2)) :
    wordMatrix μ τ (turn w) 0 0 = wordMatrix μ τ w 0 0 ∧
      wordMatrix μ τ (turn w) 1 1 = wordMatrix μ τ w 1 1 ∧
      wordMatrix μ τ (turn w) 1 0 = τ * wordMatrix μ τ w 0 1 ∧
      wordMatrix μ τ w 1 0 = τ * wordMatrix μ τ (turn w) 0 1 := by
  have h0 : ∀ i j, wordMatrix μ τ (of 0) i j = !![(μ : R), 1; 0, ↑μ⁻¹] i j := fun i j =>
    congrFun (congrFun (coe_wordMatrix_zero μ τ) i) j
  have h1 : ∀ i j, wordMatrix μ τ (of 1) i j = !![(μ : R), 0; τ, ↑μ⁻¹] i j := fun i j =>
    congrFun (congrFun (coe_wordMatrix_one μ τ) i) j
  have hof : ∀ i, wordMatrix μ τ (turn (of i)) 0 0 = wordMatrix μ τ (of i) 0 0 ∧
      wordMatrix μ τ (turn (of i)) 1 1 = wordMatrix μ τ (of i) 1 1 ∧
      wordMatrix μ τ (turn (of i)) 1 0 = τ * wordMatrix μ τ (of i) 0 1 ∧
      wordMatrix μ τ (of i) 1 0 = τ * wordMatrix μ τ (turn (of i)) 0 1 := by
    intro i
    fin_cases i <;> simp [turn, h0, h1]
  induction w using FreeGroup.induction_on with
  | C1 => simp [turn]
  | of i => exact hof i
  | inv_of i h =>
    obtain ⟨a, b, c, d⟩ := hof i
    rw [turn_inv, map_inv, map_inv]
    simp only [SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one]
    exact ⟨b, a, by rw [c, mul_neg], by rw [d, mul_neg]⟩
  | mul v w hv hw =>
    obtain ⟨a, b, c, d⟩ := hv
    obtain ⟨a', b', c', d'⟩ := hw
    rw [turn_mul, map_mul, map_mul]
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, a', b', c',
      d, d']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- If a word stays the same when it is read from right to left with the letters exchanged, then
`w a - b w` is the multiple of `a - b` by the value of the Riley polynomial. -/
theorem sub_eq_smul {w : FreeGroup (Fin 2)} (hw : turn w = w) (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ (w * of 0) : Matrix (Fin 2) (Fin 2) R) - wordMatrix μ τ (of 1 * w) =
      (rileyPolynomial w μ).eval τ • ((wordMatrix μ τ (of 0) : Matrix (Fin 2) (Fin 2) R) -
        wordMatrix μ τ (of 1)) := by
  have h := (wordMatrix_turn μ τ w).2.2.1
  rw [hw] at h
  rw [eval_rileyPolynomial, map_mul, map_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, coe_wordMatrix_zero, coe_wordMatrix_one,
    eta_fin_two (wordMatrix μ τ w).1, h, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- If a word stays the same when it is read from right to left with the letters exchanged, then
Riley's matrices satisfy the relation `w a = b w` exactly at the roots of the polynomial. -/
theorem relation_iff_isRoot {w : FreeGroup (Fin 2)} (hw : turn w = w) (μ : Rˣ) (τ : R) :
    TwoBridgeRelation w (wordMatrix μ τ (of 0)) (wordMatrix μ τ (of 1)) ↔
      (rileyPolynomial w μ).IsRoot τ := by
  have h1 : FreeGroup.lift ![wordMatrix μ τ (of 0), wordMatrix μ τ (of 1)] = wordMatrix μ τ := by
    ext i : 1
    fin_cases i <;> simp
  have h2 := sub_eq_smul hw μ τ
  rw [TwoBridgeRelation, h1, ← map_mul, ← map_mul, IsRoot.def]
  constructor
  · intro h3
    have h4 := congrFun (congrFun h2 0) 1
    rw [h3, sub_self, coe_wordMatrix_zero, coe_wordMatrix_one] at h4
    simpa using h4.symm
  · intro h3
    rw [h3, zero_smul, sub_eq_zero] at h2
    exact Subtype.ext h2

/-- For the word of a two-bridge knot, Riley's matrices satisfy the relation of the group exactly at
the roots of the Riley polynomial. -/
theorem twoBridgeRelation_iff_isRoot {p m : ℕ} (hp : Odd p) (hm : Odd m) (h : p.Coprime m) (μ : Rˣ)
    (τ : R) :
    TwoBridgeRelation (twoBridgeWord p m) (wordMatrix μ τ (of 0)) (wordMatrix μ τ (of 1)) ↔
      (rileyPolynomial (twoBridgeWord p m) μ).IsRoot τ :=
  relation_iff_isRoot (turn_twoBridgeWord hp hm h) μ τ

/-! ### Knots -/

/-- The Riley polynomial of the unknot is constant. -/
theorem rileyPolynomial_unknot (m : ℕ) (μ : Rˣ) : rileyPolynomial (twoBridgeWord 1 m) μ = 1 := by
  rw [twoBridgeWord_one, rileyPolynomial, map_one]
  simp

/-- The Riley polynomial `τ + μ² + μ⁻² - 1` of the trefoil. -/
theorem rileyPolynomial_trefoil (μ : Rˣ) :
    rileyPolynomial (twoBridgeWord 3 1) μ =
      X + C ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2 - 1) := by
  rw [twoBridgeWord_three_one, rileyPolynomial_eq, map_mul, SpecialLinearGroup.coe_mul,
    coe_wordMatrix_zero, coe_wordMatrix_one]
  have hμ : (C (μ : R)) * C ((μ⁻¹ : Rˣ) : R) = 1 := by rw [← C_mul, μ.mul_inv, C_1]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -hμ

/-- Over the field with seven elements, with `μ = 3` and `μ⁻¹ = 5`, the Riley polynomial `τ + 5` of
the trefoil has the value `5` at `0` and the root `2`. -/
theorem eval_rileyPolynomial_seven :
    (rileyPolynomial (of 0 * of 1) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)).eval 0 = 5 ∧
      (rileyPolynomial (of 0 * of 1) (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)).eval 2 = 0 := by
  rw [← twoBridgeWord_three_one, rileyPolynomial_trefoil]
  simp only [eval_add, eval_X, eval_C]
  decide

/-- The Riley polynomial of the figure-eight knot is the library's. -/
theorem rileyPolynomial_figureEight (μ : Rˣ) :
    rileyPolynomial (twoBridgeWord 5 3) μ = Published2.FigureEightGroup.rileyPolynomial μ := by
  rw [twoBridgeWord_five_three, rileyPolynomial_eq, Published2.FigureEightGroup.rileyPolynomial]
  simp only [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of, mul_fin_two]
  have hμ : (C (μ : R)) * C ((μ⁻¹ : Rˣ) : R) = 1 := by rw [← C_mul, μ.mul_inv, C_1]
  have h3 : (C 3 : R[X]) = 3 := map_ofNat C 3
  simp
  generalize C (μ : R) = m at *
  generalize C ((μ⁻¹ : Rˣ) : R) = n at *
  grind

/-! ### The formula of Le and Tran -/

/-- The word that is left when `i` letters are deleted at each end of the word of `b(p, m)`. -/
def innerWord (p m i : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.mk <| (List.range (p - 1 - 2 * i)).map fun j =>
    (if Even (i + j) then 0 else 1, decide (Even ((i + j + 1) * m / p)))

theorem innerWord_zero (p m : ℕ) : innerWord p m 0 = twoBridgeWord p m := by
  simp [innerWord, twoBridgeWord]

theorem innerWord_eq_mul {d m i : ℕ} (hm : Odd m) (h : (2 * d + 1).Coprime m) (hi : i < d) :
    ∃ s : Bool, innerWord (2 * d + 1) m i = FreeGroup.mk [(if Even i then 0 else 1, s)] *
      innerWord (2 * d + 1) m (i + 1) * FreeGroup.mk [(if Even i then 1 else 0, s)] := by
  refine ⟨decide (Even ((i + 1) * m / (2 * d + 1))), ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 * d + 1 - 1 - 2 * i = n + 1 + 1 := ⟨2 * (d - i - 1), by omega⟩
  have hn' : 2 * d + 1 - 1 - 2 * (i + 1) = n := by omega
  have h1 := even_div_iff hm h (Nat.succ_pos i) (by omega : i + 1 < 2 * d + 1)
  rw [innerWord, innerWord, hn, hn', List.range_succ, List.range_succ_eq_map, FreeGroup.mul_mk,
    FreeGroup.mul_mk]
  have h2 : i + (n + 1) + 1 = 2 * d + 1 - (i + 1) := by omega
  have h3 : Even (i + (n + 1)) ↔ ¬ Even i := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  have h4 : (if Even (i + (n + 1)) then (0 : Fin 2) else 1) = if Even i then 1 else 0 := by
    by_cases h5 : Even i <;> simp [h3, h5]
  rw [List.map_append, List.map_cons, List.map_cons, List.map_nil, h4, h2, decide_eq_decide.2 h1,
    List.map_map]
  congr 3
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  rw [show i + (j + 1) = i + 1 + j by ring]

/-- The value of the Riley polynomial of a word that begins with `a`, and of its analogue with the
letters exchanged for a word that begins with `b`. -/
private def value (μ : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) (i : ℕ) : R :=
  if Even i then M 0 0 + (((μ⁻¹ : Rˣ) : R) - μ) * M 0 1
  else M 1 1 + (μ - ((μ⁻¹ : Rˣ) : R)) * M 0 1

private theorem value_step (μ : Rˣ) (τ : R) (i : ℕ) (s : Bool) {v : FreeGroup (Fin 2)}
    (hv : wordMatrix μ τ v 1 0 = τ * wordMatrix μ τ v 0 1) {w : FreeGroup (Fin 2)}
    (hw : w = FreeGroup.mk [(if Even i then 0 else 1, s)] * v *
      FreeGroup.mk [(if Even i then 1 else 0, s)]) :
    wordMatrix μ τ w 1 0 = τ * wordMatrix μ τ w 0 1 ∧
      value μ (wordMatrix μ τ w) i =
        (wordMatrix μ τ w).1.trace - value μ (wordMatrix μ τ v) (i + 1) := by
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have e : ∀ k : Fin 2, FreeGroup.mk [(k, true)] = of k ∧ FreeGroup.mk [(k, false)] = (of k)⁻¹ :=
    fun k => ⟨rfl, rfl⟩
  have hM := eta_fin_two (wordMatrix μ τ v).1
  rw [hv] at hM
  subst hw
  generalize (wordMatrix μ τ v).1 0 0 = a at *
  generalize (wordMatrix μ τ v).1 0 1 = b at *
  generalize (wordMatrix μ τ v).1 1 1 = c at *
  generalize hm : (μ : R) = m at *
  generalize hn : ((μ⁻¹ : Rˣ) : R) = n at *
  by_cases hi : Even i <;> cases s <;>
    simp only [hi, if_true, if_false, (e _).1, (e _).2, map_mul, map_inv,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_wordMatrix_zero,
      coe_wordMatrix_one, adjugate_fin_two_of, hM, mul_fin_two, value, trace_fin_two,
      Nat.even_add_one, hm, hn, not_true_eq_false, not_false_eq_true] <;>
    simp <;> grind

private theorem value_innerWord {d m : ℕ} (hm : Odd m) (h : (2 * d + 1).Coprime m) (μ : Rˣ) (τ : R)
    {e i : ℕ} (hi : i + e = d) :
    wordMatrix μ τ (innerWord (2 * d + 1) m i) 1 0 =
        τ * wordMatrix μ τ (innerWord (2 * d + 1) m i) 0 1 ∧
      value μ (wordMatrix μ τ (innerWord (2 * d + 1) m i)) i =
        ∑ j ∈ Finset.range e,
          (-1) ^ j * (wordMatrix μ τ (innerWord (2 * d + 1) m (i + j))).1.trace + (-1) ^ e := by
  induction e generalizing i with
  | zero =>
    have h1 : innerWord (2 * d + 1) m i = 1 := by
      rw [innerWord, show 2 * d + 1 - 1 - 2 * i = 0 by omega]
      rfl
    rw [h1, map_one, value]
    simp
  | succ e ih =>
    obtain ⟨s, hs⟩ := innerWord_eq_mul hm h (by omega : i < d)
    obtain ⟨h1, h2⟩ := ih (by omega : i + 1 + e = d)
    obtain ⟨h3, h4⟩ := value_step μ τ i s h1 hs
    refine ⟨h3, ?_⟩
    have h5 : ∑ j ∈ Finset.range e, (-1) ^ (j + 1) *
        (wordMatrix μ τ (innerWord (2 * d + 1) m (i + (j + 1)))).1.trace =
        -∑ j ∈ Finset.range e, (-1) ^ j *
          (wordMatrix μ τ (innerWord (2 * d + 1) m (i + 1 + j))).1.trace := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i + (j + 1) = i + 1 + j by ring]
      ring
    rw [h4, h2, Finset.sum_range_succ', h5, pow_zero, one_mul, add_zero]
    ring

/-- **The formula of Le and Tran**: with `d = (p - 1) / 2`, the Riley polynomial of `b(p, m)` is the
alternating sum of the traces of the word and of the words that are left when equally many letters
are deleted at its two ends, ending with `(-1)^d` instead of the trace of the empty word. -/
theorem eval_rileyPolynomial_twoBridge {d m : ℕ} (hm : Odd m) (h : (2 * d + 1).Coprime m) (μ : Rˣ)
    (τ : R) :
    (rileyPolynomial (twoBridgeWord (2 * d + 1) m) μ).eval τ =
      ∑ i ∈ Finset.range d, (-1) ^ i * (wordMatrix μ τ (innerWord (2 * d + 1) m i)).1.trace +
        (-1) ^ d := by
  have h1 := (value_innerWord hm h μ τ (zero_add d)).2
  rw [innerWord_zero, value, if_pos Even.zero, ← eval_rileyPolynomial] at h1
  simpa only [zero_add] using h1

end Published3.RileyPolynomialSanity

import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagBimodule
import Mathlib.Algebra.DualNumber

open MvPolynomial Module

noncomputable section

namespace NStepFlag

/-- The sequence `(0, 1, 2)` (`sl_2`, `N = 2`). -/
abbrev seq012 : DimSeq 1 := ![0, 1, 2]

/-- The sequence `(0, 1, 3)` (`sl_2`, `N = 3`). -/
abbrev seq013 : DimSeq 1 := ![0, 1, 3]

/-- The sequence `(0, 1, 2, 3)` (`sl_3`, `N = 3`). -/
abbrev seq0123 : DimSeq 2 := ![0, 1, 2, 3]

/-- Evaluation of the variables at `0` on `H_k` for a dimension sequence `k` (the
augmentation `H_k → H⁰ = ℚ`). -/
def augZero {r : ℕ} (k : DimSeq r) (hk : IsValid k) : Cohomology k →+* ℚ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval 0) fun p hp => by
    rw [relations, if_pos hk] at hp
    refine (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval 0)) hp
    · rintro _ ⟨g, hg, rfl⟩
      have h1 : ∀ j, (blockChern k j).map (eval 0) = 1 := fun j => by
        simp only [eval_zero, blockChern, Polynomial.map_add, Polynomial.map_one,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, constantCoeff_X, map_zero,
          Polynomial.map_pow, Polynomial.map_X, zero_mul, Finset.sum_const_zero, add_zero]
      rw [SetLike.mem_coe, RingHom.mem_ker, ← Polynomial.coeff_map, Polynomial.map_prod,
        Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const_one, Polynomial.coeff_one,
        if_neg hg.ne']
    · rintro _ ⟨j, a, -, rfl⟩
      simp only [eval_zero, SetLike.mem_coe, RingHom.mem_ker, constantCoeff_X]

/-- `augZero` on a class is evaluation of a representative at `0`. -/
theorem augZero_mk {r : ℕ} (k : DimSeq r) (hk : IsValid k)
    (p : MvPolynomial (Fin (r + 1) × ℕ) ℚ) :
    augZero k hk (Ideal.Quotient.mk _ p) = MvPolynomial.eval 0 p :=
  rfl

/-- `+1 (0, 1, 2) = (0, 2, 2)`, `-1 (0, 1, 2) = (0, 0, 2)`, and `+1 (0, 2, 2) = ∅`
(`k_i = k_{i+1}`). -/
theorem shift_example :
    signedStep (1, 0) (some seq012) = some ![0, 2, 2] ∧
      signedStep (-1, 0) (some seq012) = some ![0, 0, 2] ∧
      signedStep (1, 0) (some (![0, 2, 2] : DimSeq 1)) = none := by
  decide

/-- The upper family is `x(+ik)_{i+1,α}` through `p₂*`: for `k = (0, 1, 3)`, `i = 1`, the label
`(2, 1)` is the generator `x(k^{+1})_{3,1}` of the block of `k^{+1} = (0, 1, 2, 3)` above `ξ`. -/
theorem canonicalGen_upper :
    canonicalGen seq013 0 (some (1, 1)) = gen (plusSeq seq013 0) 2 1 := by
  rw [canonicalGen, if_pos (by decide)]
  change forget (plusSeq seq013 0) (0 : Fin 2) ((signedStep (1, 0) (some seq013)).getD emptySeq)
    (fun _ j => by fin_cases j <;> rfl) (gen _ 1 1) = _
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [Ideal.Quotient.lift_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar,
    Fin.isValue, one_ne_zero, ↓reduceIte]
  rfl

/-- The lower family is `x(k)_{i,α}` through `p₁*`: for `k = (0, 1, 3)`, `i = 1`, the label
`(1, 1)` is the generator `x(k^{+1})_{1,1}`. -/
theorem canonicalGen_lower :
    canonicalGen seq013 0 (some (0, 1)) = gen (plusSeq seq013 0) 0 1 := by
  rw [canonicalGen, if_neg (by decide)]
  change forget (plusSeq seq013 0) (1 : Fin 2) seq013 (fun _ j => by fin_cases j <;> rfl)
    (gen _ 0 1) = _
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [Ideal.Quotient.lift_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar,
    Fin.isValue, zero_ne_one, ↓reduceIte]
  rfl

/-- `p₁* x(k)_{3,1} = x(k^{+1})_{4,1}` for `k = (0, 1, 2, 3)`. -/
theorem pullbackRight_shared :
    (twoStep (1, 0) (some seq0123)).2.2 (gen seq0123 2 1) = gen (plusSeq seq0123 0) 3 1 := by
  change forget (plusSeq seq0123 0) (1 : Fin 3) seq0123 (fun _ j => by fin_cases j <;> rfl)
    (gen _ 2 1) = _
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [Ideal.Quotient.lift_mk]
  simp +decide only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
    forgetVar, ↓reduceIte]
  rfl

/-- `p₂* x(+1k)_{3,1} = x(k^{+1})_{4,1}` for `k = (0, 1, 2, 3)`. -/
theorem pullbackLeft_shared :
    (twoStep (1, 0) (some seq0123)).2.1 (gen _ 2 1) = gen (plusSeq seq0123 0) 3 1 := by
  change forget (plusSeq seq0123 0) (0 : Fin 3) ((signedStep (1, 0) (some seq0123)).getD emptySeq)
    (fun _ j => by fin_cases j <;> rfl) (gen _ 2 1) = _
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [Ideal.Quotient.lift_mk]
  simp +decide only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
    forgetVar, ↓reduceIte]
  rfl

/-- The identified family: for `sl_3`, `k = (0, 1, 2, 3)`, `i = 1`, the canonical generator
`x(k)_{3,1}` (block `3 ≠ i, i + 1`) is also `p₂* x(+ik)_{3,1}`. -/
theorem canonicalGen_shared :
    canonicalGen seq0123 0 (some (2, 1)) =
      (twoStep (1, 0) (some seq0123)).2.1 (gen _ 2 1) := by
  rw [canonicalGen, if_neg (by decide), pullbackRight_shared, pullbackLeft_shared]

/-- The definition fails for elements when `k_{i+1} = k_i + 1`: for `k = (0, 1, 2)`, `i = 1`,
`ξ = p₁* x(k)_{2,1}`, because the block of `k^{+1} = (0, 1, 2, 2)` above `ξ` is empty. -/
theorem xi_eq_pullback_of_thin :
    canonicalGen seq012 0 none = (twoStep (1, 0) (some seq012)).2.2 (gen seq012 1 1) := by
  have hK1 : blockSize (plusSeq seq012 0) 1 = 1 := by decide
  have hK2 : blockSize (plusSeq seq012 0) 2 = 0 := by decide
  have hc : (blockChern (plusSeq seq012 0) 1 * blockChern (plusSeq seq012 0) 2).coeff 1 =
      X (1, 0) := by
    simp [blockChern, hK1, hK2, Polynomial.coeff_one]
  rw [canonicalGen]
  change xi seq012 0 = forget (plusSeq seq012 0) (1 : Fin 2) seq012
    (fun _ j => by fin_cases j <;> rfl) (gen _ 1 1)
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self, xi]
  rw [Ideal.Quotient.lift_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar,
    if_true, zero_add, Fin.isValue, Fin.castSucc_one, Fin.succ_one_eq_two]
  rw [hc]
  rfl

/-- It also fails for elements when `k_{i-1} = k_i`: for `k = (0, 0, 2)`, `i = 1`,
`ξ = p₂* x(+ik)_{1,1}`, because the block of `k^{+1} = (0, 0, 1, 2)` below `ξ` is empty. -/
theorem xi_eq_pullbackLeft_of_thin_low :
    canonicalGen (![0, 0, 2] : DimSeq 1) 0 none =
      (twoStep (1, 0) (some (![0, 0, 2] : DimSeq 1))).2.1 (gen _ 0 1) := by
  have hK0 : blockSize (plusSeq (![0, 0, 2] : DimSeq 1) 0) 0 = 0 := by decide
  have hK1 : blockSize (plusSeq (![0, 0, 2] : DimSeq 1) 0) 1 = 1 := by decide
  have hc : (blockChern (plusSeq (![0, 0, 2] : DimSeq 1) 0) 0 *
      blockChern (plusSeq (![0, 0, 2] : DimSeq 1) 0) 1).coeff 1 = X (1, 0) := by
    simp [blockChern, hK0, hK1, Polynomial.coeff_one]
  rw [canonicalGen]
  change xi _ 0 = forget (plusSeq (![0, 0, 2] : DimSeq 1) 0) (0 : Fin 2)
    ((signedStep (1, 0) (some (![0, 0, 2] : DimSeq 1))).getD emptySeq)
    (fun _ j => by fin_cases j <;> rfl) (gen _ 0 1)
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self, xi]
  rw [Ideal.Quotient.lift_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar,
    if_true, Fin.isValue]
  exact congrArg _ hc.symm

section PositiveHalf

open TrivSqZeroExt

/-- The weights `(1, 2, -3)` of the three degree-`2` variables of `H_{k^{+1}}`,
`k = (0, 1, 3)`; they sum to `0`. -/
def dualWeight : Fin 3 → ℚ := ![1, 2, -3]

/-- The value `x_{j,0} ↦ w_j ε`, `x_{j,a} ↦ 0` (`a > 0`) in the dual numbers `ℚ[ε]`. -/
def dualVal (v : Fin 3 × ℕ) : DualNumber ℚ := if v.2 = 0 then inr (dualWeight v.1) else 0

/-- Evaluation of the Borel variables by `dualVal`. -/
def dualEval : MvPolynomial (Fin 3 × ℕ) ℚ →+* DualNumber ℚ := (aeval dualVal).toRingHom

/-- `(1 + a t)(1 + b t) = 1 + (a + b) t` when `a b = 0`. -/
theorem one_add_C_mul_X_mul {R : Type*} [CommRing R] {a b : R} (h : a * b = 0) :
    (1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X) =
      1 + Polynomial.C (a + b) * Polynomial.X := by
  have h' : Polynomial.C a * Polynomial.C b = 0 := by rw [← Polynomial.C_mul, h, map_zero]
  rw [Polynomial.C_add]
  linear_combination Polynomial.X ^ 2 * h'

/-- Every block of `k^{+1} = (0, 1, 2, 3)`, `k = (0, 1, 3)`, has size `1`. -/
theorem blockSize_plusSeq013 (b : Fin 3) : blockSize (plusSeq seq013 0) b = 1 := by
  fin_cases b <;> decide

/-- `dualEval` sends the Chern polynomial of block `b` of `k^{+1}` to `1 + w_b ε t`. -/
theorem map_blockChern_plusSeq013 (b : Fin 3) :
    (blockChern (plusSeq seq013 0) b).map dualEval =
      1 + Polynomial.C (inr (dualWeight b)) * Polynomial.X := by
  rw [blockChern, blockSize_plusSeq013, Finset.sum_range_one, pow_one, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  simp [dualEval, dualVal]

/-- `dualEval` kills `I_{k^{+1}}`, so it descends to `H_{k^{+1}} → ℚ[ε]`. -/
def dualEvalH : Cohomology (plusSeq seq013 0) →+* DualNumber ℚ :=
  Ideal.Quotient.lift _ dualEval fun p hp => by
    rw [relations, if_pos (by decide)] at hp
    refine (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker dualEval) hp
    · rintro _ ⟨g, hg, rfl⟩
      have h1 : (∏ j, blockChern (plusSeq seq013 0) j).map dualEval = 1 := by
        rw [Polynomial.map_prod, Fin.prod_univ_three, map_blockChern_plusSeq013,
          map_blockChern_plusSeq013, map_blockChern_plusSeq013,
          one_add_C_mul_X_mul (inr_mul_inr _ _ _),
          one_add_C_mul_X_mul (by rw [← inr_add]; exact inr_mul_inr _ _ _)]
        rw [← inr_add, ← inr_add, show dualWeight 0 + dualWeight 1 + dualWeight 2 = 0 by
          simp [dualWeight]; norm_num, inr_zero, map_zero, zero_mul, add_zero]
      rw [SetLike.mem_coe, RingHom.mem_ker, ← Polynomial.coeff_map, h1, Polynomial.coeff_one,
        if_neg hg.ne']
    · rintro _ ⟨j, a, hja, rfl⟩
      rw [blockSize_plusSeq013] at hja
      simp [dualEval, dualVal, show a ≠ 0 by omega]

theorem dualEvalH_mk (p : MvPolynomial (Fin 3 × ℕ) ℚ) :
    dualEvalH (Ideal.Quotient.mk _ p) = dualEval p :=
  rfl

/-- `dualEvalH` of a pulled-back generator `x_{j,a+1}` is `dualEval` of its image
variable. -/
theorem dualEvalH_forget (c : Fin 2) (k : DimSeq 1)
    (hk : IsValid (plusSeq seq013 0) → ∀ j, k j = plusSeq seq013 0 (c.succ.castSucc.succAbove j))
    (j : Fin 2) (a : ℕ) :
    dualEvalH (forget (plusSeq seq013 0) c k hk (gen k j (a + 1))) =
      dualEval (forgetVar (plusSeq seq013 0) c (j, a)) := by
  simp only [forget, gen, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [Ideal.Quotient.lift_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
  rfl

theorem dualEval_merged (c : Fin 2) (a : ℕ) :
    dualEval ((blockChern (plusSeq seq013 0) c.castSucc *
      blockChern (plusSeq seq013 0) c.succ).coeff (a + 1)) =
      if a = 0 then inr (dualWeight c.castSucc + dualWeight c.succ) else 0 := by
  rw [← Polynomial.coeff_map, Polynomial.map_mul, map_blockChern_plusSeq013,
    map_blockChern_plusSeq013, one_add_C_mul_X_mul (inr_mul_inr _ _ _), ← inr_add]
  rcases a with _ | a <;> simp [Polynomial.coeff_one]

/-- `dualEval` of a variable. -/
theorem dualEval_X (v : Fin 3 × ℕ) : dualEval (X v) = dualVal v :=
  aeval_X _ _

/-- `inr 2 ≠ if a = 0 then inr w else 0` in `ℚ[ε]` for `w ≠ 2`. -/
theorem inr_two_ne_ite (a : ℕ) {w : ℚ} (hw : w ≠ 2) :
    (inr 2 : DualNumber ℚ) ≠ if a = 0 then inr w else 0 := by
  split_ifs
  · exact inr_injective.ne (Ne.symm hw)
  · rw [← inr_zero]
    exact inr_injective.ne two_ne_zero

/-- The positive half of the statement: for `k = (0, 1, 3)`, `i = 1` (`k_{i-1} < k_i`,
`k_i + 2 ≤ k_{i+1}`), `ξ` is not `p₁*` of any generator of `H_k` and not `p₂*` of any
generator of `H_{+ik}`. -/
theorem xi_ne_pullback :
    ∀ j α, canonicalGen seq013 0 none ≠ (twoStep (1, 0) (some seq013)).2.2 (gen seq013 j α) ∧
      canonicalGen seq013 0 none ≠ (twoStep (1, 0) (some seq013)).2.1 (gen _ j α) := by
  have hxi : dualEvalH (canonicalGen seq013 0 none) = inr 2 := by
    simp only [canonicalGen, xi]
    rw [dualEvalH_mk, dualEval_X]
    rfl
  have hne : ∀ x y, dualEvalH x ≠ dualEvalH y → x ≠ y := fun x y h e => h (congrArg _ e)
  intro j α
  rcases α with _ | a
  · simp only [gen, ↓reduceIte, map_one]
    refine ⟨hne _ _ ?_, hne _ _ ?_⟩ <;>
    · intro h
      simpa [hxi] using congrArg fst (h.trans (map_one dualEvalH))
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · constructor
    · apply hne
      change _ ≠ dualEvalH (forget (plusSeq seq013 0) (1 : Fin 2) seq013
        (fun _ j => by fin_cases j <;> rfl) (gen _ 0 (a + 1)))
      rw [hxi, dualEvalH_forget, forgetVar, if_neg (show (0 : Fin 2) ≠ 1 by decide),
        show (Fin.castSucc 1 : Fin 3).succAbove 0 = 0 from rfl, dualEval_X]
      exact inr_two_ne_ite a (by simp [dualWeight])
    · apply hne
      change _ ≠ dualEvalH (forget (plusSeq seq013 0) (0 : Fin 2)
        ((signedStep (1, 0) (some seq013)).getD emptySeq)
        (fun _ j => by fin_cases j <;> rfl) (gen _ 0 (a + 1)))
      rw [hxi, dualEvalH_forget, forgetVar, if_pos rfl, dualEval_merged]
      exact inr_two_ne_ite a (by simp [dualWeight])
  · constructor
    · apply hne
      change _ ≠ dualEvalH (forget (plusSeq seq013 0) (1 : Fin 2) seq013
        (fun _ j => by fin_cases j <;> rfl) (gen _ 1 (a + 1)))
      rw [hxi, dualEvalH_forget, forgetVar, if_pos rfl, dualEval_merged]
      exact inr_two_ne_ite a (by simp [dualWeight])
    · apply hne
      change _ ≠ dualEvalH (forget (plusSeq seq013 0) (0 : Fin 2)
        ((signedStep (1, 0) (some seq013)).getD emptySeq)
        (fun _ j => by fin_cases j <;> rfl) (gen _ 1 (a + 1)))
      rw [hxi, dualEvalH_forget, forgetVar, if_neg (show (1 : Fin 2) ≠ 0 by decide),
        show (Fin.castSucc 0 : Fin 3).succAbove 1 = 2 from rfl, dualEval_X]
      exact inr_two_ne_ite a (by simp [dualWeight]; norm_num)

end PositiveHalf

/-- Labels: for `k = (0, 1, 3)`, `i = 1`, `x(+ik)_{2,1}` is canonical but `x(+ik)_{2,2}` is not
(the block `2` of `+1 k = (0, 2, 3)` has size `k₂ - k₁ - 1 = 1`). -/
theorem canonicalIndex_upper_range :
    some (1, 1) ∈ canonicalIndex seq013 0 ∧ some (1, 2) ∉ canonicalIndex seq013 0 := by
  refine ⟨fun j α h => ?_, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    decide
  · have := (h 1 2 rfl).2
    revert this
    decide

/-- The degree-`0` classes `x_{j,0} = 1` are not canonical generators: `1 ∉` the canonical
generators of `H_{k^{+1}}`, `k = (0, 1, 2)` (all of them lie in positive degree). -/
theorem one_not_mem_canonicalGenerators :
    (1 : Cohomology (plusSeq seq012 0)) ∉ canonicalGenerators seq012 0 := by
  have hK : IsValid (plusSeq seq012 0) := by decide
  rintro ⟨o, ho, h1⟩
  have h0 : augZero _ hK (canonicalGen seq012 0 o) = 0 := by
    rcases o with _ | ⟨j, α⟩
    · simp only [canonicalGen, xi]
      rw [augZero_mk]
      simp
    · obtain ⟨hα, hle⟩ := ho j α rfl
      fin_cases j
      · rw [canonicalGen, if_neg (by decide)]
        change augZero _ hK (forget (plusSeq seq012 0) (1 : Fin 2) seq012
          (fun _ j => by fin_cases j <;> rfl) (gen _ 0 α)) = 0
        simp only [forget, gen, hα.ne', ↓reduceIte]
        rw [Ideal.Quotient.lift_mk]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          forgetVar]
        rw [augZero_mk]
        simp
      · simp [blockSize, seq012] at hle
        omega
  rw [h1] at h0
  exact one_ne_zero ((map_one (augZero _ hK)).symm.trans h0)

/-- Two lines in a finite-dimensional space meet in `0` iff they are different. -/
theorem lines_inf_eq_bot_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A B : Submodule ℂ V} (hA : finrank ℂ A = 1) (hB : finrank ℂ B = 1) :
    A ⊓ B = ⊥ ↔ A ≠ B := by
  constructor
  · rintro h rfl
    rw [inf_idem] at h
    rw [h, finrank_bot] at hA
    exact zero_ne_one hA
  · intro hne
    by_contra h
    have hpos : 0 < finrank ℂ ↥(A ⊓ B) :=
      Nat.pos_of_ne_zero fun h0 => h (Submodule.finrank_eq_zero.1 h0)
    have hle : finrank ℂ ↥(A ⊓ B) ≤ 1 := (Submodule.finrank_mono inf_le_left).trans hA.le
    have eA : A ⊓ B = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    have eB : A ⊓ B = B := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    exact hne (eA.symm.trans eB)

/-- For `n = (1, 1)` in `ℂ²` (`X(n) = X(s₁ n) = ℙ¹`), `Y` is the complement of the diagonal:
`(F, F') ∈ Y` iff the lines `F₁` and `F'₁` are different. -/
theorem swapCorrespondence_lines
    (F : Component 2 (Fin.partialSum (![1, 1] : Fin 2 → ℕ)))
    (F' : Component 2 (Fin.partialSum (Fin.swapAdjacent (![1, 1] : Fin 2 → ℕ) 0))) :
    (F, F') ∈ swapCorrespondence 2 ![1, 1] 0 ↔ (F.1 1).1 ≠ (F'.1 1).1 := by
  have hA : finrank ℂ (F.1 1).1 = 1 := (finrank_eq_of_rank_eq (F.1 1).2).trans (by decide)
  have hB : finrank ℂ (F'.1 1).1 = 1 := (finrank_eq_of_rank_eq (F'.1 1).2).trans (by decide)
  show ((∀ j, j ≠ 1 → (F.1 j).1 = (F'.1 j).1) ∧ (F.1 1).1 ⊓ (F'.1 1).1 = (F.1 0).1) ↔ _
  rw [F.2.2.1, ← lines_inf_eq_bot_iff hA hB]
  refine ⟨And.right, fun h => ⟨fun j hj => ?_, h⟩⟩
  fin_cases j
  · exact F.2.2.1.trans F'.2.2.1.symm
  · exact absurd rfl hj
  · exact F.2.2.2.trans F'.2.2.2.symm

/-- For `n = (1, 1, 1)` in `ℂ³`, `i = 1`: on `Y`, `L₁ + L'₁ = L₂` (general position makes the two
lines span the common next term). -/
theorem swapCorrespondence_sup
    (F : Component 3 (Fin.partialSum (![1, 1, 1] : Fin 3 → ℕ)))
    (F' : Component 3 (Fin.partialSum (Fin.swapAdjacent (![1, 1, 1] : Fin 3 → ℕ) 0)))
    (h : (F, F') ∈ swapCorrespondence 3 ![1, 1, 1] 0) :
    (F.1 1).1 ⊔ (F'.1 1).1 = (F.1 2).1 := by
  obtain ⟨hagree, hinf⟩ := h
  have h2 : (F.1 2).1 = (F'.1 2).1 := hagree 2 (by decide)
  change (F.1 1).1 ⊓ (F'.1 1).1 = (F.1 0).1 at hinf
  rw [F.2.2.1] at hinf
  have m1 : (F.1 1).1 ≤ (F.1 2).1 := F.2.1 1
  have m1' : (F'.1 1).1 ≤ (F'.1 2).1 := F'.2.1 1
  have hA : finrank ℂ (F.1 1).1 = 1 := (finrank_eq_of_rank_eq (F.1 1).2).trans (by decide)
  have hB : finrank ℂ (F'.1 1).1 = 1 := (finrank_eq_of_rank_eq (F'.1 1).2).trans (by decide)
  have hC : finrank ℂ (F.1 2).1 = 2 := (finrank_eq_of_rank_eq (F.1 2).2).trans (by decide)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (F.1 1).1 (F'.1 1).1
  rw [hinf, finrank_bot, hA, hB] at hs
  exact Submodule.eq_of_le_of_finrank_eq (sup_le m1 (m1'.trans h2.ge)) (by omega)

/-- Degenerate case: if `Σ n_j ≠ N` then `Y = ∅`, since no flag of `ℂ^N` has the partial sums of
`n` as dimensions. -/
theorem swapCorrespondence_eq_empty {r : ℕ} (N : ℕ) (n : Fin (r + 1) → ℕ) (i : Fin r)
    (h : ∑ j, n j ≠ N) : swapCorrespondence N n i = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p _ => h ?_
  have h1 := finrank_eq_of_rank_eq (p.1.1 (Fin.last _)).2
  rw [p.1.2.2.2, finrank_top, Module.finrank_fin_fun] at h1
  rw [h1]
  rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (List.length_ofFn ..).le, List.sum_ofFn]

/-- `k^{+i}` (Khovanov–Lauda III, §5.1.1): `plusSeq k i` is `k` with the extra step `k_i + 1`
inserted strictly between the steps `k_i` and `k_{i+1}` (our indices `i + 1` and `i + 2`), for
every `k`. For `k = (0, 1, 3)`, `k^{+1} = (0, 1, 2, 3)` is a dimension sequence; for
`k = (0, 2, 2)` (`k_1 = k_2`) it is not, the source's `k^{+1} = ∅`. And
`k^{-1} = (-1 k)^{+1} = (0, 0, 1, 3)` for `k = (0, 1, 3)`, the step `k_1 - 1` inserted below `k_1`.
Catalogue: qt-con-sequences-k-i-and-k-i-from-subspace-insertion-at-index-i. -/
theorem plusSeq_agreement :
    (∀ {r : ℕ} (k : DimSeq r) (i : Fin r),
      plusSeq k i = Fin.insertNth i.succ.succ.castSucc (k i.succ.castSucc + 1) k) ∧
    plusSeq seq013 0 = ![0, 1, 2, 3] ∧ IsValid (plusSeq seq013 0) ∧
    ¬ IsValid (plusSeq (![0, 2, 2] : DimSeq 1) 0) ∧
    plusSeq ((signedStep (-1, 0) (some seq013)).getD emptySeq) 0 = ![0, 0, 1, 3] := by
  refine ⟨fun {r} k i => ?_, by decide, by decide, by decide, by decide⟩
  have hv : ∀ (q : Fin (r + 3)) (x : Fin (r + 2)), ((q.succAbove x : Fin (r + 3)) : ℕ) =
      if (x : ℕ) < q then (x : ℕ) else (x : ℕ) + 1 := fun q x => by
    unfold Fin.succAbove
    split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castSucc, not_true_eq_false,
      not_false_eq_true, not_lt, Fin.val_succ]
  have hval : ∀ (u : Fin (r + 3)) (j : Fin (r + 2)),
      (j : ℕ) = (if (u : ℕ) ≤ i + 1 then (u : ℕ) else u - 1) →
        plusSeq k i u = k j + if (u : ℕ) = i + 2 then 1 else 0 := fun u j h => by
    simp only [plusSeq]; congr 2; exact Fin.ext h.symm
  funext u
  rcases Fin.eq_self_or_eq_succAbove i.succ.succ.castSucc u with rfl | ⟨m, rfl⟩
  · rw [Fin.insertNth_apply_same, hval _ i.succ.castSucc (by
      simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)]
    simp only [Fin.val_castSucc, Fin.val_succ, if_true]
  · have hm := hv i.succ.succ.castSucc m
    simp only [Fin.val_castSucc, Fin.val_succ] at hm
    rw [Fin.insertNth_apply_succAbove, hval _ m (by rw [hm]; split_ifs <;> omega), hm]
    split_ifs <;> omega

/-- `±i k` and `H_{±ik}` (Khovanov–Lauda III, §5.1): for a dimension sequence `k`,
`+i k = signedStep (1, i) (some k)` raises `k_i` by one when `k_i + 1 ≤ k_{i+1}` and is `∅`
(`none`) exactly when `k_i = k_{i+1}`; `-i k = signedStep (-1, i) (some k)` lowers `k_i` by one
when `k_{i-1} + 1 ≤ k_i` and is `∅` exactly when `k_{i-1} = k_i`; and `H_∅ = RingOf none = 0`.
Catalogue: qt-con-the-shift-operations-i-k-i-k-and-the-cohomology-rings-h-ik-h. -/
theorem signedStep_agreement {r : ℕ} (k : DimSeq r) (i : Fin r) (hk : IsValid k) :
    (signedStep (1, i) (some k) = if k i.succ.castSucc + 1 ≤ k i.succ.succ then
        some (Function.update k i.succ.castSucc (k i.succ.castSucc + 1)) else none) ∧
    (signedStep (1, i) (some k) = none ↔ k i.succ.castSucc = k i.succ.succ) ∧
    (signedStep (-1, i) (some k) = if k i.castSucc.castSucc + 1 ≤ k i.succ.castSucc then
        some (Function.update k i.succ.castSucc (k i.succ.castSucc - 1)) else none) ∧
    (signedStep (-1, i) (some k) = none ↔ k i.castSucc.castSucc = k i.succ.castSucc) ∧
    Subsingleton (RingOf (none : Option (DimSeq r))) := by
  have h1 := hk.2 i.succ
  have h2 := hk.2 i.castSucc
  have e : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
  rw [e] at h2
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [signedStep, Option.bind, if_true]
    split_ifs <;> (try rfl) <;> omega
  · simp only [signedStep, Option.bind, if_true]
    split_ifs <;> simp only [false_iff, true_iff] <;> omega
  · simp only [signedStep, Option.bind, hne, if_false]
    split_ifs <;> (try rfl) <;> omega
  · simp only [signedStep, Option.bind, hne, if_false]
    split_ifs <;> simp only [false_iff, true_iff] <;> omega
  · refine Ideal.Quotient.subsingleton_iff.2 ?_
    rw [relations, if_neg]
    exact fun h => one_ne_zero h.1

/-- The forgetful pullbacks `p₁*`, `p₂*` against (5.15)/(5.16) (Khovanov–Lauda III, §5.1.1):
`forget K c k` fixes every generator `x(k)_{j,α}` of a block `j` other than the merged one (as
`x(K)_{j',α}`, `j'` the same block of `K`), for all `K`, `c`, `j`, `α`. On the merged block it is
the Whitney sum: for `k = (0, 1, 3)`, `i = 1`, `K = k^{+1} = (0, 1, 2, 3)`,
`p₁* x(k)_{2,1} = ξ + x(K)_{3,1}` and `p₂* x(+1k)_{1,1} = x(K)_{1,1} + ξ`.
Catalogue: qt-con-h-i-k-hk-bimodule-structure-on-h-k-i-via-forgetful-maps. -/
theorem forget_agreement :
    (∀ {r : ℕ} (K : DimSeq (r + 1)) (c : Fin (r + 1)) (k : DimSeq r)
      (hk : IsValid K → ∀ j, k j = K (c.succ.castSucc.succAbove j))
      (j : Fin (r + 1)) (α : ℕ),
      j ≠ c → forget K c k hk (gen k j α) = gen K (c.castSucc.succAbove j) α) ∧
    forget (plusSeq seq013 0) 1 seq013 (fun _ j => by fin_cases j <;> rfl) (gen seq013 1 1) =
      xi seq013 0 + gen (plusSeq seq013 0) 2 1 ∧
    forget (plusSeq seq013 0) 0 ((signedStep (1, 0) (some seq013)).getD emptySeq)
      (fun _ j => by fin_cases j <;> rfl) (gen _ 0 1) =
      gen (plusSeq seq013 0) 0 1 + xi seq013 0 := by
  have hc : ∀ c : Fin 2, (blockChern (plusSeq seq013 0) c.castSucc *
      blockChern (plusSeq seq013 0) c.succ).coeff 1 = X (c.castSucc, 0) + X (c.succ, 0) := by
    intro c
    rw [blockChern, blockChern, blockSize_plusSeq013, blockSize_plusSeq013]
    simp only [Finset.sum_range_one, zero_add, pow_one]
    have e : ∀ a b : MvPolynomial (Fin 3 × ℕ) ℚ,
        (1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X) =
          1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X +
            Polynomial.C (a * b) * Polynomial.X ^ 2 := fun a b => by
      rw [Polynomial.C_mul]; ring
    rw [e]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    simp
  refine ⟨fun {r} K c k hk j α hj => ?_, ?_, ?_⟩
  · rcases α with _ | a
    · simp only [gen, ↓reduceIte, map_one]
    · simp only [forget, gen, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Ideal.Quotient.lift_mk]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        forgetVar, if_neg hj]
  · simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self, xi]
    rw [Ideal.Quotient.lift_mk]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      forgetVar, if_true]
    rw [hc 1, map_add]
    rfl
  · simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self, xi]
    rw [Ideal.Quotient.lift_mk]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      forgetVar, if_true]
    rw [hc 0, map_add]
    rfl

end NStepFlag

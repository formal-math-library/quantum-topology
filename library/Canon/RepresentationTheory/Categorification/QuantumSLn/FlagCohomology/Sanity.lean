import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagCohomology

open MvPolynomial
open scoped TensorProduct

noncomputable section

namespace NStepFlag

/-- The sequence `k = (0, 1, 2)` (`sl_2`, `N = 2`). -/
abbrev k012 : DimSeq 1 := ![0, 1, 2]

/-- Evaluation at `0` on `H_k` for a dimension sequence `k`. -/
def aug {r : ℕ} (k : DimSeq r) (hk : IsValid k) : Cohomology k →+* ℚ :=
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

/-- The weight of `k = (0, 1, 3, 4, 7)` is `λ = (-1, 1, -2)`. -/
theorem weight_example : weight (![0, 1, 3, 4, 7] : DimSeq 3) = ![-1, 1, -2] := by decide

/-- For `sl_2`, `λ(0, a, N) = 2a - N`, the weight of `Gr(a, N)` in the `sl_2` module. -/
theorem weight_slTwo (N a : ℕ) : weight (![0, a, N] : DimSeq 1) 0 = Grassmannian.weight N a := by
  show -((N : ℕ) : ℤ) + 2 * ((a : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 2 * (a : ℤ) - (N : ℤ)
  push_cast
  ring

/-- `λ(+3 k) - λ(k) = 3_X = (0, -1, 2)` for `k = (0, 1, 3, 4, 7)`. -/
theorem weight_plus :
    weight (![0, 1, 3, 5, 7] : DimSeq 3) - weight ![0, 1, 3, 4, 7] = ![0, -1, 2] := by
  decide

/-- `+3 (0, 1, 3, 4, 7) = (0, 1, 3, 5, 7)` (the source's example `+3 k`). -/
theorem signedAction_example :
    signedAction [(1, 2)] (![0, 1, 3, 4, 7] : DimSeq 3) = some ![0, 1, 3, 5, 7] := by decide

/-- Undefined steps give `∅`: `-1 (0, 0, 2) = ∅` and `+1 (0, 2, 2) = ∅`. -/
theorem signedAction_empty :
    signedAction [(-1, 0)] (![0, 0, 2] : DimSeq 1) = none ∧
      signedAction [(1, 0)] (![0, 2, 2] : DimSeq 1) = none := by decide

/-- Letters act from the right: `(+1)(-1) (0, 0, 2) = ∅` but `(-1)(+1) (0, 0, 2) = (0, 0, 2)`. -/
theorem signedAction_from_right :
    signedAction [(1, 0), (-1, 0)] (![0, 0, 2] : DimSeq 1) = none ∧
      signedAction [(-1, 0), (1, 0)] (![0, 0, 2] : DimSeq 1) = some ![0, 0, 2] := by decide

/-- `λ(+i k) = λ(k) + i_X`, with `i_X` the library's `weightX` of the one-letter signed
sequence `+i` for the `sl_{r+1}` root datum (stated entrywise). -/
theorem weight_signedAction_plus {r : ℕ} (k k' : DimSeq r) (i : Fin r)
    (h : signedAction [(1, i)] k = some k') (a : Fin r) :
    weight k' a =
      weight k a + (QuantumGroup.slRootDatum (r + 1)).weightX [((1 : ℤˣ), i)] a := by
  simp only [signedAction, List.foldr_cons, List.foldr_nil, signedStep, Option.bind_some,
    ↓reduceIte] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  set f : ℕ → ℕ := fun n => if h : n < r + 2 then k ⟨n, h⟩ else 0 with hf
  have hk : ∀ x : Fin (r + 2), k x = f x := fun x => by
    simp only [hf, x.isLt, ↓reduceDIte]
  simp only [weight, Function.update_apply, hk, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc,
    Matrix.RootDatum.weightX, QuantumGroup.slRootDatum, QuantumGroup.cartanOfGram,
    CartanMatrix.A, Matrix.of_apply, Matrix.transpose_apply, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Units.val_one, one_smul, Pi.add_apply]
  clear_value f
  clear hk hf h
  have e1 : (a : ℕ) + 1 + 1 = i + 1 → f (a + 1 + 1) = f (i + 1) := fun e => by rw [e]
  have e2 : (a : ℕ) + 1 = i + 1 → f (a + 1) = f (i + 1) := fun e => by rw [e]
  have e3 : (a : ℕ) = i + 1 → f a = f (i + 1) := fun e => by rw [e]
  split_ifs <;> simp only [Pi.zero_apply, add_zero] <;> omega

/-- `H_∅ = 0`. -/
theorem cohomology_empty : Subsingleton (Cohomology (emptySeq : DimSeq 1)) := by
  have h : (1 : Cohomology (emptySeq : DimSeq 1)) = 0 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, relations,
      if_neg (by simp only [not_and, emptySeq, one_ne_zero, Nat.reduceAdd, Std.le_refl,
                   implies_true, not_true_eq_false, imp_self])]
    exact Submodule.mem_top
  exact ⟨fun a b => by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero]⟩

/-- `H_{(0,1,2)} = H*(ℙ¹)` is not the zero ring. -/
theorem cohomology_nontrivial : Nontrivial (Cohomology k012) :=
  (aug k012 (by decide)).domain_nontrivial

/-- Relation (5.7) at `α = 0`: `x_{1,0} · x̄_{1,0} = 1`. -/
theorem gen_mul_dualGen_zero : gen k012 0 0 * dualGen k012 0 0 = 1 := by
  simp only [gen, ↓reduceIte, dualGen, Nat.reduceAdd, Fin.isValue, blockChern,
    Polynomial.coeff_zero_prod, Polynomial.coeff_add, Polynomial.coeff_one_zero,
    Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_pow, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_zero,
    Finset.sum_const_zero, add_zero, Finset.prod_const_one, map_one, mul_one]

/-- Relation (5.7) at `α = 1`: `x_{1,1} + x̄_{1,1} = 0` in `H_{(0,1,2)}`. -/
theorem gen_add_dualGen_one : gen k012 0 1 + dualGen k012 0 1 = 0 := by
  have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hs0 : blockSize k012 0 = 1 := rfl
  have hs1 : blockSize k012 1 = 1 := rfl
  simp only [gen, dualGen, he, Finset.prod_singleton, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [← map_add, Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
  refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
  simp only [Nat.reduceAdd, Fin.isValue, blockChern, hs1, Finset.range_one, Finset.sum_singleton,
    zero_add, pow_one, Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, ↓reduceIte,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_one, mul_one, Finset.HasAntidiagonal.antidiagonal_zero,
    Polynomial.coeff_C_succ, zero_mul, Finset.sum_const_zero, add_zero, Fin.prod_univ_two, hs0,
    Polynomial.coeff_X_zero, mul_zero, one_mul, Nat.add_eq_zero_iff, and_false]
  exact add_comm _ _

/-- Generators beyond the block size vanish: `x_{1,2} = 0` in `H_{(0,1,2)}`. -/
theorem gen_vanish : gen k012 0 2 = 0 := by
  show Ideal.Quotient.mk _ (X (0, 1)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, 1, le_rfl, rfl⟩)

/-- A plain bubble `(j, α)` evaluates to the generator `x(k)_{j,α}`. -/
theorem bubbleEval_plain {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) (α : ℕ) :
    bubbleEval k (X (j, α, false)) = gen k j α := by
  simp only [bubbleEval, aeval_X, Bool.false_eq_true, ↓reduceIte]

/-- A dual bubble `(j, α)` evaluates to the dual generator `x̄(k)_{j,α}`. -/
theorem bubbleEval_dual {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) (α : ℕ) :
    bubbleEval k (X (j, α, true)) = dualGen k j α := by
  simp only [bubbleEval, aeval_X, ↓reduceIte]

/-- (5.21) at `α = 1` for `k = (0, 1, 2)`, block 1, through the bubble calculus:
`Σ_{f ≤ 1} x_{1,f} x̄_{1,1-f} = 0`. -/
theorem bubbleEval_sum_one :
    bubbleEval k012 (∑ f ∈ Finset.range 2, X (0, f, false) * X (0, 1 - f, true)) = 0 := by
  have hd : dualGen k012 0 0 = 1 := by
    simpa only [gen, ↓reduceIte, one_mul] using gen_mul_dualGen_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
    bubbleEval_plain, bubbleEval_dual, Nat.sub_zero, Nat.sub_self, hd, mul_one]
  rw [show gen k012 0 0 = 1 from if_pos rfl, one_mul, add_comm]
  exact gen_add_dualGen_one

/-- `H_k^{-1}` for `k = (0, 1, 2)` is `H_{(0,0,1,2)} ≠ 0`. -/
theorem iterated_minus_nontrivial : Nontrivial (iterated k012 [(-1, 0)]).1 := by
  show Nontrivial (Cohomology (plusSeq ((signedStep (-1, 0) (some k012)).getD emptySeq) 0))
  exact (aug _ (by decide)).domain_nontrivial

/-- `H_k^{+1} = H_{(0,1,2,2)}` for `k = (0, 1, 2)` is not the zero ring. -/
theorem twoStep_plus_nontrivial : Nontrivial (twoStep (1, 0) (some k012)).1 := by
  show Nontrivial (Cohomology (plusSeq k012 0))
  exact (aug _ (by decide)).domain_nontrivial

/-- `H^{+1}_k = 0` when `+1 k = ∅`: `k = (0, 2, 2)`, `k^{+1} = (0, 2, 3, 2)`. -/
theorem twoStep_plus_empty :
    Subsingleton (twoStep (1, 0) (some (![0, 2, 2] : DimSeq 1))).1 := by
  show Subsingleton (Cohomology (plusSeq (![0, 2, 2] : DimSeq 1) 0))
  have h : (1 : Cohomology (plusSeq (![0, 2, 2] : DimSeq 1) 0)) = 0 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, relations,
      if_neg (by decide)]
    exact Submodule.mem_top
  exact ⟨fun a b => by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero]⟩

/-- (5.16) for the left map of `H^{+1}_k`, `k = (0, 1, 2)`, on `forget` itself: the merged block
of `+1 k = (0, 2, 2)` pulls back as `x(+1k)_{1,1} ↦ x(k^{+1})_{1,1} + ξ`. -/
theorem forget_split : forget (plusSeq k012 0) (0 : Fin 2) (![0, 2, 2] : DimSeq 1)
    (fun _ j => by fin_cases j <;> rfl) (gen _ 0 1) = gen (plusSeq k012 0) 0 1 + xi k012 0 := by
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self, xi]
  rw [Ideal.Quotient.lift_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar]
  rw [← map_add]
  congr 1
  simp only [Nat.reduceAdd, ↓reduceIte, blockChern, blockSize, plusSeq, Fin.isValue,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.coe_ofNat_eq_mod, Nat.one_mod,
    zero_add, Std.le_refl, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
    OfNat.one_ne_ofNat, add_zero, Nat.zero_mod, zero_le, Fin.zero_eta, OfNat.zero_ne_ofNat,
    tsub_zero, Finset.range_one, Finset.sum_singleton, pow_one, Fin.succ_one_eq_two, Nat.reduceMod,
    Nat.not_ofNat_le_one, Nat.add_one_sub_one, Fin.castSucc_one, Polynomial.coeff_mul,
    Finset.Nat.antidiagonal_succ, Finset.HasAntidiagonal.antidiagonal_zero, Finset.map_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Nat.succ_eq_add_one, Function.Embedding.refl_apply, Finset.cons_eq_insert, Polynomial.coeff_add,
    Polynomial.coeff_one, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self,
    not_false_eq_true, Finset.sum_insert, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
    mul_zero, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ, one_mul]
  exact add_comm _ _

/-- (5.15) for the right map of `H^{+1}_k`, `k = (0, 1, 3)`: on an untouched block
`x(k)_{1,1} ↦ x(k^{+1})_{1,1}`. -/
theorem twoStep_right_untouched :
    (twoStep (1, (0 : Fin 1)) (some ![0, 1, 3])).2.2 (gen ![0, 1, 3] 0 1)
      = gen (plusSeq ![0, 1, 3] 0) 0 1 := by
  change forget (plusSeq ![0, 1, 3] 0) (1 : Fin 2) ![0, 1, 3]
    (fun _ j => by fin_cases j <;> rfl) (gen _ 0 1) = _
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [Ideal.Quotient.lift_mk]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, aeval_eq_bind₁,
    AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, bind₁_X_right, forgetVar,
    zero_ne_one, ↓reduceIte, Fin.castSucc_one, ne_eq, one_ne_zero, not_false_eq_true,
    Fin.succAbove_ne_zero_zero]

/-- (5.16) for the right map of `H^{+1}_k`, `k = (0, 1, 3)`: on the split block
`x(k)_{2,1} ↦ x(k^{+1})_{3,1} + ξ`. -/
theorem twoStep_right_split :
    (twoStep (1, (0 : Fin 1)) (some ![0, 1, 3])).2.2 (gen ![0, 1, 3] 1 1)
      = gen (plusSeq ![0, 1, 3] 0) 2 1 + xi ![0, 1, 3] 0 := by
  have hK : ∀ j, blockSize (plusSeq (r := 1) ![0, 1, 3] 0) j = 1 := by decide
  have he : blockChern (plusSeq (r := 1) ![0, 1, 3] 0) 1 * blockChern (plusSeq ![0, 1, 3] 0) 2
      = 1 + Polynomial.C (X (1, 0) + X (2, 0)) * Polynomial.X
        + Polynomial.C (X (1, 0) * X (2, 0)) * Polynomial.X ^ 2 := by
    simp only [blockChern, hK, Finset.sum_range_one, zero_add, pow_one, map_add, map_mul]
    ring
  have hc : (blockChern (plusSeq (r := 1) ![0, 1, 3] 0) 1
      * blockChern (plusSeq ![0, 1, 3] 0) 2).coeff 1 = X (2, 0) + X (1, 0) := by
    rw [he]; simp only [Nat.reduceAdd, Fin.isValue, map_add, map_mul, Polynomial.coeff_add,
               Polynomial.coeff_one, one_ne_zero, ↓reduceIte, Polynomial.coeff_mul_X,
               Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_mul_X_pow', Nat.not_ofNat_le_one,
               add_comm]
  change forget (plusSeq ![0, 1, 3] 0) (1 : Fin 2) ![0, 1, 3]
    (fun _ j => by fin_cases j <;> rfl) (gen _ 1 1) = _
  simp only [forget, gen, xi, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [Ideal.Quotient.lift_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ↓reduceIte, Fin.castSucc_one,
    Fin.succ_one_eq_two, zero_add, hc, map_add, Fin.succ_zero_eq_one]

/-- The left map of `H^{+1}_k`, `k = (0, 1, 3)`, on the block of `+1 k = (0, 2, 3)` that does not
merge: `x(+1k)_{2,1} ↦ x(k^{+1})_{3,1}`. -/
theorem twoStep_left_shift :
    (twoStep (1, (0 : Fin 1)) (some ![0, 1, 3])).2.1 (gen _ 1 1)
      = gen (plusSeq ![0, 1, 3] 0) 2 1 := by
  change forget (plusSeq ![0, 1, 3] 0) (0 : Fin 2)
    ((signedStep (1, 0) (some (![0, 1, 3] : DimSeq 1))).getD emptySeq)
    (fun _ j => by fin_cases j <;> rfl) (gen _ 1 1) = _
  simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [Ideal.Quotient.lift_mk]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, aeval_eq_bind₁,
    AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, bind₁_X_right, forgetVar,
    one_ne_zero, ↓reduceIte, Fin.castSucc_zero, Fin.zero_succAbove, Fin.succ_one_eq_two]

/-- `ξ` is pinned: `ξ = -x_{1,1}` in `H_{(0,1,2,2)}` (`k = (0, 1, 2)`, `i = 1`). -/
theorem xi_eq_neg_gen : xi k012 0 = -gen (plusSeq k012 0) 0 1 := by
  simp only [xi, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [eq_neg_iff_add_eq_zero, ← map_add, Ideal.Quotient.eq_zero_iff_mem, relations,
    if_pos (by decide)]
  refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
  simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_one, blockChern,
    blockSize, plusSeq, Fin.val_succ, Fin.val_eq_zero, zero_add, add_le_iff_nonpos_left,
    nonpos_iff_eq_zero, Fin.val_eq_zero_iff, add_tsub_cancel_right, Nat.reduceEqDiff,
    Fin.val_castSucc, Fin.prod_univ_three, ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, zero_ne_one, add_zero, zero_le,
    Fin.zero_eta, OfNat.zero_ne_ofNat, tsub_zero, Finset.range_one, Finset.sum_singleton, pow_one,
    one_ne_zero, Nat.one_mod, Std.le_refl, OfNat.one_ne_ofNat, Nat.add_one_sub_one, Fin.reduceEq,
    Nat.mod_succ, Fin.reduceFinMk, Matrix.cons_val, OfNat.ofNat_ne_one, Nat.not_ofNat_le_one,
    tsub_self, Finset.range_zero, Finset.sum_empty, mul_one, Polynomial.coeff_mul,
    Polynomial.coeff_add, Polynomial.coeff_one, Finset.Nat.sum_antidiagonal_succ,
    Finset.HasAntidiagonal.antidiagonal_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
    mul_zero, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, zero_mul, Finset.sum_const_zero,
    one_mul, Nat.add_eq_zero_iff, and_false]

/-- (5.26) at `k = (0, 1, 3)`: the bubble `x_{2,1}` right of the upward line `1` equals the same
bubble left of it plus the line with one dot. -/
theorem upStrand_bubble_slide :
    upStrand (![0, 1, 3] : DimSeq 1) 0 1 (X (1, 1, false)) 0 =
      upStrand ![0, 1, 3] 0 (X (1, 1, false)) 1 0 + upStrand ![0, 1, 3] 0 1 1 1 := by
  simp only [upStrand, bubbleEval_plain, map_one]
  rw [twoStep_right_split, twoStep_left_shift]
  exact (fun (R : Type) (_ : CommRing R) (a c : R) => show 1 * c ^ 0 * (a + c) =
    a * c ^ 0 * 1 + 1 * c ^ 1 * 1 by ring) _ _ _ _

/-- The downward analogue at `k = (0, 1, 3)`: the bubble `x_{2,1}` left of the downward line `1`
equals the same bubble right of it plus the line with one dot. -/
theorem downStrand_bubble_slide :
    downStrand (![0, 1, 3] : DimSeq 1) 0 (X (1, 1, false)) 1 0 =
      downStrand ![0, 1, 3] 0 1 (X (1, 1, false)) 0 + downStrand ![0, 1, 3] 0 1 1 1 := by
  simp only [downStrand, bubbleEval_plain, map_one]
  rw [twoStep_right_split, twoStep_left_shift]
  exact (fun (R : Type) (_ : CommRing R) (a c : R) => show (a + c) * c ^ 0 * 1 =
    1 * c ^ 0 * a + 1 * c ^ 1 * 1 by ring) _ _ _ _

/-- The bare upward line (no dots, no bubbles) is the identity of `H_{k^{+i}}`. -/
theorem upStrand_one {r : ℕ} (k : DimSeq r) (i : Fin r) : upStrand k i 1 1 0 = 1 := by
  simp only [upStrand, map_one]
  rw [@pow_zero (↑(twoStep (1, i) (some k)).fst) _ (xi k i), mul_one, mul_one]

/-- The bare downward line (no dots, no bubbles) is the identity of `H_{k^{+i}}`. -/
theorem downStrand_one {r : ℕ} (k : DimSeq r) (i : Fin r) : downStrand k i 1 1 0 = 1 := by
  simp only [downStrand, map_one]
  rw [@pow_zero (↑(twoStep (1, i) (some k)).fst) _ (xi k i), mul_one, mul_one]

/-- (5.25) at `k = (0, 1, 2, 3)`: the bubble `x_{3,1}` of a block away from the upward line `1`
slides freely across it. -/
theorem upStrand_bubble_slide_free :
    upStrand (![0, 1, 2, 3] : DimSeq 2) 0 (X (2, 1, false)) 1 0 =
      upStrand ![0, 1, 2, 3] 0 1 (X (2, 1, false)) 0 := by
  have hL : (twoStep (1, (0 : Fin 2)) (some ![0, 1, 2, 3])).2.1
      (gen ((signedStep (1, 0) (some (![0, 1, 2, 3] : DimSeq 2))).getD emptySeq) 2 1)
      = gen (plusSeq ![0, 1, 2, 3] 0) 3 1 := by
    change forget (plusSeq ![0, 1, 2, 3] 0) (0 : Fin 3)
      ((signedStep (1, 0) (some (![0, 1, 2, 3] : DimSeq 2))).getD emptySeq)
      (fun _ j => by fin_cases j <;> rfl) (gen _ 2 1) = _
    simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
    rw [Ideal.Quotient.lift_mk]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar]
    rfl
  have hR : (twoStep (1, (0 : Fin 2)) (some ![0, 1, 2, 3])).2.2 (gen ![0, 1, 2, 3] 2 1)
      = gen (plusSeq ![0, 1, 2, 3] 0) 3 1 := by
    change forget (plusSeq ![0, 1, 2, 3] 0) (1 : Fin 3) ![0, 1, 2, 3]
      (fun _ j => by fin_cases j <;> rfl) (gen _ 2 1) = _
    simp only [forget, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
    rw [Ideal.Quotient.lift_mk]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, forgetVar]
    rfl
  simp only [upStrand, bubbleEval_plain, map_one]
  rw [hL, hR]
  simp only [mul_one, one_mul]
  exact mul_comm _ _

/-- The diagram of one upward line with no dots or bubbles is the identity. -/
theorem strandDiagram_one : strandDiagram k012 [(1, 0)] [] = 1 := by
  simp only [Fin.isValue, strandDiagram, letterDiagram, List.headD_eq_head?_getD, List.head?_nil,
    Option.getD_none, pow_zero, Option.getD_some, map_one, mul_one]
  rfl

/-- The downward dot is pinned: for `-1` at `k = (0, 1, 2)` it is `-x_{3,1}` in `H_{(0,0,1,2)}`. -/
theorem letterXi_neg_eq_neg_gen :
    letterXi (-1, (0 : Fin 1)) (some k012) =
      -gen (plusSeq ((signedStep (-1, 0) (some k012)).getD emptySeq) 0) 2 1 := by
  change xi ((signedStep (-1, 0) (some k012)).getD emptySeq) 0 = _
  simp only [xi, gen, one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [eq_neg_iff_add_eq_zero, ← map_add, Ideal.Quotient.eq_zero_iff_mem, relations,
    if_pos (by decide)]
  refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
  simp only [Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_one, blockChern,
    blockSize, plusSeq, signedStep, neg_units_ne_self, ↓reduceIte, Fin.castSucc_zero,
    Option.bind_some, Matrix.cons_val_zero, Matrix.cons_val_one, Order.lt_one_iff, tsub_self,
    Fin.val_succ, Fin.val_eq_zero, zero_add, add_le_iff_nonpos_left, nonpos_iff_eq_zero,
    Fin.val_eq_zero_iff, add_tsub_cancel_right, Option.getD_some, Nat.reduceEqDiff,
    Fin.val_castSucc, Fin.prod_univ_three, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.mk_one,
    Function.update_self, zero_ne_one, add_zero, zero_le, Fin.zero_eta, ne_eq, not_false_eq_true,
    Function.update_of_ne, OfNat.zero_ne_ofNat, Finset.range_zero, Finset.sum_empty, one_ne_zero,
    Nat.one_mod, Std.le_refl, OfNat.one_ne_ofNat, tsub_zero, Finset.range_one, Finset.sum_singleton,
    pow_one, one_mul, Fin.reduceEq, Nat.mod_succ, Fin.reduceFinMk, Matrix.cons_val,
    OfNat.ofNat_ne_one, Nat.not_ofNat_le_one, Nat.add_one_sub_one, Polynomial.coeff_mul,
    Polynomial.coeff_add, Polynomial.coeff_one, Finset.Nat.sum_antidiagonal_succ,
    Finset.HasAntidiagonal.antidiagonal_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
    mul_zero, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ, zero_mul,
    Finset.sum_const_zero, Nat.add_eq_zero_iff, and_false]
  exact add_comm _ _

/-- Balancing in `H_k^i` for `i = (+1)(-1)`, `k = (0, 1, 2)`: a bubble diagram `p` in the middle
region, read right of the upward line, equals `p` read left of the downward line (the tensor is
over `H_{-1 k}`). -/
theorem strandDiagram_balance (p : MvPolynomial (BubbleLabel 1) ℚ) :
    letI := (twoStep (1, 0) (signedAction [(-1, 0)] k012)).2.2.toAlgebra
    letI := (iterated k012 [(-1, 0)]).2.1.toAlgebra
    strandDiagram k012 [(1, 0), (-1, 0)] [(0, p)] =
      ((1 : (twoStep (1, 0) (signedAction [(-1, 0)] k012)).1) ⊗ₜ
        (iterated k012 [(-1, 0)]).2.1 (bubbleEval _ p) :
        (iterated k012 [(1, 0), (-1, 0)]).1) := by
  let _ := (twoStep (1, 0) (signedAction [(-1, 0)] k012)).2.2.toAlgebra
  let _ := (iterated k012 [(-1, 0)]).2.1.toAlgebra
  have h1 : strandDiagram k012 [(-1, 0)] [] = 1 := by
    show letterDiagram (-1, 0) (some k012) (0, 1) = 1
    simp only [letterDiagram, pow_zero, one_mul, map_one]
  show letterDiagram (1, 0) (signedAction [(-1, 0)] k012) (0, p) ⊗ₜ
    strandDiagram k012 [(-1, 0)] [] = _
  rw [h1]
  simp only [letterDiagram, pow_zero, one_mul]
  exact (Algebra.TensorProduct.algebraMap_apply (bubbleEval _ p)).symm.trans
    (Algebra.TensorProduct.algebraMap_apply' (bubbleEval _ p))

end NStepFlag

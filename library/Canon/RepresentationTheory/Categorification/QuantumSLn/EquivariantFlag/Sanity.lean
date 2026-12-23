import Canon.RepresentationTheory.Categorification.QuantumSLn.EquivariantFlag
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.EqCrossingShift
import Mathlib.CategoryTheory.Idempotents.Biproducts

open MvPolynomial CategoryTheory
open scoped TensorProduct

noncomputable section

namespace NStepFlag.EqSanity

/-- The dimension sequence `(0, 1, 2)` of `sl_2`, `Fl = P¹`. -/
abbrev k012 : DimSeq 1 := ![0, 1, 2]

/-- The dimension sequence `(0, 1, 3)` of `sl_2`, `Fl = Gr(1, 3)`. -/
abbrev k013 : DimSeq 1 := ![0, 1, 3]

/-- The object `H^G_{(0,0,2)}` of `EqFlag_2`. -/
abbrev k002 : Flag.Obj 1 2 := ⟨![0, 0, 2], by decide⟩

/-- The letter `+1` of `sl_2`. -/
abbrev sPlus : ℤˣ × Fin 1 := (1, 0)

/-- The equivariant forgetful maps on the variables. -/
theorem eqForget_mk_X {r : ℕ} (K : DimSeq (r + 1)) (c : Fin (r + 1)) (k : DimSeq r)
    (hk : IsValid K → ∀ j, k j = K (c.succ.castSucc.succAbove j)) (v : Fin (r + 1) × ℕ) :
    eqForget K c k hk (Ideal.Quotient.mk _ (X v)) = Ideal.Quotient.mk _ (forgetVar K c v) := by
  rw [eqForget, Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_X]

/-- The coefficients of `t`, `t²` in `(1 + x t)(1 + y t)`. -/
theorem coeff_pair {σ : Type} (x y : MvPolynomial σ ℚ) :
    ((1 + Polynomial.C x * Polynomial.X) * (1 + Polynomial.C y * Polynomial.X)).coeff 1 = x + y ∧
    ((1 + Polynomial.C x * Polynomial.X) * (1 + Polynomial.C y * Polynomial.X)).coeff 2 =
      x * y := by
  rw [show (1 + Polynomial.C x * Polynomial.X) * (1 + Polynomial.C y * Polynomial.X) =
      Polynomial.C (x * y) * Polynomial.X ^ 2 + Polynomial.C (x + y) * Polynomial.X + 1 by
    simp only [map_add, map_mul]; ring]
  refine ⟨?_, ?_⟩ <;> simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_one] <;> norm_num

/-- The evaluation `H^G_{(0,1,2)} → ℚ`, `x(k)_{1,1} ↦ 1`, every other generator `↦ 0`
(a ring map: `H^G_{(0,1,2)} = ℚ[x_{1,1}, x_{2,1}]` is free). -/
def evalFirst : EqCohomology k012 →+* ℚ :=
  Ideal.Quotient.lift _ (eval fun v => if v = (0, 0) then 1 else 0) fun p hp => by
    rw [eqRelations, if_pos (by decide)] at hp
    refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ :
      _ ≤ RingHom.ker (eval fun v : Fin 2 × ℕ => if v = (0, 0) then (1 : ℚ) else 0)) hp)
    rintro _ ⟨j, a, hja, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, eval_X, if_neg]
    intro h
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hja (by decide)

/-- The augmentation `H^G_{(0,1,2)} → ℚ`, every generator `x(k)_{j,α}`, `α ≥ 1`, `↦ 0`. -/
def evalZero : EqCohomology k012 →+* ℚ :=
  Ideal.Quotient.lift _ constantCoeff fun p hp => by
    rw [eqRelations, if_pos (by decide)] at hp
    refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ :
      _ ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin 2 × ℕ) ℚ →+* ℚ)) hp)
    rintro _ ⟨j, a, -, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, constantCoeff_X]

/-- `H^G_∅ = 0`: off dimension sequences the equivariant cohomology ring is the zero ring. -/
theorem eqCohomology_empty_subsingleton {r : ℕ} :
    Subsingleton (EqCohomology (emptySeq : DimSeq r)) := by
  have h : (1 : EqCohomology (emptySeq : DimSeq r)) = 0 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, eqRelations,
      if_neg (by simp only [IsValid, emptySeq, one_ne_zero, false_and, not_false_eq_true])]
    exact Submodule.mem_top
  exact ⟨fun a b => by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero]⟩

/-- `H^G_{(0,1,2)}` has no Whitney relation: `x(k)_{1,1} + x(k)_{2,1} ≠ 0` (it is `0` in
`H*(P¹)`). -/
theorem eqCohomology_k012_no_whitney : eqGen k012 0 1 + eqGen k012 1 1 ≠ 0 := by
  intro h
  have := congrArg evalFirst h
  simp only [evalFirst, Nat.reduceAdd, Fin.isValue, eqGen, one_ne_zero, ↓reduceIte, tsub_self,
    map_add, Ideal.Quotient.lift_mk, eval_X, Prod.mk.injEq, and_true, add_zero, map_zero] at this

/-- The generators above the rank of their block vanish: `x(k)_{1,2} = 0` in `H^G_{(0,1,2)}`
(block `1` has rank `1`). -/
theorem eqGen_k012_above_rank : eqGen k012 0 2 = 0 := by
  rw [eqGen, if_neg two_ne_zero, Ideal.Quotient.eq_zero_iff_mem, eqRelations, if_pos (by decide)]
  exact Ideal.subset_span ⟨0, 1, by decide, rfl⟩

/-- The inclusion `H^G_k → H_k^{G,+i}` (6.26) at `k = (0, 1, 3)`, `i = 1`:
`x(k)_{2,1} ↦ ξ + x(+ik)_{2,1}` and `x(k)_{2,2} ↦ ξ · x(+ik)_{2,1}`, where `x(+ik)_{2,1}` stands
for its image under `H^G_{+ik} → H_k^{G,+i}`. -/
theorem eqTwoStep_plus_snd :
    (eqTwoStep sPlus (some k013)).2.2 (eqGen k013 1 1) =
        eqLetterXi sPlus (some k013) + (eqTwoStep sPlus (some k013)).2.1 (eqGen _ 1 1) ∧
      (eqTwoStep sPlus (some k013)).2.2 (eqGen k013 1 2) =
        eqLetterXi sPlus (some k013) * (eqTwoStep sPlus (some k013)).2.1 (eqGen _ 1 1) := by
  have h1 : blockSize (plusSeq k013 0) 1 = 1 := by decide
  have h2 : blockSize (plusSeq k013 0) 2 = 1 := by decide
  have hb : ∀ j : Fin 3, blockSize (plusSeq k013 0) j = 1 →
      blockChern (plusSeq k013 0) j = 1 + Polynomial.C (X (j, 0)) * Polynomial.X := by
    intro j hj
    simp only [blockChern, hj, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
  simp only [eqGen, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.sub_self, Nat.reduceSub]
  refine ⟨?_, ?_⟩
  · show (Ideal.Quotient.mk (eqRelations (plusSeq k013 0))
        (aeval (forgetVar (plusSeq k013 0) 1) (X (1, 0))) : EqCohomology (plusSeq k013 0)) =
      Ideal.Quotient.mk (eqRelations (plusSeq k013 0)) (X (1, 0)) +
        Ideal.Quotient.mk (eqRelations (plusSeq k013 0))
          (aeval (forgetVar (plusSeq k013 0) 0) (X (1, 0)))
    rw [aeval_X, aeval_X, ← map_add]
    refine congrArg _ ?_
    rw [forgetVar, forgetVar, if_pos rfl, if_neg (by decide)]
    rw [show (Fin.castSucc (1 : Fin 2)) = 1 from rfl, show (Fin.succ (1 : Fin 2)) = 2 from rfl,
      hb 1 h1, hb 2 h2, (coeff_pair _ _).1]
    rfl
  · show (Ideal.Quotient.mk (eqRelations (plusSeq k013 0))
        (aeval (forgetVar (plusSeq k013 0) 1) (X (1, 1))) : EqCohomology (plusSeq k013 0)) =
      Ideal.Quotient.mk (eqRelations (plusSeq k013 0)) (X (1, 0)) *
        Ideal.Quotient.mk (eqRelations (plusSeq k013 0))
          (aeval (forgetVar (plusSeq k013 0) 0) (X (1, 0)))
    rw [aeval_X, aeval_X, ← map_mul]
    refine congrArg _ ?_
    rw [forgetVar, forgetVar, if_pos rfl, if_neg (by decide)]
    rw [show (Fin.castSucc (1 : Fin 2)) = 1 from rfl, show (Fin.succ (1 : Fin 2)) = 2 from rfl,
      hb 1 h1, hb 2 h2, (coeff_pair _ _).2]
    rfl

/-- Multiplication by `x(k)_{j,1}` is a 2-morphism `H^G_k → H^G_k{-2}`: `x(k)_{j,1}` has degree
`2`. -/
theorem eqMulGen_mem_eqTwoMorphisms {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) :
    (AddMonoidHom.mulLeft (eqGen k j 1) : (eqIterated k []).1 →+ (eqIterated k []).1) ∈
      eqTwoMorphisms k [] [] 0 (-2) := by
  refine ⟨⟨fun a x => mul_left_comm _ _ _, fun b x => mul_left_comm _ _ _⟩, fun e x hx => ?_⟩
  simp only [eqIteratedDeg, eqCohomDeg] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (j, 0) * p, ?_, ?_⟩
  · have h := (isWeightedHomogeneous_X (R := ℚ) cohomWeight (j, 0)).mul hp
    change IsWeightedHomogeneous cohomWeight (X (j, 0) * p) _
    convert h using 1
    simp only [cohomWeight]; ring
  · simp only [eqGen, one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact map_mul (Ideal.Quotient.mk _) _ _

/-- The identity of `H^G_k` (`k` a dimension sequence) is not a 2-morphism `H^G_k → H^G_k{-2}`:
`1` has degree `0`, not `2`. -/
theorem id_not_mem_eqTwoMorphisms {r : ℕ} (k : DimSeq r) (hk : IsValid k) :
    (AddMonoidHom.id _ : (eqIterated k []).1 →+ (eqIterated k []).1) ∉
      eqTwoMorphisms k [] [] 0 (-2) := by
  intro h
  have h1 : (1 : EqCohomology k) ∈ eqIteratedDeg k [] (0 - 0) := by
    rw [sub_self]
    exact ⟨1, isWeightedHomogeneous_one ℚ cohomWeight, map_one (Ideal.Quotient.mk (eqRelations k))⟩
  obtain ⟨p, hp, hpe⟩ := h.2 0 1 h1
  have hp' : IsWeightedHomogeneous cohomWeight p (0 - -2) := hp
  have hmem : p - 1 ∈ eqRelations k :=
    Ideal.Quotient.eq.1 (hpe.trans (map_one (Ideal.Quotient.mk (eqRelations k))).symm)
  rw [eqRelations, if_pos hk] at hmem
  have hc : constantCoeff (p - 1) = 0 := by
    refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ :
      _ ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin (r + 1) × ℕ) ℚ →+* ℚ)) hmem)
    rintro _ ⟨j, a, -, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, constantCoeff_X]
  have h0 : constantCoeff p = 0 :=
    hp'.coeff_eq_zero 0 (by rw [map_zero]; norm_num)
  rw [map_sub, map_one, h0] at hc
  norm_num at hc

/-- `H^{G,s}_k = 0` when `s k = ∅`: `+1` is undefined at `k = (0, 2, 2)` (block `2` is empty), so
`H^{G,+1}_{(0,2,2)}` is the zero ring. -/
theorem eqIterated_plus_k022_subsingleton :
    Subsingleton (eqIterated (![0, 2, 2] : DimSeq 1) [(1, 0)]).1 := by
  have hk : ¬ IsValid (plusSeq (![0, 2, 2] : DimSeq 1) 0) := by decide
  have h : (1 : EqCohomology (plusSeq (![0, 2, 2] : DimSeq 1) 0)) = 0 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, eqRelations, if_neg hk]
    exact Submodule.mem_top
  have hs : Subsingleton (EqCohomology (plusSeq (![0, 2, 2] : DimSeq 1) 0)) :=
    ⟨fun a b => by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero]⟩
  exact hs

/-- The hom-categories of `EqFlag_N` are additive (finite biproducts) and idempotent complete. -/
theorem eqFlagHom_additive_idempotentComplete {r N : ℕ} (k k' : Flag.Obj r N) :
    Limits.HasFiniteBiproducts (EqFlag.Hom k k') ∧ IsIdempotentComplete (EqFlag.Hom k k') :=
  ⟨inferInstance, inferInstance⟩

/-- Multiplication by `x(k)_{j,1}` (degree `2`) is a 2-morphism `H^G_k → H^G_k` of `EqFlag*_N`,
the component `s = 2` of `⊕_s EqFlag_N(H^G_k{s}, H^G_k)`. -/
theorem eqMulGen_mem_eqGraded {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) :
    (AddMonoidHom.mulLeft (eqGen k j 1) : (eqIterated k []).1 →+ (eqIterated k []).1) ∈
      eqGradedTwoMorphisms k [] [] 0 0 := by
  refine AddSubgroup.mem_iSup_of_mem 2 ⟨⟨fun a x => mul_left_comm _ _ _,
    fun b x => mul_left_comm _ _ _⟩, fun e x hx => ?_⟩
  simp only [eqIteratedDeg, eqCohomDeg] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (j, 0) * p, ?_, ?_⟩
  · have h := (isWeightedHomogeneous_X (R := ℚ) cohomWeight (j, 0)).mul hp
    change IsWeightedHomogeneous cohomWeight (X (j, 0) * p) _
    convert h using 1
    simp only [cohomWeight]; ring
  · simp only [eqGen, one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact map_mul (Ideal.Quotient.mk _) _ _

/-- `EqFlag_N ⊆ EqFlag*_N`: the degree-preserving 2-morphisms are the component `s = 0`. -/
theorem eqTwoMorphisms_le_eqGraded {r : ℕ} (k : DimSeq r)
    (i i' : QuantumGroup.SignedSequence (Fin r)) (t t' : ℤ) :
    eqTwoMorphisms k i i' t t' ≤ eqGradedTwoMorphisms k i i' t t' := by
  refine le_trans ?_ (le_iSup (fun s : ℤ => eqTwoMorphisms k i i' (t + s) t') 0)
  show eqTwoMorphisms k i i' t t' ≤ eqTwoMorphisms k i i' (t + 0) t'
  rw [add_zero]

/-- The 2-morphisms of `EqFlag*_N` compose: degrees add. -/
theorem eqGraded_comp {r : ℕ} (k : DimSeq r) (i i' i'' : QuantumGroup.SignedSequence (Fin r))
    (t t' t'' : ℤ) {f : (eqIterated k i).1 →+ (eqIterated k i').1}
    {g : (eqIterated k i').1 →+ (eqIterated k i'').1}
    (hf : f ∈ eqGradedTwoMorphisms k i i' t t') (hg : g ∈ eqGradedTwoMorphisms k i' i'' t' t'') :
    g.comp f ∈ eqGradedTwoMorphisms k i i'' t t'' := by
  have key : ∀ (s s' : ℤ) (f : (eqIterated k i).1 →+ (eqIterated k i').1)
      (g : (eqIterated k i').1 →+ (eqIterated k i'').1), f ∈ eqTwoMorphisms k i i' (t + s) t' →
        g ∈ eqTwoMorphisms k i' i'' (t' + s') t'' →
          g.comp f ∈ eqGradedTwoMorphisms k i i'' t t'' := by
    intro s s' f g hf hg
    refine AddSubgroup.mem_iSup_of_mem (s + s') ⟨⟨fun a x => ?_, fun b x => ?_⟩,
      fun e x hx => ?_⟩
    · simp only [AddMonoidHom.comp_apply, hf.1.1, hg.1.1]
    · simp only [AddMonoidHom.comp_apply, hf.1.2, hg.1.2]
    · have h1 := hf.2 (e - s') x (by rwa [show e - s' - (t + s) = e - (t + (s + s')) by ring])
      exact hg.2 e _ (by rwa [show e - (t' + s') = e - s' - t' by ring])
  refine (iSup_le fun s => ?_ : eqGradedTwoMorphisms k i i' t t' ≤
    (eqGradedTwoMorphisms k i i'' t t'').comap (AddMonoidHom.mk' (fun f => g.comp f)
      fun _ _ => AddMonoidHom.ext fun _ => map_add g _ _)) hf
  intro f hf'
  refine (iSup_le fun s' => ?_ : eqGradedTwoMorphisms k i' i'' t' t'' ≤
    (eqGradedTwoMorphisms k i i'' t t'').comap (AddMonoidHom.mk' (fun g => g.comp f)
      fun _ _ => rfl)) hg
  intro g hg'
  exact key s s' f g hf' hg'

/-- An additive map that is not `H^G_k`-linear is not a 2-morphism of `EqFlag*_N`: at
`k = (0, 1, 2)`, `x ↦ evalFirst(x) · 1` is additive but sends `x(k)_{1,1} · 1` to `1`, not to
`x(k)_{1,1} · 1`. -/
theorem evalFirst_const_not_mem_eqGraded :
    ((algebraMap ℚ (EqCohomology k012)).toAddMonoidHom.comp evalFirst.toAddMonoidHom :
      (eqIterated k012 []).1 →+ (eqIterated k012 []).1) ∉
        eqGradedTwoMorphisms k012 [] [] 0 0 := by
  intro h
  have hlin := AddSubgroup.iSup_induction (fun s : ℤ => eqTwoMorphisms k012 [] [] (0 + s) 0)
    (C := fun f => ∀ b x, f ((eqIterated k012 []).2.2 b * x) = (eqIterated k012 []).2.2 b * f x)
    h (fun _ f hf => hf.1.2) (fun b x => (mul_zero _).symm)
    (fun f g hf hg b x => by simp only [AddMonoidHom.add_apply, hf, hg, mul_add])
  have h1 : evalFirst (eqGen k012 0 1) = 1 := by
    simp only [evalFirst, eqGen, one_ne_zero, ↓reduceIte, tsub_self, Ideal.Quotient.lift_mk,
      eval_X]
  have h0 : evalZero (eqGen k012 0 1) = 0 := by
    simp only [evalZero, eqGen, one_ne_zero, ↓reduceIte, tsub_self, Ideal.Quotient.lift_mk,
      constantCoeff_X]
  have := congrArg evalZero (hlin (eqGen k012 0 1) 1)
  change evalZero (algebraMap ℚ _ (evalFirst (eqGen k012 0 1 * 1))) =
    evalZero (eqGen k012 0 1 * algebraMap ℚ _ (evalFirst 1)) at this
  simp only [mul_one, h1, map_one, h0] at this
  exact one_ne_zero this

/-- The source's computation from (6.30):
`x̄(k)_{j,3} = -x(k)_{j,1}³ + 2 x(k)_{j,1} x(k)_{j,2} - x(k)_{j,3}`. -/
theorem eqDualGen_three {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) :
    eqDualGen k j 3 = -eqGen k j 1 ^ 3 + 2 * eqGen k j 1 * eqGen k j 2 - eqGen k j 3 := by
  simp only [eqDualGen, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero,
    Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub, zero_add, Nat.sub_zero, Nat.sub_self,
    mul_one]
  ring

/-- The dual generators invert the Chern polynomial: `∑_{f=0}^{α+1} x_{j,f} x̄_{j,α+1-f} = 0`. -/
theorem sum_eqGen_mul_eqDualGen {r : ℕ} (k : DimSeq r) (j : Fin (r + 1)) (α : ℕ) :
    ∑ f ∈ Finset.range (α + 2), eqGen k j f * eqDualGen k j (α + 1 - f) = 0 := by
  have h0 : eqGen k j 0 = 1 := if_pos rfl
  rw [Finset.sum_range_succ', h0, one_mul, Nat.sub_zero, eqDualGen]
  simp only [Nat.add_sub_add_right, Finset.sum_range, add_neg_cancel]

/-- In the ordinary cohomology `H_{(0,1,2)} = H*(P¹)` the redefined dual generator agrees with
the earlier one (5.5): `x̄(k)_{1,1} = -x(k)_{1,1} = x(k)_{2,1}`. -/
theorem eqSpecialize_eqDualGen_k012 :
    eqSpecialize k012 (eqDualGen k012 0 1) = dualGen k012 0 1 := by
  have hw : Ideal.Quotient.mk (relations k012) (X (0, 0) + X (1, 0)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, relations, if_pos (by decide)]
    refine Ideal.mem_sup_left (Ideal.subset_span ⟨1, one_pos, ?_⟩)
    simp only [Nat.reduceAdd, Fin.isValue, blockChern, blockSize, Matrix.cons_val_succ,
      Fin.prod_univ_two, Matrix.cons_val_zero, Fin.castSucc_zero, tsub_zero, Finset.range_one,
      Finset.sum_singleton, zero_add, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.castSucc_one, Nat.add_one_sub_one, coeff_pair]
  have hu : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hb : blockSize k012 1 = 1 := by decide
  simp only [eqDualGen, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, zero_add,
    mul_one, map_neg, eqGen, one_ne_zero, ↓reduceIte, Nat.sub_self, dualGen, hu,
    Finset.prod_singleton,
    blockChern, hb, Finset.range_one, Finset.sum_singleton, pow_one, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
  rw [eqSpecialize, Ideal.Quotient.factor_mk, neg_eq_iff_add_eq_zero, ← map_add]
  exact hw

/-- An empty block has no dual generators: if `k` is a dimension sequence with
`k_{j+1} - k_j = 0` then `x̄(k)_{j,α+1} = 0` (the Chern polynomial of the block is `1`). -/
theorem eqDualGen_blockSize_zero {r : ℕ} (k : DimSeq r) (hk : IsValid k) (j : Fin (r + 1))
    (h : blockSize k j = 0) (α : ℕ) : eqDualGen k j (α + 1) = 0 := by
  rw [eqDualGen, neg_eq_zero]
  refine Finset.sum_eq_zero fun f _ => mul_eq_zero_of_left ?_ _
  rw [eqGen, if_neg (Nat.succ_ne_zero _), Ideal.Quotient.eq_zero_iff_mem, eqRelations, if_pos hk]
  exact Ideal.subset_span ⟨j, f, by rw [h]; exact Nat.zero_le _, by rw [Nat.add_sub_cancel]⟩

/-- The cap uses the redefined dual generator: at `k = (0, 1, 2)` the counter-clockwise cap
(`cw = true`) takes `ξ^a ⊗ ξ^b`, `a + b = 1`, to `(-1)^1 x̄(k)_{2,1} = x(k)_{2,1}`. -/
theorem eqCapValue_k012 : eqCapValue k012 0 true 1 = eqGen k012 1 1 := by
  have he : capExponent k012 0 true 1 = 1 := by decide
  rw [eqCapValue, he, if_neg (by decide)]
  simp only [Int.reduceNeg, Int.toNat_one, pow_one, cupBlock, Nat.reduceAdd, Bool.not_true,
    Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, cond_false, eqDualGen,
    Finset.univ_unique, Fin.default_eq_zero, Fin.val_eq_zero, zero_add, tsub_self, mul_one,
    Finset.sum_const, Finset.card_singleton, one_smul, smul_neg, neg_smul, neg_neg]

/-- If block `i` of `k` has rank `1` the counter-clockwise cup sends `1` to
`ξ ⊗ 1 - 1 ⊗ x(k)_{i,1}`. -/
theorem eqCup_blockSize_one {r : ℕ} (k : DimSeq r) (i : Fin r)
    (h : blockSize k i.castSucc = 1) :
    eqCup k i true 1 = eqStrandDiagram k (cupWord i true) [(1, 1), (0, X (i.castSucc, 0, false))] -
      eqStrandDiagram k (cupWord i true) [(0, 1), (0, X (i.castSucc, 1, false))] := by
  simp only [eqCup, eqCupElement, cupBlock, cond_true, h, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_smul,
    neg_smul, zero_add, AddMonoidHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one, AddMonoidHom.mulRight_apply,
    one_mul, Nat.reduceAdd]
  abel

/-- `ΓG_2(F E 1_λ)` from `H^G_{(0,0,2)}` to itself is a nonzero 1-morphism. -/
theorem eqGammaOne_FE_nonempty : Nonempty (eqGammaOne k002 k002 [(-1, 0), (1, 0)] 0).ι := by
  rw [eqGammaOne, dif_pos (by decide)]
  exact ⟨()⟩

/-- `ΓG_2(E F 1_λ)` from `H^G_{(0,0,2)}` to itself is zero: the last letter acts first, and
`(-1) (0, 0, 2) = ∅`. -/
theorem eqGammaOne_EF_isEmpty : IsEmpty (eqGammaOne k002 k002 [(1, 0), (-1, 0)] 0).ι := by
  rw [eqGammaOne, dif_neg (by decide)]
  exact inferInstanceAs (IsEmpty Empty)

/-- `ΓG_2(E 1_λ)` from `H^G_{(0,0,2)}` to itself is the zero 1-morphism: a single `E` cannot return
`(0, 0, 2)` to itself. -/
theorem eqGammaOne_E_k002_isEmpty : IsEmpty (eqGammaOne k002 k002 [(1, 0)] 0).ι := by
  rw [eqGammaOne, dif_neg (by decide)]
  exact inferInstanceAs (IsEmpty Empty)

/-- For `sl_3`, from `k = (0, 0, 1, 2)` to `(0, 1, 2, 2)`: the image of `E_1 E_2 1_λ` is shifted by
`-1` and that of `E_2 E_1 1_λ` by `0`. -/
theorem eqGammaOne_adjacent :
    (∃ h, eqGammaOne (r := 2) (N := 2) ⟨![0, 0, 1, 2], by decide⟩ ⟨![0, 1, 2, 2], by decide⟩
      [(1, 0), (1, 1)] 0 = ⟨Unit, fun _ => ⟨([(1, 0), (1, 1)], -1), h⟩⟩) ∧
    ∃ h, eqGammaOne (r := 2) (N := 2) ⟨![0, 0, 1, 2], by decide⟩ ⟨![0, 1, 2, 2], by decide⟩
      [(1, 1), (1, 0)] 0 = ⟨Unit, fun _ => ⟨([(1, 1), (1, 0)], 0), h⟩⟩ := by
  constructor <;> refine ⟨by decide, ?_⟩ <;> rw [eqGammaOne, dif_pos (by decide)] <;> rfl

section Crossing

open ComplementaryLemmas.NStepFlag

/-- The equivariant upward crossing exists for every dimension sequence and every two colours. -/
theorem nonempty_eqCrossingImage {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Nonempty (EqCrossingImage k i j) := by
  obtain ⟨f, hf, -, hv⟩ := exists_eqCrossing_up k i j
  exact ⟨⟨f, hf, fun a b h => hv h a b⟩⟩

/-- The equivariant upward crossing is determined by its values on the `ξ`-monomials. -/
theorem subsingleton_eqCrossingImage {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Subsingleton (EqCrossingImage k i j) := by
  refine ⟨fun c c' => ?_⟩
  have h : c.toHom = c'.toHom := ext_eqStrandDiagram c.isBimod.2 c'.isBimod.2 fun h a b =>
    (c.apply_xi a b h).trans (c'.apply_xi a b h).symm
  cases c
  cases c'
  cases h
  rfl

/-- The equivariant upward crossing is a 2-morphism of degree `-i·j`, from `E_i E_j 1_λ{t}` to
`E_j E_i 1_λ{t + i·j}`. -/
theorem eqCrossingImage_mem_eqTwoMorphisms {r : ℕ} {k : DimSeq r} {i j : Fin r}
    (c : EqCrossingImage k i j) (t : ℤ) :
    c.toHom ∈ eqTwoMorphisms k [(1, i), (1, j)] [(1, j), (1, i)] (t + wordShift k [(1, i), (1, j)])
      (t + CartanMatrix.A r i j + wordShift k [(1, j), (1, i)]) := by
  obtain ⟨f, hf, hd, hv⟩ := exists_eqCrossing_up k i j
  have h : c.toHom = f := ext_eqStrandDiagram c.isBimod.2 hf.2 fun h a b =>
    (c.apply_xi a b h).trans (hv h a b).symm
  rw [h]
  exact mem_eqTwoMorphisms_of hf hd fun h₁ h₂ => by rw [wordShift_up_swap h₁ h₂]; ring

/-- The signed relation (4.11): for two colours `i ≠ j` the equivariant upward crossing after the
upward crossing is the identity if they are distant, and `(i - j) (ξ_i - ξ_j)` if they are
adjacent. -/
theorem eqCrossingImage_eqCrossingImage {r : ℕ} {k : DimSeq r} {i j : Fin r} (hij : i ≠ j)
    (c : EqCrossingImage k i j) (c' : EqCrossingImage k j i)
    (h : (signedAction [(1, i), (1, j)] k).isSome) (h' : (signedAction [(1, j), (1, i)] k).isSome)
    (a b : ℕ) : c'.toHom (c.toHom (eqStrandDiagram k [(1, i), (1, j)] [(a, 1), (b, 1)])) =
      if CartanMatrix.A r i j = 0 then eqStrandDiagram k [(1, i), (1, j)] [(a, 1), (b, 1)]
      else ((i : ℤ) - j) • (eqStrandDiagram k [(1, i), (1, j)] [(a + 1, 1), (b, 1)] -
        eqStrandDiagram k [(1, i), (1, j)] [(a, 1), (b + 1, 1)]) := by
  rw [c.apply_xi _ _ h, eqCrossingValue, if_neg hij, CartanMatrix.A, Matrix.of_apply, if_neg hij]
  by_cases h₁ : (j : ℕ) + 1 = i
  · have h₂ : ¬(i : ℕ) + 1 = j := by omega
    rw [if_pos h₁, if_pos (Or.inr h₁), if_neg (by decide), map_sub, c'.apply_xi _ _ h',
      c'.apply_xi _ _ h', eqCrossingValue, eqCrossingValue, if_neg hij.symm, if_neg hij.symm,
      if_neg h₂, if_neg h₂, ← h₁]
    simp
  · rw [if_neg h₁, c'.apply_xi _ _ h', eqCrossingValue, if_neg hij.symm]
    by_cases h₂ : (i : ℕ) + 1 = j
    · rw [if_pos h₂, if_pos (Or.inl h₂), if_neg (by decide), ← h₂]
      simp
    · rw [if_neg h₂, if_neg (not_or.2 ⟨h₂, h₁⟩), if_pos rfl]

/-- The equivariant downward crossing exists for every dimension sequence and every two colours. -/
theorem nonempty_eqCrossingImageDown {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Nonempty (EqCrossingImageDown k i j) := by
  obtain ⟨f, hf, -, hv⟩ := exists_eqCrossing_down k i j
  exact ⟨⟨f, hf, fun a b h => hv h a b⟩⟩

/-- The equivariant downward crossing is determined by its values on the `ξ`-monomials. -/
theorem subsingleton_eqCrossingImageDown {r : ℕ} (k : DimSeq r) (i j : Fin r) :
    Subsingleton (EqCrossingImageDown k i j) := by
  refine ⟨fun c c' => ?_⟩
  have h : c.toHom = c'.toHom := ext_eqStrandDiagram c.isBimod.2 c'.isBimod.2 fun h a b =>
    (c.apply_xi a b h).trans (c'.apply_xi a b h).symm
  cases c
  cases c'
  cases h
  rfl

/-- The equivariant downward crossing is a 2-morphism of degree `-i·j`. -/
theorem eqCrossingImageDown_mem_eqTwoMorphisms {r : ℕ} {k : DimSeq r} {i j : Fin r}
    (c : EqCrossingImageDown k i j) (t : ℤ) :
    c.toHom ∈ eqTwoMorphisms k [(-1, i), (-1, j)] [(-1, j), (-1, i)]
      (t + wordShift k [(-1, i), (-1, j)])
      (t + CartanMatrix.A r i j + wordShift k [(-1, j), (-1, i)]) := by
  obtain ⟨f, hf, hd, hv⟩ := exists_eqCrossing_down k i j
  have h : c.toHom = f := ext_eqStrandDiagram c.isBimod.2 hf.2 fun h a b =>
    (c.apply_xi a b h).trans (hv h a b).symm
  rw [h]
  exact mem_eqTwoMorphisms_of hf hd fun h₁ h₂ => by rw [wordShift_down_swap h₁ h₂]; ring

end Crossing

/-- `ΓG(dot)` is a 2-morphism `E_i 1_λ → E_i 1_λ{-2}`: a bimodule map of degree `2`. -/
theorem eqDotImage_mem_eqTwoMorphisms {r : ℕ} (k : DimSeq r) (i : Fin r) :
    eqDotImage k (1, i) ∈ eqTwoMorphisms k [(1, i)] [(1, i)] 0 (-2) := by
  refine ⟨⟨fun a x => mul_left_comm _ _ _, fun b x => mul_left_comm _ _ _⟩, fun e x hx => ?_⟩
  simp only [eqIteratedDeg, eqCohomDeg] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (i.succ.castSucc, 0) * p, ?_, ?_⟩
  · have h := (isWeightedHomogeneous_X (R := ℚ) cohomWeight (i.succ.castSucc, 0)).mul hp
    change IsWeightedHomogeneous cohomWeight (X (i.succ.castSucc, 0) * p) _
    convert h using 1
    simp only [cohomWeight]; ring
  · exact map_mul (Ideal.Quotient.mk _) _ _

end NStepFlag.EqSanity

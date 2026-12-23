import Canon.RepresentationTheory.Modular.Demazure.Operator
import Mathlib.Algebra.DualNumber
import Canon.Models.Coxeter.SimpleInjective

open TensorProduct Matrix

namespace SymmetricAlgebra
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Generators of `S_T` sit in degree `2`.
Catalogue: rt-con-symmetric-algebra-s-t-base-ring-t. -/
theorem ι_mem_doubledGrading_two (x : M) : ι R M x ∈ doubledGrading R M 2 := by
  rw [doubledGrading, if_pos even_two, Nat.div_self two_pos, pow_one]
  exact LinearMap.mem_range_self _ x

/-- `S_T` has nothing in odd degree: the degree-one piece is zero.
Catalogue: rt-con-symmetric-algebra-s-t-base-ring-t. -/
theorem doubledGrading_one : doubledGrading R M 1 = ⊥ := by
  rw [doubledGrading, if_neg Nat.not_even_one]

/-- The unit lies in degree `0`.
Catalogue: rt-con-symmetric-algebra-s-t-base-ring-t. -/
theorem one_mem_doubledGrading_zero : (1 : SymmetricAlgebra R M) ∈ doubledGrading R M 0 := by
  have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
  rw [doubledGrading, if_pos h0, Nat.zero_div, pow_zero]
  exact Submodule.one_le.mp le_rfl

/-- Degree-one generators lie in `S^+`.
Catalogue: rt-con-field-specialized-symmetric-algebra-s-k. -/
theorem ι_mem_augmentationIdeal (x : M) : ι R M x ∈ augmentationIdeal R M := by
  rw [augmentationIdeal, RingHom.mem_ker]
  exact algebraMapInv_ι x

/-- `S^+` is proper: `1 ∉ S^+` over a nonzero ring.
Catalogue: rt-con-field-specialized-symmetric-algebra-s-k. -/
theorem one_notMem_augmentationIdeal [Nontrivial R] :
    (1 : SymmetricAlgebra R M) ∉ augmentationIdeal R M := by
  rw [augmentationIdeal, RingHom.mem_ker, map_one]
  exact one_ne_zero

end SymmetricAlgebra

namespace RootPairing
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (k : Type*) [Field k]

/-- The extended pairing gives `⟨α, α^∨⟩ = 2` on `S_k^1`.
Catalogue: rt-con-field-specialized-symmetric-algebra-s-k. -/
theorem corootPairingK_self [CharZero R] [P.IsCrystallographic] (i : ι) :
    P.corootPairingK k i (1 ⊗ₜ P.rootSpanMem ℤ i) = 2 := by
  simp only [corootPairingK, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul, coroot'In_rootSpanMem_eq_pairingIn, pairingIn_same,
    AlgebraTensorModule.rid_tmul, zsmul_eq_mul, Int.cast_ofNat, mul_one]

/-- The reflection identity `s_α(μ) = μ - ⟨μ, α^∨⟩ α` on the generators `μ = 1 ⊗ β` of `S_k^1`
(AJS D.7): `1 ⊗ s_i(β_j) = 1 ⊗ β_j - ⟨1 ⊗ β_j, α_i^∨⟩ (1 ⊗ β_i)`.
Catalogue: rt-con-field-specialized-symmetric-algebra-s-k. -/
theorem one_tmul_rootSpanMem_reflectionPerm [CharZero R] [P.IsCrystallographic] (i j : ι) :
    ((1 : k) ⊗ₜ[ℤ] P.rootSpanMem ℤ (P.reflectionPerm i j) : k ⊗[ℤ] P.rootSpan ℤ) =
      1 ⊗ₜ P.rootSpanMem ℤ j -
        P.corootPairingK k i (1 ⊗ₜ P.rootSpanMem ℤ j) • (1 ⊗ₜ P.rootSpanMem ℤ i) := by
  have hz : P.rootSpanMem ℤ (P.reflectionPerm i j) =
      P.rootSpanMem ℤ j - P.pairingIn ℤ j i • P.rootSpanMem ℤ i := by
    apply Subtype.ext
    simp only [root_reflectionPerm, reflection_apply_root, rootSpanMem, SetLike.mk_smul_mk,
      AddSubgroupClass.coe_sub, sub_right_inj]
    rw [← P.algebraMap_pairingIn ℤ, algebraMap_smul]
  rw [hz, tmul_sub, tmul_smul]
  simp only [corootPairingK, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul, coroot'In_rootSpanMem_eq_pairingIn, AlgebraTensorModule.rid_tmul,
    zsmul_eq_mul, mul_one, sub_right_inj]
  rw [← Int.cast_smul_eq_zsmul k]

/-- `⟨h_α, α^∨⟩ = 2`: evaluating `S → ℤ` along the coroot `α^∨` sends `h_α` to `2`.
Catalogue: rt-con-s-sym-z-localizations-s-s-their-units. -/
theorem lift_coroot'In_hRoot [CharZero R] [P.IsCrystallographic] (i : ι) :
    SymmetricAlgebra.lift (P.coroot'In ℤ i) (P.hRoot i) = 2 := by
  rw [hRoot, SymmetricAlgebra.lift_ι_apply, coroot'In_rootSpanMem_eq_pairingIn, pairingIn_same]

/-- `h_α ∈ S^+`: the generator `h_α` has positive degree (no constant term).
Catalogue: rt-con-s-sym-z-localizations-s-s-their-units. -/
theorem hRoot_mem_augmentationIdeal (i : ι) :
    P.hRoot i ∈ SymmetricAlgebra.augmentationIdeal ℤ (P.rootSpan ℤ) :=
  SymmetricAlgebra.ι_mem_augmentationIdeal _

/-- `⟨h_α, α^∨⟩ = 2` in `k`: evaluating `S_k → k` along the extended coroot pairing sends the
image of `h_α` to `2`.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem lift_corootPairingK_hRootK [CharZero R] [P.IsCrystallographic] (i : ι) :
    SymmetricAlgebra.lift (P.corootPairingK k i) (P.hRootK k i) = 2 := by
  rw [hRootK, SymmetricAlgebra.lift_ι_apply]
  simp only [corootPairingK, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul, coroot'In_rootSpanMem_eq_pairingIn, pairingIn_same,
    AlgebraTensorModule.rid_tmul, zsmul_eq_mul, Int.cast_ofNat, mul_one]

/-- Each `h_α` lies in the ideal at which `Ŝ_k` is completed.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem hRootK_mem_rootIdealK (i : ι) : P.hRootK k i ∈ P.rootIdealK k :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The completion ideal lies in `S_k^+` (it is the ideal of the origin, not of another point).
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem rootIdealK_le_augmentationIdeal :
    P.rootIdealK k ≤ SymmetricAlgebra.augmentationIdeal k (k ⊗[ℤ] P.rootSpan ℤ) := by
  rw [rootIdealK, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact SymmetricAlgebra.ι_mem_augmentationIdeal _

/-- The completion ideal is proper, so `Ŝ_k` is not the zero ring by construction.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem rootIdealK_ne_top : P.rootIdealK k ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  exact fun h =>
    SymmetricAlgebra.one_notMem_augmentationIdeal (P.rootIdealK_le_augmentationIdeal k h)

/-- `Ŝ_k` is not the zero ring: it maps onto `S_k / ⟨h_α⟩ ≠ 0`.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem nontrivial_completedSymK : Nontrivial (P.CompletedSymK k) := by
  have : Nontrivial (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ) ⧸ P.rootIdealK k) :=
    Ideal.Quotient.nontrivial_iff.mpr (P.rootIdealK_ne_top k)
  exact (AdicCompletion.evalOneₐ (P.rootIdealK k)).toRingHom.domain_nontrivial

/-- The image of each `h_α` in `Ŝ_k` vanishes in the residue ring `S_k / ⟨h_α⟩`: `Ŝ_k` is
completed at the origin.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem evalOneₐ_algebraMap_hRootK (i : ι) : AdicCompletion.evalOneₐ (P.rootIdealK k)
    (algebraMap _ (P.CompletedSymK k) (P.hRootK k i)) = 0 := by
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact P.hRootK_mem_rootIdealK k i

variable {P} [CharZero R] (b : P.Base)

/-- Every `h_a`, `a ∈ R⁺`, is a unit in `S^∅`.
Catalogue: rt-con-s-sym-z-localizations-s-s-their-units. -/
theorem Base.isUnit_hRoot_localizedSym_empty {i : ι} (hi : b.IsPos i) :
    IsUnit (algebraMap _ (b.LocalizedSym ∅) (P.hRoot i)) :=
  IsLocalization.map_units (M := b.posRootSubmonoid ∅) (b.LocalizedSym ∅)
    (⟨P.hRoot i, Submonoid.subset_closure ⟨i, ⟨hi, Set.notMem_empty i⟩, rfl⟩⟩ :
      b.posRootSubmonoid ∅)

/-- Every `h_a`, `a ∈ R⁺`, `a ≠ β`, is a unit in `S^β`.
Catalogue: rt-con-s-sym-z-localizations-s-s-their-units. -/
theorem Base.isUnit_hRoot_localizedSym_singleton {i β : ι} (hi : b.IsPos i) (hne : i ≠ β) :
    IsUnit (algebraMap _ (b.LocalizedSym {β}) (P.hRoot i)) :=
  IsLocalization.map_units (M := b.posRootSubmonoid {β}) (b.LocalizedSym {β})
    (⟨P.hRoot i, Submonoid.subset_closure ⟨i, ⟨hi, hne⟩, rfl⟩⟩ :
      b.posRootSubmonoid {β})

/-- Every `1 ⊗ h_a`, `a ∈ R⁺`, is a unit in the ring `S_k^∅`.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem Base.isUnit_hRootK_localizedSymK_empty {i : ι} (hi : b.IsPos i) :
    IsUnit (algebraMap _ (b.LocalizedSymK k ∅) (P.hRootK k i)) :=
  IsLocalization.map_units (b.LocalizedSymK k ∅)
    (⟨P.hRootK k i, Submonoid.subset_closure ⟨i, ⟨hi, Set.notMem_empty i⟩, rfl⟩⟩ :
      Submonoid.closure (P.hRootK k '' {j | b.IsPos j ∧ j ∉ (∅ : Set ι)}))

/-- Every `1 ⊗ h_a`, `a ∈ R⁺`, `a ≠ β`, is a unit in the ring `S_k^β`.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem Base.isUnit_hRootK_localizedSymK_singleton {i β : ι} (hi : b.IsPos i) (hne : i ≠ β) :
    IsUnit (algebraMap _ (b.LocalizedSymK k {β}) (P.hRootK k i)) :=
  IsLocalization.map_units (b.LocalizedSymK k {β})
    (⟨P.hRootK k i, Submonoid.subset_closure ⟨i, ⟨hi, hne⟩, rfl⟩⟩ :
      Submonoid.closure (P.hRootK k '' {j | b.IsPos j ∧ j ∉ ({β} : Set ι)}))

/-- Excluding every root inverts nothing: `S^{R} = S` (the generating submonoid is trivial).
Catalogue: rt-con-s-sym-z-localizations-s-s-their-units. -/
theorem Base.posRootSubmonoid_univ : b.posRootSubmonoid Set.univ = ⊥ := by
  simp only [Base.posRootSubmonoid, Set.mem_univ, not_true_eq_false, and_false,
    Set.ofPred_false, Set.image_empty, Submonoid.closure_empty]

/-- Excluding every root inverts nothing in `S_k` either: `S_k^{R} = S_k` (the localization map
is bijective), while `S_k^∅` inverts every positive `h_a`.
Catalogue: rt-con-s-k-s-k-s-k-completion-k. -/
theorem Base.bijective_algebraMap_localizedSymK_univ :
    Function.Bijective (algebraMap (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ))
      (b.LocalizedSymK k Set.univ)) := by
  refine (IsLocalization.atUnits _ (Submonoid.closure (P.hRootK k '' {i | b.IsPos i ∧
    i ∉ (Set.univ : Set ι)})) (S := b.LocalizedSymK k Set.univ) ?_).bijective
  simp only [Set.mem_univ, not_true_eq_false, and_false, Set.ofPred_false, Set.image_empty,
    Submonoid.closure_empty, bot_le]

end RootPairing

namespace MvPolynomial
variable {σ k G : Type*} [CommRing k] [Monoid G] [MulSemiringAction G (MvPolynomial σ k)]

/-- `⟨R_+^G⟩` lies in the augmentation ideal (positive degree).
Catalogue: rt-def-coinvariant-algebra. -/
theorem coinvariantIdeal_le_ker_constantCoeff :
    coinvariantIdeal σ k G ≤ RingHom.ker (constantCoeff : MvPolynomial σ k →+* k) := by
  rw [coinvariantIdeal, Ideal.span_le]
  rintro f ⟨-, n, hn, hf⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, constantCoeff_eq]
  exact hf.coeff_eq_zero (by simpa only [map_zero, ne_eq] using hn.ne)

/-- The coinvariant algebra of a nonzero ring is nonzero: `1 ∉ ⟨R_+^G⟩`.
Catalogue: rt-def-coinvariant-algebra. -/
theorem one_notMem_coinvariantIdeal [Nontrivial k] :
    (1 : MvPolynomial σ k) ∉ coinvariantIdeal σ k G :=
  fun h => by
    simpa only [RingHom.mem_ker, map_one, one_ne_zero] using
      coinvariantIdeal_le_ker_constantCoeff h

/-- No variables: `⟨R_+^G⟩ = 0`, so `C = k`.
Catalogue: rt-def-coinvariant-algebra. -/
theorem coinvariantIdeal_of_isEmpty [IsEmpty σ] : coinvariantIdeal σ k G = ⊥ := by
  rw [eq_bot_iff, coinvariantIdeal, Ideal.span_le]
  rintro f ⟨-, n, hn, hf⟩
  rw [SetLike.mem_coe, Ideal.mem_bot]
  ext d
  rw [Subsingleton.elim d 0, coeff_zero]
  exact hf.coeff_eq_zero (by simpa only [map_zero, ne_eq] using hn.ne)

/-- An invariant variable lies in `⟨R_+^G⟩`.
Catalogue: rt-def-coinvariant-algebra. -/
theorem X_mem_coinvariantIdeal (i : σ) (h : ∀ g : G, g • (X i : MvPolynomial σ k) = X i) :
    X i ∈ coinvariantIdeal σ k G :=
  Ideal.subset_span ⟨h, 1, one_pos, isHomogeneous_X k i⟩

end MvPolynomial

namespace MvPolynomial

/-- The sign automorphism `X ↦ -X` of `k[X]` (one variable, indexed by `Unit`). -/
noncomputable def negXAlgEquiv (k : Type*) [CommRing k] :
    MvPolynomial Unit k ≃ₐ[k] MvPolynomial Unit k :=
  AlgEquiv.ofAlgHom (aeval fun _ => -X ()) (aeval fun _ => -X ())
    (by ext; simp) (by ext; simp)

/-- The group `ℤˣ = {±1}` of order `2` acting on `k[X]` by `X ↦ ±X`. -/
noncomputable def signAlgEquivHom (k : Type*) [CommRing k] :
    ℤˣ →* (MvPolynomial Unit k ≃ₐ[k] MvPolynomial Unit k) :=
  MonoidHom.mk' (fun u => if u = 1 then 1 else negXAlgEquiv k) fun u v => by
    have h : negXAlgEquiv k * negXAlgEquiv k = 1 := by
      apply AlgEquiv.coe_toAlgHom_injective
      ext
      simp [negXAlgEquiv]
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp [h]

/-- Under the sign action `X ↦ -X` of `{±1}` on `k[X]` (`2 ≠ 0` in `k`), the non-invariant
variable `X` is not in `⟨R_+^G⟩ = ⟨X²⟩`: only invariants generate, so `C = k[X]/⟨X²⟩ ≠ k`.
Catalogue: rt-def-coinvariant-algebra. -/
theorem X_notMem_coinvariantIdeal_sign {k : Type*} [Field k] (hk : (2 : k) ≠ 0) :
    letI := MulSemiringAction.compHom (MvPolynomial Unit k) (signAlgEquivHom k)
    X () ∉ coinvariantIdeal Unit k ℤˣ := by
  let _ := MulSemiringAction.compHom (MvPolynomial Unit k) (signAlgEquivHom k)
  let φ : MvPolynomial Unit k →ₐ[k] DualNumber k := aeval fun _ => DualNumber.eps
  have hle : coinvariantIdeal Unit k ℤˣ ≤ RingHom.ker φ := by
    rw [coinvariantIdeal, Ideal.span_le]
    rintro f ⟨hinv, n, hn, hf⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmono : f = monomial (Finsupp.single () n) (coeff (Finsupp.single () n) f) := by
      ext d
      have hd : d = Finsupp.single () (d ()) := by
        ext
        simp
      rw [coeff_monomial]
      split_ifs with h
      · rw [h]
      · refine hf.coeff_eq_zero fun hdeg => h ?_
        rw [hd, Finsupp.degree_single] at hdeg
        rw [hd, hdeg]
    generalize coeff (Finsupp.single () n) f = c at hmono
    subst hmono
    show aeval _ _ = 0
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      have hneg := hinv (-1)
      change signAlgEquivHom k (-1) • (monomial (Finsupp.single () 1) c : MvPolynomial Unit k) = _
        at hneg
      rw [AlgEquiv.smul_def] at hneg
      have hc := congrArg (coeff (Finsupp.single () 1)) hneg
      simp [signAlgEquivHom, negXAlgEquiv, aeval_monomial] at hc
      obtain rfl : c = 0 :=
        (mul_eq_zero.mp (show (2 : k) * c = 0 by linear_combination -hc)).resolve_left hk
      rw [map_zero, map_zero]
    · rw [aeval_monomial, Finsupp.prod_single_index (by exact pow_zero _)]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [pow_add, sq, DualNumber.eps_mul_eps, zero_mul, mul_zero]
  intro hX
  have := congrArg TrivSqZeroExt.snd (hle hX)
  simp [φ] at this

end MvPolynomial

/-- Mathlib's `DomMulAct` action of `Wᵐᵒᵖ` is the source's `(w f)(x) = f(x w)`.
Catalogue: rt-con-demazure-bgg-divided-difference-operator. -/
theorem Pi.rightTranslate_apply {W K : Type*} [Mul W] (w : W) (f : W → K) (x : W) :
    Pi.rightTranslate w f x = f (x * w) := by
  rw [Pi.rightTranslate, DomMulAct.smul_apply, Equiv.symm_apply_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

/-- `(w f)(x) = f(x w)` is a left action.
Catalogue: rt-con-demazure-bgg-divided-difference-operator. -/
theorem Pi.rightTranslate_mul {W K : Type*} [Monoid W] (w w' : W) (f : W → K) :
    Pi.rightTranslate (w * w') f = Pi.rightTranslate w (Pi.rightTranslate w' f) := by
  ext x
  simp only [Pi.rightTranslate_apply, mul_assoc]

namespace CoxeterSystem
variable {B W K : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Field K]
  [MulSemiringAction W K] (α : B → K)

/-- `A_α` kills constant functions.
Catalogue: rt-con-demazure-bgg-divided-difference-operator. -/
theorem divDiff_const (i : B) (c : K) : cs.divDiff α i (fun _ => c) = 0 := by
  ext w
  simp only [divDiff, sub_self, zero_div, Pi.zero_apply]

/-- `w(α) · (A_α f)(w) = f(w s_α) - f(w)`.
Catalogue: rt-con-demazure-bgg-divided-difference-operator. -/
theorem divDiff_mul_smul (i : B) (f : W → K) (w : W) (h : w • α i ≠ 0) :
    cs.divDiff α i f w * (w • α i) = f (w * cs.simple i) - f w :=
  div_mul_cancel₀ _ h

/-- `A_α ∘ A_α = 0` when `s_α(α) = -α`.
Catalogue: rt-con-demazure-bgg-divided-difference-operator. -/
theorem divDiff_divDiff (i : B) (h : cs.simple i • α i = -α i) (f : W → K) :
    cs.divDiff α i (cs.divDiff α i f) = 0 := by
  ext w
  simp only [divDiff, mul_assoc, simple_mul_simple_self, mul_one, mul_smul, h, smul_neg,
    div_neg, ← neg_div, neg_sub, sub_self, zero_div, Pi.zero_apply]

/-- `α · Δ_α(a) = s_α(a) - a` (the source's sign).
Catalogue: rt-def-demazure-operator-5. -/
theorem mul_demazure (i : B) (a : K) (h : α i ≠ 0) :
    α i * cs.demazure α i a = cs.simple i • a - a :=
  mul_inv_cancel_left₀ h _

/-- `Δ_α` kills `s_α`-invariants.
Catalogue: rt-def-demazure-operator-5. -/
theorem demazure_of_smul_eq (i : B) (a : K) (h : cs.simple i • a = a) :
    cs.demazure α i a = 0 := by
  simp only [demazure, h, sub_self, mul_zero]

/-- `Δ_{i :: ω} = Δ_i ∘ Δ_ω`.
Catalogue: rt-def-demazure-operator-5. -/
theorem demazureWord_cons (i : B) (ω : List B) :
    cs.demazureWord α (i :: ω) = cs.demazure α i ∘ cs.demazureWord α ω := by rfl

/-- The empty word has coefficients `δ_1`.
Catalogue: rt-con-coefficients-b-w-expressing-delta-w-group-algebra-basis. -/
theorem demazureCoeffWord_nil : cs.demazureCoeffWord α [] = Finsupp.single 1 1 := by rfl

/-- `Δ_ω(a) = Σ_{w'} b(w') w'(a)` for every word `ω`.
Catalogue: rt-con-coefficients-b-w-expressing-delta-w-group-algebra-basis. -/
theorem demazureWord_eq_sum (ω : List B) (a : K) :
    cs.demazureWord α ω a = (cs.demazureCoeffWord α ω).sum fun u c => c * (u • a) := by
  induction ω with
  | nil =>
    simp only [demazureWord, List.foldr_nil, id_eq, demazureCoeffWord_nil, one_smul, zero_mul,
      Finsupp.sum_single_index, one_mul]
  | cons i ω ih =>
    rw [demazureWord_cons, Function.comp_apply, ih]
    show _ = Finsupp.sum ((α i)⁻¹ • (Finsupp.mapDomain (cs.simple i * ·)
      ((cs.demazureCoeffWord α ω).mapRange (cs.simple i • ·) (smul_zero _)) -
        cs.demazureCoeffWord α ω)) _
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _),
      Finsupp.sum_sub_index (fun _ _ _ => by simp only [smul_eq_mul]; ring),
      Finsupp.sum_mapDomain_index (fun _ => by simp only [smul_eq_mul, mul_zero, zero_mul])
        (fun _ _ _ => by simp only [smul_eq_mul]; ring),
      Finsupp.sum_mapRange_index (fun _ => by simp only [smul_eq_mul, mul_zero, zero_mul])]
    simp only [demazure, Finsupp.sum, Finset.smul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [smul_eq_mul, smul_mul', mul_smul]
    ring

/-- `Δ_ω(1) = 1` for the empty word and `0` otherwise.
Catalogue: rt-def-demazure-operator-5. -/
theorem demazureWord_one (ω : List B) :
    cs.demazureWord α ω 1 = if ω = [] then 1 else 0 := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    rw [demazureWord_cons, Function.comp_apply, ih, if_neg (List.cons_ne_nil i ω)]
    split_ifs <;> simp only [demazure, smul_one, smul_zero, sub_self, mul_zero]

variable [Fintype W] [DecidableEq W]

end CoxeterSystem

namespace DemazureConjModel

open CoxeterSystem ComplexConjugate

/-- Complex conjugation squares to the identity ring endomorphism. -/
theorem conj_mul_conj : (starRingEnd ℂ) * (starRingEnd ℂ) = 1 :=
  RingHom.ext Complex.conj_conj

/-- Conjugation at every index satisfies the Coxeter relations. -/
theorem isLiftable_conj {B : Type*} (M : CoxeterMatrix B) :
    M.IsLiftable fun _ : B => starRingEnd ℂ :=
  fun _ _ => by rw [conj_mul_conj, one_pow]

/-- A Coxeter system acting on `ℂ`, every simple reflection by conjugation. -/
noncomputable def conjHom {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* (ℂ →+* ℂ) :=
  cs.lift ⟨fun _ => starRingEnd ℂ, isLiftable_conj M⟩

/-- The Coxeter group of type `A₁ × A₁` (`I₂(2)`). -/
abbrev W2 := (CoxeterMatrix.I 0).Group

/-- Its Coxeter system. -/
abbrev cs2 : CoxeterSystem (CoxeterMatrix.I 0) W2 := (CoxeterMatrix.I 0).toCoxeterSystem

/-- `A₁ × A₁` acting on `ℂ` by conjugation. -/
noncomputable scoped instance : MulSemiringAction W2 ℂ :=
  MulSemiringAction.compHom ℂ (conjHom cs2)

/-- In `A₁ × A₁`, each simple reflection acts by conjugation. -/
theorem simple_smul_conj (i : Fin 2) (z : ℂ) : cs2.simple i • z = conj z := by
  show conjHom cs2 (cs2.simple i) z = _
  rw [conjHom, cs2.lift_apply_simple (isLiftable_conj _)]

/-- The non-realization `α = (1, i)` of `A₁ × A₁`. -/
noncomputable def αconj : Fin 2 → ℂ := ![1, Complex.I]

/-- `s₀ s₁ = s₁ s₀` in `A₁ × A₁`. -/
theorem simple_comm : cs2.simple 0 * cs2.simple 1 = cs2.simple 1 * cs2.simple 0 := by
  have h := cs2.simple_mul_simple_pow 0 1
  have h2 : (CoxeterMatrix.I 0) 0 1 = 2 := rfl
  rw [h2, pow_two, ← mul_assoc, mul_eq_one_iff_eq_inv, inv_simple] at h
  calc cs2.simple 0 * cs2.simple 1 = cs2.simple 0 * cs2.simple 1 * cs2.simple 0 * cs2.simple 0 :=
        (simple_mul_simple_cancel_right _ _).symm
    _ = cs2.simple 1 * cs2.simple 0 := by rw [h]

/-- `s_i s_j` has length two for `i ≠ j` in `A₁ × A₁`. -/
theorem isReduced_pair {i j : Fin 2} (hij : i ≠ j) : cs2.IsReduced [i, j] := by
  show cs2.length (cs2.wordProd [i, j]) = 2
  rw [wordProd_cons, wordProd_singleton]
  rcases cs2.length_mul_simple (cs2.simple i) j with h | h
  · rw [h, length_simple]
  · rw [length_simple, Nat.add_eq_right, length_eq_zero_iff, mul_eq_one_iff_eq_inv,
      inv_simple] at h
    exact absurd h (CoxeterSimple.simple_ne cs2 hij)

/-- The Coxeter group of type `A₁`. -/
abbrev W1 := (CoxeterMatrix.A 1).Group

/-- Its Coxeter system. -/
abbrev cs1 : CoxeterSystem (CoxeterMatrix.A 1) W1 := (CoxeterMatrix.A 1).toCoxeterSystem

/-- `A₁` acting on `ℂ` by conjugation. -/
noncomputable scoped instance : MulSemiringAction W1 ℂ :=
  MulSemiringAction.compHom ℂ (conjHom cs1)

/-- In `A₁`, the simple reflection acts by conjugation. -/
theorem simple_smul_conj₁ (i : Fin 1) (z : ℂ) : cs1.simple i • z = conj z := by
  show conjHom cs1 (cs1.simple i) z = _
  rw [conjHom, cs1.lift_apply_simple (isLiftable_conj _)]

/-- The Cartan matrix `(2)` of type `A₁`. -/
def cartanA1 : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2

/-- The simple root `α = i` of `A₁` on `ℂ`. -/
noncomputable def αA1 : Fin 1 → ℂ := fun _ => Complex.I

/-- `ℤˣ → A₁`, `-1 ↦ s`. -/
noncomputable def unitsToA1 : ℤˣ →* W1 :=
  MonoidHom.mk' (fun u => if u = 1 then 1 else cs1.simple 0) fun u v => by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hne, -CoxeterMatrix.toCoxeterSystem_simple]

/-- `A₁ → ℤˣ`, `s ↦ -1`. -/
def a1ToUnits : W1 →* ℤˣ :=
  cs1.lift ⟨fun _ => -1, fun _ _ => by rw [neg_one_mul, neg_neg, one_pow]⟩

/-- `a1ToUnits` sends `s` to `-1`. -/
theorem a1ToUnits_simple (i : Fin 1) : a1ToUnits (cs1.simple i) = -1 :=
  cs1.lift_apply_simple _ i

/-- `A₁` is `ℤˣ`. -/
noncomputable def unitsEquivA1 : ℤˣ ≃* W1 :=
  MonoidHom.toMulEquiv unitsToA1 a1ToUnits
    (MonoidHom.ext fun u => by
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp [unitsToA1]
      · simp [unitsToA1, hne, a1ToUnits_simple, -CoxeterMatrix.toCoxeterSystem_simple])
    (cs1.ext_simple fun i => by
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      rw [Subsingleton.elim i 0]
      simp [unitsToA1, hne, a1ToUnits_simple, -CoxeterMatrix.toCoxeterSystem_simple])

/-- `A₁` is finite. -/
noncomputable scoped instance : Fintype W1 := Fintype.ofEquiv ℤˣ unitsEquivA1.toEquiv

/-- Equality in `A₁` is decided classically. -/
noncomputable scoped instance : DecidableEq W1 := Classical.decEq _

/-- `A₁ = {1, s}`. -/
theorem w1_cases (w : W1) : w = 1 ∨ w = cs1.simple 0 := by
  have h := unitsEquivA1.apply_symm_apply w
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or (unitsEquivA1.symm w) with h1 | h1 <;> rw [h1] at h
  · left
    rw [← h, map_one]
  · right
    rw [← h]
    show unitsToA1 (-1) = _
    simp [unitsToA1, hne]

/-- `s ≠ 1` in `A₁`. -/
theorem simple_ne_one₁ : cs1.simple 0 ≠ 1 := by
  intro h
  have := congrArg a1ToUnits h
  rw [a1ToUnits_simple, map_one] at this
  exact absurd this (by decide)

end DemazureConjModel

namespace CoxeterSystem

section RegimeKiller
variable {B W K : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Field K]
  [MulSemiringAction W K] (α : B → K)

/-- In the regime, `s_i • α_i = -α_i` (from `a_ii = 2` and `s_i • α_j = α_j - a_ij α_i`).
Catalogue: rt-def-demazure-operator-5. -/
theorem IsRootRealization.simple_smul_self {A : Matrix B B ℤ} (hα : cs.IsRootRealization A α)
    (i : B) : cs.simple i • α i = -α i := by
  rw [hα.simple_smul, hα.cartan_diag]
  push_cast
  ring

/-- A separating example: an object in which a simple reflection fixes its own root (over a field
with `2 ≠ 0`) is no root realization. Without this, such objects would be admitted (the conjugation model of
`A₁ × A₁` with `α = (1, i)`), and there `Δ` along two reduced words of one element differs.
Catalogue: rt-def-demazure-operator-5. -/
theorem not_isRootRealization_of_simple_smul_eq {A : Matrix B B ℤ} (h2 : (2 : K) ≠ 0) (i : B)
    (hfix : cs.simple i • α i = α i) : ¬ cs.IsRootRealization A α := by
  intro hα
  have h0 : α i ≠ 0 := by simpa only [one_smul] using hα.root_ne_zero 1 i
  have e := IsRootRealization.simple_smul_self cs α hα i
  rw [hfix] at e
  have e2 : (2 : K) * α i = 0 := by linear_combination e
  exact (mul_eq_zero.mp e2).elim h2 h0

end RegimeKiller

variable {B W K : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Field K]
  [MulSemiringAction W K] (α : B → K) {A : Matrix B B ℤ} (hα : cs.IsRootRealization A α)

include hα in
/-- `Δ_i(α_i) = -2` in the regime (the source's sign).
Catalogue: rt-def-demazure-operator-5. -/
theorem demazure_root (i : B) : cs.demazure α i (α i) = -2 := by
  have h0 : α i ≠ 0 := by simpa only [one_smul] using hα.root_ne_zero 1 i
  rw [demazure, hα.simple_smul, hα.cartan_diag]
  push_cast
  rw [show α i - 2 * α i - α i = α i * (-2) by ring, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- The Demazure operator of the identity is the identity, `Δ_1 = id`, stated with the
hypothesis `hα`.
Catalogue: rt-def-demazure-operator-5. -/
theorem demazureOp_one_inRegime : cs.demazureOp α hα 1 = id := by
  obtain ⟨h1, h2⟩ := (cs.exists_isReduced (1 : W)).choose_spec
  have hl : (cs.exists_isReduced (1 : W)).choose.length = 0 := by
    rw [← h1.eq, ← h2, length_one]
  rw [demazureOp, List.length_eq_zero_iff.mp hl]
  rfl

/-- Version of the expansion of `Δ_w` in the group-algebra basis, with the regime hypothesis `hα`:
`Δ_w(a) = Σ_{w'} b_w(w') w'(a)`.
Catalogue: rt-con-coefficients-b-w-expressing-delta-w-group-algebra-basis. -/
theorem demazureOp_eq_sum_inRegime (w : W) (a : K) :
    cs.demazureOp α hα w a = (cs.demazureCoeff α hα w).sum fun u c => c * (u • a) :=
  cs.demazureWord_eq_sum α _ a

/-- Version with the regime hypothesis `hα`: the Demazure operator applied to `1` is
`Δ_w(1) = δ_{w,1}`.
Catalogue: rt-def-demazure-operator-5. -/
theorem demazureOp_apply_one_inRegime [DecidableEq W] (w : W) :
    cs.demazureOp α hα w 1 = if w = 1 then 1 else 0 := by
  obtain ⟨hred, h1⟩ := (cs.exists_isReduced w).choose_spec
  rw [demazureOp]
  generalize (cs.exists_isReduced w).choose = ω at hred h1 ⊢
  rw [demazureWord_one]
  subst h1
  rcases ω with _ | ⟨i, ω⟩
  · simp only [↓reduceIte, wordProd_nil]
  · have : cs.wordProd (i :: ω) ≠ 1 := by
      intro h
      rw [IsReduced, h, length_one] at hred
      simp only [List.length_cons, Nat.right_eq_add, Nat.add_eq_zero_iff,
        List.length_eq_zero_iff, one_ne_zero, and_false] at hred
    simp only [reduceCtorEq, ↓reduceIte, this]

/-- Version with the regime hypothesis `hα`: for a simple reflection, `Δ_{s_α} = Δ_α`.
Catalogue: rt-def-demazure-operator-5. -/
theorem demazureOp_simple_inRegime (hinj : Function.Injective cs.simple) (i : B) :
    cs.demazureOp α hα (cs.simple i) = cs.demazure α i := by
  obtain ⟨hred, h1⟩ := (cs.exists_isReduced (cs.simple i)).choose_spec
  rw [demazureOp]
  generalize (cs.exists_isReduced (cs.simple i)).choose = ω at hred h1 ⊢
  have hl : ω.length = 1 := by rw [← hred.eq, ← h1, length_simple]
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [wordProd_singleton] at h1
  obtain rfl := hinj h1
  rfl

/-- Version with the regime hypothesis `hα`: the coefficients of a simple reflection are
`b_{s_α} = α⁻¹ (δ_{s_α} - δ_1)`.
Catalogue: rt-con-coefficients-b-w-expressing-delta-w-group-algebra-basis. -/
theorem demazureCoeff_simple_inRegime (hinj : Function.Injective cs.simple) (i : B) :
    cs.demazureCoeff α hα (cs.simple i) =
      (α i)⁻¹ • (Finsupp.single (cs.simple i) 1 - Finsupp.single 1 1) := by
  obtain ⟨hred, h1⟩ := (cs.exists_isReduced (cs.simple i)).choose_spec
  rw [demazureCoeff]
  generalize (cs.exists_isReduced (cs.simple i)).choose = ω at hred h1 ⊢
  have hl : ω.length = 1 := by rw [← hred.eq, ← h1, length_simple]
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [wordProd_singleton] at h1
  obtain rfl := hinj h1
  simp only [demazureCoeffWord, List.foldr_cons, List.foldr_nil, Finsupp.mapRange_single,
    smul_one, Finsupp.mapDomain_single, mul_one]

variable [Fintype W] [DecidableEq W]

/-- Version with the regime hypothesis `hα`: duality between the Kostant–Kumar functions and the
coefficients, `Σ_w η^w(v) b_w(u) = δ_{v,u}` once the `b`-matrix is invertible.
Catalogue: rt-def-function-w-kostant-kumar. -/
theorem kostantKumar_dual_inRegime (h : IsUnit (cs.demazureMatrix α hα).det) (v u : W) :
    ∑ w, cs.kostantKumar α hα w v * cs.demazureCoeff α hα w u = if v = u then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ h) v) u
  simpa only [kostantKumar, demazureMatrix, Matrix.mul_apply, of_apply, Matrix.one_apply]
    using this

/-- Version with the regime hypothesis `hα`: expansion of the action in terms of Demazure
operators, `v(a) = Σ_w Δ_w(a) η^w(v)` once the `b`-matrix is invertible.
Catalogue: rt-def-function-w-kostant-kumar. -/
theorem smul_eq_sum_demazureOp_kostantKumar_inRegime (h : IsUnit (cs.demazureMatrix α hα).det)
    (v : W) (a : K) : v • a = ∑ w, cs.demazureOp α hα w a * cs.kostantKumar α hα w v := by
  have e : ∀ w, cs.demazureOp α hα w a = ∑ u, cs.demazureCoeff α hα w u * (u • a) :=
    fun w => by
      rw [cs.demazureOp_eq_sum_inRegime, Finsupp.sum_fintype]
      exact fun _ => zero_mul _
  have key : ∀ u, ∑ w, cs.demazureCoeff α hα w u * (u • a) * cs.kostantKumar α hα w v =
      (if v = u then 1 else 0) * (u • a) := fun u => by
    rw [← cs.kostantKumar_dual_inRegime α hα h v u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [key]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [DecidableEq W] in
/-- Version with the regime hypothesis `hα`: the `b`-matrix applied to `F(a)` gives the `Δ_w(a)`.
Catalogue: rt-con-coefficients-b-w-expressing-delta-w-group-algebra-basis. -/
theorem demazureMatrix_mulVec_toFun_inRegime (a : K) (w : W) :
    (cs.demazureMatrix α hα *ᵥ MulAction.toFun W K a) w = cs.demazureOp α hα w a := by
  rw [demazureOp_eq_sum_inRegime, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  rfl

omit [Fintype W] in
/-- Version with the regime hypothesis `hα`: row `1` of the `b`-matrix is `δ_1`, since
`Δ_1 = id`.
Catalogue: rt-con-coefficients-b-w-expressing-delta-w-group-algebra-basis. -/
theorem demazureMatrix_one_apply_inRegime (u : W) :
    cs.demazureMatrix α hα 1 u = if u = 1 then 1 else 0 := by
  obtain ⟨h1, h2⟩ := (cs.exists_isReduced (1 : W)).choose_spec
  have hl : (cs.exists_isReduced (1 : W)).choose.length = 0 := by
    rw [← h1.eq, ← h2, length_one]
  show cs.demazureCoeffWord α (cs.exists_isReduced (1 : W)).choose u = _
  rw [List.length_eq_zero_iff.mp hl, demazureCoeffWord_nil, Finsupp.single_apply]
  simp only [eq_comm]

/-- `η^1 ≡ 1` (AJS D.1(d)): the Kostant–Kumar function attached to `1` is constantly `1`,
provided the `b`-matrix `cs.demazureMatrix α hα` is invertible.
Catalogue: rt-def-function-w-kostant-kumar. -/
theorem kostantKumar_one_inRegime (h : IsUnit (cs.demazureMatrix α hα).det) (v : W) :
    cs.kostantKumar α hα 1 v = 1 := by
  have hF : cs.demazureMatrix α hα *ᵥ (fun _ => (1 : K)) = Pi.single 1 1 := by
    funext w
    have := cs.demazureMatrix_mulVec_toFun_inRegime α hα 1 w
    change (cs.demazureMatrix α hα *ᵥ fun u : W => u • (1 : K)) w = _ at this
    simp only [smul_one] at this
    rw [this, demazureOp_apply_one_inRegime, Pi.single_apply]
  have e := congrFun (congrArg ((cs.demazureMatrix α hα)⁻¹ *ᵥ ·) hF) v
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec] at e
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  exact e.symm

/-- `η^w(1) = δ_{w,1}` (AJS D.1(a) at `x = 1`): evaluating the Kostant–Kumar function `η^w`
at `1` gives the Kronecker delta, provided the `b`-matrix `cs.demazureMatrix α hα` is
invertible.
Catalogue: rt-def-function-w-kostant-kumar. -/
theorem kostantKumar_apply_one_inRegime (h : IsUnit (cs.demazureMatrix α hα).det) (w : W) :
    cs.kostantKumar α hα w 1 = if w = 1 then 1 else 0 := by
  have hr : Pi.single (1 : W) (1 : K) ᵥ* cs.demazureMatrix α hα = Pi.single 1 1 := by
    funext u
    simp only [vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, demazureMatrix_one_apply_inRegime]
  have e := congrFun (congrArg (· ᵥ* (cs.demazureMatrix α hα)⁻¹) hr) w
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one] at e
  simp only [Pi.single_apply, vecMul, dotProduct, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  show (cs.demazureMatrix α hα)⁻¹ 1 w = _
  rw [← e]

/-- `F(a) = Σ_w c_w(a) η^w`: the function `v ↦ v • a` expands in the Kostant–Kumar basis with
coefficients `kostantKumarCoeff`, provided the `b`-matrix `cs.demazureMatrix α hα` is
invertible.
Catalogue: rt-con-map-f-coefficients-c-w-eta-basis. -/
theorem toFun_eq_sum_kostantKumarCoeff_inRegime (h : IsUnit (cs.demazureMatrix α hα).det)
    (a : K) (v : W) : MulAction.toFun W K a v =
      ∑ w, cs.kostantKumar α hα w v * cs.kostantKumarCoeff α hα a w := by
  have hH : IsUnit (Matrix.of fun v w => cs.kostantKumar α hα w v).det :=
    Matrix.isUnit_nonsing_inv_det (cs.demazureMatrix α hα) h
  have e : (Matrix.of fun v w => cs.kostantKumar α hα w v) *ᵥ cs.kostantKumarCoeff α hα a =
      MulAction.toFun W K a := by
    rw [kostantKumarCoeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH, Matrix.one_mulVec]
  rw [← e]
  rfl

/-- `c_w(a) = Δ_w(a)` (AJS D.9, Lemma): the coefficients of `F(a)` in the Kostant–Kumar basis
are given by the Demazure operators, provided the `b`-matrix `cs.demazureMatrix α hα` is
invertible.
Catalogue: rt-con-map-f-coefficients-c-w-eta-basis. -/
theorem kostantKumarCoeff_eq_demazureOp_inRegime (h : IsUnit (cs.demazureMatrix α hα).det)
    (a : K) (w : W) : cs.kostantKumarCoeff α hα a w = cs.demazureOp α hα w a := by
  have hH : (Matrix.of fun v w => cs.kostantKumar α hα w v) = (cs.demazureMatrix α hα)⁻¹ := by
    ext v w
    rfl
  rw [kostantKumarCoeff, hH, Matrix.nonsing_inv_nonsing_inv _ h]
  exact cs.demazureMatrix_mulVec_toFun_inRegime α hα a w

/-- `F(1)` is constant, so `c_w(1) = δ_{w,1}`, provided the `b`-matrix
`cs.demazureMatrix α hα` is invertible.
Catalogue: rt-con-map-f-coefficients-c-w-eta-basis. -/
theorem kostantKumarCoeff_one_inRegime (h : IsUnit (cs.demazureMatrix α hα).det) (w : W) :
    cs.kostantKumarCoeff α hα 1 w = if w = 1 then 1 else 0 := by
  rw [cs.kostantKumarCoeff_eq_demazureOp_inRegime α hα h, demazureOp_apply_one_inRegime]

end CoxeterSystem

namespace DemazureConjModel

open CoxeterSystem ComplexConjugate

/-- In `A₁ × A₁` acting
on `ℂ` by conjugation with the non-realization `α = (1, i)`, the words `[1, 0]` and `[0, 1]` are
reduced words of one element, yet `Δ` along them sends `i` to `4` and to `0`, so a `Δ_w` read
off a chosen reduced word would depend on the choice.
Catalogue: rt-def-demazure-operator-5. -/
theorem not_demazureWord_eq_of_isReduced_conj :
    ¬ ∀ ω ω' : List (Fin 2), cs2.IsReduced ω → cs2.IsReduced ω' →
      cs2.wordProd ω = cs2.wordProd ω' → cs2.demazureWord αconj ω = cs2.demazureWord αconj ω' := by
  intro h
  have hw : cs2.wordProd [1, 0] = cs2.wordProd [0, 1] := by
    simp only [wordProd_cons, wordProd_nil, mul_one]
    exact (simple_comm).symm
  have e := congrFun (h [1, 0] [0, 1] (isReduced_pair (by decide)) (isReduced_pair (by decide))
    hw) Complex.I
  simp only [demazureWord, List.foldr_cons, List.foldr_nil, Function.comp_apply, id_eq,
    demazure, simple_smul_conj, αconj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.conj_I, map_mul, map_neg, map_sub, map_inv₀, inv_one, one_mul] at e
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp at e
  norm_num at e

/-- A separating example on the model itself: `A₁ × A₁` on `ℂ` by conjugation, `α = (1, i)`, is no
root realization for any matrix `A`: `s₀ • α₀ = 1 = α₀`, not `-α₀`.
Catalogue: rt-def-demazure-operator-5. -/
theorem not_isRootRealization_conj (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ cs2.IsRootRealization A αconj :=
  not_isRootRealization_of_simple_smul_eq cs2 αconj two_ne_zero 0 (by
    rw [simple_smul_conj]
    simp only [αconj, Matrix.cons_val_zero, map_one])

/-- A sound, non-degenerate object satisfies the regime: `A₁` acting on `ℂ` by conjugation, with
`α = i` and Cartan matrix `(2)`.
Catalogue: rt-def-demazure-operator-5. -/
theorem isRootRealization_conjA1 : cs1.IsRootRealization cartanA1 αA1 where
  cartan_diag _ := rfl
  cartan_offDiag i j h := absurd (Subsingleton.elim i j) h
  coxeter_eq i j h := absurd (Subsingleton.elim i j) h
  simple_smul i j := by
    rw [Subsingleton.elim j i, simple_smul_conj₁]
    simp only [αA1, cartanA1, Complex.conj_I]
    push_cast
    ring
  root_ne_zero w _ := (smul_eq_zero_iff_eq w).not.mpr Complex.I_ne_zero

/-- In the sound `A₁` object, `Δ_s(i) = -2`: the regime value of `Δ_s` on the simple root.
Catalogue: rt-def-demazure-operator-5. -/
theorem demazureOp_simple_conjA1 :
    cs1.demazureOp αA1 isRootRealization_conjA1 (cs1.simple 0) Complex.I = -2 := by
  rw [demazureOp_simple_inRegime _ _ _ (CoxeterSimple.simple_injective cs1)]
  exact demazure_root cs1 αA1 isRootRealization_conjA1 0

/-- In the sound `A₁` object the `b`-matrix `((1, 0), (-α⁻¹, α⁻¹))` (rows and columns `1, s`) is
invertible, with inverse `((1, 0), (1, α))`: `(b⁻¹)_{v, w}` is `1` at `w = 1`, `0` at
`v = 1 ≠ w`, and `α = i` at `v = w = s`.
Catalogue: rt-def-function-w-kostant-kumar. -/
theorem demazureMatrix_inv_conjA1 : (cs1.demazureMatrix αA1 isRootRealization_conjA1)⁻¹ =
    Matrix.of fun v w : W1 => if w = 1 then 1 else if v = 1 then 0 else Complex.I := by
  apply Matrix.inv_eq_right_inv
  have hb := demazureCoeff_simple_inRegime cs1 αA1 isRootRealization_conjA1
    (CoxeterSimple.simple_injective cs1) 0
  have hs1 : cs1.demazureMatrix αA1 isRootRealization_conjA1 (cs1.simple 0) 1 =
      -(Complex.I)⁻¹ := by
    show cs1.demazureCoeff αA1 isRootRealization_conjA1 (cs1.simple 0) 1 = _
    rw [hb, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne simple_ne_one₁.symm]
    simp [αA1]
  have hss : cs1.demazureMatrix αA1 isRootRealization_conjA1 (cs1.simple 0) (cs1.simple 0) =
      (Complex.I)⁻¹ := by
    show cs1.demazureCoeff αA1 isRootRealization_conjA1 (cs1.simple 0) (cs1.simple 0) = _
    rw [hb, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne simple_ne_one₁]
    simp [αA1]
  have h1 := demazureMatrix_one_apply_inRegime cs1 αA1 isRootRealization_conjA1
  ext w x
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_add 1 (cs1.simple 0) simple_ne_one₁.symm (fun u hu => by
    rcases w1_cases u with rfl | rfl <;> simp at hu)]
  rcases w1_cases w with rfl | rfl <;> rcases w1_cases x with rfl | rfl <;>
    simp [h1, hs1, hss, simple_ne_one₁, simple_ne_one₁.symm,
      -CoxeterMatrix.toCoxeterSystem_simple]

/-- In the sound `A₁` object, `η^1(s) = 1` (AJS D.1(d)); without the regime (`α = 0`) the
`b`-matrix is singular and Mathlib's junk inverse would give `0`.
Catalogue: rt-def-function-w-kostant-kumar. -/
theorem kostantKumar_one_simple_conjA1 :
    cs1.kostantKumar αA1 isRootRealization_conjA1 1 (cs1.simple 0) = 1 := by
  show (cs1.demazureMatrix αA1 isRootRealization_conjA1)⁻¹ (cs1.simple 0) 1 = 1
  rw [demazureMatrix_inv_conjA1]
  simp

/-- In the sound `A₁` object, `η^s(s) = α = i`.
Catalogue: rt-def-function-w-kostant-kumar. -/
theorem kostantKumar_simple_simple_conjA1 :
    cs1.kostantKumar αA1 isRootRealization_conjA1 (cs1.simple 0) (cs1.simple 0) = αA1 0 := by
  show (cs1.demazureMatrix αA1 isRootRealization_conjA1)⁻¹ (cs1.simple 0) (cs1.simple 0) = _
  rw [demazureMatrix_inv_conjA1]
  simp [simple_ne_one₁, αA1, -CoxeterMatrix.toCoxeterSystem_simple]

end DemazureConjModel

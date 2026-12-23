import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic

open Module Submodule

namespace LieAlgebra.CartanBase

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (d : CartanBase K L)

/-- The simple roots are linearly independent in `𝔥^*`.
Checks: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem linearIndepOn_simpleRoots :
    LinearIndepOn K (IsKilling.rootSystem d.cartan).root d.base.support :=
  d.base.linearIndepOn_root

/-- The simple roots span `𝔥^*`.
Checks: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem span_simpleRoots :
    span K ((IsKilling.rootSystem d.cartan).root '' d.base.support) = ⊤ :=
  d.base.span_root_support.trans RootPairing.IsRootSystem.span_root_eq_top

/-- The rank: the number `ℓ` of simple roots is `dim 𝔥^*`.
Checks: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem card_simpleRoots : d.base.support.card = finrank K (Dual K d.cartan) := by
  rw [finrank_eq_card_basis d.base.toWeightBasis, Fintype.card_coe]

end LieAlgebra.CartanBase

namespace RootPairing

namespace Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base) [P.IsRootSystem] [DecidableEq ι]

/-- `⟨ϖ_i, α_j^∨⟩ = δ_ij`: the fundamental weights are dual to the simple coroots.
Checks: qt-def-fundamental-weight. -/
theorem fundamentalWeight_coroot (i j : b.support) :
    P.toLinearMap (b.fundamentalWeight i) (P.coroot j) = if i = j then 1 else 0 := by
  have h : P.toLinearMap (b.fundamentalWeight i) (P.coroot j) =
      b.toCoweightBasis.coord i (b.toCoweightBasis j) := by
    rw [Base.toCoweightBasis_apply]
    change P.toPerfPair (P.toPerfPair.symm _) _ = _
    rw [LinearEquiv.apply_symm_apply]
  rw [h, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

omit [DecidableEq ι] in
/-- `s_i(ϖ_i) = ϖ_i − α_i`.
Checks: qt-def-fundamental-weight. -/
theorem reflection_fundamentalWeight_self (i : b.support) :
    P.reflection i (b.fundamentalWeight i) = b.fundamentalWeight i - P.root i := by
  classical
  have h := b.fundamentalWeight_coroot i i
  rw [if_pos rfl] at h
  rw [reflection_apply]
  change _ - P.toLinearMap _ (P.coroot i) • _ = _
  rw [h, one_smul]

end Base

namespace Base

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base) [P.IsRootSystem]

/-- Every fundamental weight lies in the weight lattice `X`.
Checks: qt-def-fundamental-weight. -/
theorem fundamentalWeight_mem_weightLattice (j : b.support) :
    b.fundamentalWeight j ∈ P.weightLattice := by
  classical
  refine mem_inf.2 ⟨by simp, (mem_iInf _).2 fun k => ?_⟩
  have key : ∀ n ∈ span ℤ (P.coroot '' b.support),
      ∃ z : ℤ, (z : R) = P.toLinearMap (b.fundamentalWeight j) n := by
    intro n hn
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      refine ⟨if j = ⟨k, Finset.mem_coe.1 hk⟩ then 1 else 0, ?_⟩
      change _ = P.toLinearMap (b.fundamentalWeight j)
        (P.coroot (⟨k, Finset.mem_coe.1 hk⟩ : b.support))
      rw [b.fundamentalWeight_coroot]
      split_ifs <;> simp
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨a + c, by rw [map_add, ← ha, ← hc, Int.cast_add]⟩
    | smul a x _ hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨a * c, by rw [map_zsmul, ← hc, Int.cast_mul, zsmul_eq_mul]⟩
  obtain ⟨z, hz⟩ := key _ (b.coroot_mem_span_int k)
  rw [mem_comap, LinearMap.mem_range]
  refine ⟨z, ?_⟩
  rw [Algebra.linearMap_apply, LinearMap.restrictScalars_apply, algebraMap_int_eq, eq_intCast]
  exact hz

end Base

section Form

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} (B : P.InvariantForm)

omit [Field K] in
private lemma two_mul_form_root {K : Type*} [Field K] [Module K M] [Module K N]
    {P : RootPairing ι K M N} (B : P.InvariantForm) (i : ι) (x : M) :
    2 * B.form x (P.root i) = P.coroot' i x * B.form (P.root i) (P.root i) := by
  have h := B.isOrthogonal_reflection i x (P.root i)
  rw [reflection_apply, reflection_apply_self] at h
  simp only [map_neg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at h
  linear_combination -h

private lemma cartanElement_pairing (x y : M) :
    P.toLinearMap y (B.cartanElement x) = B.form x y := by
  change P.toLinearMap.flip.toPerfPair (P.toLinearMap.flip.toPerfPair.symm (B.form x)) y = _
  rw [LinearEquiv.apply_symm_apply]

/-- `H_α = d_α α^∨`, i.e. `2 H_α = (α, α) α^∨`.
Checks: qt-def-inner-product-on-the-cartan-subalgebra-and-its-dual-basis. -/
theorem two_smul_cartanElement_root (i : ι) :
    (2 : K) • B.cartanElement (P.root i) = B.form (P.root i) (P.root i) • P.coroot i := by
  apply P.toLinearMap.flip.toPerfPair.injective
  ext y
  change P.toLinearMap y ((2 : K) • B.cartanElement (P.root i)) =
    P.toLinearMap y (B.form (P.root i) (P.root i) • P.coroot i)
  rw [map_smul, map_smul, cartanElement_pairing, smul_eq_mul, smul_eq_mul]
  have hs : B.form (P.root i) y = B.form y (P.root i) := by simpa using B.symm.eq (P.root i) y
  rw [hs, two_mul_form_root B i y, mul_comm]
  rfl

namespace HabiroLeRootDatumCheck

/-- `2 (x, α) = ⟨x, α^∨⟩ (α, α)` for an invariant form. -/
theorem two_mul_form_root (i : ι) (x : M) :
    2 * B.form x (P.root i) = P.coroot' i x * B.form (P.root i) (P.root i) := by
  have h := B.isOrthogonal_reflection i x (P.root i)
  rw [reflection_apply, reflection_apply_self] at h
  simp only [map_neg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at h
  linear_combination -h

/-- `⟨y, H_x⟩ = (x, y)`. -/
theorem cartanElement_pairing (x y : M) :
    P.toLinearMap y (B.cartanElement x) = B.form x y := by
  change P.toLinearMap.flip.toPerfPair (P.toLinearMap.flip.toPerfPair.symm (B.form x)) y = _
  rw [LinearEquiv.apply_symm_apply]

end HabiroLeRootDatumCheck

/-- Dual bases: `2 α_i(H̆_{α_j}) = δ_ij (α_i, α_i)`, since a root pairs with `H_x` as it pairs
with `x` under the form. -/
theorem two_mul_pairing_cartanElement_fundamentalWeight [P.IsRootSystem] [DecidableEq ι] (b : P.Base)
    (i j : b.support) :
    2 * P.toLinearMap (P.root i) (B.cartanElement (b.fundamentalWeight j)) =
      if i = j then B.form (P.root i) (P.root i) else 0 := by
  rw [HabiroLeRootDatumCheck.cartanElement_pairing,
    HabiroLeRootDatumCheck.two_mul_form_root B i]
  change P.toLinearMap (b.fundamentalWeight j) (P.coroot i) * _ = _
  rw [b.fundamentalWeight_coroot]
  by_cases hij : i = j
  · rw [if_pos hij.symm, if_pos hij, one_mul]
  · rw [if_neg (Ne.symm hij), if_neg hij, zero_mul]

/-- Dual bases, for the element itself: a simple root takes on `dualCartanElement B b j` the
value zero at the other simple roots and half its squared length at its own. -/
theorem two_mul_pairing_dualCartanElement [P.IsRootSystem] [DecidableEq ι] (b : P.Base)
    (i j : b.support) :
    2 * P.toLinearMap (P.root i) (InvariantForm.dualCartanElement B b j) =
      if i = j then B.form (P.root i) (P.root i) else 0 :=
  two_mul_pairing_cartanElement_fundamentalWeight B b i j

end Form

section FormSign

end FormSign

namespace Base

section Positive

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- `⟨ρ, α_j^∨⟩ = 1` for every simple root `α_j` (reduced crystallographic case).
Checks: qt-def-weyl-vector. -/
theorem weylVector_coroot [Fintype ι] [IsDomain R] [CharZero R] [Invertible (2 : R)]
    [P.IsCrystallographic] [P.IsReduced] {j : ι} (hj : j ∈ b.support) :
    P.toLinearMap b.weylVector (P.coroot j) = 1 := by
  classical
  set S := Finset.univ.filter b.IsPos with hS
  have hjS : j ∈ S := by simp [S, b.isPos_of_mem_support hj]
  have hσ : ∀ i ∈ S.erase j, P.reflectionPerm j i ∈ S.erase j := by
    intro i hi
    obtain ⟨hij, hiS⟩ := Finset.mem_erase.1 hi
    have hpos : b.IsPos i := (Finset.mem_filter.1 hiS).2
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hpos.reflectionPerm hj hij⟩⟩
    have h1 : P.reflectionPerm j j = i := by rw [← P.reflectionPerm_self j i, h]
    have h2 : b.height (P.reflectionPerm j j) = -b.height j := b.height_reflectionPerm_self j
    have h3 := b.isPos_of_mem_support hj
    rw [h1] at h2
    rw [isPos_iff] at hpos h3
    omega
  have hneg : ∀ i, P.pairing (P.reflectionPerm j i) j = -P.pairing i j := by
    intro i
    rw [← root_coroot_eq_pairing, root_reflectionPerm, reflection_apply_root, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, root_coroot_eq_pairing, root_coroot_eq_pairing,
      pairing_same, smul_eq_mul]
    ring
  have hT : ∑ i ∈ S.erase j, P.pairing i j = 0 := by
    have h : ∑ i ∈ S.erase j, P.pairing i j =
        ∑ i ∈ S.erase j, P.pairing (P.reflectionPerm j i) j :=
      Finset.sum_nbij' (P.reflectionPerm j) (P.reflectionPerm j) hσ hσ
        (fun i _ => P.reflectionPerm_self j i) (fun i _ => P.reflectionPerm_self j i)
        (fun i _ => by rw [P.reflectionPerm_self])
    simp only [hneg, Finset.sum_neg_distrib] at h
    have h2 : (2 : R) * ∑ i ∈ S.erase j, P.pairing i j = 0 := by linear_combination h
    simpa using congrArg (⅟(2 : R) * ·) h2
  have hsum : ∑ i ∈ S, P.pairing i j = 2 := by
    rw [← Finset.add_sum_erase S _ hjS, hT, pairing_same, add_zero]
  simp only [weylVector, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
    root_coroot_eq_pairing, smul_eq_mul]
  rw [← hS, hsum, invOf_mul_self]

/-- `s_j(ρ) = ρ − α_j` for every simple root `α_j`.
Checks: qt-def-weyl-vector. -/
theorem reflection_weylVector [Fintype ι] [IsDomain R] [CharZero R] [Invertible (2 : R)]
    [P.IsCrystallographic] [P.IsReduced] {j : ι} (hj : j ∈ b.support) :
    P.reflection j b.weylVector = b.weylVector - P.root j := by
  rw [reflection_apply]
  change _ - P.toLinearMap b.weylVector (P.coroot j) • _ = _
  rw [b.weylVector_coroot hj, one_smul]

/-- The lattice height extends Mathlib's height of roots: `ht(α) = b.height α` for every root.
Checks: qt-def-height-function-on-the-root-lattice. -/
theorem rootLatticeHeight_root [CharZero R] (i : ι) :
    b.rootLatticeHeight ⟨P.root i, subset_span ⟨i, rfl⟩⟩ = b.height i := by
  classical
  have hx : P.root i ∈ P.rootSpan ℤ := subset_span ⟨i, rfl⟩
  let f : ι → ℤ := fun j =>
    if h : j ∈ b.support then b.toWeightBasisInt.repr ⟨P.root i, hx⟩ ⟨j, h⟩ else 0
  have hf : ∀ j : b.support, f j = b.toWeightBasisInt.repr ⟨P.root i, hx⟩ j := fun j => dif_pos j.2
  have hroot : P.root i = ∑ j ∈ b.support, f j • P.root j := by
    have h := congrArg Subtype.val (b.toWeightBasisInt.sum_repr ⟨P.root i, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, coe_toWeightBasisInt_apply] at h
    rw [← Finset.sum_coe_sort b.support]
    simp only [hf]
    exact h.symm
  rw [height_eq_sum hroot, ← Finset.sum_coe_sort b.support]
  simp only [rootLatticeHeight, LinearMap.sum_apply, Basis.coord_apply, hf]

/-- Simple roots have height one.
Checks: qt-def-height-function-on-the-root-lattice. -/
theorem rootLatticeHeight_simple [CharZero R] {i : ι} (hi : i ∈ b.support) :
    b.rootLatticeHeight ⟨P.root i, subset_span ⟨i, rfl⟩⟩ = 1 := by
  rw [rootLatticeHeight_root, b.height_one_of_mem_support hi]

end Positive

section Braid

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base) [DecidableEq ι] [P.IsCrystallographic]

/-- For orthogonal simple roots the braid relation is `T_α T_β = T_β T_α`.
Checks: qt-def-artin-braid-group-of-a-root-system. -/
theorem braidGenerator_commute {i j : b.support} (hij : i ≠ j) (h : P.pairingIn ℤ i j = 0) :
    b.braidGenerator i * b.braidGenerator j = b.braidGenerator j * b.braidGenerator i := by
  have hm : b.coxeterMatrix i j = 2 := by simp [coxeterMatrix, hij, coxeterWeightIn, h]
  have hm' : b.coxeterMatrix j i = 2 := by rw [b.coxeterMatrix.symmetric]; exact hm
  have h1 := PresentedGroup.one_of_mem
    (show b.coxeterMatrix.artinRelation i j ∈
      Set.range (Function.uncurry b.coxeterMatrix.artinRelation) from ⟨(i, j), rfl⟩)
  simp only [CoxeterMatrix.artinRelation, CoxeterSystem.braidWord, hm, hm',
    CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, map_inv] at h1
  exact mul_inv_eq_one.1 h1

omit [DecidableEq ι] [P.IsCrystallographic] in
private lemma lift_prod_of (w : List b.support) :
    FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) (w.map FreeGroup.of).prod =
      Multiplicative.ofAdd (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, FreeGroup.lift_apply_of, List.length_cons,
      ← ofAdd_add]
    push_cast
    ring_nf

/-- The braid group is not the Weyl group: `T_α² ≠ 1`.
Checks: qt-def-artin-braid-group-of-a-root-system. -/
theorem braidGenerator_sq_ne_one (i : b.support) : b.braidGenerator i ^ 2 ≠ 1 := by
  let φ : b.BraidGroup →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
      rintro _ ⟨⟨k, l⟩, rfl⟩
      simp only [Function.uncurry_apply_pair, CoxeterMatrix.artinRelation, map_mul, map_inv,
        lift_prod_of, CoxeterSystem.length_alternatingWord, b.coxeterMatrix.symmetric k l,
        mul_inv_cancel])
  intro h
  have h1 := congrArg (fun g => Multiplicative.toAdd (φ g)) h
  simp only [map_pow, map_one, toAdd_pow, toAdd_one] at h1
  rw [show φ (b.braidGenerator i) = Multiplicative.ofAdd 1 from PresentedGroup.toGroup.of _] at h1
  simp at h1

end Braid

end Base

end RootPairing

namespace QuantumGroup

open LaurentPolynomial PowerSeries

/-- `q = v² ↦ exp(h)` under `v ↦ exp(h/2)`.
Checks: qt-def-base-ring-for-quantized-enveloping-algebras. -/
theorem baseRingToPowerSeries_q : baseRingToPowerSeries q = exp ℂ := by
  have h := LaurentPolynomial.eval₂_T_n (Int.castRingHom (PowerSeries ℂ)) expHalf 2
  rw [baseRingToPowerSeries, q]
  push_cast at h
  rw [h, sq]
  change rescale (1 / 2 : ℂ) (exp ℂ) * rescale (1 / 2 : ℂ) (exp ℂ) = exp ℂ
  rw [exp_mul_exp_eq_exp_add]
  norm_num [rescale_one]

/-- The image of `v` has linear coefficient `1/2` (it is `exp(h/2)`, not `exp h`).
Checks: qt-def-base-ring-for-quantized-enveloping-algebras. -/
theorem coeff_one_baseRingToPowerSeries_v : coeff 1 (baseRingToPowerSeries (T 1)) = 1 / 2 := by
  have h := LaurentPolynomial.eval₂_T_n (Int.castRingHom (PowerSeries ℂ)) expHalf 1
  rw [baseRingToPowerSeries]
  push_cast at h
  rw [h, pow_one]
  change coeff 1 (rescale (1 / 2 : ℂ) (exp ℂ)) = 1 / 2
  simp [coeff_rescale, coeff_exp]

end QuantumGroup

namespace RootPairing

section Agreement

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Agreement with Habiro–Lê §3.1.1: the root lattice is `Y = ℤΠ`, the `ℤ`-span of the simple
roots of a base `Π`.
Catalogue: qt-def-root-lattice-and-set-of-positive-roots. -/
theorem rootLattice_eq_span_simpleRoots (b : P.Base) :
    RootPairing.rootLattice P = span ℤ (P.root '' b.support) :=
  b.span_int_root_support.symm

end Agreement

end RootPairing

namespace RootDatumSl2Witness

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `sl₂(ℂ)`: trace-zero `2 × 2` complex matrices. -/
noncomputable abbrev sl2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := sl (Fin 2) ℂ

/-- The basis vector `e = E₀₁` of `sl₂(ℂ)`. -/
noncomputable def eSl2 : sl2 := single (0 : Fin 2) 1 Fin.zero_ne_one (1 : ℂ)

/-- The basis vector `f = E₁₀` of `sl₂(ℂ)`. -/
noncomputable def fSl2 : sl2 := single (1 : Fin 2) 0 Fin.zero_ne_one.symm (1 : ℂ)

/-- The basis vector `h = E₀₀ - E₁₁` of `sl₂(ℂ)`. -/
noncomputable def hSl2 : sl2 := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

lemma val_one_one (x : sl2) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) = 0 := LinearMap.mem_ker.mp x.prop
  rw [Matrix.trace_fin_two] at h
  linear_combination h

lemma decomp (x : sl2) :
    x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • eSl2 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • fSl2 +
      (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eSl2, fSl2, hSl2, val_one_one]

lemma lie_e_lie_e (x : sl2) :
    ⁅eSl2, ⁅eSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

lemma lie_f_lie_f (x : sl2) :
    ⁅fSl2, ⁅fSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

lemma lie_h_e : ⁅hSl2, eSl2⁆ = (2 : ℂ) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

lemma lie_e_h : ⁅eSl2, hSl2⁆ = (-2 : ℂ) • eSl2 := by
  rw [← lie_skew, lie_h_e, neg_smul]

lemma lie_f_h : ⁅fSl2, hSl2⁆ = (2 : ℂ) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

lemma lie_e_f : ⁅eSl2, fSl2⁆ = hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, fSl2, hSl2, Ring.lie_def]

lemma lie_f_e : ⁅fSl2, eSl2⁆ = -hSl2 := by
  rw [← lie_skew, lie_e_f]

lemma mem_of_smul_mem {I : LieIdeal ℂ sl2} {c : ℂ} (hc : c ≠ 0) {y : sl2} (h : c • y ∈ I) :
    y ∈ I := by
  have := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma eq_top_of_h_mem {I : LieIdeal ℂ sl2} (hh : hSl2 ∈ I) : I = ⊤ := by
  have he : eSl2 ∈ I := by
    have := I.lie_mem (x := eSl2) hh
    rw [lie_e_h] at this
    exact mem_of_smul_mem (by norm_num) this
  have hf : fSl2 ∈ I := by
    have := I.lie_mem (x := fSl2) hh
    rw [lie_f_h] at this
    exact mem_of_smul_mem (by norm_num) this
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
    (SMulMemClass.smul_mem _ hh)

lemma eq_top_of_ne_bot (I : LieIdeal ℂ sl2) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    refine not_forall_not.mp fun hcon => hI ((LieSubmodule.eq_bot_iff I).mpr fun m hm => ?_)
    by_contra h0
    exact hcon m ⟨hm, h0⟩
  by_cases hc : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · by_cases hb : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
    · have hxh : x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
        conv_lhs => rw [decomp x]
        rw [hb, hc]
        simp
      have ha : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
        intro ha
        apply hx0
        rw [hxh, ha, zero_smul]
      have : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 ∈ I := by rwa [← hxh]
      exact eq_top_of_h_mem (mem_of_smul_mem ha this)
    · have := I.lie_mem (x := fSl2) (I.lie_mem (x := fSl2) hxI)
      rw [lie_f_lie_f] at this
      have hf := mem_of_smul_mem (mul_ne_zero (by norm_num) hb) this
      have := I.lie_mem (x := eSl2) hf
      rw [lie_e_f] at this
      exact eq_top_of_h_mem this
  · have := I.lie_mem (x := eSl2) (I.lie_mem (x := eSl2) hxI)
    rw [lie_e_lie_e] at this
    have he := mem_of_smul_mem (mul_ne_zero (by norm_num) hc) this
    have := I.lie_mem (x := fSl2) he
    rw [lie_f_e] at this
    exact eq_top_of_h_mem (neg_mem_iff.mp this)

/-- `sl₂(ℂ)` is simple. -/
instance isSimple_sl2 : IsSimple ℂ sl2 where
  eq_bot_or_eq_top I := (eq_or_ne I ⊥).imp_right (eq_top_of_ne_bot I)
  non_abelian := by
    intro hab
    have h1 : ⁅hSl2, eSl2⁆ = 0 := hab.trivial _ _
    rw [lie_h_e] at h1
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
    simp [eSl2] at this

instance finite_sl2 : Module.Finite ℂ sl2 :=
  Module.Finite.of_injective (LieSubalgebra.incl sl2).toLinearMap Subtype.val_injective

/-- `sl₂(ℂ)` has non-degenerate Killing form (Cartan's criterion). -/
instance isKilling_sl2 : IsKilling ℂ sl2 := HasTrivialRadical.instIsKilling ℂ sl2

/-- The diagonal Cartan subalgebra of `sl₂(ℂ)`: the trace-zero diagonal matrices. -/
noncomputable def cartanSl2 : LieSubalgebra ℂ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
  zero_mem' := by simp
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by simp [hx1], by simp [hx2]⟩
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩ <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2,
      hy1, hy2]

lemma hSl2_mem : hSl2 ∈ cartanSl2 := by
  constructor <;> simp [hSl2]

/-- `h` as an element of `𝔥`. -/
noncomputable def h₀ : cartanSl2 := ⟨hSl2, hSl2_mem⟩

/-- The coordinate `x ↦ x₀₀` on `𝔥`, so that `x = x₀₀ • h`. -/
noncomputable def coord : cartanSl2 →ₗ[ℂ] ℂ where
  toFun x := ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coord_h₀ : coord h₀ = 1 := by
  show (hSl2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  simp [hSl2]

lemma eq_coord_smul (x : cartanSl2) : x = coord x • h₀ := by
  apply Subtype.ext
  have h := decomp (x : sl2)
  rw [x.2.1, x.2.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

lemma dual_eq (φ : Dual ℂ cartanSl2) : φ = φ h₀ • coord := by
  ext x
  conv_lhs => rw [eq_coord_smul x]
  simp [mul_comm]

instance isLieAbelian_cartanSl2 : IsLieAbelian cartanSl2 := by
  refine ⟨fun x y => ?_⟩
  rw [eq_coord_smul x, eq_coord_smul y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- `𝔥` is a Cartan subalgebra: abelian and self-normalising (`⁅h, x⁆ ∈ 𝔥` forces `x ∈ 𝔥`). -/
instance isCartanSubalgebra_cartanSl2 : cartanSl2.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    have hx' := (LieSubalgebra.mem_normalizer_iff' cartanSl2 x).mp hx hSl2 hSl2_mem
    obtain ⟨h01, h10⟩ := hx'
    simp [hSl2, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two] at h01 h10
    refine ⟨?_, ?_⟩
    · linear_combination h01
    · linear_combination -h10 / 2

lemma lie_cartan_e (x : cartanSl2) :
    ⁅(x : sl2), eSl2⁆ = (2 * coord x) • eSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, eSl2⁆ = _
  rw [smul_lie, lie_h_e, smul_smul, mul_comm]

/-- The root `α` of `(sl₂, 𝔥)`: the weight `x ↦ 2 x₀₀` of `e`. -/
noncomputable def alphaWeight : LieModule.Weight ℂ cartanSl2 sl2 where
  toFun x := 2 * coord x
  genWeightSpace_ne_bot' := by
    rw [← LieSubmodule.nontrivial_iff_ne_bot]
    refine ⟨⟨⟨eSl2, ?_⟩, 0, fun h => ?_⟩⟩
    · rw [LieModule.mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
      simp
    · have h' : eSl2 = 0 := congrArg Subtype.val h
      have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h'
      simp [eSl2] at this

lemma alphaWeight_apply (x : cartanSl2) : alphaWeight x = 2 * coord x := rfl

lemma alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro h
  have := congrFun h h₀
  simp [alphaWeight_apply, coord_h₀] at this

/-- `α` as an element of `cartanSl2.root`. -/
noncomputable def alpha : cartanSl2.root := ⟨alphaWeight, by simpa using alphaWeight_isNonZero⟩

/-- The root system of `(sl₂, 𝔥)`. -/
noncomputable abbrev P := IsKilling.rootSystem cartanSl2

lemma root_alpha_apply (x : cartanSl2) : P.root alpha x = 2 * coord x := rfl

lemma root_alpha_h₀ : P.root alpha h₀ = 2 := by rw [root_alpha_apply, coord_h₀, mul_one]

/-- Every root is `±α`: `𝔥*` is a line and the root system is reduced. -/
lemma root_eq_or_eq_neg (i : cartanSl2.root) :
    P.root i = P.root alpha ∨ P.root i = -P.root alpha := by
  refine RootPairing.IsReduced.eq_or_eq_neg i alpha fun hli => ?_
  have hφ := dual_eq (P.root i)
  have hα := dual_eq (P.root alpha)
  rw [root_alpha_h₀] at hα
  have hrel : (2 : ℂ) • P.root i + -(P.root i h₀) • P.root alpha = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    conv_lhs => rw [hφ]
    conv_rhs => rw [hα]
    rw [smul_smul, smul_smul, mul_comm]
  exact two_ne_zero (LinearIndependent.pair_iff.mp hli _ _ hrel).1

lemma coroot_eq_or_eq_neg (i : cartanSl2.root) :
    (P.root i = P.root alpha ∧ P.coroot i = P.coroot alpha) ∨
      (P.root i = -P.root alpha ∧ P.coroot i = -P.coroot alpha) := by
  rcases root_eq_or_eq_neg i with h | h
  · exact Or.inl ⟨h, by rw [P.root.injective h]⟩
  · exact Or.inr ⟨h, P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp h)⟩

/-- The base `{α}` of the root system of `(sl₂, 𝔥)`. -/
noncomputable def baseSl2 : P.Base where
  support := {alpha}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (P.ne_zero alpha)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (P.ne_zero' alpha)
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    rcases root_eq_or_eq_neg i with h | h
    · exact Or.inl (h ▸ AddSubmonoid.subset_closure rfl)
    · exact Or.inr (by rw [h, neg_neg]; exact AddSubmonoid.subset_closure rfl)
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    rcases coroot_eq_or_eq_neg i with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl (h ▸ AddSubmonoid.subset_closure rfl)
    · exact Or.inr (by rw [h, neg_neg]; exact AddSubmonoid.subset_closure rfl)

/-- `sl₂(ℂ)` with its diagonal Cartan subalgebra `𝔥 = ℂ·h` and the base `{α}` (`α(h) = 2`): the
`A₁` entry of Habiro–Lê's Table 1, the smallest simple Lie algebra over `ℂ` (`𝔥` is splitting
since `ℂ` is algebraically closed).
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
noncomputable def sl2CartanBase_prepWitness : CartanBase ℂ sl2 where
  cartan := cartanSl2
  base := baseSl2

/-- The inhabitant is non-degenerate: its base has exactly one simple root, `ℓ = 1`.
Checks: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem card_support_sl2CartanBase_prepWitness :
    sl2CartanBase_prepWitness.base.support.card = 1 :=
  Finset.card_singleton alpha

/-- `dim 𝔥^* = |Π| = 1` for the inhabitant (through `card_simpleRoots`).
Checks: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem finrank_dual_cartan_sl2CartanBase_prepWitness :
    finrank ℂ (Dual ℂ sl2CartanBase_prepWitness.cartan) = 1 :=
  (LieAlgebra.CartanBase.card_simpleRoots sl2CartanBase_prepWitness).symm.trans
    card_support_sl2CartanBase_prepWitness

end RootDatumSl2Witness

namespace RootPairing.Base

section FundamentalWeightForm

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} (B : P.InvariantForm)

/-- `2 (ϖ_i, α_j) = δ_ij (α_i, α_i)` for every invariant form `(·,·)`, i.e.
`(ϖ_i, α_j) = δ_ij d_{α_i}` with `d_α = (α, α)/2`, the source's defining clause.
Checks: qt-def-fundamental-weight. -/
theorem two_mul_form_fundamentalWeight_root [P.IsRootSystem] [DecidableEq ι] (b : P.Base)
    (i j : b.support) :
    2 * B.form (b.fundamentalWeight i) (P.root j) =
      if i = j then B.form (P.root i) (P.root i) else 0 := by
  rw [HabiroLeRootDatumCheck.two_mul_form_root B]
  change P.toLinearMap (b.fundamentalWeight i) (P.coroot j) * _ = _
  rw [b.fundamentalWeight_coroot]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, one_mul]
  · rw [if_neg hij, if_neg hij, zero_mul]

end FundamentalWeightForm

end RootPairing.Base

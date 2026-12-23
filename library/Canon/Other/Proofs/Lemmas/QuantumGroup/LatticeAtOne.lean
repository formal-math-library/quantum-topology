import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Other.Proofs.Lemmas.Algebra.RegularAtOne
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Lattices at one in simple modules over the quantum group at `ζ = s ^ L`

A finite-dimensional simple module of type one over Lusztig's form at `ζ = s ^ L` in `ℚ(s)` has a
basis whose span over the rational functions regular at `s = 1` is stable under the integral form:
the span of the products of the `F_i` applied to a vector killed by all `E_i` is finitely
generated, and stable under the `E_i` as their commutators with the `F_i` act on weight vectors by
quantum integers. The divided powers follow, as the quantum factorials are invertible at one.
-/

noncomputable section

open Finsupp

namespace Canon

namespace regularAtOne

/-- The value at a power of `s` of a Laurent polynomial that does not vanish at one is invertible
at one. -/
lemma eval₂_ne_zero_and_inv_mem (n : ℕ) {c : LaurentPolynomial ℚ}
    (hc : LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 c ≠ 0) :
    LaurentPolynomial.eval₂ RatFunc.C (qVar ^ n) c ≠ 0 ∧
      (LaurentPolynomial.eval₂ RatFunc.C (qVar ^ n) c)⁻¹ ∈ regularAtOne := by
  obtain ⟨k, P, hP⟩ := c.exists_T_pow
  have hR := congrArg (LaurentPolynomial.eval₂ (RatFunc.C (K := ℚ)) (qVar ^ n)) hP
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1) hP
  rw [LaurentPolynomial.eval₂_toLaurent, map_mul, LaurentPolynomial.eval₂_T_n] at hR h1
  rw [Units.val_pow_eq_pow_val, coe_qVar] at hR
  rw [Units.val_one, one_pow, mul_one] at h1
  have he : algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.comp (Polynomial.X ^ n)) =
      P.eval₂ RatFunc.C (RatFunc.X ^ n) := by
    rw [Polynomial.comp, Polynomial.hom_eval₂, map_pow, RatFunc.algebraMap_X,
      RingHom.ext_rat ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp Polynomial.C) RatFunc.C]
  have hP1 : (P.comp (Polynomial.X ^ n)).eval 1 ≠ 0 := by
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    exact fun h => hc (h1.symm.trans h)
  refine ⟨fun h0 => hP1 ?_, mem_iff.2 ⟨Polynomial.X ^ (n * k), P.comp (Polynomial.X ^ n), hP1, ?_⟩⟩
  · rw [h0, zero_mul, ← he] at hR
    simp [RatFunc.algebraMap_injective ℚ (hR.trans (map_zero _).symm)]
  · rw [he, hR, mul_inv_rev, map_pow, RatFunc.algebraMap_X, pow_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _
        (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0))), one_mul]

end regularAtOne

namespace LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {L : ℕ} {V : Type*} [AddCommGroup V]
  [Module (RatFunc ℚ) V] [Module (LusztigSpecialisation D (qVar ^ L)) V]
  [IsScalarTower (RatFunc ℚ) (LusztigSpecialisation D (qVar ^ L)) V]

lemma evalLaurent_qVar_pow (c : LaurentPolynomial ℚ) :
    evalLaurent (qVar ^ L) c = LaurentPolynomial.eval₂ RatFunc.C (qVar ^ (L : ℤ)) c := by
  rw [evalLaurent, zpow_natCast, RingHom.ext_rat (Rat.castHom (RatFunc ℚ)) RatFunc.C]

lemma evalLaurent_mem_regularAtOne (c : LaurentPolynomial ℚ) :
    evalLaurent (qVar ^ L) c ∈ regularAtOne := by
  rw [evalLaurent_qVar_pow]; exact regularAtOne.eval₂_C_mem _ c

lemma evalLaurent_ne_zero_and_inv_mem {c : LaurentPolynomial ℚ}
    (hc : LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 c ≠ 0) :
    evalLaurent (qVar ^ L) c ≠ 0 ∧ (evalLaurent (qVar ^ L) c)⁻¹ ∈ regularAtOne := by
  rw [evalLaurent, RingHom.ext_rat (Rat.castHom (RatFunc ℚ)) RatFunc.C]
  exact regularAtOne.eval₂_ne_zero_and_inv_mem L hc

lemma ofForm_eq_of_coe {u : lusztigForm D} {c : LaurentPolynomial ℚ} {v : lusztigForm D}
    (h : (u : GenericQuantumGroup D) = rationalLaurentHom c • (v : GenericQuantumGroup D)) :
    ofForm D (qVar ^ L) u = evalLaurent (qVar ^ L) c • ofForm D (qVar ^ L) v := by
  rw [← ofForm_smul]
  exact congrArg _ (Subtype.ext (by rw [h, SetLike.val_smul, QuantumGroup.laurent_smul_def]))

lemma coe_dividedE_one (i : I) :
    (lusztigForm.dividedE D i 1 : GenericQuantumGroup D) = QuantumGroup.E i := by
  simp [lusztigForm.dividedE, QuantumGroup.dividedE, qFactorial, qInt, qNat]

lemma coe_dividedF_one (i : I) :
    (lusztigForm.dividedF D i 1 : GenericQuantumGroup D) = QuantumGroup.F i := by
  simp [lusztigForm.dividedF, QuantumGroup.dividedF, qFactorial, qInt, qNat]

/-- A vector on which every `K i` acts by `ζ_i ^ μ i`. -/
def IsKEigen (μ : I → ℤ) (v : V) : Prop :=
  ∀ i, ofForm D (qVar ^ L) (lusztigForm.K D (single i 1)) • v =
    ((((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d i) ^ μ i : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v

lemma eigen_zpow_eq (i : I) (a : ℤ) :
    (((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d i) ^ a : (RatFunc ℚ)ˣ) = qVar ^ ((L : ℤ) * (D.d i * a)) := by
  rw [← zpow_natCast, ← zpow_natCast qVar L, ← zpow_mul, ← zpow_mul]

lemma pow_zpow_mul_zpow (a b : ℤ) :
    (qVar ^ L : (RatFunc ℚ)ˣ) ^ a * qVar ^ ((L : ℤ) * b) = qVar ^ ((L : ℤ) * (a + b)) := by
  rw [← zpow_natCast qVar L, ← zpow_mul, ← zpow_add, mul_add]

variable (hL : L ≠ 0)
include hL

lemma eigen_injective {i : I} {a b : ℤ}
    (h : ((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d i) ^ a = ((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d i) ^ b) :
    a = b := by
  rw [eigen_zpow_eq, eigen_zpow_eq] at h
  have := qVar_zpow_injective h
  exact mul_left_cancel₀ (by exact_mod_cast (D.d_pos i).ne' : (D.d i : ℤ) ≠ 0)
    (mul_left_cancel₀ (by exact_mod_cast hL) this)

/-- In a module of type one a common eigenvector of the `K i` is a weight vector. -/
lemma mem_weightSpace_of_isKEigen (hV : IsTypeOne D (qVar ^ L) V) {μ : I → ℤ} {v : V}
    (hv : IsKEigen (D := D) (L := L) μ v) : v ∈ weightSpace D (qVar ^ L) V μ := by
  classical
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1
    (show v ∈ ⨆ ν, weightSpace D (qVar ^ L) V ν from hV ▸ Submodule.mem_top)
  rw [← hsum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  by_cases hνμ : ν = μ
  · exact hνμ ▸ hf ν
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hνμ
  set c : (I → ℤ) → RatFunc ℚ := fun ρ =>
    ((((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d i) ^ ρ i : (RatFunc ℚ)ˣ) : RatFunc ℚ) with hc
  have h0 : ∑ ρ ∈ f.support, (c ρ - c μ) • f ρ = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [show ∑ ρ ∈ f.support, f ρ = v from hsum, sub_eq_zero]
    conv_rhs => rw [hc, ← hv i, ← hsum, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ρ _ => ((mem_weightSpace.1 (hf ρ)).1 i).symm
  have := ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 iSupIndep_weightSpace) f.support
    (fun ρ => (c ρ - c μ) • f ρ) (fun ρ _ => Submodule.smul_mem _ _ (hf ρ)) h0 ν hν
  rcases smul_eq_zero.1 this with h | h
  · exact absurd (eigen_injective hL (Units.ext (sub_eq_zero.1 h))) hi
  · rw [h]; exact zero_mem _

omit hL

/-- `E_i` raises the weight by the simple root. -/
lemma isKEigen_dividedE_smul {μ : I → ℤ} {v : V} (hv : IsKEigen (D := D) (L := L) μ v) (i : I) :
    IsKEigen (D := D) (L := L) (μ + D.weightLattice.root i)
      (ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1) • v) := fun j => by
  have e := ofForm_eq_of_coe (L := L)
    (u := lusztigForm.K D (single j 1) * lusztigForm.dividedE D i 1)
    (c := LaurentPolynomial.T ((D.d i : ℤ) * D.a i j))
    (v := lusztigForm.dividedE D i 1 * lusztigForm.K D (single j 1)) (by
      rw [rationalLaurentHom_T, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_dividedE_one]
      exact (QuantumGroup.K_mul_E _ i).trans (by simp [CartanDatum.rootLattice]; rfl))
  rw [← mul_smul, ← map_mul, e, evalLaurent_T, smul_assoc, map_mul, mul_smul, hv j, smul_comm
    (ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1)), smul_smul, ← Units.val_mul, eigen_zpow_eq,
    eigen_zpow_eq, pow_zpow_mul_zpow]
  congr 4
  simp only [Pi.add_apply, CartanDatum.weightLattice]
  linear_combination D.symmetrizable i j

/-- `F_i` lowers the weight by the simple root. -/
lemma isKEigen_dividedF_smul {μ : I → ℤ} {v : V} (hv : IsKEigen (D := D) (L := L) μ v) (i : I) :
    IsKEigen (D := D) (L := L) (μ - D.weightLattice.root i)
      (ofForm D (qVar ^ L) (lusztigForm.dividedF D i 1) • v) := fun j => by
  have e := ofForm_eq_of_coe (L := L)
    (u := lusztigForm.K D (single j 1) * lusztigForm.dividedF D i 1)
    (c := LaurentPolynomial.T (-((D.d i : ℤ) * D.a i j)))
    (v := lusztigForm.dividedF D i 1 * lusztigForm.K D (single j 1)) (by
      rw [rationalLaurentHom_T, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_dividedF_one]
      exact (QuantumGroup.K_mul_F _ i).trans (by simp [CartanDatum.rootLattice]; rfl))
  rw [← mul_smul, ← map_mul, e, evalLaurent_T, smul_assoc, map_mul, mul_smul, hv j, smul_comm
    (ofForm D (qVar ^ L) (lusztigForm.dividedF D i 1)), smul_smul, ← Units.val_mul, eigen_zpow_eq,
    eigen_zpow_eq, pow_zpow_mul_zpow]
  congr 4
  simp only [Pi.sub_apply, CartanDatum.weightLattice]
  linear_combination -D.symmetrizable i j

omit [Module (RatFunc ℚ) V] [IsScalarTower (RatFunc ℚ) (LusztigSpecialisation D (qVar ^ L)) V] in
/-- The commutator of `E_i` and `F_j`. -/
lemma dividedE_one_dividedF_one_smul [DecidableEq I] (i j : I) (v : V) :
    ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1) •
        ofForm D (qVar ^ L) (lusztigForm.dividedF D j 1) • v =
      ofForm D (qVar ^ L) (lusztigForm.dividedF D j 1) •
          ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1) • v +
        if i = j then ofForm D (qVar ^ L) (lusztigForm.kBinom D i 0 1) • v else 0 := by
  rcases eq_or_ne i j with rfl | h
  · have e : lusztigForm.dividedE D i 1 * lusztigForm.dividedF D i 1 =
        lusztigForm.dividedF D i 1 * lusztigForm.dividedE D i 1 +
          lusztigForm.kBinom D i 0 1 := by
      refine Subtype.ext ?_
      rw [AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_dividedE_one,
        coe_dividedF_one]
      rw [← sub_eq_iff_eq_add', QuantumGroup.E_mul_F_self]
      simp [lusztigForm.kBinom, QuantumGroup.kBinom]
    rw [if_pos rfl, ← mul_smul, ← map_mul, e, map_add, map_mul, add_smul, mul_smul]
  · have e : lusztigForm.dividedE D i 1 * lusztigForm.dividedF D j 1 =
        lusztigForm.dividedF D j 1 * lusztigForm.dividedE D i 1 := by
      refine Subtype.ext ?_
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_dividedE_one, coe_dividedF_one]
      exact QuantumGroup.E_mul_F_of_ne h
    rw [if_neg h, add_zero, ← mul_smul, ← map_mul, e, map_mul, mul_smul]

lemma exists_K_smul {μ : I → ℤ} {v : V} (hv : IsKEigen (D := D) (L := L) μ v) (γ : I →₀ ℤ) :
    ∃ e : ℤ, ofForm D (qVar ^ L) (lusztigForm.K D γ) • v =
      ((qVar ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v := by
  have hadd : ∀ γ δ, lusztigForm.K D (γ + δ) = lusztigForm.K D γ * lusztigForm.K D δ :=
    fun γ δ => Subtype.ext (QuantumGroup.K_mul_K γ δ).symm
  have h0 : lusztigForm.K D 0 = 1 := Subtype.ext QuantumGroup.K_zero
  induction γ using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [h0, map_one, one_smul, zpow_zero, Units.val_one, one_smul]⟩
  | add γ δ hγ hδ =>
    obtain ⟨e, he⟩ := hγ
    obtain ⟨f, hf⟩ := hδ
    refine ⟨e + f, ?_⟩
    rw [hadd, map_mul, mul_smul, hf, smul_comm, he, smul_smul, ← Units.val_mul, ← zpow_add,
      add_comm f]
  | single i a =>
    obtain ⟨e, he⟩ : ∃ e : ℤ, ofForm D (qVar ^ L) (lusztigForm.K D (single i 1)) • v =
        ((qVar ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v := ⟨_, (hv i).trans (by rw [eigen_zpow_eq])⟩
    refine ⟨a * e, ?_⟩
    induction a using Int.induction_on with
    | zero => rw [single_zero, h0, map_one, one_smul, zero_mul, zpow_zero, Units.val_one, one_smul]
    | succ a ha =>
      rw [single_add, hadd, map_mul, mul_smul, he, smul_comm, ha, smul_smul, ← Units.val_mul,
        ← zpow_add]
      congr 3
      ring
    | pred a ha =>
      have h : ofForm D (qVar ^ L) (lusztigForm.K D (single i (-1 : ℤ))) • v =
          ((qVar ^ (-e) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v := by
        conv_rhs => rw [← one_smul (LusztigSpecialisation D (qVar ^ L)) v, ← map_one (ofForm D _),
          ← h0, ← neg_add_cancel (single i (1 : ℤ)), ← single_neg, hadd, map_mul, mul_smul, he,
          smul_comm (ofForm D _ _), smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
          zpow_zero, Units.val_one, one_smul]
      rw [sub_eq_add_neg, single_add, hadd, map_mul, mul_smul, h, smul_comm, ha, smul_smul,
        ← Units.val_mul, ← zpow_add]
      congr 3
      ring

/-- The scalars by which `[K_i; 0; t]` acts on a weight vector are regular at one. -/
lemma qChoose_mem_regularAtOne (i : I) (m : ℤ) (t : ℕ) :
    qChoose ((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d i) m t ∈ regularAtOne := by
  rw [← lusztigForm.evalLaurent_map_laurentQ (qVar ^ L), ← map_pow, ← map_qChoose]
  exact evalLaurent_mem_regularAtOne _

/-- A power of a generator is a multiple, by a scalar invertible at one, of the divided power. -/
lemma exists_pow_eq_dividedF (i : I) (r : ℕ) : ∃ c : LaurentPolynomial ℚ,
    LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 c ≠ 0 ∧
      lusztigForm.dividedE D i 1 ^ r = c • lusztigForm.dividedE D i r ∧
      lusztigForm.dividedF D i 1 ^ r = c • lusztigForm.dividedF D i r := by
  refine ⟨qFactorial (lusztigForm.laurentQ ^ D.d i) r, ?_, ?_⟩
  · rw [map_qFactorial, map_pow, show Units.map (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 :
      LaurentPolynomial ℚ →* ℚ) lusztigForm.laurentQ =
          1 from Units.ext (by simp [lusztigForm.laurentQ]),
      one_pow, qFactorial]
    simp [qInt, qNat, Finset.prod_ne_zero_iff]
    intro a _
    rw [if_pos (by positivity)]
    positivity
  · have hc : rationalLaurentHom (qFactorial (lusztigForm.laurentQ ^ D.d i) r) =
        qFactorial (qVar ^ D.d i) r := by
      rw [map_qFactorial, map_pow, lusztigForm.map_laurentQ]
    have h0 := QuantumGroup.qFactorial_ne_zero (D := D) (QuantumGroup.parameterIsGeneric_qVar i) r
    constructor <;> refine Subtype.ext ?_
    · rw [SubmonoidClass.coe_pow, coe_dividedE_one, SetLike.val_smul, QuantumGroup.laurent_smul_def,
        hc]
      exact (smul_inv_smul₀ h0 _).symm
    · rw [SubmonoidClass.coe_pow, coe_dividedF_one, SetLike.val_smul, QuantumGroup.laurent_smul_def,
        hc]
      exact (smul_inv_smul₀ h0 _).symm

/-- The product of the `F_i` along a list, applied to a vector. -/
def fWord (v : V) : List I → V
  | [] => v
  | i :: w => ofForm D (qVar ^ L) (lusztigForm.dividedF D i 1) • fWord v w

lemma isKEigen_fWord {μ : I → ℤ} {v : V} (hv : IsKEigen (D := D) (L := L) μ v) :
    ∀ w : List I, IsKEigen (D := D) (L := L)
      (μ - D.weightLattice.rootHom (w.map fun i => single i (1 : ℤ)).sum)
      (fWord (D := D) (L := L) v w)
  | [] => by simpa [fWord] using hv
  | i :: w => by
    rw [List.map_cons, List.sum_cons, map_add, RootDatum.rootHom_single, one_smul, ← sub_sub,
      sub_right_comm]
    exact isKEigen_dividedF_smul (isKEigen_fWord hv w) i

variable [FiniteDimensional (RatFunc ℚ) V] [IsSimpleModule (LusztigSpecialisation D (qVar ^ L)) V]
include hL

/-- A simple module of type one has a basis whose span over the rational functions regular at one
is stable under the integral form and spanned by weight vectors. -/
theorem exists_lattice (hD : D.IsFiniteType) (hV : IsTypeOne D (qVar ^ L) V) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) (RatFunc ℚ) V),
      (∀ (u : lusztigForm D) (j : Fin d),
        ofForm D (qVar ^ L) u • b j ∈ Submodule.span regularAtOne (Set.range b)) ∧
      ∀ j, b j ∈ Submodule.span regularAtOne {v | v ∈ Submodule.span regularAtOne (Set.range b) ∧
        ∃ μ, v ∈ weightSpace D (qVar ^ L) V μ} := by
  classical
  have := hD.1
  cases nonempty_fintype I
  have := IsSimpleModule.nontrivial (LusztigSpecialisation D (qVar ^ L)) V
  have hfin : {μ | weightSpace D (qVar ^ L) V μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep iSupIndep_weightSpace
  have hη : ∀ μ₀, {η | weightSpace D (qVar ^ L) V (μ₀ + D.weightLattice.rootHom η) ≠ ⊥}.Finite :=
    fun μ₀ => hfin.preimage ((add_right_injective μ₀).comp hD.rootHom_injective).injOn
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ, weightSpace D (qVar ^ L) V μ ≠ ⊥ := by
    by_contra! h
    have := hV
    simp [IsTypeOne, h] at this
  obtain ⟨η₀, hη₀, hmax⟩ := (hη μ₁).exists_maximalFor (fun η : I →₀ ℤ => ∑ i, η i) _
    ⟨0, by simpa using hμ₁⟩
  obtain ⟨v₀, hv₀, hne⟩ := (Submodule.ne_bot_iff _).1 hη₀
  set μ₀ := μ₁ + D.weightLattice.rootHom η₀ with hμ₀
  have hk : IsKEigen (D := D) (L := L) μ₀ v₀ := (mem_weightSpace.1 hv₀).1
  have hE0 : ∀ i, ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1) • v₀ = 0 := fun i => by
    by_contra hne'
    have hm := mem_weightSpace_of_isKEigen hL hV (isKEigen_dividedE_smul hk i)
    rw [hμ₀, add_assoc, show D.weightLattice.root i = D.weightLattice.rootHom (single i 1) by simp,
      ← map_add] at hm
    have hle := hmax (j := η₀ + single i 1) ((Submodule.ne_bot_iff _).2 ⟨_, hm, hne'⟩) (by
      simp [Finset.sum_add_distrib, Finsupp.single_apply])
    simp [Finset.sum_add_distrib, Finsupp.single_apply] at hle
  set f : List I → V := fWord (D := D) (L := L) v₀ with hf
  have hwt : ∀ w, f w ∈ weightSpace D (qVar ^ L) V
      (μ₀ - D.weightLattice.rootHom (w.map fun i => single i (1 : ℤ)).sum) :=
    fun w => mem_weightSpace_of_isKEigen hL hV (isKEigen_fWord hk w)
  have hwords : {w | f w ≠ 0}.Finite := by
    obtain ⟨N, hN⟩ := ((hη μ₀).image fun η => (-∑ i, η i).toNat).bddAbove
    refine (List.finite_length_le I N).subset fun w hw => ?_
    refine le_trans (le_of_eq ?_) (hN ⟨-(w.map fun i => single i (1 : ℤ)).sum, ?_, rfl⟩)
    · have : ∀ w : List I,
          ∑ i, (w.map fun i => single i (1 : ℤ)).sum i = (w.length : ℤ) := fun w => by
        induction w with
        | nil => simp
        | cons i w ih =>
          simp [Finset.sum_add_distrib, Finsupp.single_apply, ih, add_comm]
      simp [Finset.sum_neg_distrib, this]
    · rw [Set.mem_ofPred_eq, map_neg, ← sub_eq_add_neg]
      exact (Submodule.ne_bot_iff _).2 ⟨_, hwt w, hw⟩
  set M : Submodule regularAtOne V := Submodule.span regularAtOne (Set.range f) with hMdef
  have hMfg : M.FG := ⟨hwords.toFinset.image f, by
    refine le_antisymm (Submodule.span_mono (by simp [Set.subset_def])) (Submodule.span_le.2 ?_)
    rintro _ ⟨w, rfl⟩
    rcases eq_or_ne (f w) 0 with h | h
    · rw [h]; exact zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simpa)))⟩
  have hscal : ∀ {c : RatFunc ℚ}, c ∈ regularAtOne → ∀ {v}, v ∈ M → c • v ∈ M := fun {c} hc v hv =>
    M.smul_mem (⟨c, hc⟩ : regularAtOne) hv
  have hspan : ∀ u, (∀ w, ofForm D (qVar ^ L) u • f w ∈ M) → ∀ v ∈ M,
      ofForm D (qVar ^ L) u • v ∈ M := fun u hu v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨w, rfl⟩ := hx; exact hu w
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [show a • x = (a : RatFunc ℚ) • x from rfl, smul_comm]
      exact hscal a.2 hx
  have hmem : ∀ w, f w ∈ M := fun w => Submodule.subset_span ⟨w, rfl⟩
  have hF1 := fun i => hspan (lusztigForm.dividedF D i 1) fun w => hmem (i :: w)
  have hE1 : ∀ i, ∀ v ∈ M, ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1) • v ∈ M := fun i =>
    hspan _ fun w => by
      induction w with
      | nil => rw [hf, fWord, hE0]; exact zero_mem _
      | cons j w ih =>
        change ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1) •
          ofForm D (qVar ^ L) (lusztigForm.dividedF D j 1) • f w ∈ M
        rw [dividedE_one_dividedF_one_smul]
        refine add_mem (hF1 j _ ih) ?_
        split_ifs
        · rw [(mem_weightSpace.1 (hwt w)).2 i 1]
          exact hscal (qChoose_mem_regularAtOne _ _ _) (hmem w)
        · exact zero_mem _
  have hstable : ∀ u : lusztigForm D, ∀ v ∈ M, ofForm D (qVar ^ L) u • v ∈ M := by
    rintro ⟨u, hu⟩
    induction hu using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩
      · obtain ⟨c, hc, e, -⟩ := exists_pow_eq_dividedF (D := D) i r
        have hpows : ∀ r : ℕ, ∀ v ∈ M,
            ofForm D (qVar ^ L) (lusztigForm.dividedE D i 1 ^ r) • v ∈ M := fun r => by
          induction r with
          | zero => simp
          | succ r ih =>
            intro v hv
            rw [pow_succ, map_mul, mul_smul]
            exact ih _ (hE1 i v hv)
        intro v hv
        have hpow := hpows r v hv
        rw [e, ofForm_smul, smul_assoc] at hpow
        obtain ⟨h0, h1⟩ := evalLaurent_ne_zero_and_inv_mem (L := L) hc
        have h := hscal h1 hpow
        rw [inv_smul_smul₀ h0] at h
        exact h
      · obtain ⟨c, hc, -, e⟩ := exists_pow_eq_dividedF (D := D) i r
        have hpows : ∀ r : ℕ, ∀ v ∈ M,
            ofForm D (qVar ^ L) (lusztigForm.dividedF D i 1 ^ r) • v ∈ M := fun r => by
          induction r with
          | zero => simp
          | succ r ih =>
            intro v hv
            rw [pow_succ, map_mul, mul_smul]
            exact ih _ (hF1 i v hv)
        intro v hv
        have hpow := hpows r v hv
        rw [e, ofForm_smul, smul_assoc] at hpow
        obtain ⟨h0, h1⟩ := evalLaurent_ne_zero_and_inv_mem (L := L) hc
        have h := hscal h1 hpow
        rw [inv_smul_smul₀ h0] at h
        exact h
      · refine hspan _ fun w => ?_
        obtain ⟨e, he⟩ := exists_K_smul (isKEigen_fWord hk w) γ
        exact (congrArg (· ∈ M) he).mpr (hscal (regularAtOne.zpow_qVar_mem e) (hmem w))
    | algebraMap c =>
      intro v hv
      change ofForm D (qVar ^ L) (algebraMap _ (lusztigForm D) c) • v ∈ M
      rw [Algebra.algebraMap_eq_smul_one, ofForm_smul, map_one, smul_assoc, one_smul]
      exact hscal (evalLaurent_mem_regularAtOne c) hv
    | add x y hx hy ihx ihy =>
      intro v hv
      change ofForm D (qVar ^ L) (⟨x, hx⟩ + ⟨y, hy⟩) • v ∈ M
      rw [map_add, add_smul]
      exact add_mem (ihx v hv) (ihy v hv)
    | mul x y hx hy ihx ihy =>
      intro v hv
      change ofForm D (qVar ^ L) (⟨x, hx⟩ * ⟨y, hy⟩) • v ∈ M
      rw [map_mul, mul_smul]
      exact ihx _ (ihy v hv)
  let N : Submodule (LusztigSpecialisation D (qVar ^ L)) V :=
    { carrier := Submodule.span (RatFunc ℚ) (M : Set V)
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun u v hv => by
        induction (span_range_ofForm (D := D) (ζ := qVar ^ L)).symm ▸ Submodule.mem_top (x := u)
          using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨u, rfl⟩ := hx
          induction hv using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span (hstable u y hy)
          | zero => rw [smul_zero]; exact zero_mem _
          | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
          | smul a y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy
        | zero => rw [zero_smul]; exact zero_mem _
        | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
        | smul a x _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ _ hx }
  have htop : ⊤ ≤ Submodule.span (RatFunc ℚ) (M : Set V) := by
    rcases eq_bot_or_eq_top N with h | h
    · exact absurd ((Submodule.eq_bot_iff _).1 h v₀ (Submodule.subset_span (hmem []))) hne
    · exact fun x _ => (h.symm ▸ Submodule.mem_top : x ∈ N)
  have : Module.IsTorsionFree regularAtOne V := .trans_faithfulSMul _ (RatFunc ℚ) _
  have : Module.Finite regularAtOne M := Module.Finite.iff_fg.2 hMfg
  obtain ⟨d, b₀⟩ := Module.basisOfFiniteTypeTorsionFree' (R := regularAtOne) (M := M)
  have hli : LinearIndependent (RatFunc ℚ) fun j => (b₀ j : V) :=
    (LinearIndependent.iff_fractionRing regularAtOne (RatFunc ℚ)).1
      (b₀.linearIndependent.map' M.subtype (Submodule.ker_subtype M))
  have hb : Submodule.span regularAtOne (Set.range fun j => (b₀ j : V)) = M := by
    rw [show (fun j => (b₀ j : V)) = M.subtype ∘ b₀ from rfl, Set.range_comp, Submodule.span_image,
      b₀.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨d, Module.Basis.mk hli (htop.trans (Submodule.span_le.2 fun x hx => ?_)), fun u j => ?_,
    fun j => ?_⟩
  · rw [SetLike.mem_coe, ← hb] at hx
    exact Submodule.span_le_restrictScalars regularAtOne (RatFunc ℚ) _ hx
  · rw [Module.Basis.coe_mk, hb]
    exact hstable u _ (b₀ j).2
  · rw [Module.Basis.coe_mk, hb]
    refine Submodule.span_mono ?_ (b₀ j).2
    rintro _ ⟨w, rfl⟩
    exact ⟨hmem w, _, hwt w⟩

end LusztigSpecialisation

end Canon

end

import Canon.RepresentationTheory.GeometricLanglands.KacMoody.SemiInfiniteRelative
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.SemiInfiniteRelative.Sanity
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

open scoped TensorProduct
open CategoryTheory SemiInfiniteRelativeSanity

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.KacMoody.SemiInfiniteRelative

/-- The tangent vector `d/dt` at `1 ∈ 𝔾_m`: `t^n ↦ n`. -/
noncomputable def gmDeriv : AddMonoidAlgebra ℚ ℤ →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp] lemma gmDeriv_single (n : ℤ) (c : ℚ) : gmDeriv (AddMonoidAlgebra.single n c) = c * n := by
  simp only [gmDeriv, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul]

@[simp] lemma gmDeriv_T (n : ℤ) : gmDeriv (LaurentPolynomial.T n) = n := by
  simpa using gmDeriv_single n 1

/-- `d/dt` at `1` is an `ε`-derivation. -/
lemma gmDeriv_mul (a b : AddMonoidAlgebra ℚ ℤ) : gmDeriv (a * b) =
    Coalgebra.counit (R := ℚ) a * gmDeriv b + Coalgebra.counit (R := ℚ) b * gmDeriv a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
  | single m r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
    | single n s =>
      simp only [AddMonoidAlgebra.single_mul_single, gmDeriv_single,
        AddMonoidAlgebra.counit_single, CommSemiring.counit_apply]
      push_cast; ring

/-- The Chevalley–Eilenberg complexes `C^•(Lie 𝔾_m; χ₁)` (`d = id : C^0 → C^1` in every even
degree, the dual of `x ↦ x · 1`), with `𝔾_m` coacting with weight `1`, `Lie 𝔾_m` mapping to the
derivative at `1`, and the contraction `C^1 → C^0`, `v ↦ x v`: the Cartan formula
`d i_x + i_x d = L_x = x · id`. -/
noncomputable def gmChevalleyCoaction :
    CochainComplex.CartanCoaction ℚ (AddMonoidAlgebra ℚ ℤ) ℚ (parityComplex 1) where
  coact _ := (TensorProduct.mk ℚ ℚ (AddMonoidAlgebra ℚ ℤ)).flip (AddMonoidAlgebra.single 1 1)
  coact_counit n v := by
    simp only [LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul,
      AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, TensorProduct.rid_tmul, one_smul]
  coact_coassoc n v := by
    simp only [LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, AddMonoidAlgebra.comul_single,
      CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
  coact_d i j := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul]
  tangent := LinearMap.smulRight LinearMap.id gmDeriv
  tangent_mul x a b := by
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul,
      gmDeriv_mul]
    ring
  tangent_lie x y := by
    have hxy : ⁅x, y⁆ = (0 : ℚ) := by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    have h : ∀ z : ℚ, WithConv.toConv
        (LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ) gmDeriv z) =
        z • WithConv.toConv gmDeriv := fun z => rfl
    rw [hxy, map_zero, WithConv.toConv_zero, h, h, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm y x, sub_self]
  contract := parityContract 0
  contract_shape i j h := by
    simp only [parityContract]; split_ifs with h'; exacts [absurd h'.1 h, rfl]
  contract_anticomm i j l x y v := parityContract_anticomm 0 i j l x y v
  cartan n x v := by
    rcases Int.even_or_odd n with hn | hn
    · simp [parityComplex, parityContract, hn, Int.not_odd_iff_even.2 hn]
    · have hn' : ¬ Even n := Int.not_even_iff_odd.2 hn
      simp [parityComplex, parityContract, hn', hn]
  lie_contract i j x y v := by
    have hxy : ⁅x, y⁆ = (0 : ℚ) := by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    simp only [hxy, map_zero, LinearMap.zero_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, LinearMap.smulRight_apply, LinearMap.id_apply,
      LinearMap.smul_apply, gmDeriv_single, TensorProduct.rid_tmul, map_smul, sub_self]

/-- The weight-`w` action of `ℚ` in every degree: `x ↦ (w x) · id`. -/
noncomputable def weightAction (w : ℚ) (n : ℤ) :
    ℚ →ₗ⁅ℚ⁆ Module.End ℚ ((parityComplex 1).X n) :=
  { w • Algebra.linearMap ℚ (Module.End ℚ ((parityComplex 1).X n)) with
    map_lie' := fun {x y} => by
      simp only [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self,
        LinearMap.toFun_eq_coe, map_zero, LinearMap.smul_apply, Algebra.linearMap_apply,
        smul_mul_smul_comm, ← map_mul] }

@[simp] lemma weightAction_apply (w x : ℚ) (n : ℤ) (v : (parityComplex 1).X n) :
    weightAction w n x v = (w * x) • v := by
  change (w • algebraMap ℚ (Module.End ℚ _) x) v = _
  rw [LinearMap.smul_apply, Module.algebraMap_end_apply, smul_smul]

/-- On the cone `ℚ →(id) ℚ` of the identity (repeated in every even shift), `i_x = x` from odd
degrees is a self-anticommuting homotopy from the weight-one action of `ℚ` to the weight-two
action: `a'(x) - a(x) = x · id = [d, i_x]`, and both actions commute with the contractions
(`ℚ` is abelian). -/
noncomputable def coneHomotopy :
    CochainComplex.ActionHomotopy (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ) (parityComplex 1) (weightAction 1)
      (weightAction 2) where
  a_d i j x := LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightAction_apply, weightAction_apply,
      map_smul]
  a'_d i j x := LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightAction_apply, weightAction_apply,
      map_smul]
  contract := parityContract 0
  contract_shape i j h := by
    simp only [parityContract]; split_ifs with h'; exacts [absurd h'.1 h, rfl]
  contract_anticomm := parityContract_anticomm 0
  homotopy n x v := by
    rw [weightAction_apply, weightAction_apply]
    rcases Int.even_or_odd n with hn | hn
    · simp [parityComplex, parityContract, hn, Int.not_odd_iff_even.2 hn]; ring
    · have hn' : ¬ Even n := Int.not_even_iff_odd.2 hn
      simp [parityComplex, parityContract, hn', hn]; ring
  a'_contract i j x y v := by
    have hxy : ⁅x, y⁆ = (0 : ℚ) := by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    rw [weightAction_apply, weightAction_apply, map_smul, sub_self, LieHom.id_apply, hxy,
      map_zero, LinearMap.zero_apply]
  a_contract i j x y v := by rw [weightAction_apply, weightAction_apply, map_smul]

section Ga

open Polynomial

/-- `O(𝔾_a) = ℚ[X]` as a bialgebra: `X` is primitive, `Δ X = X ⊗ 1 + 1 ⊗ X`, `ε X = 0`. -/
noncomputable instance gaBialgebra : Bialgebra ℚ ℚ[X] :=
  Bialgebra.ofAlgHom (aeval (X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ X)) (aeval 0)
    (by
      ext
      simp [Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (by ext; simp)
    (by ext; simp)

lemma ga_comul_X :
    Coalgebra.comul (R := ℚ) (X : ℚ[X]) = X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ X := by
  change aeval _ X = _; simp

lemma ga_comul_X_pow (n : ℕ) :
    Coalgebra.comul (R := ℚ) ((X : ℚ[X]) ^ n) = (X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ X) ^ n := by
  change aeval _ (X ^ n) = _; simp

/-- `O(𝔾_a) = ℚ[X]` as a Hopf algebra, with antipode `X ↦ -X`. -/
noncomputable instance gaHopfAlgebra : HopfAlgebra ℚ ℚ[X] where
  antipode := (aeval (-X : ℚ[X])).toLinearMap
  mul_antipode_rTensor_comul := by
    have h : (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ).comp ((Algebra.TensorProduct.map
        (aeval (-X : ℚ[X])) (AlgHom.id ℚ ℚ[X])).comp (Bialgebra.comulAlgHom ℚ ℚ[X])) =
        (Algebra.ofId ℚ ℚ[X]).comp (Bialgebra.counitAlgHom ℚ ℚ[X]) := by
      apply Polynomial.algHom_ext
      change (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ) (Algebra.TensorProduct.map _ _
        (Coalgebra.comul (R := ℚ) (X : ℚ[X]))) = algebraMap ℚ ℚ[X] (aeval 0 X)
      simp [ga_comul_X]
    exact congr(($h).toLinearMap)
  mul_antipode_lTensor_comul := by
    have h : (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ).comp ((Algebra.TensorProduct.map
        (AlgHom.id ℚ ℚ[X]) (aeval (-X : ℚ[X]))).comp (Bialgebra.comulAlgHom ℚ ℚ[X])) =
        (Algebra.ofId ℚ ℚ[X]).comp (Bialgebra.counitAlgHom ℚ ℚ[X]) := by
      apply Polynomial.algHom_ext
      change (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ) (Algebra.TensorProduct.map _ _
        (Coalgebra.comul (R := ℚ) (X : ℚ[X]))) = algebraMap ℚ ℚ[X] (aeval 0 X)
      simp [ga_comul_X]
    exact congr(($h).toLinearMap)

/-- Applying the coefficient of `X^d` to the right tensor factor of `Δ(X^n)`. -/
lemma ga_rid_lcoeff_X_pow (d n : ℕ) :
    TensorProduct.rid ℚ ℚ[X] (LinearMap.lTensor ℚ[X] (lcoeff ℚ d)
      (Coalgebra.comul (R := ℚ) ((X : ℚ[X]) ^ n))) =
      if d ≤ n then (n.choose d : ℚ) • X ^ (n - d) else 0 := by
  rw [ga_comul_X_pow, (Commute.all _ _).add_pow, map_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (n + 1), TensorProduct.rid ℚ ℚ[X]
      (LinearMap.lTensor ℚ[X] (lcoeff ℚ d) ((X ⊗ₜ[ℚ] (1 : ℚ[X])) ^ m * (1 ⊗ₜ X) ^ (n - m) *
        (n.choose m : ℚ[X] ⊗[ℚ] ℚ[X]))) =
      if d ≤ n ∧ m = n - d then (n.choose m : ℚ) • X ^ m else 0 := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul,
      ← nsmul_eq_mul', map_nsmul, map_nsmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, lcoeff_apply, coeff_X_pow]
    by_cases h : d ≤ n ∧ m = n - d
    · have hd : d = n - m := by omega
      rw [if_pos h, if_pos hd, one_smul, Nat.cast_smul_eq_nsmul]
    · have hd : ¬ d = n - m := by omega
      rw [if_neg h, if_neg hd, zero_smul, smul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : d ≤ n
  · simp only [hd, true_and]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)), if_pos trivial,
      Nat.choose_symm hd]
  · simp only [hd, false_and, if_false, Finset.sum_const_zero]

/-- Applying the leading coefficient functional to the right tensor factor of `Δ p` gives the
constant `lc(p)`. -/
lemma ga_rid_lcoeff_natDegree (p : ℚ[X]) :
    TensorProduct.rid ℚ ℚ[X] (LinearMap.lTensor ℚ[X] (lcoeff ℚ p.natDegree)
      (Coalgebra.comul (R := ℚ) p)) = p.leadingCoeff • (1 : ℚ[X]) := by
  have key : Coalgebra.comul (R := ℚ) p = ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i • Coalgebra.comul (R := ℚ) ((X : ℚ[X]) ^ i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [map_sum, C_mul', map_smul]
  rw [key]
  simp only [map_sum, map_smul, ga_rid_lcoeff_X_pow]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun n hn => by
    rw [if_neg (by have := Finset.mem_range.1 hn; omega), smul_zero]]
  rw [zero_add, if_pos le_rfl, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_smul,
    leadingCoeff]

/-- Contracting the right factor of `C ⊗ C` against a functional stays in `C`. -/
lemma rid_lTensor_map_subtype_mem {M : Type*} [AddCommGroup M] [Module ℚ M] (C : Submodule ℚ M)
    (f : M →ₗ[ℚ] ℚ) (t : C ⊗[ℚ] C) :
    TensorProduct.rid ℚ M (LinearMap.lTensor M f (TensorProduct.map C.subtype C.subtype t)) ∈ C :=
  by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simpa using C.smul_mem (f y) x.2
  | add x y hx hy => simpa only [map_add] using C.add_mem hx hy

/-- Contracting against `f` commutes with `g ⊗ g`. -/
lemma rid_lTensor_map {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (g : M →ₗ[ℚ] N) (f : N →ₗ[ℚ] ℚ) (t : M ⊗[ℚ] M) :
    TensorProduct.rid ℚ N (LinearMap.lTensor N f (TensorProduct.map g g t)) =
      g (TensorProduct.rid ℚ M (LinearMap.lTensor M (f ∘ₗ g) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `𝔾_a → 1` as a reductive quotient splitting: `H = 𝔾_a`, `H_red = 1`, the unit
`O(1) = ℚ → ℚ[X]` and the counit `ℚ[X] → ℚ` (the point `0 ∈ 𝔾_a`); the kernel `H_u = 𝔾_a` is
unipotent since every non-zero subcoalgebra `C` of `ℚ[X]` contains `1`: for `p ∈ C` of degree `d`,
contracting `Δ p ∈ C ⊗ C` against the coefficient of `X^d` gives `lc(p) · 1 ∈ C`. -/
noncomputable def gaSplitting : HopfAlgebra.ReductiveQuotientSplitting ℚ ℚ[X] ℚ where
  quotient := Bialgebra.unitBialgHom ℚ ℚ[X]
  splitting := Bialgebra.counitBialgHom ℚ ℚ[X]
  splitting_comp_quotient := BialgHom.ext fun x => by
    simp [Bialgebra.unitBialgHom, Bialgebra.counitBialgHom]
  finiteType := inferInstance
  exists_integral := ⟨LinearMap.id, rfl, fun a => by simp [CommSemiring.comul_apply]⟩
  kernel_unipotent := by
    have hI : HopfAlgebra.kernelIdeal (Bialgebra.unitBialgHom ℚ ℚ[X]) = ⊥ := by
      have : RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).1 fun x y hxy => by
          simpa [CommSemiring.counit_apply] using hxy
      rw [HopfAlgebra.kernelIdeal, this, Ideal.map_bot]
    set I := HopfAlgebra.kernelIdeal (Bialgebra.unitBialgHom ℚ ℚ[X])
    have hinj : Function.Injective (Ideal.Quotient.mkₐ ℚ I) := fun x y hxy => by
      rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, hI, Ideal.mem_bot, sub_eq_zero] at hxy
    let e : ℚ[X] ≃ₐ[ℚ] ℚ[X] ⧸ I :=
      AlgEquiv.ofBijective _ ⟨hinj, Ideal.Quotient.mkₐ_surjective ℚ I⟩
    intro C hC hsub
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨t, ht⟩ := hsub p hc
    have hp : p ≠ 0 := by rintro rfl; exact hc0 (map_zero _)
    have hmem := rid_lTensor_map_subtype_mem C
      (lcoeff ℚ p.natDegree ∘ₗ e.symm.toLinearMap) t
    rw [ht, rid_lTensor_map] at hmem
    have hcomp : (lcoeff ℚ p.natDegree ∘ₗ e.symm.toLinearMap) ∘ₗ
        (Ideal.Quotient.mkₐ ℚ I).toLinearMap = lcoeff ℚ p.natDegree := LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply]
      exact congrArg _ (e.symm_apply_apply x)
    rw [hcomp, ga_rid_lcoeff_natDegree, AlgHom.toLinearMap_apply, map_smul, map_one] at hmem
    have := C.smul_mem p.leadingCoeff⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp), one_smul] at this

/-- Waterhouse's criterion for a kernel isomorphic to `𝔾_a`: if `O(H)/I → ℚ[X]` is induced by a
bialgebra map `π : O(H) → ℚ[X]` with a section `ψ` (`mk a = ψ (π a)`, `ψ 1 = 1`), every non-zero
subcoalgebra of `O(H)/I` contains `1`. -/
lemma one_mem_of_proj_ga {A : Type*} [CommRing A] [HopfAlgebra ℚ A] (I : Ideal A)
    (π : A →ₐc[ℚ] ℚ[X]) (hπ : ∀ a ∈ I, π a = 0) (ψ : ℚ[X] →ₗ[ℚ] A ⧸ I) (hψ1 : ψ 1 = 1)
    (hψ : ∀ a, Ideal.Quotient.mk I a = ψ (π a)) (C : Submodule ℚ (A ⧸ I)) (hC : C ≠ ⊥)
    (hsub : ∀ a : A, Ideal.Quotient.mk _ a ∈ C →
      TensorProduct.map (Ideal.Quotient.mkₐ ℚ I).toLinearMap
        (Ideal.Quotient.mkₐ ℚ I).toLinearMap (Coalgebra.comul a) ∈
        LinearMap.range (TensorProduct.map C.subtype C.subtype)) : 1 ∈ C := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨t, ht⟩ := hsub a hc
  have hp : π a ≠ 0 := fun h => hc0 (by rw [hψ a, h, map_zero])
  let φ : A ⧸ I →ₗ[ℚ] ℚ[X] := (Ideal.Quotient.liftₐ I (π : A →ₐ[ℚ] ℚ[X]) hπ).toLinearMap
  have hmem := rid_lTensor_map_subtype_mem C (lcoeff ℚ (π a).natDegree ∘ₗ φ) t
  rw [ht, rid_lTensor_map] at hmem
  have hcomp : (lcoeff ℚ (π a).natDegree ∘ₗ φ) ∘ₗ (Ideal.Quotient.mkₐ ℚ I).toLinearMap =
      lcoeff ℚ (π a).natDegree ∘ₗ (π : A →ₗ[ℚ] ℚ[X]) := LinearMap.ext fun x => rfl
  rw [hcomp, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, hψ] at hmem
  have key : (π : A →ₗ[ℚ] ℚ[X]) (TensorProduct.rid ℚ A (LinearMap.lTensor A
      (lcoeff ℚ (π a).natDegree ∘ₗ (π : A →ₗ[ℚ] ℚ[X])) (Coalgebra.comul (R := ℚ) a))) =
      (π a).leadingCoeff • 1 := by
    rw [← rid_lTensor_map]
    have hΔ := CoalgHomClass.map_comp_comul_apply π a
    exact (congrArg (fun y => TensorProduct.rid ℚ ℚ[X]
      (LinearMap.lTensor ℚ[X] (lcoeff ℚ (π a).natDegree) y)) hΔ).trans
      (ga_rid_lcoeff_natDegree (π a))
  have h1 : ψ ((π a).leadingCoeff • 1) ∈ C := by rw [← key]; exact hmem
  rw [map_smul, hψ1] at h1
  have := C.smul_mem (π a).leadingCoeff⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp), one_smul] at this

/-- `O(𝔾_m × 𝔾_a) = ℚ[ℤ] ⊗ ℚ[X]`. -/
abbrev GmGa := AddMonoidAlgebra ℚ ℤ ⊗[ℚ] ℚ[X]

/-- The Haar integral on `O(𝔾_m)`: the coefficient of `t^0`. -/
noncomputable def gmHaar : AddMonoidAlgebra ℚ ℤ →ₗ[ℚ] ℚ :=
  Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma gmHaar_apply (x : AddMonoidAlgebra ℚ ℤ) : gmHaar x = x.coeff 0 := rfl

/-- The projection `H = 𝔾_m × 𝔾_a → 𝔾_a`, i.e. `O(𝔾_a) → O(H)`, read backwards:
`a ⊗ p ↦ ε(a) p`. -/
noncomputable def gmGaProj : GmGa →ₐc[ℚ] ℚ[X] :=
  (Bialgebra.TensorProduct.lid ℚ ℚ[X]).toBialgHom.comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom ℚ (AddMonoidAlgebra ℚ ℤ))
      (BialgHom.id ℚ ℚ[X]))

@[simp] lemma gmGaProj_tmul (a : AddMonoidAlgebra ℚ ℤ) (p : ℚ[X]) :
    gmGaProj (a ⊗ₜ p) = Coalgebra.counit (R := ℚ) a • p := rfl

/-- The quotient `H = 𝔾_m × 𝔾_a → 𝔾_m`: `a ↦ a ⊗ 1`. -/
noncomputable def gmGaQuot : AddMonoidAlgebra ℚ ℤ →ₐc[ℚ] GmGa :=
  (Bialgebra.TensorProduct.map (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ))
      (Bialgebra.unitBialgHom ℚ ℚ[X])).comp
    (Bialgebra.TensorProduct.rid ℚ ℚ (AddMonoidAlgebra ℚ ℤ)).symm.toBialgHom

lemma gmGaQuot_apply (x : AddMonoidAlgebra ℚ ℤ) : gmGaQuot x = x ⊗ₜ 1 := by
  change (Bialgebra.TensorProduct.map _ _) ((Bialgebra.TensorProduct.rid ℚ ℚ _).symm x) = _
  rw [Bialgebra.TensorProduct.rid_symm_apply, Bialgebra.TensorProduct.map_tmul,
    show Bialgebra.unitBialgHom ℚ ℚ[X] 1 = 1 from map_one _]
  rfl

/-- `𝔾_m × 𝔾_a → 𝔾_m` as a reductive quotient splitting: `H = 𝔾_m × 𝔾_a`, `H_red = 𝔾_m`
(linearly reductive: the Haar integral picks the coefficient of `t^0`), the quotient
`a ↦ a ⊗ 1` and the splitting `a ⊗ p ↦ ε(p) a` (the subgroup `𝔾_m × 0`); the kernel
`H_u = Spec (O(H)/⟨(t^n - 1) ⊗ 1⟩) ≅ 𝔾_a` is unipotent (`one_mem_of_proj_ga` along the
projection `gmGaProj` to `O(𝔾_a)`). -/
noncomputable def gmGaSplitting :
    HopfAlgebra.ReductiveQuotientSplitting ℚ GmGa (AddMonoidAlgebra ℚ ℤ) where
  quotient := gmGaQuot
  splitting := (Bialgebra.TensorProduct.rid ℚ ℚ (AddMonoidAlgebra ℚ ℤ)).toBialgHom.comp
    (Bialgebra.TensorProduct.map (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ))
      (Bialgebra.counitBialgHom ℚ ℚ[X]))
  splitting_comp_quotient := BialgHom.ext fun x => by
    change (Bialgebra.TensorProduct.rid ℚ ℚ _) ((Bialgebra.TensorProduct.map _ _)
      ((Bialgebra.TensorProduct.map _ _) ((Bialgebra.TensorProduct.rid ℚ ℚ _).symm x))) = x
    rw [Bialgebra.TensorProduct.rid_symm_apply, Bialgebra.TensorProduct.map_tmul,
      Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.rid_tmul,
      show Bialgebra.unitBialgHom ℚ ℚ[X] 1 = 1 from map_one _,
      show Bialgebra.counitBialgHom ℚ ℚ[X] 1 = 1 from map_one _, one_smul]
    rfl
  finiteType := inferInstance
  exists_integral := ⟨gmHaar, by
    rw [gmHaar_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same], fun a => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_smul]
    | single n c =>
      simp only [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
        AddMonoidAlgebra.lsingle_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        gmHaar_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single',
          AddMonoidAlgebra.smul_single', mul_one, one_mul]
      · rw [zero_smul, zero_smul]⟩
  kernel_unipotent := by
    intro C hC hsub
    have hle : HopfAlgebra.kernelIdeal gmGaQuot ≤
        RingHom.ker (gmGaProj : GmGa →ₐ[ℚ] ℚ[X]) := by
      rw [HopfAlgebra.kernelIdeal, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [RingHom.mem_ker] at hx
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change gmGaProj (gmGaQuot x) = 0
      rw [gmGaQuot_apply, gmGaProj_tmul]
      change Bialgebra.counitAlgHom ℚ _ x • (1 : ℚ[X]) = 0
      rw [hx, zero_smul]
    refine one_mem_of_proj_ga _ gmGaProj (fun a ha => hle ha)
      ((Ideal.Quotient.mkₐ ℚ _).toLinearMap ∘ₗ
        (Algebra.TensorProduct.includeRight : ℚ[X] →ₐ[ℚ] GmGa).toLinearMap) ?_ ?_ C hC hsub
    · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one,
        map_one]
    · intro a
      induction a using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
      | tmul x y =>
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, gmGaProj_tmul, Algebra.TensorProduct.includeRight_apply,
          Ideal.Quotient.eq]
        have h : x ⊗ₜ[ℚ] y - 1 ⊗ₜ (Coalgebra.counit (R := ℚ) x • y) =
            gmGaQuot (x - algebraMap ℚ _ (Coalgebra.counit (R := ℚ) x)) * (1 ⊗ₜ y) := by
          rw [gmGaQuot_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            TensorProduct.sub_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        rw [h]
        refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
        simp [RingHom.mem_ker]

end Ga

section Heisenberg

open Polynomial TrivSqZeroExt

/-- The Heisenberg Lie conformal algebra `ℚ[T] u ⊕ ℚ c`: a pair `(f, s)` is `f(T) u + s c`. -/
abbrev HeisW := ℚ[X] × ℚ

/-- `ℚ ⊕ (ℚ[T] u ⊕ ℚ c)`, the Heisenberg vertex Poisson algebra `Sym(ℚ[T] u ⊕ ℚ c)` truncated
modulo `Sym^{≥ 2}` (a square-zero extension of `ℚ`). -/
abbrev HeisV := TrivSqZeroExt ℚ HeisW

/-- The coefficient of `c` in `(f u)_(n) (g u)`: `{u_λ u} = λ c` gives
`(T^i u)_(n) (T^j u) = (-1)^i n! δ_{n, i+j+1} c`. -/
noncomputable def heisPair (n : ℕ) : HeisW →ₗ[ℚ] HeisW →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun w w' => ∑ i ∈ Finset.range n,
      ((n.factorial : ℚ) * (-1) ^ i) * (w.1.coeff i * w'.1.coeff (n - 1 - i)))
    (fun w₁ w₂ w' => by
      simp only [Prod.fst_add, coeff_add, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c w w' => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.smul_fst, coeff_smul, smul_eq_mul]; ring)
    (fun w w₁ w₂ => by
      simp only [Prod.fst_add, coeff_add, mul_add, Finset.sum_add_distrib])
    (fun c w w' => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.smul_fst, coeff_smul, smul_eq_mul]; ring)

lemma heisPair_apply (n : ℕ) (w w' : HeisW) : heisPair n w w' = ∑ i ∈ Finset.range n,
    ((n.factorial : ℚ) * (-1) ^ i) * (w.1.coeff i * w'.1.coeff (n - 1 - i)) := rfl

/-- The central element `c` with coefficient `x`, as a vector of `HeisV`. -/
noncomputable def heisC : ℚ →ₗ[ℚ] HeisV := inrHom ℚ HeisW ∘ₗ LinearMap.inr ℚ ℚ[X] ℚ

@[simp] lemma heisC_apply (x : ℚ) : heisC x = inr ((0 : ℚ[X]), x) := rfl

/-- The products `a_(n) b = ⟨a, b⟩_n c`. -/
noncomputable def heisProd (n : ℕ) : HeisV →ₗ[ℚ] HeisV →ₗ[ℚ] HeisV :=
  ((heisPair n).compl₁₂ (sndHom ℚ HeisW) (sndHom ℚ HeisW)).compr₂ heisC

lemma heisProd_apply (n : ℕ) (a b : HeisV) :
    heisProd n a b = inr ((0 : ℚ[X]), heisPair n a.snd b.snd) := rfl

/-- The translation `T (r + f u + s c) = (X f) u`. -/
noncomputable def heisTlin : HeisV →ₗ[ℚ] HeisV :=
  inrHom ℚ HeisW ∘ₗ LinearMap.prodMap (LinearMap.mulLeft ℚ X) 0 ∘ₗ sndHom ℚ HeisW

lemma heisTlin_apply (a : HeisV) : heisTlin a = inr (X * a.snd.1, (0 : ℚ)) := rfl

/-- The translation operator as a derivation. -/
noncomputable def heisT : Derivation ℚ HeisV HeisV :=
  Derivation.mk' heisTlin fun a b => by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [heisTlin_apply]
    · refine Prod.ext ?_ ?_
      · simp [heisTlin_apply, mul_add]
      · simp [heisTlin_apply]

@[simp] lemma heisT_apply (a : HeisV) : heisT a = inr (X * a.snd.1, (0 : ℚ)) := rfl

@[simp] lemma heisPair_zero (w w' : HeisW) : heisPair 0 w w' = 0 := by
  simp [heisPair_apply]

@[simp] lemma heisPair_zero_left (n : ℕ) (s : ℚ) (w' : HeisW) :
    heisPair n ((0 : ℚ[X]), s) w' = 0 := by
  simp [heisPair_apply]

@[simp] lemma heisPair_zero_right (n : ℕ) (w : HeisW) (t : ℚ) :
    heisPair n w ((0 : ℚ[X]), t) = 0 := by
  simp [heisPair_apply]

/-- Translation covariance on the pairing: `(T a)_(n+1) b = -(n+1) a_(n) b`. -/
lemma heisPair_X_mul (n : ℕ) (w w' : HeisW) (t : ℚ) :
    heisPair (n + 1) (X * w.1, t) w' = -(((n : ℚ) + 1) * heisPair n w w') := by
  rw [heisPair_apply, heisPair_apply, Finset.sum_range_succ', coeff_X_mul_zero, zero_mul,
    mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_X_mul, show n + 1 - 1 - (i + 1) = n - 1 - i by omega, Nat.factorial_succ]
  push_cast; ring

/-- Skew-symmetry of the pairing: `⟨b, a⟩_n = (-1)^(n+1) ⟨a, b⟩_n`. -/
lemma heisPair_swap (n : ℕ) (w w' : HeisW) :
    heisPair n w' w = (-1) ^ (n + 1) * heisPair n w w' := by
  rw [heisPair_apply, heisPair_apply, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [show n - 1 - (n - 1 - i) = i by omega]
  have hpow : ((-1 : ℚ) ^ (n - 1 - i)) = (-1) ^ (n + 1) * (-1) ^ i := by
    rw [← pow_add, show n + 1 + i = (n - 1 - i) + 2 * (i + 1) by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  rw [hpow]; ring

/-- Truncation of the pairing. -/
lemma heisPair_eventually (n : ℕ) (w w' : HeisW)
    (hn : w.1.natDegree + w'.1.natDegree + 2 ≤ n) : heisPair n w w' = 0 := by
  rw [heisPair_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases h : w.1.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt h]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (show w'.1.natDegree < n - 1 - i by omega)]; ring

@[simp] lemma heisProd_apply' (n : ℕ) (a b : HeisV) :
    heisProd n a b = inr ((0 : ℚ[X]), heisPair n a.snd b.snd) := rfl

@[simp] lemma heis_inr_zero : (inr ((0 : ℚ[X]), (0 : ℚ)) : HeisV) = 0 := by
  exact inr_zero (R := ℚ) (M := HeisW)

/-- The translation kills the central element. -/
lemma heisT_pow_inr (j : ℕ) (x : ℚ) :
    ((heisT : HeisV →ₗ[ℚ] HeisV) ^ (j + 1)) (inr ((0 : ℚ[X]), x)) = 0 := by
  rw [pow_succ, Module.End.mul_apply]
  have : (heisT : HeisV →ₗ[ℚ] HeisV) (inr ((0 : ℚ[X]), x)) = 0 := by
    change heisT _ = _; simp
  rw [this, map_zero]

/-- The Heisenberg vertex Poisson algebra, truncated: `V = ℚ ⊕ (ℚ[T] u ⊕ ℚ c)` with `W² = 0`
(the quotient of the Heisenberg vertex Poisson algebra `Sym(ℚ[T] u ⊕ ℚ c)` by `Sym^{≥ 2}`), `T` the
translation `T^i u ↦ T^{i+1} u`, `T c = 0`, and the `λ`-bracket `{u_λ u} = λ c`, i.e.
`(T^i u)_(n) (T^j u) = (-1)^i n! δ_{n, i+j+1} c` (FBZ §16.1–16.2). -/
noncomputable def heisenbergVPA : VertexPoissonAlgebra ℚ HeisV where
  T := heisT
  nprod := heisProd
  nprod_eventually_zero a b := ⟨a.snd.1.natDegree + b.snd.1.natDegree + 2, fun n hn => by
    rw [heisProd_apply', heisPair_eventually n _ _ hn]; rfl⟩
  nprod_T_zero a b := by simp
  nprod_T_succ n a b := by
    rw [heisProd_apply', heisProd_apply', heisT_apply, snd_inr, heisPair_X_mul]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  skew n N a b h := by
    rw [heisProd_apply', heisPair_swap]
    rcases N with _ | N
    · have h0 := congrArg (fun v : HeisV => v.snd.2) (h n (Nat.zero_le n))
      simp only [heisProd_apply', snd_inr, snd_zero, Prod.snd_zero] at h0
      rw [Finset.sum_range_zero, h0, mul_zero]; rfl
    · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
        rw [heisProd_apply', heisT_pow_inr, smul_zero]]
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  commutator m n a b c := by simp
  leibniz n a b c := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · refine Prod.ext ?_ ?_
      · simp
      · simp [op_smul_eq_smul]; ring

end Heisenberg

end RT.Witnesses.RepresentationTheory.GeometricLanglands.KacMoody.SemiInfiniteRelative

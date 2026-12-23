import Canon.Published2.SlTwoVerma.Basis
import Canon.Published2.SlTwoVerma.RaiseCoeff.Sanity
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Tests for the standard basis of a Verma module of quantum `𝔰𝔩₂`
-/

namespace Published2.SlTwoVerma.BasisTests

open QuantumGroup

variable {k : Type*} [Field k] (q s : kˣ)

/-- Property. The first vector is the highest weight vector. -/
theorem basis_zero : basis q s 0 = vac q s := by
  rw [basis, Module.Basis.mk_apply, pow_zero, one_smul]

/-- Property. The operator `F` maps each vector of the basis to the next one. -/
theorem F_smul_basis (j : ℕ) :
    Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • basis q s j = basis q s (j + 1) := by
  rw [basis, Module.Basis.mk_apply, Module.Basis.mk_apply, pow_succ', mul_smul]

/-- Property. The operator `K` multiplies the vector `j` of the basis by `s q^(-2j)`. -/
theorem K_smul_basis (j : ℕ) :
    Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • basis q s j =
      ((s * q ^ (-2 * (j : ℤ)) : kˣ) : k) • basis q s j := by
  rw [basis, Module.Basis.mk_apply, K_smul_F_pow q s (K_smul_vac q s)]

/-- Property. The operator `E` maps each vector of the basis to a multiple of the one before it. -/
theorem E_smul_basis_succ (j : ℕ) :
    Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • basis q s (j + 1) =
      raiseCoeff q s (j + 1) • basis q s j := by
  rw [basis, Module.Basis.mk_apply, Module.Basis.mk_apply, RaiseCoeffTests.raiseCoeff_succ,
    E_smul_F_pow_succ q s (E_smul_vac q s) (K_smul_vac q s)]

/-- Property. The Verma module is the generic Verma module of Jackson and Kerler exactly when no
coefficient of `F` vanishes in the latter. -/
theorem exists_equiv_generic_iff : (∃ e : VermaModule q s ≃ₗ[k] (ℕ →₀ k),
    ∀ u m, e (u • m) = GenericVerma.rep q s u (e m)) ↔ ∀ j, GenericVerma.lowerCoeff q s j ≠ 0 := by
  have hb (j : ℕ) : basis q s j =
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s :=
    Module.Basis.mk_apply _ _ j
  constructor
  · rintro ⟨e, he⟩ j hj
    obtain ⟨m, hm⟩ := e.surjective (Finsupp.single j 1)
    have h : Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • m = 0 := by
      apply e.injective
      rw [he, hm, GenericVerma.rep, Uq.liftRootLattice_F, GenericVerma.opF_single, hj, zero_smul,
        map_zero]
    have h1 : Finsupp.linearCombination k (fun j => basis q s (j + 1))
        ((basis q s).repr m) = 0 := by
      rw [← h]
      conv_rhs => rw [← (basis q s).linearCombination_repr m]
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      beta_reduce
      rw [smul_algebra_smul_comm, hb, hb, pow_succ', mul_smul]
    have h2 : (basis q s).repr m = 0 := linearIndependent_iff.1
      ((basis q s).linearIndependent.comp (· + 1) (add_left_injective 1)) _ h1
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [h2, map_zero] at hm
    exact Finsupp.single_ne_zero.2 one_ne_zero hm.symm
  · intro h
    let _ : Module (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (ℕ →₀ k) :=
      Module.compHom _ (GenericVerma.rep q s).toRingHom
    have hU (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (x : ℕ →₀ k) :
      u • x = GenericVerma.rep q s u x := rfl
    have : IsScalarTower k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (ℕ →₀ k) :=
      ⟨fun c u x => by rw [hU, hU, map_smul]; rfl⟩
    obtain ⟨f, hf⟩ := exists_hom q s (v := Finsupp.single 0 (1 : k))
      (by rw [hU, GenericVerma.rep, Uq.liftRootLattice_E, GenericVerma.opE_single_zero])
      (by
        rw [hU, GenericVerma.rep, Uq.liftRootLattice_K_single]
        exact (GenericVerma.opDiag_single _ 0).trans (by simp))
    have hF (j : ℕ) : f (Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s) =
        (∏ i ∈ Finset.range j, GenericVerma.lowerCoeff q s i) • Finsupp.single j 1 := by
      induction j with
      | zero => rw [pow_zero, one_smul, hf, Finset.prod_range_zero, one_smul]
      | succ j ih =>
        rw [pow_succ', mul_smul, map_smul, ih, hU, map_smul, GenericVerma.rep, Uq.liftRootLattice_F,
          GenericVerma.opF_single, smul_smul, Finset.prod_range_succ]
    let e := (basis q s).equiv (Finsupp.basisSingleOne.unitsSMul fun j => Units.mk0
      (∏ i ∈ Finset.range j, GenericVerma.lowerCoeff q s i)
        (Finset.prod_ne_zero_iff.2 fun i _ => h i))
      (Equiv.refl ℕ)
    have he : e.toLinearMap = f.restrictScalars k := (basis q s).ext fun j => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, hb]
      exact (hF j).symm ▸ by simp
    refine ⟨e, fun u m => ?_⟩
    have he (m) : e m = f m := LinearMap.congr_fun he m
    rw [he, he, map_smul, hU]

end Published2.SlTwoVerma.BasisTests

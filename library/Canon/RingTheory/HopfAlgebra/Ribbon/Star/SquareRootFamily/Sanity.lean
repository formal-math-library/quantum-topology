import Canon.RingTheory.HopfAlgebra.Ribbon.Star.SquareRootFamily
import Mathlib.Analysis.Complex.Basic

namespace RibbonSquareRootFamilySanity

open TensorProduct HopfAlgebra

/-- An algebra map `ℂ → End(M)` is the scalar action. -/
theorem algHom_complex_apply' {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : ℂ →ₐ[ℂ] Module.End ℂ M) (x : ℂ) : τ x = algebraMap ℂ _ x := by
  simpa using τ.commutes x

/-- A linear map commutes with scalars. -/
theorem comp_algebraMap_complex' {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (C : M →ₗ[ℂ] N) (x : ℂ) :
    C ∘ₗ algebraMap ℂ (Module.End ℂ M) x = algebraMap ℂ (Module.End ℂ N) x ∘ₗ C := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul,
    LinearMap.smul_comp, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.comp_id,
    LinearMap.id_comp]

/-- Every map `ℂ ⊗ ℂ → ℂ` is a Clebsch–Gordan map `ε ✷× ε → ε` for `H = ℂ`. -/
theorem mem_clebschGordanSpace_unitRep (C : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ) :
    C ∈ clebschGordanSpace (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
      (Bialgebra.unitRep ℂ ℂ) := by
  change ∀ x : ℂ, _
  intro x
  rw [algHom_complex_apply', algHom_complex_apply', comp_algebraMap_complex']

/-- The fusion rule `N_ε^{εε}` of `H = ℂ` is `1`. -/
theorem fusionRule_unitRep_complex' :
    fusionRule (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ) = 1 := by
  have htop : clebschGordanSpace (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
      (Bialgebra.unitRep ℂ ℂ) = ⊤ :=
    eq_top_iff.2 fun C _ => mem_clebschGordanSpace_unitRep C
  rw [fusionRule, htop, finrank_top, Module.finrank_linearMap, Module.finrank_tensorProduct,
    Module.finrank_self]

/-- `(τ ⊗ τ)(R')` at `R = 1` is the identity. -/
theorem endTensorEnd_map_comm_one :
    Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
        (TensorProduct.comm ℂ ℂ ℂ 1)) = LinearMap.id := by
  rw [Algebra.TensorProduct.one_def, TensorProduct.comm_tmul, ← Algebra.TensorProduct.one_def,
    map_one, Algebra.TensorProduct.one_def, Module.endTensorEndAlgHom_apply,
    Module.End.one_eq_id]
  exact TensorProduct.ext' fun _ _ => rfl

/-- The adjoint of `λ : ℂ ⊗ ℂ → ℂ` is its inverse. -/
theorem adjoint_lid :
    LinearMap.adjoint (TensorProduct.lid ℂ ℂ).toLinearMap =
      (TensorProduct.lid ℂ ℂ).symm.toLinearMap := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  conv_rhs => rw [← (TensorProduct.lid ℂ ℂ).apply_symm_apply x]
  simp only [LinearEquiv.coe_coe, TensorProduct.inner_lid_lid]

/-- A sound object satisfies the family predicate: the trivial representation of `ℂ` with
`R = 1 ⊗ 1`, `v = 1`, `κ = 1` and the basis `λ : ℂ ⊗ ℂ → ℂ` of its Clebsch–Gordan space.
Catalogue: qt-con-ribbon-eigenvalues-v-i-and-their-square-roots-i. -/
theorem isRibbonSquareRootFamily_unitRep_one :
    IsRibbonSquareRootFamily (1 : ℂ ⊗[ℂ] ℂ) (1 : ℂ) (fun _ : Unit => Bialgebra.unitRep ℂ ℂ)
      (fun _ => (1 : ℂ)) := by
  refine ⟨fun _ => ?_, ?_⟩
  · simp [IsRibbonSquareRoot, IsRibbonEigenvalue]
  · have hfr := fusionRule_unitRep_complex'
    have : Unique (Fin (fusionRule (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
        (Bialgebra.unitRep ℂ ℂ))) := by rw [hfr]; infer_instance
    let c : clebschGordanSpace (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
        (Bialgebra.unitRep ℂ ℂ) :=
      ⟨(TensorProduct.lid ℂ ℂ).toLinearMap, mem_clebschGordanSpace_unitRep _⟩
    have hc : c ≠ 0 := by
      intro h
      have h1 := LinearMap.congr_fun (congrArg Subtype.val h) ((1 : ℂ) ⊗ₜ (1 : ℂ))
      simp [c] at h1
    have hli : LinearIndependent ℂ (fun _ : Fin (fusionRule (Bialgebra.unitRep ℂ ℂ)
        (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)) => c) :=
      LinearIndependent.of_subsingleton default hc
    refine ⟨fun _ _ _ => basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin]; rfl), ?_, fun _ _ K L hKL => absurd (Subsingleton.elim K L) hKL⟩
    intro _ _ _ a b
    beta_reduce
    rw [if_pos (Subsingleton.elim a b), endTensorEnd_map_comm_one]
    simp only [c, coe_basisOfLinearIndependentOfCardEqFinrank, adjoint_lid, LinearMap.id_comp]
    refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      LinearMap.id_coe, id_eq, mul_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_smul]

/-- A separating example: on the trivial representation of `ℂ` with `R = 1 ⊗ 1` and `v = 1`, the
normalisation (3.13) forces the square root `κ = +1` (the bare `κ² = v^I` also admits `κ = -1`).
Catalogue: qt-con-ribbon-eigenvalues-v-i-and-their-square-roots-i. -/
theorem isRibbonSquareRootFamily_unitRep_eq_one :
    ∀ κ : Unit → ℂ, IsRibbonSquareRootFamily (1 : ℂ ⊗[ℂ] ℂ) (1 : ℂ)
      (fun _ : Unit => Bialgebra.unitRep ℂ ℂ) κ → κ () = 1 := by
  intro κ ⟨hsq, C, h1, _⟩
  have hk2 : κ () ^ 2 = 1 := by
    have h := hsq ()
    simp only [IsRibbonSquareRoot, IsRibbonEigenvalue, map_one] at h
    have h2 := LinearMap.congr_fun h 1
    simp only [Module.End.one_apply, Module.algebraMap_end_apply, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have hfr := fusionRule_unitRep_complex'
  let a : Fin (fusionRule (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
      (Bialgebra.unitRep ℂ ℂ)) := ⟨0, by rw [hfr]; norm_num⟩
  set c : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ := (C () () () a : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ) with hcdef
  have hc0 : c ≠ 0 := by
    intro h
    exact (C () () ()).ne_zero a (Subtype.ext h)
  have h := h1 () () () a a
  beta_reduce at h
  rw [if_pos rfl, endTensorEnd_map_comm_one, LinearMap.id_comp] at h
  have hin := LinearMap.adjoint_inner_right c (LinearMap.adjoint c 1) 1
  have happ := LinearMap.congr_fun h 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at happ
  rw [happ] at hin
  set w : ℂ ⊗[ℂ] ℂ := LinearMap.adjoint c 1
  have hw : w ≠ 0 := by
    intro hw0
    apply hc0
    have hadj : LinearMap.adjoint c = 0 := by
      refine LinearMap.ext fun z => ?_
      have : z = z • (1 : ℂ) := by rw [smul_eq_mul, mul_one]
      rw [this, map_smul, show LinearMap.adjoint c 1 = 0 from hw0, smul_zero]; rfl
    rw [← LinearMap.adjoint_adjoint c, hadj, map_zero]
  set r : ℝ := RCLike.re (inner ℂ w w) with hr
  have hpos : 0 < r := re_inner_self_pos.2 hw
  have hre : (inner ℂ w w : ℂ) = (r : ℂ) := (inner_self_ofReal_re w).symm
  have h3 : (starRingEnd ℂ) (κ () * κ () / κ ()) = (r : ℂ) := by
    rw [← hre, hin, inner_smul_left]
    simp only [mul_self_div_self, inner_self_eq_norm_sq_to_K, norm_one, Complex.coe_algebraMap,
      Complex.ofReal_one, one_pow, mul_one]
  have h4 := congrArg (starRingEnd ℂ) h3
  simp only [RCLike.conj_conj, Complex.conj_ofReal, mul_self_div_self] at h4
  have hr2 : r ^ 2 = 1 := by
    have := hk2
    rw [h4] at this
    exact_mod_cast this
  have hr1 : r = 1 := by nlinarith [sq_nonneg (r - 1)]
  rw [h4, hr1]
  exact Complex.ofReal_one

end RibbonSquareRootFamilySanity

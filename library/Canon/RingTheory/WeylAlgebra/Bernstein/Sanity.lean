import Canon.RingTheory.WeylAlgebra.Bernstein
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open Filter

namespace WeylAlgebra

section Lift

variable {R : Type} [CommRing R] {ι : Type} {A : Type} [Ring A] [Algebra R A]

/-- `lift` sends `X_i` to `x_i`. -/
theorem lift_X (x d : ι → A) (hx hd hdx hdxs) (i : ι) :
    lift (R := R) x d hx hd hdx hdxs (X i) = x i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `lift` sends `∂_i` to `d_i`. -/
theorem lift_D (x d : ι → A) (hx hd hdx hdxs) (i : ι) :
    lift (R := R) x d hx hd hdx hdxs (D i) = d i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end Lift

variable (R : Type) [CommRing R] (ι : Type)

theorem polynomialAction_X (i : ι) :
    polynomialAction R ι (X i) = LinearMap.mulLeft R (MvPolynomial.X i) := by
  simp only [polynomialAction, lift_X]

theorem polynomialAction_D (i : ι) :
    polynomialAction R ι (D i) = (MvPolynomial.pderiv i).toLinearMap := by
  simp only [polynomialAction, lift_D]

/-- `∂_i` sends `X_i` to `1`. -/
theorem polynomialAction_D_X (i : ι) :
    polynomialAction R ι (D i) (MvPolynomial.X i) = 1 := by
  rw [polynomialAction_D]; simp

/-- `X_i ∂_i` fixes `X_i` (Euler operator, eigenvalue `1`). -/
theorem polynomialAction_XD_X (i : ι) :
    polynomialAction R ι (X i * D i) (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [map_mul, Module.End.mul_apply, polynomialAction_D, polynomialAction_X]; simp

theorem X_mem_bernsteinFiltration_one (i : ι) : X i ∈ bernsteinFiltration R ι 1 := by
  rw [bernsteinFiltration, pow_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))

theorem D_mem_bernsteinFiltration_one (i : ι) : D i ∈ bernsteinFiltration R ι 1 := by
  rw [bernsteinFiltration, pow_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))

/-- `∂_i X_i ∈ D_2(n)`, by multiplicativity of the Bernstein filtration. -/
theorem D_mul_X_mem_bernsteinFiltration (i : ι) :
    D i * X i ∈ bernsteinFiltration R ι 2 :=
  (Submodule.mem_toAddSubgroup _).1 <| SetLike.mul_mem_graded
    (A := fun p => (bernsteinFiltration R ι p).toAddSubgroup) (i := 1) (j := 1)
    ((Submodule.mem_toAddSubgroup _).2 (D_mem_bernsteinFiltration_one R ι i))
    ((Submodule.mem_toAddSubgroup _).2 (X_mem_bernsteinFiltration_one R ι i))

/-- `[∂_i, X_i] = 1 ∈ D_0(n)`: the commutator of two degree-one elements drops to degree zero. -/
theorem commutator_mem_bernsteinFiltration_zero (i : ι) :
    D i * X i - X i * D i ∈ bernsteinFiltration R ι 0 := by
  have h : (D i * X i : WeylAlgebra R ι) = X i * D i + 1 := by
    simpa only [map_mul, map_add, map_one, X, D] using RingQuot.mkAlgHom_rel R (Rel.DXSelf i)
  rw [h, add_sub_cancel_left]
  exact SetLike.one_mem_graded (fun p => (bernsteinFiltration R ι p).toAddSubgroup)

/-- `F^(s)_0 D(n) = R · 1` for `s ≥ 1`. -/
theorem fFiltration_zero (s : ℕ) (hs : 0 < s) : fFiltration R ι s 0 = 1 := by
  refine le_antisymm (iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_) ?_
  · have ha : a = 0 := by omega
    have hb : b = 0 := by
      rcases Nat.mul_eq_zero.1 (show s * b = 0 by omega) with h' | h'
      · omega
      · exact h'
    subst ha hb; rw [pow_zero, pow_zero, one_mul]
  · refine le_iSup_of_le 0 (le_iSup_of_le 0 (le_iSup_of_le (by omega) ?_))
    rw [pow_zero, pow_zero, one_mul]

/-- `X_i ∈ F^(s)_1 D(n)`: the `X_i` have weight one. -/
theorem X_mem_fFiltration (s : ℕ) (i : ι) : X i ∈ fFiltration R ι s 1 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem 0 <|
    Submodule.mem_iSup_of_mem (by omega) <| by
      rw [pow_one, pow_zero, mul_one]; exact Submodule.subset_span ⟨i, rfl⟩

/-- `∂_i ∈ F^(s)_s D(n)`: the `∂_i` have weight `s`. -/
theorem D_mem_fFiltration (s : ℕ) (i : ι) : D i ∈ fFiltration R ι s s :=
  Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem 1 <|
    Submodule.mem_iSup_of_mem (by omega) <| by
      rw [pow_one, pow_zero, one_mul]; exact Submodule.subset_span ⟨i, rfl⟩

theorem symbolAction_X (i : ι) :
    symbolAction R ι (X i) = LinearMap.mulLeft R (MvPolynomial.X (.inl i)) := by
  simp only [symbolAction, lift_X]

theorem symbolAction_D (i : ι) : symbolAction R ι (D i) =
    LinearMap.mulLeft R (MvPolynomial.X (.inr i)) + (MvPolynomial.pderiv (.inl i)).toLinearMap := by
  simp only [symbolAction, lift_D]

/-- Normal ordering: `Symb(∂_i X_i) = X_i ξ_i + 1`. -/
theorem symbol_D_mul_X (i : ι) : symbol R ι (D i * X i) =
    MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i) + 1 := by
  classical
  simp [symbol, symbolAction_X, symbolAction_D, mul_comm]

/-- `Symb(X_i ∂_i) = X_i ξ_i`. -/
theorem symbol_X_mul_D (i : ι) : symbol R ι (X i * D i) =
    MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i) := by
  classical
  simp [symbol, symbolAction_X, symbolAction_D]

theorem symbol_X (i : ι) : symbol R ι (X i) = MvPolynomial.X (.inl i) := by
  simp [symbol, symbolAction_X]

theorem symbol_D (i : ι) : symbol R ι (D i) = MvPolynomial.X (.inr i) := by
  simp [symbol, symbolAction_D]

/-- `σ^(2)_1(X_i) = X_i`: `X_i` has weight one for `F^(2)`. -/
theorem symbolProjection_two_one_X (i : ι) :
    symbolProjection R ι 2 1 (X i) = MvPolynomial.X (.inl i) := by
  rw [symbolProjection, LinearMap.comp_apply, symbol_X,
    MvPolynomial.weightedHomogeneousComponent_of_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule
      _ _ _ _).2 (MvPolynomial.isWeightedHomogeneous_X _ _ _))]
  simp

/-- `σ^(2)_2(∂_i) = ξ_i`: `∂_i` has weight `s = 2` for `F^(2)`. -/
theorem symbolProjection_two_two_D (i : ι) :
    symbolProjection R ι 2 2 (D i) = MvPolynomial.X (.inr i) := by
  rw [symbolProjection, LinearMap.comp_apply, symbol_D,
    MvPolynomial.weightedHomogeneousComponent_of_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule
      _ _ _ _).2 (MvPolynomial.isWeightedHomogeneous_X _ _ _))]
  simp

/-- `σ^(1)_0(∂_i X_i) = 1`: the lower-order term of `∂_i X_i` sits in Bernstein weight `0`. -/
theorem symbolProjection_one_zero_D_mul_X (i : ι) :
    symbolProjection R ι 1 0 (D i * X i) = 1 := by
  classical
  have h2 : MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ : ι => 1) fun _ => 1)
      (MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i) : MvPolynomial (ι ⊕ ι) R) 2 :=
    (MvPolynomial.isWeightedHomogeneous_X _ _ _).mul (MvPolynomial.isWeightedHomogeneous_X _ _ _)
  rw [symbolProjection, LinearMap.comp_apply, symbol_D_mul_X, map_add,
    MvPolynomial.weightedHomogeneousComponent_of_mem
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2 h2),
    MvPolynomial.weightedHomogeneousComponent_of_mem
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_one _ _))]
  simp

/-- `F(X_i) = ∂_i`. -/
theorem fourier_X (i : ι) : fourier R ι (X i) = D i := by
  show (fourier R ι).toAlgHom (X i) = D i
  simp only [fourier, AlgEquiv.toAlgHom_ofAlgHom, lift_X]

/-- `F(∂_i) = -X_i`. -/
theorem fourier_D (i : ι) : fourier R ι (D i) = -X i := by
  show (fourier R ι).toAlgHom (D i) = -X i
  simp only [fourier, AlgEquiv.toAlgHom_ofAlgHom, lift_D]

/-- `ι = F²` sends `X_i` to `-X_i`. -/
theorem fourier_fourier_X (i : ι) : fourier R ι (fourier R ι (X i)) = -X i := by
  rw [fourier_X, fourier_D]

/-- `F⁴ = 1`. -/
theorem fourier_four (x : WeylAlgebra R ι) :
    fourier R ι (fourier R ι (fourier R ι (fourier R ι x))) = x := by
  have h : ((fourier R ι).toAlgHom.comp (fourier R ι).toAlgHom).comp
      ((fourier R ι).toAlgHom.comp (fourier R ι).toAlgHom) = AlgHom.id R _ :=
    RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun a => by
      rcases a with i | i
      · change fourier R ι (fourier R ι (fourier R ι (fourier R ι (X i)))) = X i
        rw [fourier_X, fourier_D, map_neg, fourier_X, map_neg, fourier_D, neg_neg]
      · change fourier R ι (fourier R ι (fourier R ι (fourier R ι (D i)))) = D i
        rw [fourier_D, map_neg, fourier_X, map_neg, fourier_D, neg_neg, fourier_X]
  exact AlgHom.congr_fun h x

instance : Module (WeylAlgebra R ι) (MvPolynomial ι R) :=
  Module.compHom _ (polynomialAction R ι).toRingHom

/-- The `R`-structure of `O_n` is the one it inherits from `D(n)`. -/
instance : IsScalarTower R (WeylAlgebra R ι) (MvPolynomial ι R) :=
  ⟨fun c T f => by
    change polynomialAction R ι (c • T) f = c • polynomialAction R ι T f
    rw [map_smul, LinearMap.smul_apply]⟩

/-- `O_n = R[X]` as an object of `ModuleCat D(n)`. -/
abbrev bernsteinPolyModule : ModuleCat (WeylAlgebra R ι) := ModuleCat.of (WeylAlgebra R ι) (MvPolynomial ι R)

/-- The element `1 ∈ F(O_n)`. -/
def fourierOne : (fourierTransform R ι).functor.obj (bernsteinPolyModule R ι) := (1 : MvPolynomial ι R)

/-- In `F(O_n)`, `X_i · 1 = 0` (`1` is a δ-function at the origin). -/
theorem fourierTransform_X_smul_one (i : ι) :
    (show MvPolynomial ι R from (X i : WeylAlgebra R ι) • fourierOne R ι) = 0 := by
  change polynomialAction R ι (fourier R ι (X i)) 1 = 0
  rw [fourier_X, polynomialAction_D]; simp

/-- In `F(O_n)`, `∂_i · 1 = -X_i`. -/
theorem fourierTransform_D_smul_one (i : ι) :
    (show MvPolynomial ι R from (D i : WeylAlgebra R ι) • fourierOne R ι) = -MvPolynomial.X i := by
  change polynomialAction R ι (fourier R ι (D i)) 1 = _
  rw [fourier_D, map_neg, LinearMap.neg_apply, polynomialAction_X]; simp

/-- The extension of `α` sends `T` to `α ∘ T ∘ α⁻¹`. -/
theorem extendAut_apply (α : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (T : WeylAlgebra R ι)
    (f : MvPolynomial ι R) : extendAut R ι α T (α f) = α (polynomialAction R ι T f) := by
  simp [extendAut, LinearEquiv.conjAlgEquiv_apply]

/-- The extension of `α` extends `α`: multiplication by `X_i` goes to multiplication by `α X_i`. -/
theorem extendAut_X (α : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (i : ι) :
    extendAut R ι α (X i) = LinearMap.mulLeft R (α (MvPolynomial.X i)) := by
  refine LinearMap.ext fun f => ?_
  simp [extendAut, polynomialAction_X, LinearEquiv.conjAlgEquiv_apply]

/-- The same for every polynomial: multiplication by `f` goes to multiplication by `α f`. -/
theorem extendAut_of_polynomialAction_eq (α : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R)
    {T : WeylAlgebra R ι} {f : MvPolynomial ι R}
    (h : polynomialAction R ι T = LinearMap.mulLeft R f) :
    extendAut R ι α T = LinearMap.mulLeft R (α f) := by
  refine LinearMap.ext fun g => ?_
  obtain ⟨g, rfl⟩ := α.surjective g
  rw [extendAut_apply, h, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul]

/-- The identity extends to the standard action. -/
theorem extendAut_refl : extendAut R ι AlgEquiv.refl = polynomialAction R ι := by
  refine AlgHom.ext fun T => LinearMap.ext fun f => ?_
  simp [extendAut, LinearEquiv.conjAlgEquiv_apply]

/-- The extension of `α` sends `∂_i` to the vector field `∑ j, α (∂_i (α⁻¹ X_j)) ∂_j`. -/
theorem extendAut_D [Fintype ι] (α : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (i : ι) :
    extendAut R ι α (D i) = ∑ j, LinearMap.mulLeft R
      (α (MvPolynomial.pderiv i (α.symm (MvPolynomial.X j)))) * polynomialAction R ι (D j) := by
  classical
  let c (j : ι) : MvPolynomial ι R := α (MvPolynomial.pderiv i (α.symm (MvPolynomial.X j)))
  let δ : Derivation R (MvPolynomial ι R) (MvPolynomial ι R) :=
    Derivation.mk' (extendAut R ι α (D i)) fun f g => by
      obtain ⟨f, rfl⟩ := α.surjective f
      obtain ⟨g, rfl⟩ := α.surjective g
      rw [← map_mul, extendAut_apply, extendAut_apply, extendAut_apply, polynomialAction_D,
        Derivation.coeFn_coe, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul,
        map_mul, smul_eq_mul, smul_eq_mul]
  have hsum (f : MvPolynomial ι R) :
      (∑ j, c j • MvPolynomial.pderiv j : Derivation R _ _) f = ∑ j, c j * MvPolynomial.pderiv j f :=
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun j => c j • MvPolynomial.pderiv j) _)
      f).trans (Finset.sum_apply _ _ _)
  have h : δ = ∑ j, c j • MvPolynomial.pderiv j := MvPolynomial.derivation_ext fun l => by
    rw [hsum, Finset.sum_eq_single l (fun j _ hj => by simp [MvPolynomial.pderiv_X, hj.symm])
      (by simp), MvPolynomial.pderiv_X_self, mul_one]
    change extendAut R ι α (D i) (MvPolynomial.X l) = _
    conv_lhs => rw [← α.apply_symm_apply (MvPolynomial.X l)]
    rw [extendAut_apply, polynomialAction_D, Derivation.coeFn_coe]
  refine LinearMap.ext fun f => (DFunLike.congr_fun h f).trans ((hsum f).trans ?_)
  simp [polynomialAction_D, LinearMap.sum_apply, c]

/-- Over finitely many variables `α` extends to an automorphism of `D_X`: the extension takes
differential operators to differential operators, and every one of them is a value. -/
theorem range_extendAut [Finite ι] (α : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :
    (extendAut R ι α).range = (polynomialAction R ι).range := by
  have := Fintype.ofFinite ι
  have hmul (f : MvPolynomial ι R) : LinearMap.mulLeft R f ∈ (polynomialAction R ι).range := by
    induction f using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap R _ r, LinearMap.ext fun g => by simp [MvPolynomial.smul_eq_C_mul]⟩
    | add f g hf hg =>
      rw [show LinearMap.mulLeft R (f + g) = LinearMap.mulLeft R f + LinearMap.mulLeft R g from
        map_add (LinearMap.mul R _) f g]
      exact add_mem hf hg
    | mul_X f i hf =>
      rw [LinearMap.mulLeft_mul]
      exact mul_mem hf ⟨X i, polynomialAction_X R ι i⟩
  have hle (β : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (T : WeylAlgebra R ι) :
      extendAut R ι β T ∈ (polynomialAction R ι).range := by
    obtain ⟨T, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R ι) T
    induction T using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | grade1 a =>
      rcases a with i | i
      · exact (extendAut_X R ι β i).symm ▸ hmul _
      · exact (extendAut_D R ι β i).symm ▸ sum_mem fun j _ => mul_mem (hmul _) ⟨D j, rfl⟩
    | mul S T hS hT => rw [map_mul, map_mul]; exact mul_mem hS hT
    | add S T hS hT => rw [map_add, map_add]; exact add_mem hS hT
  refine le_antisymm (fun _ ⟨T, hT⟩ => hT ▸ hle α T) fun _ ⟨T, hT⟩ => ?_
  obtain ⟨U, hU⟩ := hle α.symm T
  refine hT ▸ ⟨U, LinearMap.ext fun f => ?_⟩
  obtain ⟨f, rfl⟩ := α.surjective f
  have h := extendAut_apply R ι α.symm T (α f)
  rw [α.symm_apply_apply] at h
  exact (extendAut_apply R ι α U f).trans ((congrArg α ((LinearMap.congr_fun hU f).trans h)).trans
    (α.apply_symm_apply _))

/-- The change of variables `x ↦ x + 1` of the line. -/
def shift : MvPolynomial Unit R ≃ₐ[R] MvPolynomial Unit R :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => MvPolynomial.X i + 1)
    (MvPolynomial.aeval fun i => MvPolynomial.X i - 1)
    (MvPolynomial.algHom_ext fun i => by simp) (MvPolynomial.algHom_ext fun i => by simp)

/-- Example: the change of variables `x ↦ x + 1` of the line sends multiplication by `x` to
multiplication by `x + 1`, and not by `x - 1`, and it fixes `∂`. -/
theorem extendAut_shift :
    extendAut R Unit (shift R) (X ()) = LinearMap.mulLeft R (MvPolynomial.X () + 1) ∧
      extendAut R Unit (shift R) (D ()) = polynomialAction R Unit (D ()) := by
  refine ⟨(extendAut_X R Unit _ ()).trans (congrArg _ (MvPolynomial.aeval_X _ _)), ?_⟩
  have h : (shift R).symm (MvPolynomial.X ()) = MvPolynomial.X () - 1 := MvPolynomial.aeval_X _ _
  rw [extendAut_D, Fintype.sum_unique]
  refine LinearMap.ext fun f => ?_
  simp [h]

section Dimension

variable (k : Type) [Field k]

/-- `dim_k k = 1`. -/
theorem additiveFunction_finrank_self : (Module.AdditiveFunction.finrank.{0, 0} k).toFun k = 1 :=
  Module.finrank_self k

/-- `dim_k 0 = 0`. -/
theorem additiveFunction_finrank_punit :
    (Module.AdditiveFunction.finrank.{0, 0} k).toFun PUnit = 0 :=
  Module.finrank_zero_of_subsingleton

/-- `F_{-1} M = 0`. -/
theorem goodFiltration_neg {M : Type} [AddCommGroup M] [Module k M] [Module (WeylAlgebra k ι) M]
    [IsScalarTower k (WeylAlgebra k ι) M] (S : Set M) : goodFiltration k ι S (-1) = ⊥ :=
  if_pos (by omega)

/-- Regression: `F_p`, `d` and `e` take the compatibility `IsScalarTower k D(n) M` as an
argument (the `k`-structure of `M` is the one inherited from `D(n)`); passing it explicitly
fails to elaborate if the binder is dropped. -/
example {M : Type} [AddCommGroup M] [Module k M] [Module (WeylAlgebra k ι) M]
    [Module.Finite (WeylAlgebra k ι) M] (hT : IsScalarTower k (WeylAlgebra k ι) M) (S : Set M) :
    Submodule k M × WithBot ℕ × ℚ :=
  (@goodFiltration k _ ι M _ _ _ hT S 0, @bernsteinDimension k _ ι M _ _ _ _ hT,
    @bernsteinMultiplicity k _ ι M _ _ _ _ hT)

/-- In `O_1 = k[x]` with `S = {1}`, `x^p ∈ F_p = D_p(1) · 1`. -/
theorem X_pow_mem_goodFiltration (p : ℕ) :
    (MvPolynomial.X () : MvPolynomial Unit k) ^ p ∈
      goodFiltration k Unit ({1} : Set (MvPolynomial Unit k)) p := by
  have hmem : (X () ^ p : WeylAlgebra k Unit) ∈ bernsteinFiltration k Unit p := by
    have h := X_mem_bernsteinFiltration_one k Unit ()
    rw [bernsteinFiltration, pow_one] at h
    rw [bernsteinFiltration]; exact Submodule.pow_mem_pow _ h p
  have hsm : (X () ^ p : WeylAlgebra k Unit) • (1 : MvPolynomial Unit k) =
      MvPolynomial.X () ^ p := by
    change polynomialAction k Unit (X () ^ p) 1 = _
    rw [map_pow, polynomialAction_X, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one]
  rw [goodFiltration, if_neg (by omega), Int.toNat_natCast]
  exact Submodule.subset_span ⟨_, hmem, 1, rfl, hsm⟩

omit [Field k] in
theorem hilbertPolynomial_eq_C {R₀ M : Type} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    (ℓ : Module.AdditiveFunction.{0, 0} R₀) (FM : ℤ → Submodule R₀ M) (c : ℕ)
    (h : ∀ᶠ n in atTop, ℓ.toFun (FM n) = c) :
    FilteredModule.hilbertPolynomial ℓ FM = Polynomial.C (c : ℚ) := by
  have hex : ∃ P : Polynomial ℚ, ∀ᶠ n in atTop, (ℓ.toFun (FM n) : ℚ) = P.eval (n : ℚ) :=
    ⟨Polynomial.C (c : ℚ), h.mono fun n hn => by rw [hn, Polynomial.eval_C]⟩
  rw [FilteredModule.hilbertPolynomial, dif_pos hex]
  obtain ⟨N, hN⟩ := (hex.choose_spec.and h).exists_forall_of_atTop
  refine Polynomial.eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => (((N + m : ℤ)) : ℚ)) (fun a b hab => ?_) fun m => ?_
  · have := Int.cast_injective hab; omega
  · obtain ⟨h1, h2⟩ := hN (N + m) (by omega)
    show Polynomial.eval _ _ = Polynomial.eval _ _
    rw [Polynomial.eval_C, ← h1, h2]

/-- `D(0) ≅ k`: `dim_k D(0) = 1`. -/
theorem finrank_weylAlgebra_empty : Module.finrank k (WeylAlgebra k Empty) = 1 := by
  let ε : WeylAlgebra k Empty →ₐ[k] k := lift (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  have e : WeylAlgebra k Empty ≃ₐ[k] k := AlgEquiv.ofAlgHom ε (Algebra.ofId k _)
    (AlgHom.ext fun x => by simp)
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun a => by
      rcases a with i | i <;> exact i.elim)
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

theorem goodFiltration_empty_eq_top (S : Set (WeylAlgebra k Empty))
    (hS : Submodule.span (WeylAlgebra k Empty) S = ⊤) (p : ℤ) (hp : 0 ≤ p) :
    goodFiltration k Empty S p = ⊤ := by
  have hfin := finrank_weylAlgebra_empty k
  have : Nontrivial (WeylAlgebra k Empty) := Module.nontrivial_of_finrank_eq_succ hfin
  have : FiniteDimensional k (WeylAlgebra k Empty) := Module.finite_of_finrank_eq_succ hfin
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
    by_contra hne
    have hne' : ∀ x ∈ S, x = 0 := fun x hx => by_contra fun h => hne ⟨x, hx, h⟩
    have h1 : (1 : WeylAlgebra k Empty) ∈ Submodule.span (WeylAlgebra k Empty) S :=
      hS ▸ Submodule.mem_top
    rw [Submodule.span_eq_bot.2 hne'] at h1
    exact one_ne_zero ((Submodule.mem_bot _).1 h1)
  have h1 : (1 : WeylAlgebra k Empty) ∈ bernsteinFiltration k Empty p.toNat :=
    IsFiltration.mono (F := fun p => (bernsteinFiltration k Empty p).toAddSubgroup)
      (Nat.zero_le _)
      (SetLike.one_mem_graded fun p => (bernsteinFiltration k Empty p).toAddSubgroup)
  have htop : Submodule.span k {s} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hs0).trans hfin.symm)
  rw [goodFiltration, if_neg (by omega), eq_top_iff, ← htop]
  exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨1, h1, s, hs, one_smul _ _⟩)

theorem hilbertPolynomial_weylAlgebra_empty :
    FilteredModule.hilbertPolynomial (Module.AdditiveFunction.finrank k) (goodFiltration k Empty
      ((Module.Finite.fg_top (R := WeylAlgebra k Empty) (M := WeylAlgebra k Empty)).choose :
        Set (WeylAlgebra k Empty))) = Polynomial.C 1 := by
  have := hilbertPolynomial_eq_C (Module.AdditiveFunction.finrank.{0, 0} k) (goodFiltration k Empty
      ((Module.Finite.fg_top (R := WeylAlgebra k Empty) (M := WeylAlgebra k Empty)).choose :
        Set (WeylAlgebra k Empty))) 1 (eventually_atTop.2 ⟨0, fun n hn => ?_⟩)
  · simpa using this
  · show Module.finrank k _ = 1
    rw [goodFiltration_empty_eq_top k _ (Module.Finite.fg_top.choose_spec) n hn, finrank_top,
      finrank_weylAlgebra_empty]

/-- At `n = 0`: `d(D(0)) = 0` (`dim_k D_p(0) = 1 = C(p + 0, 0)`). -/
theorem bernsteinDimension_weylAlgebra_empty :
    bernsteinDimension k Empty (WeylAlgebra k Empty) = 0 := by
  rw [bernsteinDimension, FilteredModule.dimension, hilbertPolynomial_weylAlgebra_empty]
  exact Polynomial.degree_C one_ne_zero

/-- At `n = 0`: `e(D(0)) = 1`. -/
theorem bernsteinMultiplicity_weylAlgebra_empty :
    bernsteinMultiplicity k Empty (WeylAlgebra k Empty) = 1 := by
  rw [bernsteinMultiplicity, FilteredModule.multiplicity, hilbertPolynomial_weylAlgebra_empty]
  simp

theorem hilbertPolynomial_punit :
    FilteredModule.hilbertPolynomial (Module.AdditiveFunction.finrank k) (goodFiltration k ι
      ((Module.Finite.fg_top (R := WeylAlgebra k ι) (M := PUnit.{1})).choose : Set PUnit)) = 0 := by
  have := hilbertPolynomial_eq_C (Module.AdditiveFunction.finrank.{0, 0} k) (goodFiltration k ι
      ((Module.Finite.fg_top (R := WeylAlgebra k ι) (M := PUnit.{1})).choose : Set PUnit)) 0
      (Eventually.of_forall fun n => Module.finrank_zero_of_subsingleton)
  simpa using this

/-- The zero module has `d(0) = ⊥` (Hilbert polynomial `0`). -/
theorem bernsteinDimension_punit : bernsteinDimension k ι PUnit.{1} = ⊥ := by
  rw [bernsteinDimension, FilteredModule.dimension, hilbertPolynomial_punit, Polynomial.degree_zero]

/-- The zero module has `e(0) = 0`. -/
theorem bernsteinMultiplicity_punit : bernsteinMultiplicity k ι PUnit.{1} = 0 := by
  rw [bernsteinMultiplicity, FilteredModule.multiplicity, hilbertPolynomial_punit]; simp

end Dimension

end WeylAlgebra

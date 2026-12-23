import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Canon.Algebra.Lie.Loop.CentralExtension
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Prod
import Mathlib.RingTheory.MatrixAlgebra

universe u v w

open scoped TensorProduct
open HahnSeries LaurentSeries

attribute [local instance 2000] HahnSeries.instAlgebra Algebra.toModule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.KacMoodyCentralSanity

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g]

/-- The element `u + λ·1` of `𝔤̂ ⊗ K_x`. -/
noncomputable abbrev km (u : LaurentSeries k ⊗[k] g) (l : k) : KacMoodyExtension k g :=
  ofProd _ (u, (TrivialLieModule.equiv k _ k).symm l)

omit [CharZero k] in
/-- `E(a tⁿ) = n a tⁿ`, i.e. `E = t d/dt`. Fails for `E = d/dt`, for `-t d/dt`, or for a
shifted weight `(n + 1)`.
Catalogue: rt-con-kac-moody-extension. -/
theorem eulerDerivation_single (n : ℤ) (a : k) :
    eulerDerivation k (single n a) = single n ((n : k) * a) := by
  ext m
  change (m : k) * (single n a).coeff m = _
  by_cases h : m = n
  · subst h; simp
  · simp [coeff_single_of_ne h]

omit [CharZero k] in
/-- `Res(t · d(t⁻¹))`-type normalisation `Res(t⁻¹ dt) = 1`: the residue pairing of `t`
against `t⁻¹` is `1`. Fails for `Res(f dh)` (gives `-1`) and for `Res(f h dt)` (gives `0`).
Catalogue: rt-con-kac-moody-extension. -/
theorem residuePairing_t_tinv :
    residuePairing k (single 1 1) (single (-1) 1) = 1 := by
  simp [residuePairing, constantPairing, eulerDerivation_single, single_mul_single]

/-- In `𝔤̂`, the central part of `[t ⊗ x, t⁻¹ ⊗ y]` is `Res(t⁻¹dt) c(x, y) = -½ κ(x, y)`.
Fails for the opposite sign of `c`, the unnormalised Killing form, or a sign-flipped cocycle.
Catalogue: rt-con-kac-moody-extension. -/
theorem central_lie_t_tinv (x y : g) :
    ((ofProd _).symm ⁅km k g (single 1 1 ⊗ₜ x) 0, km k g (single (-1) 1 ⊗ₜ y) 0⁆).2 =
      (TrivialLieModule.equiv k _ k).symm (-(2 : k)⁻¹ * killingForm k g x y) := by
  show (TrivialLieModule.equiv k _ k).symm ((residuePairing k).tmul (kacMoodyForm k g)
    (single 1 1 ⊗ₜ x) (single (-1) 1 ⊗ₜ y)) + 0 - 0 = _
  rw [add_zero, sub_zero]
  congr 1
  simp [residuePairing_t_tinv, kacMoodyForm]

/-- Degenerate: constant loops have no central term, `[1 ⊗ x, 1 ⊗ y]` has central part `0`.
Fails for a cocycle `Res c(u, v)` without the derivative (`Res(f h dt/t) ≠ 0` for constants).
Catalogue: rt-con-kac-moody-extension. -/
theorem central_lie_const (x y : g) :
    ((ofProd _).symm ⁅km k g (1 ⊗ₜ x) 0, km k g (1 ⊗ₜ y) 0⁆).2 = 0 := by
  show (TrivialLieModule.equiv k _ k).symm ((residuePairing k).tmul (kacMoodyForm k g)
    (1 ⊗ₜ x) (1 ⊗ₜ y)) + 0 - 0 = _
  rw [add_zero, sub_zero, ← single_zero_one]
  simp [residuePairing, constantPairing]

/-- Characterisation: the central element is `1 = (0, 1)`. Fails for `1 = 0` or a rescaled `1`.
Catalogue: rt-con-kac-moody-extension. -/
theorem kacMoodyOne_eq : (KacMoodyExtension.one k g : KacMoodyExtension k g) = km k g 0 1 := rfl

/-- Non-degeneracy: the central element `1` of `𝔤̂` is nonzero (the extension is not split off by
taking `1 = 0`). Catalogue: rt-con-kac-moody-extension. -/
theorem kacMoodyOne_ne_zero : (KacMoodyExtension.one k g : KacMoodyExtension k g) ≠ 0 := by
  intro h
  have h' := congrArg (fun z ↦ ((ofProd _).symm z).2) h
  simp [KacMoodyExtension.one] at h'

/-- Agreement: `c = kacMoodyForm` is Canon's critical form `κ_c = -½ κ_Kil`
(`rt-def-critical-level`). Fails for the opposite sign of `c` or the unnormalised Killing form.
Catalogue: rt-con-kac-moody-extension. -/
theorem kacMoodyForm_eq_criticalForm [Invertible (2 : k)] :
    kacMoodyForm k g = criticalForm k g := by
  simp [kacMoodyForm, criticalForm, invOf_eq_inv]

/-- Agreement: the central element `1` is Canon's `ofTwoCocycle.central` of the Kac–Moody cocycle.
Fails for `1 = 0` or a rescaled `1`.
Catalogue: rt-con-kac-moody-extension. -/
theorem kacMoodyOne_eq_central :
    (KacMoodyExtension.one k g : KacMoodyExtension k g) = ofTwoCocycle.central _ := rfl

/-- `Res c(u, v)` with `c = -½κ` is `-½ coeff₀` of the base-changed Killing form. -/
lemma constantPairing_tmul_kacMoodyForm (u v : LaurentSeries k ⊗[k] g) :
    (constantPairing k).tmul (kacMoodyForm k g) u v =
      -(2 : k)⁻¹ * ((killingForm k g).baseChange (LaurentSeries k) u v).coeff 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' =>
    simp only [map_add, LinearMap.add_apply, HahnSeries.coeff_add, mul_add, hu, hu']
  | tmul f x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' =>
      simp only [map_add, HahnSeries.coeff_add, mul_add, hv, hv']
    | tmul h y =>
      simp [LinearMap.BilinForm.tensorDistrib_tmul, constantPairing, kacMoodyForm,
        HahnSeries.coeff_smul]
      ring

variable {k g} {Γ : Type w} [Group Γ] (A : LoopGroupAction k g Γ)

omit [CharZero k] [FiniteDimensional k g] in
/-- Maurer–Cartan cocycle rule: `θ(γ⁻¹) = -Ad γ θ(γ)` (from `θ(γδ) = Ad δ⁻¹ θ(γ) + θ(δ)`). Fails for
the right-invariant convention `θ(γδ) = θ(γ) + Ad γ θ(δ)`, which gives `θ(γ⁻¹) = -Ad γ⁻¹ θ(γ)`.
Catalogue: rt-con-kac-moody-extension. -/
theorem mc_inv (γ : Γ) : A.mc γ⁻¹ = -A.Ad γ (A.mc γ) := by
  have h1 : A.mc 1 = 0 := by simpa using A.mc_mul 1 1
  have h := A.mc_mul γ γ⁻¹
  rw [mul_inv_cancel, inv_inv, h1] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h.symm

/-- Degenerate: the identity of `G(K_x)` acts trivially on `𝔤̂` (`γ⁻¹dγ = 0` at `γ = 1`). Fails for
an action that shifts the central coordinate by a constant or does not fix `u` at `γ = 1`.
Catalogue: rt-con-kac-moody-extension. -/
theorem kacMoodyAd_one (X : KacMoodyExtension k g) : LoopGroupAction.kacMoodyAd k g A 1 X = X := by
  have h0 : A.mc 1 = 0 := by simpa using A.mc_mul 1 1
  simp [LoopGroupAction.kacMoodyAd, h0]

/-- Every `γ ∈ G(K_x)` fixes the central element: `1 ↦ 1`. Fails for an action rescaling `k·1`.
Catalogue: rt-con-kac-moody-extension. -/
theorem kacMoodyAd_apply_one (γ : Γ) :
    LoopGroupAction.kacMoodyAd k g A γ (KacMoodyExtension.one k g) = KacMoodyExtension.one k g := by
  simp [LoopGroupAction.kacMoodyAd, KacMoodyExtension.one]

/-- Agreement: the central part of `γ · u` is `Res c(u, γ⁻¹dγ) = -½ Res κ(u, θ(γ) dt/t)`, computed
with the `k((t))`-bilinear Killing form. Fails for the action `u ↦ γuγ⁻¹` without the correction,
for the opposite sign, or for `θ(γ⁻¹)` in place of `θ(γ)`.
Catalogue: rt-con-kac-moody-extension. -/
theorem kacMoodyAd_central (γ : Γ) (u : LaurentSeries k ⊗[k] g) :
    ((ofProd _).symm (LoopGroupAction.kacMoodyAd k g A γ (km k g u 0))).2 =
      (TrivialLieModule.equiv k _ k).symm
        (-(2 : k)⁻¹ * ((killingForm k g).baseChange (LaurentSeries k) u (A.mc γ)).coeff 0) := by
  show (TrivialLieModule.equiv k _ k).symm 0 + (TrivialLieModule.equiv k _ k).symm
    ((constantPairing k).tmul (kacMoodyForm k g) u (A.mc γ)) = _
  rw [map_zero, zero_add, constantPairing_tmul_kacMoodyForm]

omit [CharZero k] [FiniteDimensional k g] in
variable (k g) in
/-- A group acting trivially on `𝔤((t))`, with zero Maurer–Cartan form. -/
noncomputable def trivialLoopGroupAction (Γ : Type w) [Group Γ] : LoopGroupAction k g Γ where
  Ad := 1
  map_lie _ _ _ := rfl
  killingForm_Ad _ _ _ := rfl
  mc _ := 0
  mc_mul _ _ := by simp
  euler_Ad _ u := by simp; exact zero_lie u

/-- Degenerate inhabitant: the trivial group acting trivially on `ℚ((t)) ⊗ ℚ`.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def trivialLoopGroupActionRat : LoopGroupAction ℚ ℚ PUnit :=
  trivialLoopGroupAction ℚ ℚ PUnit

end LieAlgebra.KacMoodyCentralSanity

namespace LieAlgebra.KacMoodyCentralSanity

section GLLoop

variable (k : Type u) [Field k] (n : Type) [Fintype n] [DecidableEq n]

local notation "K" => LaurentSeries k
local notation "𝔤" => Matrix n n k
local notation "E" => eulerDerivation k

/-- `k((t)) ⊗ 𝔤𝔩ₙ ≅ 𝔤𝔩ₙ(k((t)))`, `f ⊗ x ↦ f x`. -/
noncomputable def glLoopEquiv : (K ⊗[k] 𝔤) ≃ₗ[K] Matrix n n K where
  __ := ((matrixEquivTensor n k K).symm : (K ⊗[k] 𝔤) ≃ₐ[k] Matrix n n K)
  map_smul' c u := by
    change (matrixEquivTensor n k K).symm (c • u) = c • (matrixEquivTensor n k K).symm u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      change (matrixEquivTensor n k K).symm (c • a ⊗ₜ x) = c • (matrixEquivTensor n k K).symm _
      rw [TensorProduct.smul_tmul', matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm,
        smul_eq_mul, mul_smul]
    | add u v hu hv =>
      rw [smul_add, map_add, map_add, hu, hv, smul_add]

variable {k n}

lemma glLoopEquiv_mul (u v : K ⊗[k] 𝔤) :
    glLoopEquiv k n (u * v) = glLoopEquiv k n u * glLoopEquiv k n v :=
  map_mul (matrixEquivTensor n k K).symm u v

lemma glLoopEquiv_lie (u v : K ⊗[k] 𝔤) :
    glLoopEquiv k n ⁅u, v⁆ =
      glLoopEquiv k n u * glLoopEquiv k n v - glLoopEquiv k n v * glLoopEquiv k n u := by
  rw [← glLoopEquiv_mul, ← glLoopEquiv_mul, ← map_sub]
  congr 1
  induction u using TensorProduct.induction_on with
  | zero => rw [show ⁅(0 : K ⊗[k] 𝔤), v⁆ = 0 from zero_lie v]; simp
  | add u u' hu hu' =>
    rw [show ⁅u + u', v⁆ = ⁅u, v⁆ + ⁅u', v⁆ from add_lie u u' v, hu, hu', add_mul, mul_add]
    abel
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => rw [show ⁅a ⊗ₜ[k] x, (0 : K ⊗[k] 𝔤)⁆ = 0 from lie_zero (a ⊗ₜ[k] x : K ⊗[k] 𝔤)]; simp
    | add v v' hv hv' =>
      rw [show ⁅a ⊗ₜ[k] x, v + v'⁆ = ⁅a ⊗ₜ[k] x, v⁆ + ⁅a ⊗ₜ[k] x, v'⁆ from
        lie_add (a ⊗ₜ[k] x : K ⊗[k] 𝔤) v v', hv, hv', add_mul, mul_add]
      abel
    | tmul b y =>
      rw [ExtendScalars.bracket_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm b a, ← TensorProduct.tmul_sub, Ring.lie_def]

omit [DecidableEq n] in
lemma map_euler_mul (M N : Matrix n n K) : (M * N).map E = M.map E * N + M * N.map E := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

omit [Fintype n] in
lemma map_euler_one : (1 : Matrix n n K).map E = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j <;> simp [h]

lemma glLoopEquiv_euler (u : K ⊗[k] 𝔤) :
    glLoopEquiv k n ((eulerDerivation k).toLinearMap.rTensor 𝔤 u) = (glLoopEquiv k n u).map E := by
  induction u using TensorProduct.induction_on with
  | zero => ext; simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]; ext; simp
  | tmul a x =>
    change (matrixEquivTensor n k K).symm (eulerDerivation k a ⊗ₜ x) =
      ((matrixEquivTensor n k K).symm (a ⊗ₜ x)).map E
    rw [matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm]
    ext i j
    simp [Derivation.leibniz, mul_comm]

variable (k n) in
/-- Conjugation `M ↦ γ M γ⁻¹` by `γ ∈ GLₙ(k((t)))`. -/
noncomputable def glConj (γ : (Matrix n n K)ˣ) : Matrix n n K ≃ₗ[K] Matrix n n K where
  toFun M := γ * M * (γ⁻¹).val
  invFun M := (γ⁻¹).val * M * γ
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' c M := by simp
  left_inv M := by simp [mul_assoc, -Matrix.coe_units_inv]
  right_inv M := by simp [mul_assoc, -Matrix.coe_units_inv]

variable (k n) in
/-- The adjoint action of `GLₙ(k((t)))` on `k((t)) ⊗ 𝔤𝔩ₙ`. -/
noncomputable def glAd : (Matrix n n K)ˣ →* ((K ⊗[k] 𝔤) ≃ₗ[K] (K ⊗[k] 𝔤)) where
  toFun γ := (glLoopEquiv k n).trans ((glConj k n γ).trans (glLoopEquiv k n).symm)
  map_one' := by ext u; simp [glConj, -Matrix.coe_units_inv]
  map_mul' γ δ := by ext u; simp [glConj, mul_assoc, -Matrix.coe_units_inv]

lemma glLoopEquiv_glAd (γ : (Matrix n n K)ˣ) (u : K ⊗[k] 𝔤) :
    glLoopEquiv k n (glAd k n γ u) = γ.val * glLoopEquiv k n u * (γ⁻¹).val := by
  simp [glAd, glConj, -Matrix.coe_units_inv]

lemma glAd_lie (γ : (Matrix n n K)ˣ) (u v : K ⊗[k] 𝔤) :
    glAd k n γ ⁅u, v⁆ = ⁅glAd k n γ u, glAd k n γ v⁆ := by
  apply (glLoopEquiv k n).injective
  simp only [glLoopEquiv_lie, glLoopEquiv_glAd, mul_sub, sub_mul, mul_assoc,
    Units.inv_mul_cancel_left]

variable (k n) in
/-- `Ad γ` as a `k((t))`-linear Lie automorphism of `k((t)) ⊗ 𝔤𝔩ₙ`. -/
noncomputable def glAdLie (γ : (Matrix n n K)ˣ) : (K ⊗[k] 𝔤) ≃ₗ⁅K⁆ (K ⊗[k] 𝔤) :=
  { glAd k n γ with map_lie' := glAd_lie γ _ _ }

lemma map_euler_inv (γ : (Matrix n n K)ˣ) :
    (γ⁻¹).val.map E = -((γ⁻¹).val * γ.val.map E * (γ⁻¹).val) := by
  have h := map_euler_mul (γ⁻¹).val γ.val
  rw [Units.inv_mul, map_euler_one] at h
  calc (γ⁻¹).val.map E
      = ((γ⁻¹).val.map E * γ.val + (γ⁻¹).val * γ.val.map E) * (γ⁻¹).val
        - (γ⁻¹).val * γ.val.map E * (γ⁻¹).val := by
        simp [add_mul, mul_assoc, -Matrix.coe_units_inv]
    _ = _ := by rw [← h]; simp

variable (k n) in
/-- The loop group `GLₙ(k((t))) = G(K_x)` for `G = GLₙ`, acting on `𝔤𝔩ₙ((t))` by
conjugation `Ad γ u = γuγ⁻¹`, with Maurer–Cartan form `θ(γ) = γ⁻¹ t∂ₜγ`.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def glLoopGroupAction : LoopGroupAction k 𝔤 (Matrix n n K)ˣ where
  Ad := glAd k n
  map_lie := glAd_lie
  killingForm_Ad γ u v := by
    show (LieModule.traceForm k 𝔤 𝔤).baseChange K _ _ =
      (LieModule.traceForm k 𝔤 𝔤).baseChange K _ _
    rw [← LieModule.traceForm_baseChange]
    exact killingForm_of_equiv_apply (glAdLie k n γ) u v
  mc γ := (glLoopEquiv k n).symm ((γ⁻¹).val * γ.val.map E)
  mc_mul γ δ := by
    apply (glLoopEquiv k n).injective
    rw [map_add, glLoopEquiv_glAd, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    simp [map_euler_mul, mul_add, mul_assoc, -Matrix.coe_units_inv]
  euler_Ad γ u := by
    apply (glLoopEquiv k n).injective
    rw [glLoopEquiv_euler, glLoopEquiv_glAd, glLoopEquiv_glAd, map_add, glLoopEquiv_euler,
      glLoopEquiv_lie, LinearEquiv.apply_symm_apply, map_euler_mul, map_euler_mul, map_euler_inv]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, Units.mul_inv_cancel_left]
    abel

variable (k) in
/-- The loop `diag(t, 1) ∈ GL₂(k((t)))` (the coweight `ε₁` of `GL₂` evaluated at `t`). -/
noncomputable def diagTOne : (Matrix (Fin 2) (Fin 2) (LaurentSeries k))ˣ :=
  ⟨Matrix.diagonal ![single 1 1, 1], Matrix.diagonal ![single (-1) 1, 1],
    by simp [single_mul_single, ← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal],
    by simp [single_mul_single, ← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal]⟩

end GLLoop

/-- The model of `LoopGroupAction`: the loop group `GL₂(ℚ((t)))` acting on `𝔤𝔩₂((t))` over `ℚ` by
conjugation, with `θ(γ) = γ⁻¹ t∂ₜγ` (Beilinson–Drinfeld 2.5.1, `G = GL₂`).
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def glTwoLoopGroupAction :
    LoopGroupAction ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ))ˣ :=
  glLoopGroupAction ℚ (Fin 2)

/-- Non-degeneracy of the model: the loop `diag(t, 1)` has Maurer–Cartan form
`θ = diag(t⁻¹ · t, 0) = diag(1, 0) ≠ 0` (a non-constant loop, outside `GL₂(ℚ)`). Fails for the
trivial action (`θ = 0`) and for `θ(γ) = t∂ₜγ · γ` without the inverse (`diag(t², 0)`).
Catalogue: rt-con-kac-moody-extension. -/
theorem glTwo_mc_diagTOne :
    glLoopEquiv ℚ (Fin 2) (glTwoLoopGroupAction.mc (diagTOne ℚ)) = Matrix.diagonal ![1, 0] := by
  simp only [glTwoLoopGroupAction, glLoopGroupAction, LinearEquiv.apply_symm_apply]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [diagTOne, Units.inv_mk, eulerDerivation_single, single_mul_single]

end LieAlgebra.KacMoodyCentralSanity

namespace NormalizedEnvelopingAlgebra.Sanity

variable (k : Type u) [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

/-- Characterisation: in `U⁰𝔤` the central element `1 ∈ 𝔤̃` becomes the unit. Fails for the
quotient by `1` (level `0`, `1 ↦ 0`) or for a quotient map that kills `𝔤̃`.
Catalogue: rt-def-normalized-enveloping-algebra-u-0-g-central-extension. -/
theorem mk_ι_one (one : LieAlgebra.center k L) :
    NormalizedEnvelopingAlgebra.mk k one (UniversalEnvelopingAlgebra.ι k (one : L)) = 1 :=
  (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (map_one _)

/-- Degenerate: if the chosen central element is `0`, then `U⁰𝔤` is the zero algebra.
Catalogue: rt-def-normalized-enveloping-algebra-u-0-g-central-extension. -/
theorem zero_eq_one_of_zero :
    (0 : NormalizedEnvelopingAlgebra k (0 : LieAlgebra.center k L)) = 1 :=
  calc (0 : NormalizedEnvelopingAlgebra k (0 : LieAlgebra.center k L))
      = NormalizedEnvelopingAlgebra.mk k 0 (UniversalEnvelopingAlgebra.ι k (0 : L)) := by simp
    _ = 1 := mk_ι_one k 0

/-- `1` is central in the abelian Lie algebra `k`. -/
lemma one_mem_center : (1 : k) ∈ LieAlgebra.center k k :=
  (LieModule.mem_maxTrivSubmodule ..).mpr fun x ↦ by simp [Ring.lie_def]

/-- Non-instance of the zero algebra: for `𝔤̃ = k` with `1 = 1`, `U⁰𝔤 = U(k)/(1 - 1) ≅ k` is not
the zero ring. Fails for a relation generating the unit ideal (e.g. `ι 1 = 0` or `1 = 0`).
Catalogue: rt-def-normalized-enveloping-algebra-u-0-g-central-extension. -/
theorem nontrivial_self :
    Nontrivial (NormalizedEnvelopingAlgebra k (⟨1, one_mem_center k⟩ : LieAlgebra.center k k)) := by
  let f : UniversalEnvelopingAlgebra k k →ₐ[k] k := UniversalEnvelopingAlgebra.lift k LieHom.id
  let F : NormalizedEnvelopingAlgebra k (⟨1, one_mem_center k⟩ : LieAlgebra.center k k) →ₐ[k] k :=
    RingQuot.liftAlgHom k ⟨f, by rintro a b ⟨rfl, rfl⟩; simp [f]⟩
  exact ⟨0, 1, fun h ↦ (zero_ne_one : (0 : k) ≠ 1) (by simpa using congrArg F h)⟩

section TrivialExtension

attribute [local instance] LieAlgebra.ofAssociativeAlgebra

variable (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The central element `1 = (0, 1)` of the trivial central extension `𝔤 × k` of `𝔤`. -/
def trivialExtensionOne : LieAlgebra.center k (g × k) :=
  ⟨((0 : g), (1 : k)), by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro x; ext <;> simp [LieAlgebra.Prod.bracket_apply, Ring.lie_def, mul_comm]⟩

/-- The Lie map `𝔤 × k → U𝔤`, `(x, a) ↦ ι x + a`. -/
noncomputable def trivialExtensionLift : g × k →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g :=
  { toLinearMap :=
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ _).toLinearMap ∘ₗ LinearMap.fst k g k +
      Algebra.linearMap k _ ∘ₗ LinearMap.snd k g k
    map_lie' := by
      rintro ⟨x, a⟩ ⟨y, b⟩
      have hab : ⁅a, b⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
      simp [LieAlgebra.Prod.bracket_apply, hab, Ring.lie_def (algebraMap k _ a),
        Ring.lie_def _ (algebraMap k _ b), Algebra.commutes] }

lemma trivialExtensionLift_apply (p : g × k) :
    trivialExtensionLift k g p = UniversalEnvelopingAlgebra.ι k p.1 + algebraMap k _ p.2 := rfl

/-- `U⁰𝔤 → U𝔤` for the trivial extension, induced by `trivialExtensionLift`. -/
noncomputable def trivialExtensionToU :
    NormalizedEnvelopingAlgebra k (trivialExtensionOne k g) →ₐ[k] UniversalEnvelopingAlgebra k g :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k (trivialExtensionLift k g), by
    rintro a b ⟨rfl, rfl⟩; simp [trivialExtensionLift_apply, trivialExtensionOne]⟩

/-- `U𝔤 → U⁰𝔤`, `ι x ↦ mk (ι (x, 0))`. -/
noncomputable def trivialExtensionOfU :
    UniversalEnvelopingAlgebra k g →ₐ[k] NormalizedEnvelopingAlgebra k (trivialExtensionOne k g) :=
  UniversalEnvelopingAlgebra.lift k
    (((NormalizedEnvelopingAlgebra.mk k (trivialExtensionOne k g)).toLieHom).comp
      ((UniversalEnvelopingAlgebra.ι k).comp (LieHom.inl k g k)))

/-- Test: for the trivial central extension `𝔤̃ = 𝔤 × k` with `1 = (0, 1)`,
`U⁰𝔤 ≅ U𝔤` as `k`-algebras. Fails for the quotient by `1` (level `0`: `(x, a) ↦ ι x + a` does
not factor through `ι (0, 1) ↦ 0`) and for a quotient map that kills `𝔤̃` (then
`U⁰ → U𝔤 → U⁰` is not the identity on `mk (ι (x, 0))`).
Catalogue: rt-def-normalized-enveloping-algebra-u-0-g-central-extension. -/
theorem trivial_extension_test :
    Nonempty (NormalizedEnvelopingAlgebra k (trivialExtensionOne k g) ≃ₐ[k]
      UniversalEnvelopingAlgebra k g) := by
  refine ⟨AlgEquiv.ofAlgHom (trivialExtensionToU k g) (trivialExtensionOfU k g) ?_ ?_⟩
  · apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro x
    simp [trivialExtensionToU, trivialExtensionOfU, trivialExtensionLift_apply,
      NormalizedEnvelopingAlgebra.mk]
  · apply RingQuot.ringQuot_ext'; apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext
    rintro ⟨x, a⟩
    have hxa : ((x, a) : g × k) =
        (x, 0) + a • ((trivialExtensionOne k g : LieAlgebra.center k (g × k)) : g × k) := by
      ext <;> simp [trivialExtensionOne]
    have h1 := mk_ι_one k (trivialExtensionOne k g)
    have key : NormalizedEnvelopingAlgebra.mk k (trivialExtensionOne k g)
          (UniversalEnvelopingAlgebra.ι k (x, a)) =
        NormalizedEnvelopingAlgebra.mk k (trivialExtensionOne k g)
          (UniversalEnvelopingAlgebra.ι k (x, 0)) + algebraMap k _ a := by
      rw [hxa, map_add, map_smul, map_add, map_smul, h1, Algebra.algebraMap_eq_smul_one]
    simp [trivialExtensionToU, trivialExtensionOfU, trivialExtensionLift_apply]
    exact key.symm

end TrivialExtension

end NormalizedEnvelopingAlgebra.Sanity

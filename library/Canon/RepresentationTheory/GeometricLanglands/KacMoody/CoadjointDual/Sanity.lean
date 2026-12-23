import Canon.RepresentationTheory.GeometricLanglands.KacMoody.CoadjointDual
import Canon.Algebra.Lie.Duflo
import Mathlib.LinearAlgebra.CrossProduct

universe u v

open LieModule.Cohomology TensorProduct LaurentSeries HahnSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.CoadjointDualSanity

section Biderivation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Characterisation: the extended derivation restricts to `f` on `M`. Fails for a rescaled or
sign-flipped `ε`-part.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem extendDerivation_ι (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) :
    SymmetricAlgebra.extendDerivation f (SymmetricAlgebra.ι R M m) = f m := by
  simp [SymmetricAlgebra.extendDerivation]

/-- Agreement: the extended derivation is Canon's `SymmetricAlgebra.mkDerivationEquiv f` (Duflo
module), the same `ε`-part construction. Fails for a rescaled or sign-flipped `ε`-part.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem extendDerivation_eq_mkDerivationEquiv (f : M →ₗ[R] SymmetricAlgebra R M) :
    SymmetricAlgebra.extendDerivation f = SymmetricAlgebra.mkDerivationEquiv f := by
  ext a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp only [Derivation.map_algebraMap]
  | ι m => simp [SymmetricAlgebra.extendDerivation, SymmetricAlgebra.mkDerivationEquiv]
  | mul a b ha hb => simp only [Derivation.leibniz, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Characterisation: with a generator `x` in the first slot the bracket is the derivation
extending `β x`. Fails for the transposed biderivation.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem biderivation_ι_left (β : M →ₗ[R] M →ₗ[R] SymmetricAlgebra R M) (x : M)
    (b : SymmetricAlgebra R M) :
    SymmetricAlgebra.biderivation β (SymmetricAlgebra.ι R M x) b =
      SymmetricAlgebra.extendDerivation (β x) b := by
  simp [SymmetricAlgebra.biderivation, extendDerivation_ι]

/-- Characterisation: `{x, y} = β x y` on generators. Fails for `{x, y} = β y x`.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem biderivation_ι_ι (β : M →ₗ[R] M →ₗ[R] SymmetricAlgebra R M) (x y : M) :
    SymmetricAlgebra.biderivation β (SymmetricAlgebra.ι R M x) (SymmetricAlgebra.ι R M y) =
      β x y := by
  rw [biderivation_ι_left, extendDerivation_ι]

/-- Characterisation: the Leibniz rule `{x, ab} = {x, a} b + a {x, b}`.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem biderivation_ι_mul (β : M →ₗ[R] M →ₗ[R] SymmetricAlgebra R M) (x : M)
    (a b : SymmetricAlgebra R M) :
    SymmetricAlgebra.biderivation β (SymmetricAlgebra.ι R M x) (a * b) =
      SymmetricAlgebra.biderivation β (SymmetricAlgebra.ι R M x) a * b +
        a * SymmetricAlgebra.biderivation β (SymmetricAlgebra.ι R M x) b := by
  simp only [biderivation_ι_left, Derivation.leibniz, smul_eq_mul]
  ring

end Biderivation

section KirillovKostant

variable (k : Type u) [CommRing k] {L : Type v} [LieRing L] [LieAlgebra k L]

/-- Characterisation: `{x, y} = [x, y]` for `x, y ∈ L`, i.e. `L → Fun(L*)` is a Lie map. Fails for
the opposite sign `{x, y} = [y, x]`.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem kirillovKostantBracket_ι_ι (x y : L) :
    kirillovKostantBracket k L (SymmetricAlgebra.ι k L x) (SymmetricAlgebra.ι k L y) =
      SymmetricAlgebra.ι k L ⁅x, y⁆ := by
  simp [kirillovKostantBracket, biderivation_ι_ι]

/-- Characterisation: on the hyperplane, `{x, y} = [x, y] + c(x, y)`. Fails if `c` is dropped or
transposed.
Catalogue: rt-def-lie-poisson-structure. -/
theorem levelOneKirillovKostantBracket_ι_ι (c : twoCocycle k L (TrivialLieModule k L k))
    (x y : L) :
    levelOneKirillovKostantBracket k c (SymmetricAlgebra.ι k L x) (SymmetricAlgebra.ι k L y) =
      SymmetricAlgebra.ι k L ⁅x, y⁆ + algebraMap k (SymmetricAlgebra k L)
        (TrivialLieModule.equiv k L k ((c : L →ₗ[k] L →ₗ[k] TrivialLieModule k L k) x y)) := by
  simp [levelOneKirillovKostantBracket, biderivation_ι_ι]

/-- Degenerate: for abelian `L` the bracket vanishes identically (the zero Poisson structure on
`L*`). Fails for a bracket with a term not coming from `[x, y]`.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem kirillovKostantBracket_eq_zero [IsLieAbelian L] : kirillovKostantBracket k L = 0 := by
  have h : (ad k L).toLinearMap.compr₂ (SymmetricAlgebra.ι k L) = 0 := by
    ext x y
    simp only [LinearMap.compr₂_apply, LieHom.coe_toLinearMap, ad_apply, trivial_lie_zero,
      map_zero, LinearMap.zero_apply]
  simp only [kirillovKostantBracket, SymmetricAlgebra.biderivation, h, LinearMap.comp_zero]
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, Derivation.coeFn_coe]
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact Derivation.map_algebraMap _ r
  | ι m => exact extendDerivation_ι 0 m
  | mul a b ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

/-- Degenerate: at the zero cocycle (the split extension `L̂ = L × k`) the level-one bracket is
the Kirillov–Kostant bracket of `L`. Fails if the cocycle term is rescaled by a constant term.
Catalogue: rt-def-lie-poisson-structure. -/
theorem levelOneKirillovKostantBracket_zero :
    levelOneKirillovKostantBracket k (0 : twoCocycle k L (TrivialLieModule k L k)) =
      kirillovKostantBracket k L := by
  simp only [levelOneKirillovKostantBracket, kirillovKostantBracket]
  congr 1
  ext x y
  simp

/-- Restriction of functions from `L̂*` to the hyperplane `l(1) = 1 ≅ L*`,
`S(L̂) → S(L)`, `u + λ·1 ↦ u + λ`. -/
noncomputable def restrictLevelOne (c : twoCocycle k L (TrivialLieModule k L k)) :
    SymmetricAlgebra k (ofTwoCocycle c) →ₐ[k] SymmetricAlgebra k L :=
  SymmetricAlgebra.lift
    { toFun := fun x => SymmetricAlgebra.ι k L ((ofProd c).symm x).1 +
        algebraMap k _ (TrivialLieModule.equiv k L k ((ofProd c).symm x).2)
      map_add' := fun x y => by simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun r x => by simp [Algebra.smul_def, mul_add] }

/-- Agreement: the level-one bracket is the Kirillov–Kostant bracket of `L̂*` restricted to the
hyperplane `l(1) = 1`. Fails if the cocycle term is dropped or has the wrong sign.
Catalogue: rt-def-lie-poisson-structure. -/
theorem restrictLevelOne_kirillovKostantBracket (c : twoCocycle k L (TrivialLieModule k L k))
    (x y : L) :
    restrictLevelOne k c (kirillovKostantBracket k (ofTwoCocycle c)
      (SymmetricAlgebra.ι k _ (ofProd c (x, 0))) (SymmetricAlgebra.ι k _ (ofProd c (y, 0)))) =
      levelOneKirillovKostantBracket k c (SymmetricAlgebra.ι k L x) (SymmetricAlgebra.ι k L y) := by
  rw [kirillovKostantBracket_ι_ι, levelOneKirillovKostantBracket_ι_ι]
  simp [restrictLevelOne, bracket_ofTwoCocycle]

/-- Non-instance: the zero functional is not in the level-one dual. Fails if the condition
`l(1) = 1` is dropped.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem zero_not_mem_levelOneDual [Nontrivial k] (c : twoCocycle k L (TrivialLieModule k L k)) :
    (0 : Module.Dual k (ofTwoCocycle c)) ∉ levelOneDual k c := by
  simp [levelOneDual]

/-- Characterisation: the level-one dual is stable under adding functionals vanishing on `1` (it
is an affine hyperplane modelled on `(L̂/k·1)*`).
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem add_mem_levelOneDual (c : twoCocycle k L (TrivialLieModule k L k))
    {l m : Module.Dual k (ofTwoCocycle c)} (hl : l ∈ levelOneDual k c)
    (hm : m (ofProd c (0, (TrivialLieModule.equiv k L k).symm 1)) = 0) :
    l + m ∈ levelOneDual k c := by
  have hl' : l (ofProd c (0, (TrivialLieModule.equiv k L k).symm 1)) = 1 := hl
  show (l + m) (ofProd c (0, (TrivialLieModule.equiv k L k).symm 1)) = 1
  rw [LinearMap.add_apply, hl', hm, add_zero]

end KirillovKostant

section SO3

/-- `𝔰𝔬₃ = (ℚ³, ×)`. -/
def SO3 : Type := Fin 3 → ℚ

instance : LieRing SO3 := Cross.lieRing

instance : Module ℚ SO3 := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

instance : LieAlgebra ℚ SO3 where
  lie_smul r x y := (crossProduct (R := ℚ) x).map_smul r y

/-- The standard basis of `𝔰𝔬₃`. -/
def e₀ : SO3 := ![1, 0, 0]

/-- The standard basis of `𝔰𝔬₃`. -/
def e₁ : SO3 := ![0, 1, 0]

/-- The standard basis of `𝔰𝔬₃`. -/
def e₂ : SO3 := ![0, 0, 1]

theorem lie_e₀_e₁ : ⁅e₀, e₁⁆ = e₂ := by
  change crossProduct ![(1 : ℚ), 0, 0] ![0, 1, 0] = ![0, 0, 1]
  rw [cross_apply]; simp

theorem lie_e₀_e₂ : ⁅e₀, e₂⁆ = -e₁ := by
  change crossProduct ![(1 : ℚ), 0, 0] ![0, 0, 1] = -![0, 1, 0]
  rw [cross_apply]; simp

/-- For the finite-dimensional `𝔰𝔬₃` (no loop variable) the bracket is the classical
Kirillov–Kostant–Souriau bracket, for which the Casimir `x₀² + x₁² + x₂²` is Poisson-central:
`{x₀, x₀² + x₁² + x₂²} = 0`. Fails for a bracket that is not a derivation in its second argument.
Catalogue: rt-def-kirillov-kostant-souriau-bracket. -/
theorem kirillovKostantBracket_casimir :
    kirillovKostantBracket ℚ SO3 (SymmetricAlgebra.ι ℚ SO3 e₀)
      (SymmetricAlgebra.ι ℚ SO3 e₀ * SymmetricAlgebra.ι ℚ SO3 e₀ +
        SymmetricAlgebra.ι ℚ SO3 e₁ * SymmetricAlgebra.ι ℚ SO3 e₁ +
        SymmetricAlgebra.ι ℚ SO3 e₂ * SymmetricAlgebra.ι ℚ SO3 e₂) = 0 := by
  have hb (x : SO3) (a b : SymmetricAlgebra ℚ SO3) :
      kirillovKostantBracket ℚ SO3 (SymmetricAlgebra.ι ℚ SO3 x) (a * b) =
        kirillovKostantBracket ℚ SO3 (SymmetricAlgebra.ι ℚ SO3 x) a * b +
          a * kirillovKostantBracket ℚ SO3 (SymmetricAlgebra.ι ℚ SO3 x) b :=
    biderivation_ι_mul _ x a b
  simp only [map_add, hb, kirillovKostantBracket_ι_ι, lie_self, lie_e₀_e₁, lie_e₀_e₂, map_zero,
    map_neg]
  ring

end SO3

section Connection

variable (k : Type u) [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm)

/-- The connection `d + (t⁻¹ ⊗ y) dt` pairs with `1 ⊗ x` to `Res Φ(x, y) t⁻¹dt = Φ(x, y)`.
Fails for the `dt/t` convention (`coeff₀`, giving `0`).
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem connectionFunctional_residue (x y : g) :
    (connectionFunctional k Φ hΦ hΦs (single (-1) (1 : k) ⊗ₜ y)).1
      (ofProd _ ((1 : LaurentSeries k) ⊗ₜ x, 0)) = Φ x y := by
  simp [connectionFunctional, LinearMap.BilinForm.tensorDistrib_tmul]

/-- Characterisation: the connection functional takes `λ·1` to `λ`.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem connectionFunctional_central (η : formalLoopAlgebra k g) (r : k) :
    (connectionFunctional k Φ hΦ hΦs η).1
      (ofProd _ (0, (TrivialLieModule.equiv k _ k).symm r)) = r := by
  simp [connectionFunctional]

/-- Characterisation: a continuous level-one functional kills `tⁿ ⊗ x` for all large `n`. Fails
for the plain level-one dual, which also holds functionals nonzero on every `tⁿ ⊗ x`, `n ≥ 0`.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem continuousLevelOneDual_single
    {l : Module.Dual k (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs))}
    (hl : l ∈ continuousLevelOneDual k Φ hΦ hΦs) :
    ∃ N : ℤ, ∀ n ≥ N, ∀ x : g, l (ofProd _ (single n (1 : k) ⊗ₜ x, 0)) = 0 := by
  obtain ⟨-, N, hN⟩ := hl
  exact ⟨N, fun n hn x => hN _ x fun m hm => coeff_single_of_ne (by omega)⟩

/-- Characterisation: the connection `d + (tᵐ ⊗ y) dt` pairs to `0` with `tⁿ ⊗ x` for `n ≥ -m`
(an explicit continuity bound `N = -m`). Fails for the `dt/t` convention (at `n = -m`).
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem connectionFunctional_single_single (m n : ℤ) (hn : -m ≤ n) (x y : g) :
    (connectionFunctional k Φ hΦ hΦs (single m (1 : k) ⊗ₜ y)).1
      (ofProd _ (single n (1 : k) ⊗ₜ x, 0)) = 0 := by
  simp [connectionFunctional, LinearMap.BilinForm.tensorDistrib_tmul, single_mul_single,
    coeff_single_of_ne (show (-1 : ℤ) ≠ n + m by omega)]

/-- Characterisation: the coadjoint action of `G(K)` preserves the level-one dual (`Ad γ` fixes
`1`). Fails if the adjoint action rescales or drops the central coordinate `λ`.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem kacMoodyCoadjoint_mem_levelOneDual {Γ : Type*} [Group Γ] (A : LoopGroupAction k g Γ)
    (γ : Γ) {l : Module.Dual k (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs))}
    (hl : l ∈ levelOneDual k (kacMoodyCocycle k g Φ hΦ hΦs)) :
    A.kacMoodyCoadjoint Φ hΦ hΦs γ l ∈ levelOneDual k (kacMoodyCocycle k g Φ hΦ hΦs) := by
  have hl' : l (ofProd _ (0, (TrivialLieModule.equiv k _ k).symm 1)) = 1 := hl
  show l (A.kacMoodyAdOf Φ hΦ hΦs γ⁻¹ (ofProd _ (0, (TrivialLieModule.equiv k _ k).symm 1))) = 1
  simpa [LoopGroupAction.kacMoodyAdOf] using hl'

/-- Agreement: for `γ` with `Ad γ = id` (so `θ(γ⁻¹) = -θ(γ)`), the coadjoint action on
`l_η = connectionFunctional η` is `l` of the gauge transform: `γ · l_η = l_{γ · η}`, with
`γ · η = η - t⁻¹ θ(γ)`. Fails for the opposite sign of the Maurer–Cartan term in either action,
for a coadjoint action through `γ` instead of `γ⁻¹`, and for a gauge action without `t⁻¹`.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem kacMoodyCoadjoint_connectionFunctional {Γ : Type*} [Group Γ] (A : LoopGroupAction k g Γ)
    (γ : Γ) (hγ : ∀ u, A.Ad γ u = u) (η : formalLoopAlgebra k g) :
    A.kacMoodyCoadjoint Φ hΦ hΦs γ (connectionFunctional k Φ hΦ hΦs η).1 =
      (connectionFunctional k Φ hΦ hΦs (A.gaugeAction γ η)).1 := by
  have hinv (u : formalLoopAlgebra k g) : A.Ad γ⁻¹ u = u := by
    rw [map_inv]
    exact (LinearEquiv.symm_apply_eq _).mpr (hγ u).symm
  have hmc1 : A.mc 1 = 0 := by
    have h := A.mc_mul 1 1
    rw [mul_one, inv_one, map_one, LinearEquiv.coe_one, id_eq] at h
    exact left_eq_add.mp h
  have hmc : A.mc γ⁻¹ = -A.mc γ := by
    have h := A.mc_mul γ γ⁻¹
    rw [mul_inv_cancel, inv_inv, hγ, hmc1] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hB : (LinearMap.BilinForm.tmul
        ((LinearMap.mul k (LaurentSeries k)).compr₂ (HahnSeries.coeff.linearMap (-1))) Φ).compl₂
        ((LinearMap.mulLeft k (single (-1) (1 : k) : LaurentSeries k)).rTensor g) =
      (constantPairing k).tmul Φ :=
    TensorProduct.ext' fun f x ↦ TensorProduct.ext' fun h y ↦ by
      have hc : (f * (single (-1) (1 : k) * h)).coeff (-1) = (f * h).coeff 0 := by
        rw [mul_left_comm]
        simpa using coeff_single_mul_add (r := (1 : k)) (x := f * h) (a := 0) (b := -1)
      simp only [LinearMap.compl₂_apply, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
        LinearMap.BilinForm.tensorDistrib_tmul, constantPairing, LinearMap.compr₂_apply,
        LinearMap.mul_apply', HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe,
        AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply, hc]
  have key (u v : formalLoopAlgebra k g) := LinearMap.congr_fun₂ hB u v
  simp only [LinearMap.compl₂_apply] at key
  ext x
  simp only [LoopGroupAction.kacMoodyCoadjoint, LoopGroupAction.gaugeAction,
    LoopGroupAction.kacMoodyAdOf, connectionFunctional, LinearMap.dualMap_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.symm_apply_apply, hinv, hγ, hmc, map_sub, map_neg, map_add,
    LinearEquiv.apply_symm_apply, key]
  ring

omit [CharZero k] in
/-- Characterisation: the gauge action is a left action, `γ · (δ · η) = (γδ) · η`, for every `γ`
(not only `Ad γ = id`). Fails for `η ↦ Ad γ η - t⁻¹ θ(γ)` (`Ad γ` dropped from the Maurer–Cartan
term), whose composition law would need `Ad γ θ(δ) + θ(γ) = Ad δ⁻¹ θ(γ) + θ(δ)`.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem gaugeAction_mul {Γ : Type*} [Group Γ] (A : LoopGroupAction k g Γ) (γ δ : Γ)
    (η : formalLoopAlgebra k g) :
    A.gaugeAction γ (A.gaugeAction δ η) = A.gaugeAction (γ * δ) η := by
  simp only [LoopGroupAction.gaugeAction, A.mc_mul, map_mul, LinearEquiv.mul_apply, map_sub,
    map_add]
  have h (v : formalLoopAlgebra k g) : (A.Ad δ) ((A.Ad δ⁻¹) v) = v := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, LinearEquiv.coe_one, id_eq]
  have hT (v : formalLoopAlgebra k g) :
      (LinearMap.mulLeft k (HahnSeries.single (-1) (1 : k) : LaurentSeries k)).rTensor g v =
        (HahnSeries.single (-1) (1 : k) : LaurentSeries k) • v := by
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul f x => simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
        TensorProduct.smul_tmul', smul_eq_mul]
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]
  simp only [hT, map_smul, h]
  abel

omit [CharZero k] in
/-- Degenerate: the identity acts trivially by the gauge action.
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem gaugeAction_one {Γ : Type*} [Group Γ] (A : LoopGroupAction k g Γ)
    (η : formalLoopAlgebra k g) : A.gaugeAction 1 η = η := by
  have hmc1 : A.mc 1 = 0 := by
    have h := A.mc_mul 1 1
    rw [mul_one, inv_one, map_one, LinearEquiv.coe_one, id_eq] at h
    exact left_eq_add.mp h
  simp [LoopGroupAction.gaugeAction, hmc1]

/-- Agreement: at `Φ = -½ Tr(ad · ad)` the adjoint action `kacMoodyAdOf` is Central's
`LoopGroupAction.kacMoodyAd`, for every `γ`. Fails for a Maurer–Cartan term paired with `Ad γ u`
instead of `u` (`coeff₀ Φ(Ad γ u, θ(γ))`, not a Lie map).
Catalogue: rt-con-identification-connections-spec-k-level-one-coadjoint-dual. -/
theorem kacMoodyAdOf_kacMoodyForm [FiniteDimensional k g] {Γ : Type*} [Group Γ]
    (A : LoopGroupAction k g Γ) (hK : (kacMoodyForm k g).lieInvariant g)
    (hKs : (kacMoodyForm k g).IsSymm) (γ : Γ) :
    A.kacMoodyAdOf (kacMoodyForm k g) hK hKs γ = LoopGroupAction.kacMoodyAd k g A γ := rfl

/-- `d(tⁿ ⊗ x) = n tⁿ ⊗ x`, i.e. `d = t∂ₜ`. Fails for `d = 0`, `∂ₜ` or `-t∂ₜ`.
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
theorem kacMoodyEulerDerivation_single (n : ℤ) (x : g) :
    kacMoodyEulerDerivation k Φ hΦ hΦs (ofProd _ (single n (1 : k) ⊗ₜ x, 0)) =
      ofProd _ (single n (n : k) ⊗ₜ x, 0) := by
  have hE : eulerDerivation k (single n (1 : k)) = single n (n : k) := by
    ext m
    change (m : k) * (single n (1 : k)).coeff m = _
    by_cases h : m = n
    · subst h; simp
    · simp [coeff_single_of_ne h]
  change ofProd _ ((eulerDerivation k).toLinearMap.rTensor g
    ((ofProd _).symm (ofProd _ (single n (1 : k) ⊗ₜ x, 0))).1, 0) = _
  simp only [Equiv.symm_apply_apply, LinearMap.rTensor_tmul, Derivation.coeFn_coe, hE]

/-- Degenerate: `d(λ·1) = 0`.
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
theorem kacMoodyEulerDerivation_central (r : k) :
    kacMoodyEulerDerivation k Φ hΦ hΦs (ofProd _ (0, (TrivialLieModule.equiv k _ k).symm r)) =
      0 := by
  change ofProd _ (_, 0) = 0
  rw [Equiv.symm_apply_apply, map_zero]; rfl

/-- In `𝔤̂' = kd ⋉ 𝔤̂`, `[d, tⁿ ⊗ x] = n tⁿ ⊗ x`. Fails for the direct product (`d`
acting by `0`) and for a sign-flipped action.
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
theorem extendedKacMoody_lie_d (n : ℤ) (x : g) :
    ⁅(⟨0, 1⟩ : ExtendedKacMoody k Φ hΦ hΦs),
      (⟨ofProd _ (single n (1 : k) ⊗ₜ x, 0), 0⟩ : ExtendedKacMoody k Φ hΦ hΦs)⁆ =
      (⟨ofProd _ (single n (n : k) ⊗ₜ x, 0), 0⟩ : ExtendedKacMoody k Φ hΦ hΦs) := by
  simp [SemiDirectSum.lie_eq_mk, kacMoodyEulerDerivation_single]

/-- Characterisation: in `U'_κ(𝔤̂)` the central element `1 = (0, 1)` of `𝔤̂_κ ⊂ 𝔤̂'` is the unit.
Fails for a rescaled or zero central element.
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
theorem extendedKacMoody_unit :
    NormalizedEnvelopingAlgebra.mk k (ExtendedKacMoody.one k Φ hΦ hΦs)
      (UniversalEnvelopingAlgebra.ι k (⟨ofProd _ (0, (TrivialLieModule.equiv k _ k).symm 1), 0⟩ :
        ExtendedKacMoody k Φ hΦ hΦs)) = 1 :=
  (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (map_one _)

/-- Non-instance: the central element of `𝔤̂'` is not `0` (else `U'_κ = 0`).
Catalogue: rt-con-extended-affine-kac-moody-algebra-cd-enveloping-algebra. -/
theorem extendedKacMoody_one_ne_zero :
    (ExtendedKacMoody.one k Φ hΦ hΦs : ExtendedKacMoody k Φ hΦ hΦs) ≠ 0 := by
  intro h
  have := congrArg (fun z : ExtendedKacMoody k Φ hΦ hΦs =>
    TrivialLieModule.equiv k _ k ((ofProd _).symm z.left).2) h
  simp [ExtendedKacMoody.one] at this

end Connection

section Check

variable {k : Type u} [CommRing k] {a : Type v} [LieRing a] [LieAlgebra k a] {H : Type*} [Ring H]
  [Algebra k H]

/-- Characterisation: the class `f(x)` of a primitive `x ∈ 𝔞` has `(f x)ˇ = x ∈ U(𝔞)`. Fails for a
sign-flipped identification.
Catalogue: rt-con-element-u-associated-u-h. -/
theorem checkOf_apply (f : a →ₗ⁅k⁆ H)
    (hf : Function.Bijective (UniversalEnvelopingAlgebra.lift k f)) (x : a) :
    UniversalEnvelopingAlgebra.checkOf f hf (f x) = UniversalEnvelopingAlgebra.ι k x := by
  rw [UniversalEnvelopingAlgebra.checkOf, AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]

/-- Agreement (non-vacuity): for `H = U(𝔞)` and `f = ι` the hypothesis holds and `ǔ = u`.
Catalogue: rt-con-element-u-associated-u-h. -/
theorem checkOf_self (u : UniversalEnvelopingAlgebra k a) :
    ∃ hf : Function.Bijective (UniversalEnvelopingAlgebra.lift k
      (UniversalEnvelopingAlgebra.ι k : a →ₗ⁅k⁆ UniversalEnvelopingAlgebra k a)),
      UniversalEnvelopingAlgebra.checkOf (UniversalEnvelopingAlgebra.ι k) hf u = u := by
  have h : UniversalEnvelopingAlgebra.lift k
      (UniversalEnvelopingAlgebra.ι k : a →ₗ⁅k⁆ UniversalEnvelopingAlgebra k a) =
        AlgHom.id k _ := by
    ext x; simp
  refine ⟨h ▸ Function.bijective_id, ?_⟩
  rw [UniversalEnvelopingAlgebra.checkOf, AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply, h,
    AlgHom.id_apply]

end Check

end LieAlgebra.CoadjointDualSanity

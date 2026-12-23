import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Quantization
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivative

set_option maxSynthPendingDepth 3

open CategoryTheory MonoidalCategory TensorProduct LieModule.Cohomology AlgebraicGeometry

namespace HitchinQuantizationSanity

section Lambda

open LieAlgebra LieAlgebra.ofTwoCocycle

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  (c : twoCocycle k L (TrivialLieModule k L k)) (lam : kˣ)

/-- The rescaling sends the central element `1` to `λ·1_λ`: `rescaleEquiv c λ (central c)` equals
`λ • central (λ • c)`.
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
theorem rescaleEquiv_central :
    rescaleEquiv c lam (central c) = (lam : k) • central ((lam : k) • c) := by
  apply (ofProd _).symm.injective
  have h : ∀ y, (ofProd ((lam : k) • c)).symm (rescaleEquiv c lam y) =
      (((ofProd c).symm y).1, (lam : k) • ((ofProd c).symm y).2) := fun _ => rfl
  rw [h, of_symm_smul]
  simp [central]

/-- `1` is central in the extension: `[1, y] = 0`.
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
theorem lie_central (y : ofTwoCocycle c) : ⁅central c, y⁆ = 0 := by
  apply (ofProd c).symm.injective
  simp only [central, bracket_ofTwoCocycle, Equiv.symm_apply_apply, map_zero, zero_lie,
    LinearMap.zero_apply, trivial_lie_zero, add_zero, sub_zero, of_symm_zero, Prod.mk_zero_zero]

/-- The normalisation of `h_λ`: `λ h_λ = λ·1_λ − 1`, the image of `h = 1 − 1` under `1 ↦ λ·1_λ`
(whence `f_λ = λ f_1`).
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
theorem smul_renormalizer :
    (lam : k) • renormalizer c lam =
      (lam : k) • UniversalEnvelopingAlgebra.ι k (central ((lam : k) • c)) - algebraMap k _ 1 := by
  simp only [renormalizer, smul_sub, Algebra.smul_def (lam : k) (algebraMap k _ _), ← map_mul,
    Units.mul_inv]

/-- Degenerate case `λ = 1`: the rescaling is the identity on `ofProd` coordinates.
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
theorem rescaleEquiv_one_ofProd (y : ofTwoCocycle c) :
    (ofProd _).symm (rescaleEquiv c 1 y) = (ofProd c).symm y := by
  have h : (ofProd (((1 : kˣ) : k) • c)).symm (rescaleEquiv c 1 y) =
      (((ofProd c).symm y).1, ((1 : kˣ) : k) • ((ofProd c).symm y).2) := rfl
  rw [h, Units.val_one, one_smul]

/-- The identification `A ≅ A_λ` is the map of enveloping algebras induced by `rescaleEquiv`.
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
theorem envelopingRescaleEquiv_ι (y : ofTwoCocycle c) :
    envelopingRescaleEquiv c lam (UniversalEnvelopingAlgebra.ι k y) =
      UniversalEnvelopingAlgebra.ι k (rescaleEquiv c lam y) :=
  UniversalEnvelopingAlgebra.lift_ι_apply k _ y

/-- Remark 5.6.11 at the level of enveloping algebras: the induced isomorphism `A ≅ A_λ` sends
`h = ι(1) − 1` to `λ·h_λ`.
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
theorem envelopingRescaleEquiv_sub_one :
    envelopingRescaleEquiv c lam (UniversalEnvelopingAlgebra.ι k (central c) - 1) =
      (lam : k) • renormalizer c lam := by
  have h1 : envelopingRescaleEquiv c lam (UniversalEnvelopingAlgebra.ι k (central c)) =
      UniversalEnvelopingAlgebra.ι k ((lam : k) • central ((lam : k) • c)) := by
    rw [envelopingRescaleEquiv_ι]
    exact congrArg _ (rescaleEquiv_central c lam)
  have h2 : UniversalEnvelopingAlgebra.ι k ((lam : k) • central ((lam : k) • c)) =
      (lam : k) • UniversalEnvelopingAlgebra.ι k (central ((lam : k) • c)) :=
    map_smul _ _ _
  have h3 : (lam : k) • renormalizer c lam =
      (lam : k) • UniversalEnvelopingAlgebra.ι k (central ((lam : k) • c)) -
        algebraMap k _ 1 := by
    simp only [renormalizer, smul_sub, Algebra.smul_def (lam : k) (algebraMap k _ _), ← map_mul,
      Units.mul_inv]
  simp only [map_sub, map_one, h1, h2, h3]

/-- `A_λ` is a `k[X]`-algebra through `X ↦ h_λ` (fails for `X ↦ 1_λ`, the unshifted generator).
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
theorem renormalizerAlgebra_algebraMap_X :
    @algebraMap (Polynomial k) _ _ _ (renormalizerAlgebra c lam) Polynomial.X =
      renormalizer c lam :=
  Polynomial.aeval_X _

end Lambda

/-- The tautological map `A → A[S/ℏ]/ℏ` kills `ℏ`, for any `R`-algebra `A`. -/
theorem reductionMap_algebraMap_self {R : Type*} [CommRing R] (h : R) {A : Type*} [Ring A]
    [Algebra R A] (S : Set A) : Algebra.renormalizedReductionMap h S (algebraMap R A h) = 0 := by
  rw [AlgHom.commutes]
  refine (RingCon.eq (c := (TwoSidedIdeal.span
    {algebraMap R (Algebra.renormalization h S) h}).ringCon) (a := algebraMap R _ h)
    (b := 0)).2 ?_
  rw [TwoSidedIdeal.rel_iff, sub_zero]
  exact TwoSidedIdeal.subset_span rfl

/-- The tautological map kills every `a = ℏ·1`. -/
theorem reductionMap_eq_zero_of_eq {R : Type*} [CommRing R] (h : R) {A : Type*} [Ring A]
    [Algebra R A] (S : Set A) {a : A} (ha : algebraMap R A h = a) :
    Algebra.renormalizedReductionMap h S a = 0 :=
  ha ▸ reductionMap_algebraMap_self h S

section LambdaReduction

open LieAlgebra LieAlgebra.ofTwoCocycle

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  (c : twoCocycle k L (TrivialLieModule k L k)) (lam : kˣ)

-- `private` keeps this statement out of the symbol-frequency table that Lean builds when it
-- writes the `.olean`: that table walks the statement of every public theorem as a tree, and the
-- type of the reduction map at `k[X] → A_λ` (a quotient of a subalgebra of `A_λ ⊗ k[X, X⁻¹]`)
-- is a tree large enough to make the walk last half an hour.
/-- `h_λ = 0` in `U^♮_λ`: `RenormalizedLambda` is the reduction modulo `h_λ = 1_λ − λ⁻¹` (not
modulo `X = 1_λ`, not at a scalar). Fails if `U^♮_λ` is renormalized at the wrong element.
Catalogue: rt-con-family-renormalized-enveloping-algebras-f-f-1. -/
private theorem renormalizedLambda_renormalizer
    (J : Set (UniversalEnvelopingAlgebra k (ofTwoCocycle ((lam : k) • c)))) :
    (@Algebra.renormalizedReductionMap (Polynomial k) _ Polynomial.X _ _
      (renormalizerAlgebra c lam) J (renormalizer c lam) : RenormalizedLambda c lam J) = 0 :=
  @reductionMap_eq_zero_of_eq (Polynomial k) _ Polynomial.X _ _ (renormalizerAlgebra c lam) J _
    (renormalizerAlgebra_algebraMap_X c lam)

end LambdaReduction

section Connections

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]

/-- Every admissible derivation `τ ∈ 𝔡` of `K`, acting on `F = K`, gives the pair `(τ, τ) ∈ L`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem derivation_mem_infinitesimalSymmetries (𝔡 : LieSubalgebra k (Derivation k K K))
    {δ : Derivation k K K} (hδ : δ ∈ 𝔡) :
    ((⟨δ, hδ⟩ : 𝔡), (δ : Module.End k K)) ∈ Module.End.infinitesimalSymmetries k K K 𝔡 := by
  refine ⟨?_, fun a m => ?_⟩
  swap
  · change δ (a * m) = δ a * m + a * δ m
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [LieSubalgebra.mem_normalizer_iff]
  intro X hX
  have hX' : ∀ a m : K, X (a * m) = a * X m := hX
  change ∀ a m : K, δ (X (a * m)) - X (δ (a * m)) = a * (δ (X m) - X (δ m))
  intro a m
  have e1 : δ (X (a * m)) = a * δ (X m) + X m * δ a := by
    rw [hX', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have e2 : X (δ (a * m)) = a * X (δ m) + δ a * X m := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, hX', mul_comm m, hX']
  rw [e1, e2]; ring

/-- Multiplication by `a ∈ K` on `F = K` lies in `E = End_K K`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem mulLeft_mem_baseLinear (a : K) :
    LinearMap.mulLeft k a ∈ Module.End.baseLinear k K K := fun b m => by
  simp only [LinearMap.mulLeft_apply, smul_eq_mul]
  ring

open Polynomial in
/-- `d/dx` on `ℚ[x]` is `ℚ`-linear but not `ℚ[x]`-linear: it is not in `E`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem derivative_not_mem_baseLinear :
    (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) ∉ Module.End.baseLinear ℚ ℚ[X] ℚ[X] := by
  intro h
  have h1 : derivative ((X : ℚ[X]) • (1 : ℚ[X])) = (X : ℚ[X]) • derivative (1 : ℚ[X]) := h X 1
  simp at h1

open Polynomial in
/-- `L ≠ 𝔡 × End_k M`: no pair `(τ, d²/dx²)` on `ℚ[x]` is in `L`, since `[d², x] = 2 d/dx` is not
`ℚ[x]`-linear (second-order operators do not normalise `E`).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem derivative_sq_not_mem_infinitesimalSymmetries
    (τ : (⊤ : LieSubalgebra ℚ (Derivation ℚ ℚ[X] ℚ[X]))) :
    (τ, ((derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) * derivative : Module.End ℚ ℚ[X])) ∉
      Module.End.infinitesimalSymmetries ℚ ℚ[X] ℚ[X] ⊤ := by
  rintro ⟨h, -⟩
  rw [LieSubalgebra.mem_normalizer_iff] at h
  have h1 := h _ (mulLeft_mem_baseLinear (k := ℚ) (X : ℚ[X])) X 1
  simp [Ring.lie_def, derivative_mul] at h1

open Polynomial in
/-- The vector fields on `𝔸¹` vanishing at `0` (`x ∣ δ(x)`), a Lie algebra `𝔡` of
admissible derivations of `ℚ[x]` not containing `d/dx`. -/
def vanishingAtZero : LieSubalgebra ℚ (Derivation ℚ ℚ[X] ℚ[X]) where
  carrier := {δ | (X : ℚ[X]) ∣ δ X}
  zero_mem' := dvd_zero _
  add_mem' {δ δ'} h h' := dvd_add h h'
  smul_mem' r δ h := by
    change (X : ℚ[X]) ∣ r • δ X
    rw [Polynomial.smul_eq_C_mul]
    exact Dvd.dvd.mul_left h _
  lie_mem' {δ δ'} h h' := by
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := h'
    change (X : ℚ[X]) ∣ δ (δ' X) - δ' (δ X)
    rw [hf, hg, Derivation.leibniz, Derivation.leibniz, hf, hg, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    exact ⟨δ g + g * f - δ' f - f * g, by ring⟩

open Polynomial in
/-- `L` sees `𝔡`: no pair `(τ, d/dx)` with `τ ∈ 𝔡` is in `L` on `F = ℚ[x]`, for `𝔡` the vector
fields vanishing at `0` (`d/dx` lifts only `d/dx ∉ 𝔡`), although `d/dx` normalises `E`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem derivative_not_mem_infinitesimalSymmetries_vanishingAtZero (τ : vanishingAtZero) :
    (τ, (derivative : ℚ[X] →ₗ[ℚ] ℚ[X])) ∉
      Module.End.infinitesimalSymmetries ℚ ℚ[X] ℚ[X] vanishingAtZero := by
  rintro ⟨-, h⟩
  have h1 : ∀ a : ℚ[X], derivative a = (τ : Derivation ℚ ℚ[X] ℚ[X]) a := fun a => by
    simpa using h a 1
  have hX : (X : ℚ[X]) ∣ 1 := by
    rw [← derivative_X, h1]
    exact τ.2
  rw [Polynomial.X_dvd_iff, coeff_one_zero] at hX
  exact one_ne_zero hX

/-- `E ⊆ L`: every `e ∈ E = End_K M` gives the pair `(0, e) ∈ L` (symbol `τ = 0`).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem baseLinear_le_infinitesimalSymmetries {M : Type*} [AddCommGroup M] [Module K M]
    [Module k M] [IsScalarTower k K M] (𝔡 : LieSubalgebra k (Derivation k K K)) :
    (Module.End.baseLinear k K M).map (LieHom.inr k 𝔡 (Module.End k M)) ≤
      Module.End.infinitesimalSymmetries k K M 𝔡 := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := (LieSubalgebra.mem_map _ _ _).1 hx
  refine ⟨LieSubalgebra.le_normalizer _ he, fun a m => ?_⟩
  change e (a • m) = ((0 : 𝔡) : Derivation k K K) a • m + a • e m
  simp only [ZeroMemClass.coe_zero, Derivation.coe_zero, Pi.zero_apply, zero_smul, zero_add]
  exact he a m

/-- Degenerate case `M = 0`: the symbol `L → 𝔡`, `(τ, τ̃) ↦ τ`, is bijective (`L ≅ 𝔡`, as in the
source; every `τ ∈ 𝔡` has the unique action `τ̃ = 0` on `0`).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem infinitesimalSymmetries_punit_symbol_bijective (𝔡 : LieSubalgebra k (Derivation k K K)) :
    Function.Bijective fun X : Module.End.infinitesimalSymmetries k K PUnit.{1} 𝔡 =>
      (X : 𝔡 × Module.End k PUnit.{1}).1 :=
  ⟨fun _ _ h => Subtype.ext (Prod.ext h (LinearMap.ext fun _ => Subsingleton.elim _ _)),
    fun τ => ⟨⟨(τ, 0), zero_mem _, fun _ _ => Subsingleton.elim _ _⟩, rfl⟩⟩

/-- Every `(τ, τ̃) ∈ L` satisfies `τ̃(am) = τ(a)m + aτ̃(m)`, the hypothesis of
`LieDerivative.tensorMap`, `homAction` and `connectionAction`: `L` acts on `E°` and on connections.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem infinitesimalSymmetries_leibniz {M : Type*} [AddCommGroup M] [Module K M] [Module k M]
    [IsScalarTower k K M] {𝔡 : LieSubalgebra k (Derivation k K K)} {X : 𝔡 × Module.End k M}
    (hX : X ∈ Module.End.infinitesimalSymmetries k K M 𝔡) (a : K) (m : M) :
    X.2 (a • m) = (X.1 : Derivation k K K) a • m + a • X.2 m :=
  hX.2 a m

variable {Ω : Type*} [AddCommGroup Ω] [Module K Ω] [Module k Ω] (d : Derivation k K Ω)

/-- The trivial line `K` carries the connection `a ↦ da ⊗ 1`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem nonempty_connection_self : Nonempty (d.Connection K) :=
  ⟨{ toFun := ((TensorProduct.mk K Ω K).flip 1).toAddMonoidHom.comp d.toLinearMap.toAddMonoidHom
     leibniz := fun a m => by
       change d (a * m) ⊗ₜ[K] (1 : K) = d a ⊗ₜ[K] m + a • (d m ⊗ₜ[K] (1 : K))
       rw [Derivation.leibniz, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
         TensorProduct.smul_tmul m (d a) (1 : K), smul_eq_mul, mul_one, add_comm] }⟩

/-- Connections form an `E°`-torsor: any two differ by exactly one `φ ∈ Hom_K(M, Ω ⊗ M)`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem connection_torsor {M : Type*} [AddCommGroup M] [Module K M] (D D' : d.Connection M) :
    ∃! φ : M →ₗ[K] Ω ⊗[K] M, φ +ᵥ D' = D := by
  refine ⟨{ toFun := fun m => D.toFun m - D'.toFun m
            map_add' := fun m n => by simp only [map_add]; abel
            map_smul' := fun a m => by
              simp only [D.leibniz, D'.leibniz, RingHom.id_apply, smul_sub]; abel }, ?_, ?_⟩
  · exact Derivation.Connection.ext (AddMonoidHom.ext fun m => sub_add_cancel _ _)
  · intro ψ hψ
    ext m
    have h : ψ m + D'.toFun m = D.toFun m := congrArg (fun E => E.toFun m) hψ
    exact eq_sub_of_add_eq h

/-- `L`-equivariance of the `E°`-torsor of connections: `X·(φ + ∇) = X·φ + X·∇`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem connectionAction_vadd {𝔡 : LieSubalgebra k (Derivation k K K)} {d : Derivation k K Ω}
    (Lie : d.LieDerivative 𝔡) {M : Type*} [AddCommGroup M] [Module K M] [Module k M]
    (X : 𝔡 × Module.End k M)
    (hX : ∀ (a : K) (m : M), X.2 (a • m) = (X.1 : Derivation k K K) a • m + a • X.2 m)
    (φ : M →ₗ[K] Ω ⊗[K] M) (D : d.Connection M) :
    Lie.connectionAction X hX (φ +ᵥ D) = Lie.homAction X hX φ + Lie.connectionAction X hX D := by
  ext m
  change Lie.tensorMap X hX (φ m + D.toFun m) - (φ (X.2 m) + D.toFun (X.2 m)) =
    Lie.tensorMap X hX (φ m) - φ (X.2 m) + (Lie.tensorMap X hX (D.toFun m) - D.toFun (X.2 m))
  rw [map_add]
  abel

end Connections

section DiscConnection

open PowerSeries

/-- The trivial connection `m ↦ dm ⊗ 1` on the line `K`. -/
noncomputable def lineConnection {k K Ω : Type*} [CommRing k] [CommRing K] [Algebra k K]
    [AddCommGroup Ω] [Module K Ω] [Module k Ω] (d : Derivation k K Ω) : d.Connection K where
  toFun := ((TensorProduct.mk K Ω K).flip 1).toAddMonoidHom.comp d.toLinearMap.toAddMonoidHom
  leibniz a m := by
    change d (a * m) ⊗ₜ[K] (1 : K) = d a ⊗ₜ[K] m + a • (d m ⊗ₜ[K] (1 : K))
    rw [Derivation.leibniz, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.smul_tmul m (d a) (1 : K), smul_eq_mul, mul_one, add_comm]

/-- The connection `∇ = d/dt + t` on the trivial line `O = ℚ[[t]]` over the formal disc, with
`Ω = O·dt` identified with `O` (the de Rham differential `d = d/dt`): `∇m = dm ⊗ 1 + t ⊗ m`. It is
the connection form `t dt` acting on the trivial connection (Example 7.13.21, `M = F = O`). -/
noncomputable def discConnection : (derivative ℚ).Connection ℚ⟦X⟧ :=
  TensorProduct.mk ℚ⟦X⟧ ℚ⟦X⟧ ℚ⟦X⟧ X +ᵥ lineConnection (derivative ℚ)

/-- `∇1 = t ⊗ 1 ≠ 0`: the model is not the trivial connection. -/
theorem discConnection_one : discConnection.toFun 1 = (X : ℚ⟦X⟧) ⊗ₜ[ℚ⟦X⟧] (1 : ℚ⟦X⟧) := by
  change X ⊗ₜ[ℚ⟦X⟧] (1 : ℚ⟦X⟧) + derivative ℚ 1 ⊗ₜ[ℚ⟦X⟧] (1 : ℚ⟦X⟧) = _
  simp

end DiscConnection

section Translation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K] (D : Derivation k K K)

/-- The constant multiples `k·D` of a derivation `D` (BD's `𝔡 = K·∂_t` cut down to the
translations `k·∂_t`), an abelian Lie algebra. -/
def constMultiples : LieSubalgebra k (Derivation k K K) where
  carrier := {δ | ∃ c : k, δ = c • D}
  zero_mem' := ⟨0, (zero_smul k D).symm⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨c + c', (add_smul c c' D).symm⟩
  smul_mem' := by
    rintro r _ ⟨c, rfl⟩
    exact ⟨r * c, smul_smul r c D⟩
  lie_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    refine ⟨0, Derivation.ext fun a => ?_⟩
    simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.map_smul,
      smul_comm c c', sub_self, zero_smul, Derivation.zero_apply]

/-- `Lie_τ = τ` on `Ω = K` with `d = D` (`ω_K = K·dt` identified with `K` by `dt ↦ 1`): a
Lie derivative for `k·D`, since every `τ ∈ k·D` commutes with `D`. -/
def constLieDerivative : D.LieDerivative (constMultiples D) where
  toLieHom :=
    { toFun := fun τ => ((τ : Derivation k K K) : K →ₗ[k] K)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {x y} => Derivation.commutator_coe_linear_map (D1 := x.1) (D2 := y.1) }
  leibniz τ a ν := by
    change (τ : Derivation k K K) (a * ν) =
      (τ : Derivation k K K) a * ν + a * (τ : Derivation k K K) ν
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  map_d := by
    rintro ⟨_, c, rfl⟩ a
    change (c • D) (D a) = D ((c • D) a)
    rw [Derivation.smul_apply, Derivation.smul_apply, Derivation.map_smul]

/-- On the line `Ω = K`, a Lie derivative is determined by `Lie_τ(1)`:
`Lie_τ(a) = τ(a) + a·Lie_τ(1)`. Fails if the Leibniz rule of `LieDerivative` drops `τ(a)ν`
(making `Lie_τ` `K`-linear, `Lie_τ(a) = a·Lie_τ(1)`).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem lieDerivative_line_apply {𝔡 : LieSubalgebra k (Derivation k K K)}
    (Lie : D.LieDerivative 𝔡) (τ : 𝔡) (a : K) :
    Lie.toLieHom τ a = (τ : Derivation k K K) a + a * Lie.toLieHom τ 1 := by
  simpa only [smul_eq_mul, mul_one] using Lie.leibniz τ a 1

/-- The translation `∂ = (D, D) ∈ 𝔡 × End_k K` of the line `M = K`. -/
def translation : constMultiples D × Module.End k K :=
  (⟨D, 1, (one_smul k D).symm⟩, (D : Module.End k K))

/-- `∂ = (D, D)` lies in `L`. -/
theorem translation_mem :
    translation D ∈ Module.End.infinitesimalSymmetries k K K (constMultiples D) :=
  derivation_mem_infinitesimalSymmetries (constMultiples D) _

/-- The `L`-action on `E°` is the Lie derivative of forms: on the line, `∂ = (D, D)` sends the
form `f dt` (`m ↦ f ⊗ m`) to `D(f) dt`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem homAction_translation (f : K) :
    (constLieDerivative D).homAction (translation D) (translation_mem D).2
      (TensorProduct.mk K K K f) = TensorProduct.mk K K K (D f) := by
  refine LinearMap.ext_ring ?_
  change (constLieDerivative D).tensorMap _ _ (f ⊗ₜ[K] 1) - f ⊗ₜ[K] D 1 = D f ⊗ₜ[K] 1
  change D f ⊗ₜ[K] (1 : K) + f ⊗ₜ[K] D 1 - f ⊗ₜ[K] D 1 = D f ⊗ₜ[K] 1
  rw [add_sub_cancel_right]

/-- The `L`-action on connections on the line: `∂ = (D, D)` sends `∇ = d + f dt` to `D(f) dt` (the
trivial connection `d` is translation invariant).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem connectionAction_translation (f : K) :
    (constLieDerivative D).connectionAction (translation D) (translation_mem D).2
      (TensorProduct.mk K K K f +ᵥ lineConnection D) = TensorProduct.mk K K K (D f) := by
  rw [connectionAction_vadd, homAction_translation, add_eq_left]
  refine LinearMap.ext_ring ?_
  change (constLieDerivative D).tensorMap _ _ (D 1 ⊗ₜ[K] 1) - D (D 1) ⊗ₜ[K] (1 : K) = 0
  simp only [Derivation.map_one_eq_zero, map_zero, zero_tmul, sub_self]

end Translation

section Bracket

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K Ω M : Type*} [CommRing k] [CommRing K] [Algebra k K] [AddCommGroup Ω] [Module K Ω]
  [Module k Ω] {d : Derivation k K Ω} {𝔡 : LieSubalgebra k (Derivation k K K)}
  (Lie : d.LieDerivative 𝔡) [AddCommGroup M] [Module K M] [Module k M]

/-- `tensorMap` is `Lie_τ ⊗ 1 + 1 ⊗ τ̃` on a pure tensor: fails if either summand is dropped
(e.g. `Lie_τ ⊗ 1` alone, which ignores the action `τ̃` on `M`).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem tensorMap_tmul (X : 𝔡 × Module.End k M)
    (hX : ∀ (a : K) (m : M), X.2 (a • m) = (X.1 : Derivation k K K) a • m + a • X.2 m)
    (ν : Ω) (m : M) :
    Lie.tensorMap X hX (ν ⊗ₜ m) = Lie.toLieHom X.1 ν ⊗ₜ m + ν ⊗ₜ X.2 m := by
  simp only [Derivation.LieDerivative.tensorMap, liftAddHom_tmul, AddMonoidHom.mk'_apply]

/-- `T_{⁅X,Y⁆} = T_X ∘ T_Y − T_Y ∘ T_X` on `Ω ⊗ M` (`Lie` is a Lie algebra map).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem tensorMap_lie (X Y : 𝔡 × Module.End k M)
    (hX : ∀ (a : K) (m : M), X.2 (a • m) = (X.1 : Derivation k K K) a • m + a • X.2 m)
    (hY : ∀ (a : K) (m : M), Y.2 (a • m) = (Y.1 : Derivation k K K) a • m + a • Y.2 m)
    (hXY : ∀ (a : K) (m : M),
      ⁅X, Y⁆.2 (a • m) = ((⁅X, Y⁆ : 𝔡 × Module.End k M).1 : Derivation k K K) a • m +
        a • ⁅X, Y⁆.2 m) (t : Ω ⊗[K] M) :
    Lie.tensorMap ⁅X, Y⁆ hXY t =
      Lie.tensorMap X hX (Lie.tensorMap Y hY t) - Lie.tensorMap Y hY (Lie.tensorMap X hX t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_self]
  | tmul ν m =>
    rw [tensorMap_tmul, tensorMap_tmul, tensorMap_tmul]
    change Lie.toLieHom ⁅X.1, Y.1⁆ ν ⊗ₜ m + ν ⊗ₜ ⁅X.2, Y.2⁆ m = _
    simp only [tensorMap_tmul, map_add, LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, sub_tmul, tmul_sub]
    abel
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel

variable [IsScalarTower k K M]

/-- `L` acts on `E°` by a Lie algebra action: `⁅X, Y⁆·φ = X·(Y·φ) − Y·(X·φ)`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem homAction_lie (X Y : Module.End.infinitesimalSymmetries k K M 𝔡)
    (φ : M →ₗ[K] Ω ⊗[K] M) :
    Lie.homAction (⁅X, Y⁆ : Module.End.infinitesimalSymmetries k K M 𝔡).1 ⁅X, Y⁆.2.2 φ =
      Lie.homAction X.1 X.2.2 (Lie.homAction Y.1 Y.2.2 φ) -
        Lie.homAction Y.1 Y.2.2 (Lie.homAction X.1 X.2.2 φ) := by
  ext m
  change Lie.tensorMap ⁅X.1, Y.1⁆ ⁅X, Y⁆.2.2 (φ m) - φ ((⁅X.1, Y.1⁆ : 𝔡 × Module.End k M).2 m) =
    (Lie.tensorMap X.1 X.2.2 (Lie.tensorMap Y.1 Y.2.2 (φ m) - φ (Y.1.2 m)) -
      (Lie.tensorMap Y.1 Y.2.2 (φ (X.1.2 m)) - φ (Y.1.2 (X.1.2 m)))) -
    (Lie.tensorMap Y.1 Y.2.2 (Lie.tensorMap X.1 X.2.2 (φ m) - φ (X.1.2 m)) -
      (Lie.tensorMap X.1 X.2.2 (φ (Y.1.2 m)) - φ (X.1.2 (Y.1.2 m))))
  rw [tensorMap_lie Lie X.1 Y.1 X.2.2 Y.2.2,
    show (⁅X.1, Y.1⁆ : 𝔡 × Module.End k M).2 = X.1.2 * Y.1.2 - Y.1.2 * X.1.2 from rfl]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  abel

/-- The `L`-action on connections respects brackets: `⁅X, Y⁆·∇ = X·(Y·∇) − Y·(X·∇)`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem connectionAction_lie (X Y : Module.End.infinitesimalSymmetries k K M 𝔡)
    (D : d.Connection M) :
    Lie.connectionAction (⁅X, Y⁆ : Module.End.infinitesimalSymmetries k K M 𝔡).1 ⁅X, Y⁆.2.2 D =
      Lie.homAction X.1 X.2.2 (Lie.connectionAction Y.1 Y.2.2 D) -
        Lie.homAction Y.1 Y.2.2 (Lie.connectionAction X.1 X.2.2 D) := by
  ext m
  change Lie.tensorMap ⁅X.1, Y.1⁆ ⁅X, Y⁆.2.2 (D.toFun m) -
      D.toFun ((⁅X.1, Y.1⁆ : 𝔡 × Module.End k M).2 m) =
    (Lie.tensorMap X.1 X.2.2 (Lie.tensorMap Y.1 Y.2.2 (D.toFun m) - D.toFun (Y.1.2 m)) -
      (Lie.tensorMap Y.1 Y.2.2 (D.toFun (X.1.2 m)) - D.toFun (Y.1.2 (X.1.2 m)))) -
    (Lie.tensorMap Y.1 Y.2.2 (Lie.tensorMap X.1 X.2.2 (D.toFun m) - D.toFun (X.1.2 m)) -
      (Lie.tensorMap X.1 X.2.2 (D.toFun (Y.1.2 m)) - D.toFun (X.1.2 (Y.1.2 m))))
  rw [tensorMap_lie Lie X.1 Y.1 X.2.2 Y.2.2,
    show (⁅X.1, Y.1⁆ : 𝔡 × Module.End k M).2 = X.1.2 * Y.1.2 - Y.1.2 * X.1.2 from rfl]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  abel

end Bracket

section Residue

variable {k : Type*} [Field k]

/-- The trace of a `K`-linear endomorphism of `K` is its value at `1`. -/
theorem trace_self_eq (f : Module.End (LaurentSeries k) (LaurentSeries k)) :
    LinearMap.trace (LaurentSeries k) (LaurentSeries k) f = f 1 := by
  have hf : f = Algebra.lmul (LaurentSeries k) (LaurentSeries k) (f 1) :=
    LinearMap.ext_ring (by simp)
  have h := Algebra.trace_self_apply (R := LaurentSeries k) (f 1)
  rwa [Algebra.trace_apply, ← hf] at h

/-- On `M = K`, `⟨a, b⟩ = Res(b(a 1))`. -/
theorem residueTracePairing_self_apply (a : Module.End (LaurentSeries k) (LaurentSeries k))
    (b : LaurentSeries k →ₗ[LaurentSeries k] LaurentSeries k ⊗[LaurentSeries k] LaurentSeries k) :
    LaurentSeries.residueTracePairing k (LaurentSeries k) a b =
      (TensorProduct.lid (LaurentSeries k) (LaurentSeries k) (b (a 1))).coeff (-1) := by
  rw [LaurentSeries.residueTracePairing, trace_self_eq]
  rfl

/-- `⟨id, t⁻¹dt⟩ = 1` on `M = K = k((t))`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem residueTracePairing_id_inv :
    LaurentSeries.residueTracePairing k (LaurentSeries k) LinearMap.id
      (TensorProduct.mk (LaurentSeries k) (LaurentSeries k) (LaurentSeries k)
        (HahnSeries.single (-1) 1)) = 1 := by
  rw [residueTracePairing_self_apply]
  simp

/-- Non-degeneracy on `M = K`, in `E`: `⟨a, −⟩ = 0` forces `a = 0`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem residueTracePairing_self_separatingLeft
    (a : Module.End (LaurentSeries k) (LaurentSeries k))
    (h : ∀ b, LaurentSeries.residueTracePairing k (LaurentSeries k) a b = 0) : a = 0 := by
  by_contra ha
  have h1 : a 1 ≠ 0 := fun h0 => ha (LinearMap.ext_ring (by rw [h0, LinearMap.zero_apply]))
  have := h (TensorProduct.mk (LaurentSeries k) (LaurentSeries k) (LaurentSeries k)
    (HahnSeries.single (-1) 1 * (a 1)⁻¹))
  rw [residueTracePairing_self_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul,
    smul_eq_mul, mul_assoc, inv_mul_cancel₀ h1, mul_one, HahnSeries.coeff_single_same] at this
  exact one_ne_zero this

/-- Non-degeneracy on `M = K`, in `E°`: `⟨−, b⟩ = 0` forces `b = 0`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem residueTracePairing_self_separatingRight
    (b : LaurentSeries k →ₗ[LaurentSeries k] LaurentSeries k ⊗[LaurentSeries k] LaurentSeries k)
    (h : ∀ a, LaurentSeries.residueTracePairing k (LaurentSeries k) a b = 0) : b = 0 := by
  by_contra hb
  set g := TensorProduct.lid (LaurentSeries k) (LaurentSeries k) (b 1) with hg
  have h1 : g ≠ 0 := fun h0 => hb (LinearMap.ext_ring (by
    rw [LinearMap.zero_apply,
      ← (TensorProduct.lid (LaurentSeries k) (LaurentSeries k)).map_eq_zero_iff]
    exact h0))
  have := h (LinearMap.mulLeft (LaurentSeries k) (HahnSeries.single (-1) 1 * g⁻¹))
  rw [residueTracePairing_self_apply, LinearMap.mulLeft_apply,
    ← smul_eq_mul (HahnSeries.single (-1) 1 * g⁻¹), map_smul, map_smul, ← hg, smul_eq_mul,
    mul_assoc, inv_mul_cancel₀ h1, mul_one, HahnSeries.coeff_single_same] at this
  exact one_ne_zero this

/-- The identification of `E°` with the Tate dual of `E` for `M = Kⁿ` (`K = k((t))`), injectivity:
`b ↦ ⟨·, b⟩` is injective on `E° = Hom_K(M, Ω ⊗ M)` (fails if the pairing is not `Res tr`).
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem residueTracePairing_pi_injective (n : ℕ) :
    Function.Injective fun (b : (Fin n → LaurentSeries k) →ₗ[LaurentSeries k]
        LaurentSeries k ⊗[LaurentSeries k] (Fin n → LaurentSeries k))
        (a : Module.End (LaurentSeries k) (Fin n → LaurentSeries k)) =>
      LaurentSeries.residueTracePairing k (Fin n → LaurentSeries k) a b := by
  intro b₁ b₂ h
  have hsub : ∀ a, LaurentSeries.residueTracePairing k (Fin n → LaurentSeries k) a (b₁ - b₂) =
      0 := fun a => by
    have h' := congrFun h a
    simp only [LaurentSeries.residueTracePairing] at h' ⊢
    rw [LinearMap.sub_comp, LinearMap.comp_sub, map_sub, HahnSeries.coeff_sub, h', sub_self]
  refine sub_eq_zero.mp (by_contra fun hb => ?_)
  set g := (TensorProduct.lid (LaurentSeries k) (Fin n → LaurentSeries k)).toLinearMap ∘ₗ
    (b₁ - b₂) with hg
  obtain ⟨v, hv⟩ : ∃ v, g v ≠ 0 := by
    by_contra! h0
    exact hb (LinearMap.ext fun v => (TensorProduct.lid _ _).injective (by
      rw [LinearMap.zero_apply, map_zero]; exact h0 v))
  obtain ⟨i, hi⟩ : ∃ i, g v i ≠ 0 := by
    by_contra! h0
    exact hv (funext h0)
  set f : (Fin n → LaurentSeries k) →ₗ[LaurentSeries k] LaurentSeries k :=
    (HahnSeries.single (-1) (1 : k) * (g v i)⁻¹) • LinearMap.proj i with hf
  have hc : g ∘ₗ f.smulRight v = f.smulRight (g v) :=
    LinearMap.ext fun x => by simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul]
  have := hsub (f.smulRight v)
  rw [LaurentSeries.residueTracePairing, ← LinearMap.comp_assoc, ← hg, hc,
    LinearMap.trace_smulRight, hf, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    mul_assoc, inv_mul_cancel₀ hi, mul_one, HahnSeries.coeff_single_same] at this
  exact one_ne_zero this

end Residue

section Transport

variable {k A P Z P' H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing P]
  [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing Z] [Algebra k Z] [CommRing P']
  [Algebra k P'] [Algebra Z P'] [IsScalarTower k Z P'] [CommRing H] [HopfAlgebra k H]

/-- Along the identity of the base, `F` is its own transport.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem nonempty_transport_refl (F : DerOTorsor k A P H) :
    Nonempty (F.Transport AlgEquiv.refl P) :=
  ⟨⟨F, ⟨{ base := AlgEquiv.refl, total := AlgEquiv.refl, total_algebraMap := fun _ => rfl
          coaction_total := fun p => by
            change F.coaction p = LinearMap.rTensor H LinearMap.id (F.coaction p)
            rw [LinearMap.rTensor_id, LinearMap.id_apply]
          base_derA := fun _ _ => rfl, total_derP := fun _ _ => rfl }, rfl⟩⟩⟩

/-- The `z`-algebra structure of `F_L` is the one of `F` through the Feigin–Frenkel map.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem transport_algebraMap {F : DerOTorsor k A P H} {ff : A ≃ₐ[k] Z} (T : F.Transport ff P')
    (z : Z) : algebraMap Z P' z = T.2.1.total (algebraMap A P (ff.symm z)) := by
  rw [T.2.1.total_algebraMap, T.2.2, AlgEquiv.apply_symm_apply]

/-- The `Der O`-action on `z` is the transported one: `ξ·z = ff(ξ·ff⁻¹ z)`.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem transport_derA {F : DerOTorsor k A P H} {ff : A ≃ₐ[k] Z} (T : F.Transport ff P')
    (ξ : Derivation k (PowerSeries k) (PowerSeries k)) (z : Z) :
    T.1.derA ξ z = ff (F.derA ξ (ff.symm z)) := by
  obtain ⟨T, e, rfl⟩ := T
  rw [e.base_derA, AlgEquiv.apply_symm_apply]

/-- `F_L` exists along every `ff`: the canonical transport `DerOTorsor.transport` (total space `P`,
`z` acting through `ff⁻¹`).
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem nonempty_transport (F : DerOTorsor k A P H) (ff : A ≃ₐ[k] Z) :
    Nonempty (F.Transport ff (DerOTorsor.TransportSpace ff P)) :=
  ⟨F.transport ff⟩

/-- `Derivation.conjAlgEquiv e` is conjugation `D ↦ e ∘ D ∘ e⁻¹` (fails for the zero map, i.e.
`Der O` acting trivially on `z`, or for `e⁻¹ ∘ D ∘ e`).
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem conjAlgEquiv_apply (e : A ≃ₐ[k] Z) (D : Derivation k A A) (z : Z) :
    Derivation.conjAlgEquiv e D z = e (D (e.symm z)) :=
  rfl

/-- On the canonical `F_L`, `Der O` acts on `z` by `ff ∘ ξ ∘ ff⁻¹` and `z` acts on `P` through
`ff⁻¹`: fails if `transportTorsor` keeps an untransported (or trivial) action on the base.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem transportTorsor_derA_algebraMap (F : DerOTorsor k A P H) (ff : A ≃ₐ[k] Z)
    (ξ : Derivation k (PowerSeries k) (PowerSeries k)) (z : Z) :
    (F.transportTorsor ff).derA ξ z = ff (F.derA ξ (ff.symm z)) ∧
      algebraMap Z (DerOTorsor.TransportSpace ff P) z = algebraMap A P (ff.symm z) :=
  ⟨rfl, rfl⟩

variable {P₁ P₂ : Type*} [CommRing P₁] [Algebra k P₁] [Algebra Z P₁] [IsScalarTower k Z P₁]
  [CommRing P₂] [Algebra k P₂] [Algebra Z P₂] [IsScalarTower k Z P₂]

/-- Uniqueness of `F_L`: two transports of `F` along `ff` are isomorphic as torsors over `Spec z`,
by an isomorphism over `id_z` compatible with their identifications with `F`.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem transport_unique {F : DerOTorsor k A P H} {ff : A ≃ₐ[k] Z} (t₁ : F.Transport ff P₁)
    (t₂ : F.Transport ff P₂) :
    ∃ e : DerOTorsor.Equiv t₁.1 t₂.1, e.base = AlgEquiv.refl ∧
      ∀ p, e.total (t₁.2.1.total p) = t₂.2.1.total p := by
  obtain ⟨T₁, e₁, h₁⟩ := t₁
  obtain ⟨T₂, e₂, h₂⟩ := t₂
  subst h₁
  refine ⟨{ base := AlgEquiv.refl, total := e₁.total.symm.trans e₂.total
            total_algebraMap := fun z => ?_, coaction_total := fun q => ?_
            base_derA := fun ξ z => ?_, total_derP := fun ξ q => ?_ }, rfl, fun p => by simp⟩
  · obtain ⟨a, rfl⟩ := e₁.base.surjective z
    rw [AlgEquiv.trans_apply, ← e₁.total_algebraMap, AlgEquiv.symm_apply_apply,
      e₂.total_algebraMap, h₂]
    rfl
  · obtain ⟨p, rfl⟩ := e₁.total.surjective q
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, e₂.coaction_total, e₁.coaction_total,
      ← LinearMap.rTensor_comp_apply]
    congr 2
    ext p
    simp
  · obtain ⟨a, rfl⟩ := e₁.base.surjective z
    change T₁.derA ξ (e₁.base a) = T₂.derA ξ (e₁.base a)
    rw [← e₁.base_derA, ← h₂, ← e₂.base_derA]
  · obtain ⟨p, rfl⟩ := e₁.total.surjective q
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← e₁.total_derP, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply, e₂.total_derP]

section Twist

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- `V^χ` of the canonical `F_L` is `V^χ` of `F`: the same subset of `P ⊗ V`.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem transportTorsor_twist (F : DerOTorsor k A P H) (ff : A ≃ₐ[k] Z)
    (δ : V →ₗ[k] H ⊗[k] V) :
    ((F.transportTorsor ff).twist δ : Set (DerOTorsor.TransportSpace ff P ⊗[k] V)) =
      (F.twist δ : Set (P ⊗[k] V)) := rfl

/-- On `V^χ` of the canonical `F_L`, `z` acts as `ff⁻¹ z` on `V^χ` of `F`.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem transportTorsor_twist_smul (F : DerOTorsor k A P H) (ff : A ≃ₐ[k] Z)
    (δ : V →ₗ[k] H ⊗[k] V) (z : Z) (x : (F.transportTorsor ff).twist δ) :
    @id (P ⊗[k] V) ((z • x : (F.transportTorsor ff).twist δ) :
      DerOTorsor.TransportSpace ff P ⊗[k] V) =
      ff.symm z • @id (P ⊗[k] V) (x : DerOTorsor.TransportSpace ff P ⊗[k] V) := by
  have key (t : DerOTorsor.TransportSpace ff P ⊗[k] V) :
      @id (P ⊗[k] V) (z • t) = ff.symm z • @id (P ⊗[k] V) t := by
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (smul_zero (A := DerOTorsor.TransportSpace ff P ⊗[k] V) z).trans
        (smul_zero (A := P ⊗[k] V) (ff.symm z)).symm
    | tmul p v =>
      exact congrArg (fun q : P => q ⊗ₜ[k] v)
        ((Algebra.smul_def z (p : DerOTorsor.TransportSpace ff P)).trans
          (Algebra.smul_def (ff.symm z) (@id P p)).symm)
    | add t t' ht ht' =>
      exact (smul_add z t t').trans ((congrArg₂ (· + ·) ht ht').trans
        (smul_add (ff.symm z) (@id (P ⊗[k] V) t) (@id (P ⊗[k] V) t')).symm)
  exact key x

/-- For any transport `(T, e)` of `F` along `ff`, `e.total ⊗ id_V` carries `V^χ` of `F` onto
`V^χ` of `T`.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem transport_twist_map (F : DerOTorsor k A P H) (ff : A ≃ₐ[k] Z) (T : F.Transport ff P')
    (δ : V →ₗ[k] H ⊗[k] V) :
    LinearMap.rTensor V T.2.1.total.toLinearMap '' (F.twist δ : Set (P ⊗[k] V)) =
      (T.1.twist δ : Set (P' ⊗[k] V)) := by
  obtain ⟨T, e, -⟩ := T
  let E : (P ⊗[k] H) ⊗[k] V →ₗ[k] (P' ⊗[k] H) ⊗[k] V :=
    (e.total.toLinearMap.rTensor H).rTensor V
  have hE : Function.Injective E := by
    have : E = ((e.total.toLinearEquiv.rTensor H).rTensor V).toLinearMap := rfl
    rw [this]
    exact LinearEquiv.injective _
  have h₁ (x : P ⊗[k] V) :
      AlgebraTensorModule.rTensor k V T.coaction.toLinearMap
        (e.total.toLinearMap.rTensor V x) =
      E (AlgebraTensorModule.rTensor k V F.coaction.toLinearMap x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p v =>
      simp only [E, LinearMap.rTensor_tmul, AlgebraTensorModule.rTensor_tmul,
        AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply]
      exact congrArg (· ⊗ₜ[k] v) (e.coaction_total p)
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ (x : P ⊗[k] V) :
      (AlgebraTensorModule.assoc k k Z P' H V).symm
        (AlgebraTensorModule.lTensor Z P' δ (e.total.toLinearMap.rTensor V x)) =
      E ((AlgebraTensorModule.assoc k k A P H V).symm (AlgebraTensorModule.lTensor A P δ x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p v =>
      simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.lTensor_tmul]
      induction δ v using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | tmul h v' => simp only [E, AlgebraTensorModule.assoc_symm_tmul, LinearMap.rTensor_tmul]
      | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | add x y hx hy => simp only [map_add, hx, hy]
  have hmem (x : P ⊗[k] V) :
      e.total.toLinearMap.rTensor V x ∈ T.twist δ ↔ x ∈ F.twist δ := by
    simp only [DerOTorsor.twist, LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, h₁, h₂]
    exact hE.eq_iff
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).2 hx
  · intro hy
    refine ⟨e.total.symm.toLinearMap.rTensor V y, (hmem _).1 ?_, ?_⟩
    · rwa [← LinearMap.rTensor_comp_apply, show e.total.toLinearMap ∘ₗ e.total.symm.toLinearMap =
        LinearMap.id from LinearMap.ext e.total.apply_symm_apply, LinearMap.rTensor_id,
        LinearMap.id_apply]
    · rw [← LinearMap.rTensor_comp_apply, show e.total.toLinearMap ∘ₗ e.total.symm.toLinearMap =
        LinearMap.id from LinearMap.ext e.total.apply_symm_apply, LinearMap.rTensor_id,
        LinearMap.id_apply]

end Twist

end Transport

section TransportModel

open PowerSeries

noncomputable section

variable {k A Z : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing Z] [Algebra k Z]

/-- `A` as a torsor over `Spec A` under the trivial group `Spec k`, with `Der O` acting
through `α` on `A = P`. -/
def unitTorsor (α : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k A A) : DerOTorsor k A A k where
  coaction := Algebra.TensorProduct.includeLeft
  coaction_counit := by ext; simp
  coaction_coassoc := by ext; simp
  bijective := by
    have : (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
        Algebra.TensorProduct.includeLeft fun _ _ ↦ Commute.all _ _ : A ⊗[A] A →ₐ[A] A ⊗[k] k) =
        ((Algebra.TensorProduct.rid k A A).symm.toAlgHom.comp
          (Algebra.TensorProduct.lid A A).toAlgHom) :=
      Algebra.TensorProduct.ext' fun a b => by simp
    rw [this]
    exact ((Algebra.TensorProduct.lid A A).trans (Algebra.TensorProduct.rid k A A).symm).bijective
  faithfullyFlat := inferInstance
  derA := α
  derP := α
  derP_algebraMap _ _ := rfl
  coaction_derP _ _ := by simp

/-- The transport of `unitTorsor α` along any `ff : A ≅ Z`: `unitTorsor (ff α ff⁻¹)`. -/
def unitTransport (α : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k A A) (ff : A ≃ₐ[k] Z) :
    (unitTorsor α).Transport ff Z :=
  ⟨unitTorsor ((Derivation.conjAlgEquiv ff).comp α),
    ⟨{ base := ff
       total := ff
       total_algebraMap _ := rfl
       coaction_total p := by simp [unitTorsor]
       base_derA ξ a := by
         change ff (α ξ a) = ff (α ξ (ff.symm (ff a)))
         rw [AlgEquiv.symm_apply_apply]
       total_derP ξ a := by
         change ff (α ξ a) = ff (α ξ (ff.symm (ff a)))
         rw [AlgEquiv.symm_apply_apply] }, rfl⟩⟩

/-- `t ↦ c t` on `k[[t]]`, for a unit `c`. -/
def rescaleAlgEquiv (c : kˣ) : k⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
  AlgEquiv.ofAlgHom
    { rescale (c : k) with
      commutes' := fun r => by ext n; simp [coeff_C]; split_ifs <;> simp_all }
    { rescale ((c⁻¹ : kˣ) : k) with
      commutes' := fun r => by ext n; simp [coeff_C]; split_ifs <;> simp_all }
    (AlgHom.ext fun f => by simp [rescale_rescale])
    (AlgHom.ext fun f => by simp [rescale_rescale])

end

/-- A transport along a non-identity base isomorphism: the trivial-group torsor over the disc
`Spec ℚ[[t]]` transported along `t ↦ 2t`, which is not the identity.
Catalogue: rt-con-aut-z-o-equivariant-torsor-f-l-spec-z. -/
theorem exists_transport_rescale_two :
    ∃ ff : ℚ⟦X⟧ ≃ₐ[ℚ] ℚ⟦X⟧, ff ≠ AlgEquiv.refl ∧
      Nonempty ((unitTorsor (k := ℚ) (A := ℚ⟦X⟧) LieHom.id).Transport ff ℚ⟦X⟧) := by
  refine ⟨rescaleAlgEquiv (Units.mk0 2 two_ne_zero), fun h => ?_, ⟨unitTransport _ _⟩⟩
  have := congrArg (fun e : ℚ⟦X⟧ ≃ₐ[ℚ] ℚ⟦X⟧ => coeff 1 (e X)) h
  simp [rescaleAlgEquiv] at this

end TransportModel

section Arc

variable (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] (Y : Type*)
  [MulAction (HopfAlgebra.Points k H k) Y]

/-- Constant arcs `G ⊂ G(O)` act on `orbχ` as `G` does.
Catalogue: rt-con-g-equivariance-p-orb-orb-via-quotient-g-g. -/
theorem reductionAction_const (g : HopfAlgebra.Points k H k) (y : Y) :
    letI := ArcGroup.reductionAction k H Y
    HopfAlgebra.pointsMap k H (Algebra.ofId k (PowerSeries k)) g • y = g • y := by
  have : ArcGroup.reduction k H (HopfAlgebra.pointsMap k H (Algebra.ofId k (PowerSeries k)) g)
      = g := by
    apply Units.ext
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro h
    simp only [ArcGroup.reduction, HopfAlgebra.pointsMap]
    exact PowerSeries.constantCoeff_C _
  exact congrArg (· • y) this

/-- The congruence kernel `ker(G(O) → G)` acts trivially on `orbχ`.
Catalogue: rt-con-g-equivariance-p-orb-orb-via-quotient-g-g. -/
theorem reductionAction_ker (γ : ArcGroup k H k) (hγ : γ ∈ (ArcGroup.reduction k H).ker)
    (y : Y) :
    letI := ArcGroup.reductionAction k H Y
    γ • y = y := by
  change ArcGroup.reduction k H γ • y = y
  rw [MonoidHom.mem_ker.mp hγ, one_smul]

end Arc

/-- Degenerate case: for the trivial group scheme `G = Spec k` (`H = k`), every arc acts trivially
(`G(O) = G(k[[t]])` is itself trivial).
Catalogue: rt-con-g-equivariance-p-orb-orb-via-quotient-g-g. -/
theorem reductionAction_trivialGroup (k Y : Type*) [CommRing k]
    [MulAction (HopfAlgebra.Points k k k) Y] (γ : ArcGroup k k k) (y : Y) :
    letI := ArcGroup.reductionAction k k Y
    γ • y = y := by
  have h : γ = 1 := Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))
  rw [h, one_smul]

section Grading

open DirectSum

variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] (n : ℤ)

/-- `R[ε]` graded with `R` in degree `0` and `Rε` in degree `n`. -/
def sqZeroGrading (i : ℤ) : Submodule k (DualNumber R) where
  carrier := {x | (i = 0 ∨ x.fst = 0) ∧ (i = n ∨ x.snd = 0)}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by rcases ha1 with h | h <;> rcases hb1 with h' | h' <;> simp_all,
      by rcases ha2 with h | h <;> rcases hb2 with h' | h' <;> simp_all⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by rcases h1 with h | h <;> simp_all, by rcases h2 with h | h <;> simp_all⟩

variable {k R n}

theorem mem_sqZeroGrading {i : ℤ} {x : DualNumber R} :
    x ∈ sqZeroGrading k R n i ↔ (i = 0 ∨ x.fst = 0) ∧ (i = n ∨ x.snd = 0) := Iff.rfl

instance : SetLike.GradedMonoid (sqZeroGrading k R n) where
  one_mem := by simp [mem_sqZeroGrading]
  mul_mem := by
    rintro i j a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    simp only [mem_sqZeroGrading, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    constructor
    · rcases ha1 with rfl | h <;> rcases hb1 with rfl | h' <;> simp_all
    · by_cases hij : i + j = n
      · exact Or.inl hij
      right
      rcases ha1 with rfl | h1 <;> rcases hb1 with rfl | h1' <;>
        rcases ha2 with h2 | h2 <;> rcases hb2 with h2' | h2' <;> simp_all

variable [NeZero n]

/-- The decomposition `x = x.fst + x.snd ε`. -/
noncomputable def sqZeroDecompose : DualNumber R →ₗ[k] ⨁ i, sqZeroGrading k R n i :=
  lof k ℤ (fun i => sqZeroGrading k R n i) 0 ∘ₗ
      { toFun := fun x => ⟨TrivSqZeroExt.inl x.fst, by simp [mem_sqZeroGrading, eq_comm]⟩
        map_add' := fun x y => Subtype.ext (by ext <;> simp)
        map_smul' := fun c x => Subtype.ext (by ext <;> simp) } +
    lof k ℤ (fun i => sqZeroGrading k R n i) n ∘ₗ
      { toFun := fun x => ⟨TrivSqZeroExt.inr x.snd, by simp [mem_sqZeroGrading]⟩
        map_add' := fun x y => Subtype.ext (by ext <;> simp)
        map_smul' := fun c x => Subtype.ext (by ext <;> simp) }

noncomputable instance : DirectSum.Decomposition (sqZeroGrading k R n) :=
  .ofLinearMap _ sqZeroDecompose
    (LinearMap.ext fun x => by ext <;> simp [sqZeroDecompose])
    (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun y => by
      obtain ⟨hy1, hy2⟩ := y.2
      have hn : n ≠ 0 := NeZero.ne n
      have h0 : ∀ j h, (⟨0, h⟩ : sqZeroGrading k R n j) = 0 := fun _ _ => rfl
      by_cases hi0 : i = 0
      · subst hi0
        have hs : (y : DualNumber R).snd = 0 := hy2.resolve_left (Ne.symm hn)
        simp only [sqZeroDecompose, LinearMap.comp_apply, coeLinearMap_lof, LinearMap.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk, hs, TrivSqZeroExt.inr_zero, h0, map_zero, add_zero,
          LinearMap.id_apply]
        congr 1
        exact Subtype.ext (TrivSqZeroExt.ext rfl (by simp [hs]))
      by_cases hin : i = n
      · subst hin
        have hf : (y : DualNumber R).fst = 0 := hy1.resolve_left hi0
        simp only [sqZeroDecompose, LinearMap.comp_apply, coeLinearMap_lof, LinearMap.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk, hf, TrivSqZeroExt.inl_zero, h0, map_zero, zero_add,
          LinearMap.id_apply]
        congr 1
        exact Subtype.ext (TrivSqZeroExt.ext (by simp [hf]) (by simp))
      · have : y = 0 := Subtype.ext (TrivSqZeroExt.ext (by simpa [hi0] using hy1)
          (by simpa [hin] using hy2))
        rw [this, map_zero, map_zero])

noncomputable instance : GradedAlgebra (sqZeroGrading k R n) where

instance : NeZero (-1 : ℤ) := ⟨by decide⟩

end Grading

section BRST

variable {k A B C : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C]
  [Algebra k C] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B}
  [GradedAlgebra ℬ] {𝒞 : ℤ → Submodule k C} [GradedAlgebra 𝒞] (D : DGAlgebra k A 𝒜)

/-- Exact cocycles have zero class in `H·A`.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem class_d_eq_zero (x : A) :
    RingCon.mkₐ k D.cohomologyCon ⟨D.d x, D.d_d x⟩ = 0 := by
  rw [← map_zero (RingCon.mkₐ k D.cohomologyCon)]
  exact (RingCon.eq _).mpr ⟨x, by simp⟩

/-- `A` with `d = 0`, `σ = id`, for a grading without odd-degree elements. -/
def zeroDG (h : ∀ i, Odd i → ∀ a ∈ 𝒜 i, a = 0) : DGAlgebra k A 𝒜 where
  parity := AlgEquiv.refl
  parity_mem i a ha := by
    split_ifs with hi
    · rfl
    · rw [h i (Int.not_even_iff_odd.mp hi) a ha, neg_zero]; rfl
  parity_parity _ := rfl
  d := 0
  d_mem _ _ _ := zero_mem _
  d_d _ := rfl
  d_parity _ := by simp
  leibniz _ _ := by simp

/-- With `d = 0`, `σ = id`, `H·A = A`: distinct elements have distinct classes.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem class_injective_of_d_zero (h : ∀ i, Odd i → ∀ a ∈ 𝒜 i, a = 0) :
    Function.Injective (RingCon.mkₐ k (zeroDG h).cohomologyCon) := by
  intro z w hzw
  obtain ⟨x, hx⟩ := (RingCon.eq (a := z) (b := w) (zeroDG h).cohomologyCon).mp hzw
  have h0 : (z : A) - w = 0 := hx.symm
  exact Subtype.ext (sub_eq_zero.mp h0)

/-- The identity morphism of graded DG algebras. -/
def homId : D.Hom D := ⟨AlgHom.id k A, fun _ => rfl, fun _ _ ha => ha⟩

/-- The composite of morphisms of graded DG algebras. -/
def homComp {D' : DGAlgebra k B ℬ} {D'' : DGAlgebra k C 𝒞} (g : D'.Hom D'') (f : D.Hom D') :
    D.Hom D'' :=
  ⟨g.toAlgHom.comp f.toAlgHom, fun a => by simp [f.map_d, g.map_d],
    fun i _ ha => g.map_mem i (f.map_mem i ha)⟩

/-- `cohomologyMap f` sends the class of a cocycle `z` to the class of `f z`.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem cohomologyMap_mk {D' : DGAlgebra k B ℬ} (f : D.Hom D') (z : D.cocycles) :
    D.cohomologyMap f (RingCon.mkₐ k D.cohomologyCon z) =
      RingCon.mkₐ k D'.cohomologyCon ⟨f.toAlgHom z, by
        change D'.d (f.toAlgHom z) = 0; rw [← f.map_d, show D.d (z : A) = 0 from z.2, map_zero]⟩ :=
  rfl

/-- The class of a cocycle of degree `i` lies in `HⁱA`: fails if `cohomologyPiece` is shifted in
degree (e.g. built from `𝒜 (i + 1)`).
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem mk_mem_cohomologyPiece (i : ℤ) (z : D.cocycles) (hz : (z : A) ∈ 𝒜 i) :
    RingCon.mkₐ k D.cohomologyCon z ∈ D.cohomologyPiece i :=
  ⟨z, hz, rfl⟩

/-- Functoriality: the identity induces the identity on `H·A`.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem cohomologyMap_id : D.cohomologyMap (homId D) = AlgHom.id k D.cohomology := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := RingCon.mk'_surjective D.cohomologyCon x
  rfl

/-- Functoriality: a composite induces the composite on cohomology.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem cohomologyMap_comp {D' : DGAlgebra k B ℬ} {D'' : DGAlgebra k C 𝒞} (g : D'.Hom D'')
    (f : D.Hom D') :
    D.cohomologyMap (homComp D g f) = (D'.cohomologyMap g).comp (D.cohomologyMap f) := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := RingCon.mk'_surjective D.cohomologyCon x
  rfl

/-- (367) is graded: `cohomologyMap f` sends `HⁱA` into `HⁱB`.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem cohomologyMap_mem_cohomologyPiece {D' : DGAlgebra k B ℬ} (f : D.Hom D') (i : ℤ)
    {x : D.cohomology} (hx : x ∈ D.cohomologyPiece i) :
    D.cohomologyMap f x ∈ D'.cohomologyPiece i := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨_, f.map_mem i hz, (cohomologyMap_mk D f z).symm⟩

/-- (368): a degree-`0` cocycle (e.g. an element of `z ⊂ R^n ⊂ C⁰(n,R)`) is sent by the class map
followed by `cohomologyMap f` into `H⁰B`.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem cohomologyMap_mk_mem_cohomologyZero {D' : DGAlgebra k B ℬ} (f : D.Hom D')
    (z : D.cocycles) (hz : (z : A) ∈ 𝒜 0) :
    D.cohomologyMap f (RingCon.mkₐ k D.cohomologyCon z) ∈ D'.cohomologyZero :=
  cohomologyMap_mem_cohomologyPiece D f 0 ⟨z, hz, rfl⟩

/-- `ℚ[ε]` (`ε` in degree `−1`) with `dε = 1`, `σ(ε) = −ε` is a graded DG algebra, and it is
acyclic: `1 = 0` in `H·`.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem dualNumber_acyclic :
    ∃ D : DGAlgebra ℚ (DualNumber ℚ) (sqZeroGrading ℚ ℚ (-1)),
      D.d DualNumber.eps = 1 ∧ (1 : D.cohomology) = 0 := by
  let σ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ :=
    { toFun := fun x => TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd
      invFun := fun x => TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp
      map_mul' := fun x y => by ext <;> simp [TrivSqZeroExt.snd_mul]; ring
      map_add' := fun x y => by ext <;> simp; ring
      commutes' := fun r => by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl] }
  let dd : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ :=
    { toFun := fun x => TrivSqZeroExt.inl x.snd
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
  refine ⟨{ parity := σ
            parity_mem := fun i x ⟨h1, h2⟩ => by
              rcases h1 with rfl | h1
              · have hs : x.snd = 0 := h2.resolve_left (by decide)
                rw [if_pos ⟨0, rfl⟩]
                ext <;> simp [σ, hs]
              · rcases h2 with rfl | h2
                · simp only [show ¬ Even (-1 : ℤ) by decide, if_false]
                  ext <;> simp [σ, h1]
                · have hx : x = 0 := by ext <;> simp [h1, h2]
                  subst hx; split_ifs <;> simp [σ]
            parity_parity := fun x => by ext <;> simp [σ]
            d := dd
            d_mem := fun i x ⟨h1, h2⟩ => by
              refine ⟨?_, Or.inr (by simp [dd])⟩
              rcases h2 with rfl | h2
              · exact Or.inl (by norm_num)
              · exact Or.inr (by simp [dd, h2])
            d_d := fun x => by ext <;> simp [dd]
            d_parity := fun x => by ext <;> simp [σ, dd]
            leibniz := fun x y => by ext <;> simp [σ, dd, TrivSqZeroExt.snd_mul]; ring },
    by ext <;> simp [dd], ?_⟩
  exact (RingCon.eq _).mpr ⟨DualNumber.eps, by ext <;> simp [dd]⟩

/-- The de Rham complex of the affine line, `Ω•(𝔸¹) = ℚ[x] ⊕ ℚ[x]·dx = ℚ[x][ε]` (`ε = dx` in
degree `1`, `ε² = 0`): `d(f + g dx) = f' dx`, parity `σ(f + g dx) = f − g dx`. -/
noncomputable def deRhamLine :
    DGAlgebra ℚ (DualNumber (Polynomial ℚ)) (sqZeroGrading ℚ (Polynomial ℚ) 1) where
  parity :=
    { toFun := fun x => TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd
      invFun := fun x => TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp
      map_mul' := fun x y => by ext <;> simp [TrivSqZeroExt.snd_mul]; ring
      map_add' := fun x y => by ext <;> simp; ring
      commutes' := fun r => by
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl'] }
  parity_mem i x := fun ⟨h1, h2⟩ => by
    rcases h1 with rfl | h1
    · have hs : x.snd = 0 := h2.resolve_left (by decide)
      rw [if_pos ⟨0, rfl⟩]
      ext <;> simp [hs]
    · rcases h2 with rfl | h2
      · simp only [Int.not_even_one, if_false]
        ext <;> simp [h1]
      · have hx : x = 0 := by ext <;> simp [h1, h2]
        subst hx; split_ifs <;> simp
  parity_parity x := by ext <;> simp
  d :=
    { toFun := fun x => TrivSqZeroExt.inr (Polynomial.derivative x.fst)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
  d_mem i x := fun ⟨h1, h2⟩ => by
    refine ⟨Or.inr (by simp), ?_⟩
    rcases h1 with rfl | h1
    · exact Or.inl (by norm_num)
    · exact Or.inr (by simp [h1])
  d_d x := by ext <;> simp
  d_parity x := by ext <;> simp
  leibniz x y := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.snd_mul, Polynomial.derivative_mul]
    ring

/-- `d x = dx`: the de Rham model has a non-zero differential. -/
theorem deRhamLine_d_X :
    deRhamLine.d (TrivSqZeroExt.inl Polynomial.X) = DualNumber.eps := by
  ext <;> simp [deRhamLine]

/-- `x` is not closed on the de Rham line (`dx ≠ 0`): fails if `cocycles` is all of `A` rather
than `ker d`.
Catalogue: rt-con-cohomology-morphisms-induced-brst-sub-dg-algebra. -/
theorem deRhamLine_X_not_mem_cocycles :
    (TrivSqZeroExt.inl Polynomial.X : DualNumber (Polynomial ℚ)) ∉ deRhamLine.cocycles := by
  intro h
  have h' : deRhamLine.d (TrivSqZeroExt.inl Polynomial.X) = 0 := h
  rw [deRhamLine_d_X] at h'
  have h'' := congrArg TrivSqZeroExt.snd h'
  simp at h''

/-- Pull-back of forms `g + h dx ↦ g(p) + h(p) p' dx` along `p : 𝔸¹ → 𝔸¹`. -/
noncomputable def deRhamPullbackAlgHom (p : Polynomial ℚ) :
    DualNumber (Polynomial ℚ) →ₐ[ℚ] DualNumber (Polynomial ℚ) where
  toFun x := TrivSqZeroExt.inl (x.fst.comp p) +
    TrivSqZeroExt.inr (x.snd.comp p * Polynomial.derivative p)
  map_one' := by ext <;> simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.snd_mul, Polynomial.mul_comp]
    ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Polynomial.add_comp, add_mul]
  commutes' r := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

/-- The pull-back along `p` is a morphism of the de Rham DG algebra (chain rule). -/
noncomputable def deRhamPullback (p : Polynomial ℚ) : deRhamLine.Hom deRhamLine where
  toAlgHom := deRhamPullbackAlgHom p
  map_d x := by
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp [deRhamPullbackAlgHom, deRhamLine, Polynomial.derivative_comp]
    ring
  map_mem i x := fun ⟨h1, h2⟩ => by
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [deRhamPullbackAlgHom, h])
    · rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [deRhamPullbackAlgHom, h])

/-- The pull-back of forms along the squaring map `x ↦ x²` of the affine line, a morphism of
graded DG algebras `Ω•(𝔸¹) → Ω•(𝔸¹)`, inducing (367) on de Rham cohomology. -/
noncomputable def deRhamSquare : deRhamLine.Hom deRhamLine :=
  deRhamPullback (Polynomial.X ^ 2)

/-- `deRhamSquare` sends `dx` to `d(x²) = 2x dx`: it is not the identity. -/
theorem deRhamSquare_eps :
    deRhamSquare.toAlgHom DualNumber.eps =
      TrivSqZeroExt.inr (2 * Polynomial.X : Polynomial ℚ) := by
  change TrivSqZeroExt.inl ((0 : Polynomial ℚ).comp _) + TrivSqZeroExt.inr
    ((1 : Polynomial ℚ).comp _ * Polynomial.derivative (Polynomial.X ^ 2)) = _
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp; norm_num

end BRST

section Affine

open DelignePicardCategory

variable {K₁ : Type} [CommGroup K₁]

/-- The value of `f ⊗ g` in `P(K•)` is the product. -/
theorem tensorHom_val {K₀ : Type} [CommGroup K₀] {d : K₁ →* K₀}
    {a a' b b' : DelignePicardCategory d} (f : a ⟶ a') (g : b ⟶ b') :
    ((f ⊗ₘ g : _ ⟶ _) : {κ : K₁ // d κ * (a ⊗ b).as = (a' ⊗ b').as}).1 =
      (f : {κ : K₁ // d κ * a.as = a'.as}).1 * (g : {κ : K₁ // d κ * b.as = b'.as}).1 := rfl

/-- The identity Picard functor. -/
def idPicard (A : Type) [Category A] [MonoidalCategory A] [SymmetricCategory A] :
    PicardFunctor A A where
  toFunctor := 𝟭 A
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := by simp
  μIso_hom_natural_right _ _ := by simp
  associativity _ _ _ := by simp
  braided _ _ := by simp

/-- The one-point torsor over the one-object `P(K₁ → 1)` (automorphisms `K₁`). -/
def pointTorsor (K₁ : Type) [CommGroup K₁] :
    PicardTorsor (DelignePicardCategory (1 : K₁ →* Unit)) Unit where
  nonempty := ⟨()⟩
  act _ _ := ()
  diff _ _ := ⟨()⟩
  diffAct _ _ := Iso.refl _
  cocycle _ _ _ := Iso.refl _
  unit _ := Iso.refl _
  cocycle_assoc _ _ _ _ := hom_ext (by simp; rfl)
  unit_left _ _ := hom_ext (by simp; rfl)
  unit_right _ _ := hom_ext (by simp; rfl)

/-- The cocycle law forces `Φ(c)/Φ(c) ≅ F(c/c)` to be the identity (the unit law follows):
for `F = id` on `P(K₁ → 1)`, `ν_{cc} = 1`.
Catalogue: rt-def-f-affine-functor. -/
theorem affineFunctor_diffIso_self {K₁ : Type} [CommGroup K₁]
    (Φ : PicardTorsor.AffineFunctor (idPicard _) (pointTorsor K₁) (pointTorsor K₁)) (c : Unit) :
    (Φ.diffIso c c).hom = 𝟙 _ := by
  have h := Φ.cocycle c c c
  simp only [idPicard, pointTorsor, Iso.refl_hom, Category.id_comp, Functor.id_map,
    Category.comp_id] at h
  have h' := congrArg (fun f : (⟨()⟩ : DelignePicardCategory (1 : K₁ →* Unit)) ⟶ ⟨()⟩ =>
    (f : {κ : K₁ // (1 : K₁ →* Unit) κ * () = ()}).1) h
  simp only [tensorHom_val] at h'
  exact hom_ext (by simpa using h')

variable {K₀ K₀' : Type} [CommGroup K₀] [CommGroup K₀']

/-- The regular torsor `K₀` over `P(1 → K₀)`, `c₂/c₁ = c₂ c₁⁻¹`. -/
def regTorsor (K₀ : Type) [CommGroup K₀] :
    PicardTorsor (DelignePicardCategory (1 : Unit →* K₀)) K₀ where
  nonempty := ⟨1⟩
  act a c := a.as * c
  diff c₁ c₂ := ⟨c₂ * c₁⁻¹⟩
  diffAct a c := eqToIso (DelignePicardCategory.ext (mul_inv_cancel_right a.as c))
  cocycle c₁ c₂ c₃ := eqToIso (DelignePicardCategory.ext
    (show c₃ * c₂⁻¹ * (c₂ * c₁⁻¹) = c₃ * c₁⁻¹ by rw [mul_assoc, inv_mul_cancel_left]))
  unit c := eqToIso (DelignePicardCategory.ext (mul_inv_cancel c).symm)
  cocycle_assoc _ _ _ _ := hom_ext (Subsingleton.elim _ _)
  unit_left _ _ := hom_ext (Subsingleton.elim _ _)
  unit_right _ _ := hom_ext (Subsingleton.elim _ _)

/-- `f_* : P(1 → K₀) ⥤ P(1 → K₀')` for `f : K₀ → K₀'`. -/
def picardOfHom (f : K₀ →* K₀') :
    PicardFunctor (DelignePicardCategory (1 : Unit →* K₀))
      (DelignePicardCategory (1 : Unit →* K₀')) where
  obj a := ⟨f a.as⟩
  map {a b} φ := ⟨(), by
    have : a.as = b.as := (one_mul a.as).symm.trans φ.2
    simp [this]⟩
  map_id _ := hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := hom_ext (Subsingleton.elim _ _)
  μIso a b := eqToIso (DelignePicardCategory.ext (map_mul f a.as b.as).symm)
  μIso_hom_natural_left _ _ := hom_ext (Subsingleton.elim _ _)
  μIso_hom_natural_right _ _ := hom_ext (Subsingleton.elim _ _)
  associativity _ _ _ := hom_ext (Subsingleton.elim _ _)
  braided _ _ := hom_ext (Subsingleton.elim _ _)

/-- `f : K₀ → K₀'` is an `f_*`-affine functor between the regular torsors.
Catalogue: rt-def-f-affine-functor. -/
theorem exists_affineFunctor_ofHom (f : K₀ →* K₀') :
    ∃ Φ : PicardTorsor.AffineFunctor (picardOfHom f) (regTorsor K₀) (regTorsor K₀'),
      Φ.obj = f :=
  ⟨{ obj := f
     diffIso c c' := eqToIso (DelignePicardCategory.ext
       (show f c' * (f c)⁻¹ = f (c' * c⁻¹) by rw [map_mul, map_inv]))
     cocycle _ _ _ := hom_ext (Subsingleton.elim _ _) }, rfl⟩

/-- `f : K₀ → K₀'` as an `f_*`-affine functor between the regular torsors. -/
def affineFunctorOfHom (f : K₀ →* K₀') :
    PicardTorsor.AffineFunctor (picardOfHom f) (regTorsor K₀) (regTorsor K₀') where
  obj := f
  diffIso c c' := eqToIso (DelignePicardCategory.ext
    (show f c' * (f c)⁻¹ = f (c' * c⁻¹) by rw [map_mul, map_inv]))
  cocycle _ _ _ := hom_ext (Subsingleton.elim _ _)

/-- Reduction mod 2, `ℤ → ℤ/2`, as a `(mod 2)_*`-affine functor from the regular `ℤ`-torsor over
`P(1 → ℤ)` to the regular `ℤ/2`-torsor over `P(1 → ℤ/2)` (§3.4.6). -/
def affineFunctorModTwo :
    PicardTorsor.AffineFunctor
      (picardOfHom (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))))
      (regTorsor (Multiplicative ℤ)) (regTorsor (Multiplicative (ZMod 2))) :=
  affineFunctorOfHom _

/-- Every `f_*`-affine functor satisfies `Φ(c')Φ(c)⁻¹ = f(c')f(c)⁻¹`: it is `f` up to a
translation; a constant map is not `f_*`-affine unless `f = 1`.
Catalogue: rt-def-f-affine-functor. -/
theorem affineFunctor_obj_div (f : K₀ →* K₀')
    (Φ : PicardTorsor.AffineFunctor (picardOfHom f) (regTorsor K₀) (regTorsor K₀')) (c c' : K₀) :
    Φ.obj c' * (Φ.obj c)⁻¹ = f c' * (f c)⁻¹ := by
  have h : (1 : Unit →* K₀') (Φ.diffIso c c').hom.1 * (Φ.obj c' * (Φ.obj c)⁻¹) = f (c' * c⁻¹) :=
    (Φ.diffIso c c').hom.2
  simpa [map_mul, map_inv] using h

/-- The isomorphism `a ≅ b` of `P(K•)` with `κ = 1`, for `a = b` in `K⁰`. -/
def isoOfEq {d : K₁ →* K₀} {a b : DelignePicardCategory d} (h : a.as = b.as) : a ≅ b where
  hom := ⟨1, by rw [map_one, one_mul, h]⟩
  inv := ⟨1, by rw [map_one, one_mul, h]⟩
  hom_inv_id := hom_ext (mul_one 1)
  inv_hom_id := hom_ext (mul_one 1)

/-- The regular `K₀`-torsor over `P(K₁ → K₀)` for any `d`, `c₂/c₁ = c₂ c₁⁻¹`, with
constraints `κ = 1` (for `K₁ ≠ 1` its differences have non-trivial automorphisms `ker d`). -/
def regularTorsor (d : K₁ →* K₀) : PicardTorsor (DelignePicardCategory d) K₀ where
  nonempty := ⟨1⟩
  act a c := a.as * c
  diff c₁ c₂ := ⟨c₂ * c₁⁻¹⟩
  diffAct a c := isoOfEq (mul_inv_cancel_right a.as c)
  cocycle c₁ c₂ c₃ := isoOfEq
    (show c₃ * c₂⁻¹ * (c₂ * c₁⁻¹) = c₃ * c₁⁻¹ by rw [mul_assoc, inv_mul_cancel_left])
  unit c := isoOfEq (mul_inv_cancel c).symm
  cocycle_assoc _ _ _ _ := hom_ext (by
    change (1 : K₁) * 1 = 1 * 1 * 1
    rw [mul_one, mul_one])
  unit_left _ _ := hom_ext (by
    change (1 : K₁) * 1 = 1
    rw [mul_one])
  unit_right _ _ := hom_ext (by
    change (1 : K₁) * 1 = 1
    rw [mul_one])

/-- `ν_{cc'} = g(c') g(c)⁻¹ ∈ Aut(c'c⁻¹) = K₁` for `d = 1`. -/
def twistIso (g : K₀ → K₁) (c c' : K₀) :
    (⟨c' * c⁻¹⟩ : DelignePicardCategory (1 : K₁ →* K₀)) ≅ ⟨c' * c⁻¹⟩ where
  hom := ⟨g c' * (g c)⁻¹, by rw [MonoidHom.one_apply, one_mul]⟩
  inv := ⟨(g c' * (g c)⁻¹)⁻¹, by rw [MonoidHom.one_apply, one_mul]⟩
  hom_inv_id := hom_ext (inv_mul_cancel _)
  inv_hom_id := hom_ext (mul_inv_cancel _)

/-- Example (non-degenerate): the `id`-affine functor `Φ = id` of the regular `K₀`-torsor over
`P(K₁ → K₀)` with `d = 1` (so `Aut = K₁`), with `Φ(c')/Φ(c) ≅ c'/c` the automorphism
`g(c') g(c)⁻¹` for a function `g : K₀ → K₁`; the cocycle law holds because `g(c')g(c)⁻¹` is a
coboundary. -/
def affineFunctorTwist (g : K₀ → K₁) :
    PicardTorsor.AffineFunctor (idPicard _) (regularTorsor (1 : K₁ →* K₀))
      (regularTorsor (1 : K₁ →* K₀)) where
  obj := id
  diffIso c c' := twistIso g c c'
  cocycle c₁ c₂ c₃ := hom_ext (by
    change g c₃ * (g c₁)⁻¹ * 1 = 1 * 1 * (g c₃ * (g c₂)⁻¹ * (g c₂ * (g c₁)⁻¹))
    simp only [mul_one, one_mul, mul_assoc, inv_mul_cancel_left])

/-- Example: `affineFunctorTwist id` for `K₀ = K₁ = ℤ/2`: the identity of the regular
`ℤ/2`-torsor over `P(ℤ/2 → ℤ/2)` with `d = 1`, with `Φ(c')/Φ(c) ≅ c'/c` the automorphism `c'c⁻¹`. -/
def affineFunctorTwistZModTwo :
    PicardTorsor.AffineFunctor (idPicard _)
      (regularTorsor (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)))
      (regularTorsor (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2))) :=
  affineFunctorTwist id

/-- The model is not the identity: for `K₀ = K₁ = ℤ/2` and `g = id`, `Φ(t)/Φ(1) ≅ F(t/1)` is the
non-trivial automorphism `t` of `t` (`t` the generator).
Catalogue: rt-def-f-affine-functor. -/
theorem affineFunctorTwist_diffIso_ne_id :
    ((affineFunctorTwist (K₀ := Multiplicative (ZMod 2)) id).diffIso 1
      (Multiplicative.ofAdd 1)).hom ≠ 𝟙 _ := fun h => by
  have h' := congrArg (fun f : (⟨Multiplicative.ofAdd 1 * 1⁻¹⟩ :
    DelignePicardCategory (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2))) ⟶ _ =>
      (f : {κ : Multiplicative (ZMod 2) // _}).1) h
  exact absurd h' (by decide)

/-- The cocycle law is the `2`-cocycle identity `ν₁₃ = ν₂₃ ν₁₂` on the values of any
`id`-affine functor `Φ = id` between the regular torsors over `P(K₁ → K₀)`, `d = 1`.
Catalogue: rt-def-f-affine-functor. -/
theorem affineFunctor_diffIso_val_cocycle
    (Φ : PicardTorsor.AffineFunctor (idPicard _) (regularTorsor (1 : K₁ →* K₀))
      (regularTorsor (1 : K₁ →* K₀))) (c₁ c₂ c₃ : K₀) :
    ((Φ.diffIso c₁ c₃).hom : {_κ : K₁ // _}).1 =
      ((Φ.diffIso c₂ c₃).hom : {_κ : K₁ // _}).1 * ((Φ.diffIso c₁ c₂).hom : {_κ : K₁ // _}).1 := by
  have h := congrArg (fun f => (f : {_κ : K₁ // _}).1) (Φ.cocycle c₁ c₂ c₃)
  simpa [comp_val, tensorHom_val, idPicard, regularTorsor, isoOfEq] using h

end Affine

section VectorFields

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K] (D : Derivation k K K) (x : K)

/-- The vector fields `K·D` (BD's `𝔡 = K·∂_t`): the derivations `τ` with
`τ(a) = τ(x)·D(a)`, for a coordinate `x` with `D x = 1`. -/
def vectorFields (hx : D x = 1) : LieSubalgebra k (Derivation k K K) where
  carrier := {τ | ∀ a, τ a = τ x * D a}
  zero_mem' a := by simp
  add_mem' {τ σ} h h' a := by simp only [Derivation.coe_add, Pi.add_apply, h a, h' a]; ring
  smul_mem' r τ h a := by
    simp only [Derivation.coe_smul, Pi.smul_apply, h a, smul_mul_assoc]
  lie_mem' {τ σ} h h' a := by
    simp only [Derivation.commutator_apply]
    rw [h' a, h a, Derivation.leibniz, Derivation.leibniz, h (σ x), h (D a), h' (τ x),
      h' (D a), h' x, h x, Derivation.leibniz, Derivation.leibniz, hx]
    simp only [smul_eq_mul]
    ring

variable {D x} (hx : D x = 1)

/-- The Lie derivative of `1`-forms `g·dt` (identified with `g`) along `τ = f·D`:
`Lie_τ(g) = τ(g) + D(f)·g`. -/
def vectorFieldLie : vectorFields D x hx →ₗ⁅k⁆ Module.End k K where
  toFun τ :=
    (τ : Derivation k K K).toLinearMap + LinearMap.mulLeft k (D ((τ : Derivation k K K) x))
  map_add' τ σ := by
    ext g
    change ((τ : Derivation k K K) + σ) g + D (((τ : Derivation k K K) + σ) x) * g = _
    simp only [Derivation.coe_add, Pi.add_apply, map_add, LinearMap.add_apply,
      Derivation.coeFn_coe, LinearMap.mulLeft_apply]
    ring
  map_smul' r τ := by
    ext g
    change (r • (τ : Derivation k K K)) g + D ((r • (τ : Derivation k K K)) x) * g = _
    simp only [Derivation.coe_smul, Pi.smul_apply, Derivation.map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.mulLeft_apply, RingHom.id_apply, smul_add, smul_mul_assoc]
    rfl
  map_lie' {τ σ} := by
    ext g
    obtain ⟨τ, h⟩ := τ
    obtain ⟨σ, h'⟩ := σ
    obtain ⟨f, hf⟩ : ∃ f, τ x = f := ⟨_, rfl⟩
    obtain ⟨f', hf'⟩ : ∃ f', σ x = f' := ⟨_, rfl⟩
    have e : ∀ a, τ a = f * D a := fun a => hf ▸ h a
    have e' : ∀ a, σ a = f' * D a := fun a => hf' ▸ h' a
    simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, map_add, Derivation.coeFn_coe, LieSubalgebra.coe_bracket,
      Derivation.commutator_apply]
    simp only [e, e', Derivation.leibniz, map_sub, hx, smul_eq_mul, Derivation.map_one_eq_zero]
    ring

/-- `Lie_τ(dν) = d(τν)` — the Lie derivative along `τ = f·D` commutes with `d = D`. -/
theorem vectorFieldLie_map_d (τ : vectorFields D x hx) (a : K) :
    vectorFieldLie hx τ (D a) = D ((τ : Derivation k K K) a) := by
  obtain ⟨τ, h⟩ := τ
  change τ (D a) + D (τ x) * D a = D (τ a)
  rw [h (D a), h a, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The Lie derivative `Lie_τ(g dt) = (τ(g) + D(τ x)·g) dt` of `1`-forms (`ω_K = K·dt`
identified with `K`) along the vector fields `τ = τ(x)·D`, compatible with `d = D`. -/
def vectorFieldLieDerivative : D.LieDerivative (vectorFields D x hx) where
  toLieHom := vectorFieldLie hx
  leibniz τ a ν := by
    change (τ : Derivation k K K) (a * ν) + D ((τ : Derivation k K K) x) * (a * ν) =
      (τ : Derivation k K K) a * ν +
        a * ((τ : Derivation k K K) ν + D ((τ : Derivation k K K) x) * ν)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  map_d := vectorFieldLie_map_d hx

end VectorFields

section DiscLieDerivative

open PowerSeries

/-- The Lie derivative of `1`-forms on the formal disc `Spec ℚ[[t]]` (BD's `Lie_τ` on `ω_O`, with
`ω_O = O·dt` identified with `O = ℚ[[t]]` and `d = d/dt`), for `𝔡 = O·∂_t` the vector fields on
the disc: `Lie_{f∂_t}(g dt) = (f g' + f' g) dt`.
See more: beilinson-drinfeld-hitchin, Example 7.13.21.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
noncomputable def discLieDerivative :
    (derivative ℚ).LieDerivative
      (vectorFields (derivative ℚ) (X : ℚ⟦X⟧) (derivative_X (R := ℚ))) :=
  vectorFieldLieDerivative (derivative_X (R := ℚ))

/-- The Euler vector field `t∂_t` is a vector field on the disc. -/
theorem euler_mem : (X : ℚ⟦X⟧) • derivative ℚ ∈
    vectorFields (derivative ℚ) (X : ℚ⟦X⟧) (derivative_X (R := ℚ)) := fun a => by
  simp [Derivation.smul_apply, smul_eq_mul]

/-- `Lie_{t∂_t}(dt) = dt`: the model carries the divergence term (`t∂_t` kills the constant `1`,
its Lie derivative does not), so it is not the naive `Lie_τ = τ`.
Catalogue: rt-con-normaliser-l-e-d-lie-dual-e-torsor-connections-f-omega-k-1-2. -/
theorem discLieDerivative_euler_one :
    discLieDerivative.toLieHom ⟨_, euler_mem⟩ 1 = 1 := by
  change ((X : ℚ⟦X⟧) • derivative ℚ) 1 +
    derivative ℚ (((X : ℚ⟦X⟧) • derivative ℚ) X) * 1 = 1
  simp [Derivation.smul_apply]

end DiscLieDerivative

end HitchinQuantizationSanity

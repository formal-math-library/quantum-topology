import Canon.RingTheory.FormalGroup.FormalAModule.DieudonneManin
import Mathlib.Algebra.Module.RingHom
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open MvPowerSeries TensorProduct

namespace FormalAModule

variable {R : Type*} [CommRing R] {m : ℕ}

variable (R) in
/-- The Frobenius `ℱ(X) = X^q = (X_1^q, …, X_m^q)`, a homomorphism `Γ → σ*Γ` of formal `A`-modules
over an extension `l` of `k` with `σ(x) = x^q` (also `ℱ^n : σ^{*n}Γ → σ^{*n+1}Γ`).
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.1).
Catalogue: ht-con-frobenius-and-verschiebung-homomorphisms-of-a-formal-group. -/
def frobeniusSeries (q m : ℕ) : Fin m → MvPowerSeries (Fin m) R :=
  fun i ↦ X i ^ q

/-- The series `𝒱` with `f(X) = 𝒱(X^q)` when `f` is a power series in `X^q`: the coefficient of
`Xⁿ` in `𝒱` is the coefficient of `X^{qn}` in `f`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.1).
Catalogue: ht-con-frobenius-and-verschiebung-homomorphisms-of-a-formal-group. -/
def verschiebungSeries (q : ℕ) (f : MvPowerSeries (Fin m) R) : MvPowerSeries (Fin m) R :=
  fun n ↦ coeff (q • n) f

/-- The data `(B, σ)` behind the generalized Lubin–Tate construction: a local ring `B` over `A`
without `A`-torsion whose maximal ideal is `πB`, and an `A`-algebra endomorphism `σ` with
`σ(b) ≡ b^q mod πB`. In §30 the ring `A` is a discrete valuation ring with uniformizer `π`, and
its residue field has `q` elements. Neither is asked here. Without them the formal `A`-module of
(30.1.8) need not exist, for instance over `A = B = ℤ₂` with `π = 2` and `q = 3`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.7).
Catalogue: ht-con-setting-for-the-generalized-lubin-tate-construction-semiline. -/
structure LubinTateSetting (A : Type*) [CommRing A] (π : A) (q : ℕ) (B : Type*) [CommRing B]
    [Algebra A B] [IsLocalRing B] [Module.IsTorsionFree A B] where
  /-- The `A`-algebra endomorphism `σ`. -/ σ : B →ₐ[A] B
  /-- The maximal ideal of `B` is `πB`. -/
  maximalIdeal_eq : IsLocalRing.maximalIdeal B = Ideal.span {algebraMap A B π}
  /-- `σ(b) ≡ b^q mod πB`. -/
  sub_pow_mem (b : B) : σ b - b ^ q ∈ Ideal.span {algebraMap A B π}

variable {A B M : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] [CommRing B]
  [Algebra A B] [AddCommGroup M] [Module B M] {h : ℕ}

/-- The matrix `D(η)` of a σ-semilinear `η` in the basis `e`: entry `(i, j)` is the `i`-th
coordinate of `η(e_j)`, so the coordinates of `η(x)` are `D σ(x)`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.8).
Catalogue: ht-con-generalized-lubin-tate-formal-group. -/
def semilinearMatrix {σ : B →+* B} (e : Module.Basis (Fin h) B M) (η : M →ₛₗ[σ] M) :
    Matrix (Fin h) (Fin h) B :=
  .of fun i j ↦ e.repr (η (e j)) i

/-- The coefficients `a_k ∈ (B ⊗_A K)^{h×h}` of `g(X) = Σ_k a_k X^{q^k}`: `a_0 = 1`,
`a_{k+1} = π⁻¹ D σ(a_k)`, so `a_k = π^{-k} D σ(D) ⋯ σ^{k-1}(D)`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.8).
Catalogue: ht-con-generalized-lubin-tate-formal-group. -/
def lubinTateLogCoeff (π : A) (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    ℕ → Matrix (Fin h) (Fin h) (B ⊗[A] K)
  | 0 => 1
  | k + 1 => ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) • (D.map (· ⊗ₜ[A] (1 : K)) *
      (lubinTateLogCoeff π σ D k).map (Algebra.TensorProduct.map σ (AlgHom.id A K)))

/-- The logarithm `g(X) = Σ_k a_k X^{q^k}`, for `2 ≤ q` the solution of
`g(X) = X + π⁻¹ D σ_* g(X^q)`: its `i`-th component has coefficient `(a_k)_{ij}` at `X_j^{q^k}`
and `0` at every other monomial, `k = Nat.log q` of the exponent. For `q ≤ 1` it is `X`
(`Nat.log q _ = 0`), which solves no functional equation when `D ≠ 0`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.8).
Catalogue: ht-con-generalized-lubin-tate-formal-group. -/
def lubinTateLog (π : A) (q : ℕ) (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) (i : Fin h) :
    MvPowerSeries (Fin h) (B ⊗[A] K) := fun n ↦
  ∑ j, if n = Finsupp.single j (q ^ Nat.log q (n j)) then
    lubinTateLogCoeff K π σ D (Nat.log q (n j)) i j else 0

/-- The generalized Lubin–Tate formal `A`-module `G(M, η)` in the basis `e`: a formal `A`-module
over `B` with `A`-logarithm `g = g(M, η)`, i.e. `g(G(X, Y)) = g(X) + g(Y)` and
`g(ρ(a)(X)) = a g(X)` over `B ⊗_A K`, `K = Frac A`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.8).
Catalogue: ht-con-generalized-lubin-tate-formal-group. -/
structure GeneralizedLubinTate [IsDomain A] [IsFractionRing A K] {π : A} {q : ℕ} [IsLocalRing B]
    [Module.IsTorsionFree A B] (S : LubinTateSetting A π q B) (e : Module.Basis (Fin h) B M)
    (η : M →ₛₗ[(S.σ : B →+* B)] M) extends MvFormalAModule A B h where
  /-- `g(G(X, Y)) = g(X) + g(Y)`. -/
  log_law (i : Fin h) : (lubinTateLog K π q S.σ (semilinearMatrix e η) i).subst
      (fun j ↦ MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom (law.toFun j)) =
    (lubinTateLog K π q S.σ (semilinearMatrix e η) i).subst
        (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin h) (B ⊗[A] K))) +
      (lubinTateLog K π q S.σ (semilinearMatrix e η) i).subst
        (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin h) (B ⊗[A] K)))
  /-- `g(ρ(a)(X)) = a g(X)`. -/
  log_smul (a : A) (i : Fin h) : (lubinTateLog K π q S.σ (semilinearMatrix e η) i).subst
      (fun j ↦ MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom (smul a j)) =
    algebraMap A (B ⊗[A] K) a • lubinTateLog K π q S.σ (semilinearMatrix e η) i

variable {K} {π : A} {q : ℕ} [IsLocalRing B] [Module.IsTorsionFree A B]
  {S : LubinTateSetting A π q B} {e : Module.Basis (Fin h) B M} {η : M →ₛₗ[(S.σ : B →+* B)] M}

/-- The ghost components of a curve `γ` of `G(M, η)`: `g(γ(t)) = Σ_i x_i t^{q^i} + ⋯`, `x_i` the
coefficient of `t^{q^i}` in `g(γ(t))`, in coordinates `(B ⊗_A K)^h ≅ M ⊗_A K`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, unnumbered (30.1.15)-(30.1.16b).
Catalogue: ht-con-the-ghost-map-g-m-on-q-typical-curves-of-g-m. -/
def GeneralizedLubinTate.ghost [IsDomain A] [IsFractionRing A K]
    (G : GeneralizedLubinTate K S e η) (γ : G.law.Curve) : ℕ → Fin h → B ⊗[A] K :=
  fun i j ↦ PowerSeries.coeff (q ^ i) ((lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
    fun k ↦ PowerSeries.map Algebra.TensorProduct.includeLeftRingHom (γ.toFun k))

variable (K) in
/-- The prescribed ghost components `π^{-i} η^i(x)` of `β₀(x)`, in the coordinates of `e`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, unnumbered (30.1.17)-(30.1.19).
Catalogue: ht-con-canonical-map-m-cq-g-m-b. -/
def canonicalGhost (π : A) {σ : B →+* B} (e : Module.Basis (Fin h) B M) (η : M →ₛₗ[σ] M)
    (x : M) : ℕ → Fin h → B ⊗[A] K :=
  fun i j ↦ ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) ^ i * (e.repr (η^[i] x) j ⊗ₜ[A] (1 : K))

/-- The canonical map `β₀ : M → 𝒞_q(G(M, η); B)`, `x ↦ γ_x(t)`: the q-typical curve with
`g(γ_x(t)) = Σ_i π^{-i} η^i(x) t^{q^i}` (chosen; it exists and is unique by (30.1.16)).
See more: Hazewinkel, Formal Groups and Applications, §30.1, unnumbered (30.1.17)-(30.1.19).
Catalogue: ht-con-canonical-map-m-cq-g-m-b. -/
def GeneralizedLubinTate.canonicalCurve [IsDomain A] [IsFractionRing A K]
    (G : GeneralizedLubinTate K S e η) (hq : 2 ≤ q) (x : M) : G.law.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun γ ↦
    γ ∈ G.toMvFormalAModule.qTypicalCurves K π hq ∧ G.ghost γ = canonicalGhost K π e η x

variable (K) (S) (e) (η) in
/-- The Verschiebung `v(M, η)(X) : σ*G(M, η) → G(M, η)`, the lift to `B` of
`g⁻¹(D σ_* g(X))` over `B ⊗_A K`, `K = Frac A` (the map of (30.1.13) for `η : M^σ → M`,
`g(M^σ, η) = σ_* g`).
See more: Hazewinkel, Formal Groups and Applications, §30.1, unnumbered (30.1.24)-(30.1.25).
Catalogue: ht-con-induced-homomorphism-v-m-x-g-m-g-m. -/
def lubinTateVerschiebung [IsDomain A] [IsFractionRing A K] : Fin h → MvPowerSeries (Fin h) B :=
  Classical.epsilon fun v ↦ ∀ i, MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom (v i) =
    (compInv (lubinTateLog K π q S.σ (semilinearMatrix e η)) i).subst fun j ↦ ∑ k,
      (semilinearMatrix e η j k ⊗ₜ[A] (1 : K)) •
        MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id A K)).toRingHom
          (lubinTateLog K π q S.σ (semilinearMatrix e η) k)

/-- The twisted module `M^σ` for an automorphism `σ` of `B`: `M` with `b * m = σ⁻¹(b) m`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, unnumbered (30.1.22)-(30.1.23).
Catalogue: ht-con-twisted-module-m-and-the-formal-a-module-g-m. -/
def SemilinearTwist {B : Type*} [CommRing B] (_σ : B ≃+* B) (M : Type*) : Type _ := M

/-- The additive group of `M^σ` is that of `M`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, unnumbered (30.1.22)-(30.1.23).
Catalogue: ht-con-twisted-module-m-and-the-formal-a-module-g-m. -/
instance {σ : B ≃+* B} : AddCommGroup (SemilinearTwist σ M) := inferInstanceAs (AddCommGroup M)

/-- The `B`-module structure `b * m = σ⁻¹(b) m` on `M^σ`.
See more: Hazewinkel, Formal Groups and Applications, §30.1, unnumbered (30.1.22)-(30.1.23).
Catalogue: ht-con-twisted-module-m-and-the-formal-a-module-g-m. -/
instance {σ : B ≃+* B} : Module B (SemilinearTwist σ M) := Module.compHom M (σ.symm : B →+* B)

end FormalAModule

namespace MvFormalAModule

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ}

/-- The Verschiebung `𝒱(X)` of a formal `A`-module `Γ`: `[π]_Γ(X) = 𝒱(X^q)` (over a field `l ⊇ k`,
`𝒱 : σ*Γ → Γ` with `ℱ ∘ 𝒱 = [π]_{σ*Γ}`, `𝒱 ∘ ℱ = [π]_Γ`).
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.1).
Catalogue: ht-con-frobenius-and-verschiebung-homomorphisms-of-a-formal-group. -/
def verschiebung (Γ : MvFormalAModule A B m) (π : A) (q : ℕ) : Fin m → MvPowerSeries (Fin m) B :=
  fun i ↦ FormalAModule.verschiebungSeries q (Γ.smul π i)

end MvFormalAModule

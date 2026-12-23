import Canon.RingTheory.FormalGroup.FormalAModule.GeneralizedLubinTate
import Canon.RingTheory.FormalGroup.FormalAModule.InfiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.AdicCompletion.Basic

noncomputable section

open MvPowerSeries TensorProduct

namespace FormalAModule

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
  {π : A} {q : ℕ} [IsLocalRing B] [Module.IsTorsionFree A B]

/-- The setting of the lifting property (30.2.19): on top of `(B, σ, M, η)` of (30.1.7), `B` is
complete in the `πB`-adic topology, `σ` is an automorphism, and `ζ : M → M` is
`σ⁻¹`-semilinear (`ζ(σ(b) x) = b ζ(x)`) with `ηζ = ζη = π` and `ζ^r M ⊆ πM` for some `r`.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.1)-(30.3.3).
Catalogue: ht-con-quotient-of-a-lubin-tate-formal-a-module-by-an-additive-kern. -/
structure LubinTateLiftingSetting (S : LubinTateSetting A π q B)
    (η : M →ₛₗ[(S.σ : B →+* B)] M) where
  /-- `σ` is an automorphism of `B`. -/
  bijective_σ : Function.Bijective S.σ
  /-- `B` is adically complete with respect to the ideal `πB`. -/
  isAdicComplete : IsAdicComplete (Ideal.span {algebraMap A B π}) B
  /-- The endomorphism `ζ`. -/
  ζ : M →+ M
  /-- `ζ` is `σ⁻¹`-semilinear: `ζ(σ(b) x) = b ζ(x)`. -/
  map_σ_smul (b : B) (x : M) : ζ (S.σ b • x) = b • ζ x
  /-- `η ζ = π`. -/
  η_ζ (x : M) : η (ζ x) = algebraMap A B π • x
  /-- `ζ η = π`. -/
  ζ_η (x : M) : ζ (η x) = algebraMap A B π • x
  /-- `ζ^r M ⊆ πM` for some `r`. -/
  exists_iterate_mem : ∃ r : ℕ, ∀ x : M, ∃ z : M, ζ^[r] x = algebraMap A B π • z

variable {S : LubinTateSetting A π q B} {η : M →ₛₗ[(S.σ : B →+* B)] M}

/-- An additive kernel (30.3.1) for the setting `Z` of (30.2.19): a free submodule `N ⊆ M` with
`M/N` free and `N + πM = ζM`.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.1)-(30.3.3).
Catalogue: ht-con-quotient-of-a-lubin-tate-formal-a-module-by-an-additive-kern. -/
structure AdditiveKernel (Z : LubinTateLiftingSetting S η) where
  /-- The submodule `N`, the Lie algebra of the additive kernel `N⁺`. -/
  N : Submodule B M
  /-- `N` is free. -/
  free : Module.Free B N
  /-- `M / N` is free. -/
  free_quotient : Module.Free B (M ⧸ N)
  /-- `N + πM = ζM`. -/
  add_pi_eq_range_ζ (x : M) :
    (∃ n ∈ N, ∃ z : M, x = n + algebraMap A B π • z) ↔ ∃ z : M, x = Z.ζ z

variable {K : Type*} [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K] {h : ℕ}
  {e : Module.Basis (Fin h) B M} {Z : LubinTateLiftingSetting S η}

/-- The embedding `𝒞_q(N⁺; B) → 𝒞_q(G; B)` of (30.3.2), `G = G(M, η)` with `A`-logarithm `g`: the
q-typical curve `y(t) = Σ_i y_i t^{q^i}` of `N⁺` (`y_i ∈ N`) goes to the curve `g⁻¹(y(t))` of
`G`, i.e. the curve `γ` over `B` with `g(γ(t)) = Σ_i y_i t^{q^i}` over `B ⊗_A K` in the coordinates
of `e` (chosen; it exists by (30.2.23), and is unique since `B → B ⊗_A K` is injective). For
`y = (ζx, 0, 0, …)` it is `δ_{ζx}(t) = g⁻¹(ζxt)`.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.1)-(30.3.3).
Catalogue: ht-con-quotient-of-a-lubin-tate-formal-a-module-by-an-additive-kern. -/
def GeneralizedLubinTate.additiveKernelCurve (G : GeneralizedLubinTate K S e η)
    (N : AdditiveKernel Z) (y : ℕ → N.N) : G.law.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun γ ↦ ∀ j, (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
      (fun k ↦ PowerSeries.map Algebra.TensorProduct.includeLeftRingHom (γ.toFun k)) =
    PowerSeries.mk fun n ↦
      if q ^ Nat.log q n = n then e.repr (y (Nat.log q n)) j ⊗ₜ[A] (1 : K) else 0

/-- The curve `γ` of `G = G(M, η)` as a curve of `G` regarded as a formal `A`-module with index
set `Fin h`, whose curves `𝒞(G; B)` form an `A`-module: the same components `γ_i(t)` (compact
support is automatic for a finite index set).
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.1)-(30.3.3).
Catalogue: ht-con-quotient-of-a-lubin-tate-formal-a-module-by-an-additive-kern. -/
def GeneralizedLubinTate.curveTransport (G : GeneralizedLubinTate K S e η) (γ : G.law.Curve) :
    G.toMvFormalAModule.toInfiniteDimFormalAModule.Curve B :=
  ⟨γ.toFun, γ.constantCoeff_eq_zero, hasSubst_of_constantCoeff_zero γ.constantCoeff_eq_zero⟩

/-- `𝒞_q(G; B)` of (30.3.3) as an `A`-module: the `A`-submodule of `𝒞(G; B)` spanned by the
q-typical curves of `G = G(M, η)`, those with `e^q_G(γ) = γ` (they form one, (25.5.17)-(25.5.19)).
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.1)-(30.3.3).
Catalogue: ht-con-quotient-of-a-lubin-tate-formal-a-module-by-an-additive-kern. -/
def GeneralizedLubinTate.qTypicalSubmodule (G : GeneralizedLubinTate K S e η) (hq : 2 ≤ q) :
    Submodule A (G.toMvFormalAModule.toInfiniteDimFormalAModule.Curve B) :=
  Submodule.span A (G.curveTransport '' G.toMvFormalAModule.qTypicalCurves K π hq)

/-- The cokernel `R` of `𝒞_q(N⁺; B) → 𝒞_q(G; B)` in (30.3.3),
`0 → 𝒞_q(N⁺; B) → 𝒞_q(G; B) → R → 0`, as an `A`-module: the q-typical curves of `G = G(M, η)`
modulo the `A`-span of the curves `g⁻¹(y(t))`, `y(t)` a q-typical curve of `N⁺`.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.1)-(30.3.3).
Catalogue: ht-con-quotient-of-a-lubin-tate-formal-a-module-by-an-additive-kern. -/
abbrev GeneralizedLubinTate.AdditiveKernelQuotient (G : GeneralizedLubinTate K S e η)
    (N : AdditiveKernel Z) (hq : 2 ≤ q) : Type _ :=
  G.qTypicalSubmodule hq ⧸
    (Submodule.span A (Set.range fun y ↦ G.curveTransport (G.additiveKernelCurve N y))).comap
      (G.qTypicalSubmodule hq).subtype

/-- The quotient map `𝒞_q(G; B) → R` of (30.3.3), `0 → 𝒞_q(N⁺; B) → 𝒞_q(G; B) → R → 0`: a
q-typical curve `γ` of `G = G(M, η)` goes to its class `[γ]` modulo the image of `𝒞_q(N⁺; B)`;
an `A`-linear surjection.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.1)-(30.3.3).
Catalogue: ht-con-quotient-of-a-lubin-tate-formal-a-module-by-an-additive-kern. -/
def GeneralizedLubinTate.AdditiveKernelQuotient.mk (G : GeneralizedLubinTate K S e η)
    (N : AdditiveKernel Z) (hq : 2 ≤ q) :
    G.qTypicalSubmodule hq →ₗ[A] G.AdditiveKernelQuotient N hq :=
  Submodule.mkQ _

end FormalAModule

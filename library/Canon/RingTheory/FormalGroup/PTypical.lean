import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.Law
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

noncomputable section

open Finset

namespace MvPolynomial

/-- The coordinate projection `φ_n : R[V] → R`, the `R`-algebra map with `φ_n(V_n) = 1` and
`φ_n(V_i) = 0` for `i ≠ n`; the source's `φ_n : ℤ[V] → ℤ` is the case `R = ℤ`, `σ = ℕ+`.
See more: Hazewinkel, Formal Groups and Applications, Remark (3.3.11).
Catalogue: ht-not-coordinate-projection-ring-homomorphism-n-z-v-z. -/
def coordinateProjection (R : Type*) [CommRing R] {σ : Type*} [DecidableEq σ] (n : σ) :
    MvPolynomial σ R →ₐ[R] R :=
  aeval (Pi.single n 1)

end MvPolynomial

namespace FormalGroup

/-- Hazewinkel's `f_V(X)` for a prime `p`: the series `f_g(X)` over `K = ℚ[V] = ℚ[V₁, V₂, …]` for
`A = ℤ[V]`, `σ(Vᵢ) = Vᵢ^p`, `q = p`, `sᵢ = p⁻¹ Vᵢ` and `g(X) = X`, so that
`f_V(X) = X + Σ_{i ≥ 1} p⁻¹ Vᵢ σ^i_* f_V(X^{pⁱ}) = Σ_{n ≥ 0} aₙ(V) X^{pⁿ}` with `a₀(V) = 1`.
See more: Hazewinkel, Formal Groups and Applications, §2.3, Construction (2.3.5), eqns (2.3.6).
Catalogue: ht-con-the-power-series-f-v-x-and-f-v-t-x. -/
def hazewinkelLogV (p : ℕ) [Fact p.Prime] : PowerSeries (MvPolynomial ℕ+ ℚ) :=
  PowerSeries.functionalEquationSeries (MvPolynomial.expand p).toRingHom p
    (Fact.out : p.Prime).one_lt (fun i ↦ MvPolynomial.C (p : ℚ)⁻¹ * MvPolynomial.X i)
    (PowerSeries.X : PowerSeries ℤ)

/-- Hazewinkel's `f_{V,T}(X)` for a prime `p`: the series `f_ĝ(X)` over `K = ℚ[V;T]` for
`A = ℤ[V;T]`, `σ(Vᵢ) = Vᵢ^p`, `σ(Tᵢ) = Tᵢ^p`, `q = p`, `sᵢ = p⁻¹ Vᵢ` and
`ĝ(X) = X + Σ_{i ≥ 1} Tᵢ X^{pⁱ}`, with `Vᵢ = X (.inl i)` and `Tᵢ = X (.inr i)`.
See more: Hazewinkel, Formal Groups and Applications, §2.3, Construction (2.3.5), eqns (2.3.6).
Catalogue: ht-con-the-power-series-f-v-x-and-f-v-t-x. -/
def hazewinkelLogVT (p : ℕ) [Fact p.Prime] : PowerSeries (MvPolynomial (ℕ+ ⊕ ℕ+) ℚ) :=
  PowerSeries.functionalEquationSeries (MvPolynomial.expand p).toRingHom p
    (Fact.out : p.Prime).one_lt (fun i ↦ MvPolynomial.C (p : ℚ)⁻¹ * MvPolynomial.X (Sum.inl i))
    (PowerSeries.mk fun n ↦ (if n = 1 then 1 else 0) +
      ∑ i ∈ range n, if p ^ (i + 1) = n then MvPolynomial.X (Sum.inr i.succPNat) else 0 :
      PowerSeries (MvPolynomial (ℕ+ ⊕ ℕ+) ℚ))

/-- Hazewinkel's `α_{V,T}(X) = f_{V,T}⁻¹(f_V(X))` over `ℤ[V;T]`: the series without constant term
whose image over `ℚ[V;T]` satisfies `f_{V,T}(α(X)) = f_V(X)` (`f_V` with `Vᵢ ↦ X (.inl i)`). It
exists by the functional-equation lemma and is then unique; this chooses it.
See more: Hazewinkel, Formal Groups and Applications, (2.3.7)-(2.3.9).
Catalogue: ht-con-the-formal-group-laws-f-v-x-y-f-v-t-x-y-and-the-strict-isomo. -/
def hazewinkelAlpha (p : ℕ) [Fact p.Prime] : PowerSeries (MvPolynomial (ℕ+ ⊕ ℕ+) ℤ) :=
  Classical.epsilon fun a ↦ a.constantCoeff = 0 ∧
    (hazewinkelLogVT p).subst (PowerSeries.map (MvPolynomial.map (Int.castRingHom ℚ)) a) =
      PowerSeries.map (MvPolynomial.rename (R := ℚ) (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom
        (hazewinkelLogV p)

namespace FGL

/-- Hazewinkel's formal group law `F_V(X, Y) = f_V⁻¹(f_V(X) + f_V(Y))` over `ℤ[V]`: the law over
`ℤ[V]` whose image over `ℚ[V]` satisfies `f_V(F(X, Y)) = f_V(X) + f_V(Y)`. It exists by the
functional-equation lemma and is then unique (`ℤ[V] ⊂ ℚ[V]`, `f_V` invertible); this chooses it.
See more: Hazewinkel, Formal Groups and Applications, (2.3.7)-(2.3.9).
Catalogue: ht-con-the-formal-group-laws-f-v-x-y-f-v-t-x-y-and-the-strict-isomo. -/
def hazewinkelV (p : ℕ) [Fact p.Prime] : FGL (MvPolynomial ℕ+ ℤ) :=
  @Classical.epsilon _ ⟨⟨𝔾ₐ⟩⟩ fun F ↦
    (hazewinkelLogV p).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogV p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogV p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)

/-- Hazewinkel's formal group law `F_{V,T}(X, Y) = f_{V,T}⁻¹(f_{V,T}(X) + f_{V,T}(Y))` over
`ℤ[V;T]`: the law over `ℤ[V;T]` whose image over `ℚ[V;T]` satisfies
`f_{V,T}(F(X, Y)) = f_{V,T}(X) + f_{V,T}(Y)`. It exists by the functional-equation lemma and is
then unique; this chooses it.
See more: Hazewinkel, Formal Groups and Applications, (2.3.7)-(2.3.9).
Catalogue: ht-con-the-formal-group-laws-f-v-x-y-f-v-t-x-y-and-the-strict-isomo. -/
def hazewinkelVT (p : ℕ) [Fact p.Prime] : FGL (MvPolynomial (ℕ+ ⊕ ℕ+) ℤ) :=
  @Classical.epsilon _ ⟨⟨𝔾ₐ⟩⟩ fun F ↦
    (hazewinkelLogVT p).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogVT p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogVT p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)

variable {A : Type*} [CommRing A]

open scoped Classical in
/-- Goerss's series `f_n(x) = [1/n]_F(x +_F ζx +_F ⋯ +_F ζ^{n-1}x)` for a formal group law `F`
over `A`, over `A[ζ] = A[t]/(Φₙ(t))` with `ζ` the class of `t` (a primitive `n`-th root of unity
when `A ≠ 0` and `n` is a unit in `A`). `[1/n]_F` is the compositional inverse of
`[n]_F(x) = x +_F ⋯ +_F x`, which exists when its linear coefficient (`n`) is a unit; otherwise
(never for `A` over `ℤ_(p)`, `n` prime to `p`) the `F`-sum itself is returned.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Def. 2.40, part 1.
Catalogue: ht-def-p-typical-formal-group-law. -/
def typicalSeries (F : FGL A) (n : ℕ) : PowerSeries (AdjoinRoot (Polynomial.cyclotomic n A)) :=
  let F' := (baseChange (algebraMap A (AdjoinRoot (Polynomial.cyclotomic n A)))).obj F
  let pt (c : AdjoinRoot (Polynomial.cyclotomic n A)) : F'.toFormalGroup.Point Unit :=
    ⟨PowerSeries.C c * PowerSeries.X, PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)⟩
  let S : PowerSeries _ := (∑ i ∈ range n, pt (AdjoinRoot.root _ ^ i)).val
  let N : PowerSeries _ := (n • pt 1).val
  if h : IsUnit (PowerSeries.coeff 1 N) then
    (PowerSeries.substInvOfIsUnit N h).subst S else S

/-- A formal group law `F` over `A` is `p`-typical (Goerss) if `f_ℓ(x) = 0` for every prime
`ℓ ≠ p`, where `f_ℓ(x) = [1/ℓ]_F(x +_F ζx +_F ⋯ +_F ζ^{ℓ-1}x)` (`FGL.typicalSeries`). The source
takes `A` over `ℤ_(p)`; homomorphisms of `p`-typical laws are those of the underlying laws.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Def. 2.40, part 1.
Catalogue: ht-def-p-typical-formal-group-law. -/
def IsPTypical (p : ℕ) (F : FGL A) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → F.typicalSeries ℓ = 0

/-- A formal group law `F` over `A` is `p`-typical (Hazewinkel) if
there is a ring map `φ : ℤ[V] → A` with `φ_* F_V(X, Y) = F(X, Y)`.
See more: Hazewinkel, Formal Groups and Applications, Definition 15.2.1.
Catalogue: ht-def-p-typical-formal-group-law-2. -/
def IsHazewinkelPTypical (p : ℕ) [Fact p.Prime] (F : FGL A) : Prop :=
  ∃ φ : MvPolynomial ℕ+ ℤ →+* A, (baseChange φ).obj (hazewinkelV p) = F

end FGL

end FormalGroup

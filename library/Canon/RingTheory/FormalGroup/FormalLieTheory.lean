import Canon.RingTheory.FormalGroup.OneDimensional
import Canon.RingTheory.FormalGroup.FormalAModule.Twisted
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.PowerSeries.PiTopology

noncomputable section

open MvPowerSeries Matrix

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The structure constant `γⁱ_{jk}`: the coefficient of `X_j Y_k` in `F⁽ⁱ⁾(X, Y)`. The quadratic
part of `F⁽ⁱ⁾(X, Y)` is `Bⁱ(X, Y) = Σ_{j,k} γⁱ_{jk} X_j Y_k`.
See more: Hazewinkel, Formal Groups and Applications, §9.7, (9.7.1)-(9.7.3).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law. -/
def structureConstant (F : MvFormalGroup A n) (i j k : Fin n) : A :=
  coeff (Finsupp.single (0, j) 1 + Finsupp.single (1, k) 1) (F.toFun i)

/-- The Lie bracket of `L(F)` on `Aⁿ`, `[v, w]ᵢ = Σ_{j,k} (γⁱ_{jk} - γⁱ_{kj}) v_j w_k`. On the
canonical basis it is `[e_j, e_k] = Σᵢ γⁱ_{jk} eᵢ - Σᵢ γⁱ_{kj} eᵢ`.
See more: Hazewinkel, Formal Groups and Applications, §9.7, (9.7.1)-(9.7.3).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law. -/
def lieBracket (F : MvFormalGroup A n) : (Fin n → A) →ₗ[A] (Fin n → A) →ₗ[A] (Fin n → A) :=
  LinearMap.mk₂ A
    (fun v w i ↦ v ⬝ᵥ (Matrix.of (fun j k ↦ F.structureConstant i j k - F.structureConstant i k j)
      *ᵥ w))
    (fun _ _ _ ↦ funext fun _ ↦ add_dotProduct _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ by simp only [mulVec_add, dotProduct_add, Pi.add_apply])
    (fun _ _ _ ↦ funext fun _ ↦ by simp only [mulVec_smul, dotProduct_smul, Pi.smul_apply])

/-- The Lie algebra `L(F)` of the `n`-dimensional formal group law `F` over `A`: the free module
`Aⁿ` with canonical basis `e₁, …, eₙ` and the bracket `MvFormalGroup.lieBracket`.
See more: Hazewinkel, Formal Groups and Applications, §9.7, (9.7.1)-(9.7.3).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law. -/
def LieAlg (_F : MvFormalGroup A n) : Type _ := Fin n → A

/-- `L(F)` is an additive group, that of `Aⁿ`.
See more: Hazewinkel, Formal Groups and Applications, §9.7, (9.7.1)-(9.7.3).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law. -/
instance (F : MvFormalGroup A n) : AddCommGroup F.LieAlg :=
  inferInstanceAs (AddCommGroup (Fin n → A))

/-- `L(F)` is an `A`-module, the free module `Aⁿ`.
See more: Hazewinkel, Formal Groups and Applications, §9.7, (9.7.1)-(9.7.3).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law. -/
instance (F : MvFormalGroup A n) : Module A F.LieAlg := inferInstanceAs (Module A (Fin n → A))

/-- The bracket `⁅v, w⁆ = F.lieBracket v w` on `L(F)`.
See more: Hazewinkel, Formal Groups and Applications, §9.7, (9.7.1)-(9.7.3).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law. -/
instance (F : MvFormalGroup A n) : Bracket F.LieAlg F.LieAlg := ⟨fun v w ↦ F.lieBracket v w⟩

end MvFormalGroup

namespace FormalGroup

open PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R] [UniformSpace R] [IsLocalRing R]

/-- The translation `φ_y : R⟦X⟧ → R⟦X⟧`, `α(X) ↦ α(F(X, y))`, by a point `y ∈ F(𝔪_R)`. Here
`F(X, y)` is `F` evaluated at `(X, y)` in `R⟦X⟧` with the product topology, and then `α` is
evaluated at `F(X, y)`.
See more: Hazewinkel, Formal Groups and Applications, (35.2.6).
Catalogue: ht-con-translation-action-of-a-finite-subgroup-of-f-r-on-r-x. -/
def translate (F : FormalGroup R) (y : F.IdealPoint (IsLocalRing.maximalIdeal R))
    (α : PowerSeries R) : PowerSeries R :=
  PowerSeries.eval₂ PowerSeries.C
    (MvPowerSeries.eval₂ PowerSeries.C ![PowerSeries.X, PowerSeries.C y.val] F.toPowerSeries) α

/-- The invariants `Inv_N(R⟦X⟧) = {α | φ_y(α) = α for all y ∈ N}` of a set `N` of points of
`F(𝔪_R)` (in the source, a finite subgroup of `F(R)`) under the translations `φ_y`.
See more: Hazewinkel, Formal Groups and Applications, (35.2.6).
Catalogue: ht-con-translation-action-of-a-finite-subgroup-of-f-r-on-r-x. -/
def translationInvariants (F : FormalGroup R)
    (N : Set (F.IdealPoint (IsLocalRing.maximalIdeal R))) : Set (PowerSeries R) :=
  {α | ∀ y ∈ N, F.translate y α = α}

end FormalGroup

namespace MvFormalAModule

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ}
  (hq : 2 ≤ q) {B : Type*} [CommRing B] [Algebra A B] {m₀ m₁ : ℕ}

/-- For a homomorphism `α : F₀ → F₁` of formal `A`-modules, two `q`-typical curves `γ, γ'` of
`F₁` are related when `γ' = γ +_{F₁} α(δ)` for a `q`-typical curve `δ` of `F₀`.
See more: Hazewinkel, Formal Groups and Applications, (E.4.1)(f), unnumbered.
Catalogue: ht-con-covariant-dieudonn-theory-for-finite-local-group-schemes-ove. -/
def covariantDieudonneRel (M₀ : MvFormalAModule A B m₀) (M₁ : MvFormalAModule A B m₁)
    (α : MvFormalGroup.Hom M₀.law M₁.law) (γ γ' : M₁.qTypicalCurves K π hq) : Prop :=
  ∃ δ ∈ M₀.qTypicalCurves K π hq, (γ' : M₁.law.Curve).toFun =
    MvFormalGroup.subst₂ M₁.law.toFun (γ : M₁.law.Curve).toFun
      fun i ↦ ((α.toFun i).subst δ.toFun : PowerSeries B)

/-- Oort's covariant Dieudonné module `𝒟_Γ(N) = Coker(𝒟_Γ(F₀) → 𝒟_Γ(F₁))` of the kernel `N` of
`α : F₀ → F₁`. It is the quotient of the `q`-typical curves of `F₁` by the translations by
images under `α` of `q`-typical curves of `F₀`.
See more: Hazewinkel, Formal Groups and Applications, (E.4.1)(f), unnumbered.
Catalogue: ht-con-covariant-dieudonn-theory-for-finite-local-group-schemes-ove. -/
def CovariantDieudonne (M₀ : MvFormalAModule A B m₀) (M₁ : MvFormalAModule A B m₁)
    (α : MvFormalGroup.Hom M₀.law M₁.law) : Type _ :=
  Quot (covariantDieudonneRel K π hq M₀ M₁ α)

end MvFormalAModule

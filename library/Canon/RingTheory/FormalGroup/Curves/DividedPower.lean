import Canon.RingTheory.FormalGroup.Curves.Basic
import Canon.RingTheory.FormalGroup.CovariantBialgebra
import Canon.RingTheory.FormalGroup.LieAlgebra
import Canon.RingTheory.FormalGroup.FormalLieTheory
import Canon.Algebra.Lie.UniversalEnveloping
import Canon.Algebra.Lie.BakerCampbellHausdorff
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic

noncomputable section

open MvPowerSeries TensorProduct

namespace MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The exponent of the monomial `X^d Y^e` in `A⟦X, Y⟧`, `X_j = X (0, j)`, `Y_j = X (1, j)`.
See more: Hazewinkel, Formal Groups and Applications, (38.2.6), Left invariant endomorphisms.
Catalogue: ht-def-left-invariant-endomorphism-of-a-contravariant-bialgebra. -/
def prodExp (d e : Fin n →₀ ℕ) : Fin 2 × Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2

/-- The coefficient of `X^d` in `f ∈ A⟦X, Y⟧`, the series `Σ_e coeff_{X^d Y^e} f · Y^e` in `Y`.
See more: Hazewinkel, Formal Groups and Applications, (38.2.6), Left invariant endomorphisms.
Catalogue: ht-def-left-invariant-endomorphism-of-a-contravariant-bialgebra. -/
def coeffLeft (d : Fin n →₀ ℕ) :
    MvPowerSeries (Fin 2 × Fin n) A →ₗ[A] MvPowerSeries (Fin n) A :=
  (LinearMap.pi fun e ↦ coeff (prodExp d e) : _ →ₗ[A] ((Fin n →₀ ℕ) → A))

/-- The map `1 ⊗̂ σ` of `R(F) ⊗̂ R(F) = A⟦X, Y⟧` for `σ : A⟦X⟧ → A⟦X⟧`:
`Σ_d X^d g_d(Y) ↦ Σ_d X^d σ(g_d)(Y)`, i.e. `σ` applied to the right tensor factor.
See more: Hazewinkel, Formal Groups and Applications, (38.2.6), Left invariant endomorphisms.
Catalogue: ht-def-left-invariant-endomorphism-of-a-contravariant-bialgebra. -/
def completedLTensor (σ : MvPowerSeries (Fin n) A →ₗ[A] MvPowerSeries (Fin n) A) :
    MvPowerSeries (Fin 2 × Fin n) A →ₗ[A] MvPowerSeries (Fin 2 × Fin n) A :=
  (LinearMap.pi fun m ↦ coeff (Finsupp.equivFunOnFinite.symm fun i ↦ m (1, i)) ∘ₗ σ ∘ₗ
      coeffLeft (Finsupp.equivFunOnFinite.symm fun i ↦ m (0, i)) :
    _ →ₗ[A] ((Fin 2 × Fin n →₀ ℕ) → A))

variable {ι k : Type*} [CommRing k]

/-- A semiderivation of level `r` (Dieudonné) of `R = k⟦X_i⟧`: a `k`-linear `D : R → R` with
`D(xy) = D(x) y + x D(y)` for all `y ∈ R` and all `x ∈ k⟦X_i^{p^r}⟧`, the series in which every
exponent of every variable is divisible by `p^r`.
See more: Hazewinkel, Formal Groups and Applications, (38.2.14)-(38.2.15), Semiderivations.
Catalogue: ht-def-semiderivation-dieudonn. -/
def IsSemiderivation (p r : ℕ) (D : MvPowerSeries ι k →ₗ[k] MvPowerSeries ι k) : Prop :=
  ∀ x y : MvPowerSeries ι k, (∀ m, coeff m x ≠ 0 → ∀ i, p ^ r ∣ m i) →
    D (x * y) = D x * y + x * D y

end MvPowerSeries

namespace MvFormalGroup

open MvPowerSeries.WithPiTopology

variable {A : Type*} [CommRing A] [TopologicalSpace A] {n : ℕ}

/-- A continuous `A`-linear endomorphism `σ` of `R(F)` is left invariant if
`μ ∘ σ = (1 ⊗ σ) ∘ μ`.
See more: Hazewinkel, Formal Groups and Applications, (38.2.6), Left invariant endomorphisms.
Catalogue: ht-def-left-invariant-endomorphism-of-a-contravariant-bialgebra. -/
def IsLeftInvariant [DiscreteTopology A] (F : MvFormalGroup A n)
    (σ : MvPowerSeries (Fin n) A →L[A] MvPowerSeries (Fin n) A) : Prop :=
  ∀ f, F.contraComul (σ f) =
    completedLTensor (σ : MvPowerSeries (Fin n) A →ₗ[A] MvPowerSeries (Fin n) A) (F.contraComul f)

end MvFormalGroup

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (A L : Type*) [CommRing A] [LieRing L] [LieAlgebra A L]

/-- The dual algebra `R_g = Mod_A(Ug, A)` of `A`-linear functionals on `Ug`, with the convolution
product `f g = m_A ∘ (f ⊗ g) ∘ Δ` dual to the diagonal `Δ(x) = x ⊗ 1 + 1 ⊗ x` and the augmentation
as unit: Mathlib's `WithConv` carrier, a commutative `A`-algebra by `LinearMap.convCommRing` and
`LinearMap.convAlgebra` over the cocommutative bialgebra
`UniversalEnvelopingAlgebra.instBialgebra` / `instIsCocomm`.
See more: Hazewinkel, Formal Groups and Applications, §37.4.11, prose.
Catalogue: ht-def-dual-algebra-r-g-of-the-universal-enveloping-algebra. -/
abbrev DualAlgebra : Type _ := WithConv (Module.Dual A (UniversalEnvelopingAlgebra A L))

namespace DualAlgebra

/-- The comultiplication of `R_g`, dual to the product of `Ug`: `f ↦ (u ⊗ v ↦ f(u v))`.
See more: Hazewinkel, Formal Groups and Applications, §37.4.11, prose.
Catalogue: ht-def-dual-algebra-r-g-of-the-universal-enveloping-algebra. -/
def comul : DualAlgebra A L →ₗ[A] Module.Dual A (UniversalEnvelopingAlgebra A L ⊗[A]
    UniversalEnvelopingAlgebra A L) :=
  (LinearMap.mul' A (UniversalEnvelopingAlgebra A L)).dualMap ∘ₗ
    (WithConv.linearEquiv A (Module.Dual A (UniversalEnvelopingAlgebra A L))).toLinearMap

/-- The counit of `R_g`, dual to the unit of `Ug`: `f ↦ f 1`. It is the counit
`HopfAlgebra.dualCounit` (evaluation at `1`) of `Canon.RingTheory.HopfAlgebra.Drinfeld.Basic` on the
dual of the bialgebra `Ug`, which needs no finiteness.
See more: Hazewinkel, Formal Groups and Applications, §37.4.11, prose.
Catalogue: ht-def-dual-algebra-r-g-of-the-universal-enveloping-algebra. -/
abbrev counit : DualAlgebra A L →ₗ[A] A :=
  HopfAlgebra.dualCounit A (UniversalEnvelopingAlgebra A L)

end DualAlgebra

end UniversalEnvelopingAlgebra

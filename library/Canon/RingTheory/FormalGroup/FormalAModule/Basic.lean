import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.OneDimensional
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

universe u

/-- A (one-dimensional) formal `A`-module over an `A`-algebra `B`: a commutative formal group law
`F(X, Y)` over `B` with a ring homomorphism `ρ_F : A → End_B(F)`, `a ↦ [a]_F(X)`, whose leading
linear term is the structure map: `[a]_F(X) ≡ aX` modulo degree `2`. In `End_B(F)` the sum of
`α, β` is `F(α(X), β(X))` and the product is `α(β(X))`. This is the `m = 1` case of the source's
notion, the one HHR §11.2 defines and the one `π(F)` and Lubin–Tate theory below use; the
`m`-dimensional notion is `MvFormalAModule`, in
`Canon.RingTheory.FormalGroup.FormalAModule.Frobenius`.
See more: Hazewinkel, Formal Groups and Applications, §18.6, (18.6.1).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §11.2,
unnumbered.
Catalogue: ht-def-formal-a-module-2. -/
structure FormalAModule (A : Type*) [CommRing A] (B : Type*) [CommRing B] [Algebra A B] where
  /-- The underlying commutative formal group law `F(X, Y)`. -/
  law : FormalGroup.FGL B
  /-- The series `[a]_F(X) = ρ_F(a)(X)`. -/
  smul : A → PowerSeries B
  /-- `[a]_F(0) = 0`. -/
  constantCoeff_smul (a : A) : (smul a).constantCoeff = 0
  /-- `[a]_F ∈ End_B(F)`: `[a]_F(F(X, Y)) = F([a]_F(X), [a]_F(Y))`. -/
  smul_map_add (a : A) : (smul a).subst law.toFormalGroup.toPowerSeries =
    law.toFormalGroup.toPowerSeries.subst
      fun i ↦ (smul a).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)
  /-- `[a + b]_F(X) = F([a]_F(X), [b]_F(X))`. -/
  smul_add (a b : A) : smul (a + b) = law.toFormalGroup.toPowerSeries.subst ![smul a, smul b]
  /-- `[a b]_F(X) = [a]_F([b]_F(X))`. -/
  smul_mul (a b : A) : smul (a * b) = (smul a).subst (smul b)
  /-- `[1]_F(X) = X`. -/
  smul_one : smul 1 = PowerSeries.X
  /-- `[a]_F(X) ≡ aX` modulo degree `2`. -/
  coeff_one_smul (a : A) : PowerSeries.coeff 1 (smul a) = algebraMap A B a

namespace FormalAModule

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]

/-- A homomorphism `α : (F, ρ_F) → (G, ρ_G)` of formal `A`-modules over `B`: a homomorphism
`α(X)` of the formal group laws (`FormalGroup.Hom`: `α(0) = 0`, `α(F(X, Y)) = G(α(X), α(Y))`)
with `α([a]_F(X)) = [a]_G(α(X))` for all `a ∈ A`.
See more: Hazewinkel, Formal Groups and Applications, §18.6, (18.6.1).
Catalogue: ht-def-homomorphism-of-formal-a-modules. -/
@[ext]
structure Hom (M N : FormalAModule A B) extends
    FormalGroup.Hom M.law.toFormalGroup N.law.toFormalGroup where
  /-- `α([a]_F(X)) = [a]_G(α(X))`. -/
  map_smul (a : A) : toPowerSeries.subst (M.smul a) = (N.smul a).subst toPowerSeries

/-- `M` over the `A`-algebra `L` is a universal formal `A`-module: for every `A`-algebra `B` (in
the universe of `L`) and formal `A`-module `N` over `B` there is exactly one `A`-algebra map
`φ : L → B` with `φ_* M = N`, coefficientwise on `F(X, Y)` and on every `[a]_F(X)`. So `L = L_A`
represents `B ↦ {formal A-modules over B}`.
See more: Hazewinkel, Formal Groups and Applications, §18.6, (18.6.3).
Catalogue: ht-con-universal-formal-a-module. -/
def IsUniversal {L : Type u} [CommRing L] [Algebra A L] (M : FormalAModule A L) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra A B] (N : FormalAModule A B), ∃! φ : L →ₐ[A] B,
    M.law.toFormalGroup.map (φ : L →+* B) = N.law.toFormalGroup ∧
      ∀ a, PowerSeries.map (φ : L →+* B) (M.smul a) = N.smul a

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- `[ϖ]_F` lifts the Frobenius of the residue field: `[ϖ]_F(X) ≡ X^q` coefficientwise modulo the
maximal ideal `𝔪` of the local ring `R`, where `q = #(R/𝔪)` (`0` if infinite). For a formal
`R`-module of `R`-height `1`, in the setting of the source, the uniformizing element `π(F)` is
the unique such `ϖ`: the reduction of `[π(F)]_F` is the Frobenius `X^q`, i.e. the
characteristic polynomial is `x - π(F)`.
See more: Hazewinkel, Formal Groups and Applications, §25.3, (25.3.1).
Catalogue: ht-def-uniformizing-element-attached-to-a-height-one-formal-a-modul. -/
def IsFrobeniusLift (M : FormalAModule R R) (ϖ : R) : Prop :=
  ∀ n, PowerSeries.coeff n (M.smul ϖ) -
      PowerSeries.coeff n (PowerSeries.X ^ Nat.card (R ⧸ IsLocalRing.maximalIdeal R)) ∈
    IsLocalRing.maximalIdeal R

open Classical in
/-- The uniformizing element `π(F)` of a formal `R`-module `F` over `R`: the element `ϖ` with
`[ϖ]_F(X) ≡ X^q` modulo `𝔪` (`FormalAModule.IsFrobeniusLift`). Under the source's hypotheses
(complete discrete valuation ring, finite residue field, `R`-height `1`) this `ϖ` exists and is
unique. When no such `ϖ` exists (an infinite residue field, `R` a field, the additive formal
module) the value is decided to be `0`; otherwise it is a chosen one (lifts also exist outside
the source's situation, e.g. `p` for `𝔾̂_m` over `ℤ_(p)`, and are not unique when `⋂ 𝔪ⁿ ≠ 0`).
See more: Hazewinkel, Formal Groups and Applications, §25.3, (25.3.1).
Catalogue: ht-def-uniformizing-element-attached-to-a-height-one-formal-a-modul. -/
def uniformizer (M : FormalAModule R R) : R :=
  if h : ∃ ϖ, M.IsFrobeniusLift ϖ then h.choose else 0

end FormalAModule

/-- The set `ℰ_π` of Lubin–Tate power series attached to `ϖ`: the `e(X) ∈ A[[X]]` with
`e(X) ≡ ϖX` modulo degree `2` and `e(X) ≡ X^q` modulo `ϖ`, where `q = #(A/(ϖ))` (`0` if
infinite). In the source `A` is the ring of integers of a complete discretely valued field with
finite residue field `A/(ϖ)`, and `ϖ` is a uniformizer; e.g. `ϖX + X^q ∈ ℰ_π`.
See more: Hazewinkel, Formal Groups and Applications, §8.1, equation (8.1.1).
Catalogue: ht-def-lubin-tate-power-series. -/
def PowerSeries.lubinTateSeries {A : Type*} [CommRing A] (ϖ : A) : Set (PowerSeries A) :=
  {e | e.constantCoeff = 0 ∧ coeff 1 e = ϖ ∧
    ∀ n, coeff n e - coeff n (X ^ Nat.card (A ⧸ Ideal.span {ϖ})) ∈ Ideal.span {ϖ}}

/-- The set `E_{M,r}` of `m`-tuples `d(X)` of power series in `X = (X_1, …, X_m)` with
`d(X) ≡ MX` modulo degree `2` and `d_i(X) ≡ X_i^{q^r}` modulo `ϖ`, where `q = #(A/(ϖ))`. In the
source `ϖ` is a prime element of the ring of integers `A` of a complete discretely valued field,
and `ϖ⁻¹M` is invertible over `A` (a standing assumption, not needed to form the set).
See more: Hazewinkel, Formal Groups and Applications, §13.3, (13.3.2).
Catalogue: ht-def-the-set-e-m-r-of-m-tuples-of-power-series-congruent-to-frobe. -/
def MvPowerSeries.lubinTateTuples {A : Type*} [CommRing A] {m : ℕ} (ϖ : A)
    (M : Matrix (Fin m) (Fin m) A) (r : ℕ) : Set (Fin m → MvPowerSeries (Fin m) A) :=
  {d | ∀ i, (d i).constantCoeff = 0 ∧ (∀ j, coeff (Finsupp.single j 1) (d i) = M i j) ∧
    ∀ n, coeff n (d i) - coeff n (X i ^ Nat.card (A ⧸ Ideal.span {ϖ}) ^ r) ∈ Ideal.span {ϖ}}

/-- A Drinfeld module (elliptic module) over a field `K` of characteristic `p` over `A`: an
injective ring map `φ : A → K{τ}` into the twisted polynomials `∑ aᵢτⁱ` with `τx = x^p τ` (the
endomorphisms of `𝔾_a` over `K`, `τ` being `X ↦ X^p`), whose image is not contained in `K`, and
with constant terms `φ(a)₀ = a` in `K`. The source places further hypotheses on `A` in relation
to `p`, which are not recorded here; the code only asks that `A` be a commutative ring and `K`
an `A`-algebra of characteristic `p`.
See more: Hazewinkel, Formal Groups and Applications, §B.1.1, unnumbered (reporting Drinfel'd
[134]).
Catalogue: ht-def-drinfeld-module. -/
structure DrinfeldModule (A : Type*) [CommRing A] (K : Type*) [Field K] [Algebra A K] (p : ℕ)
    [Fact p.Prime] [CharP K p] where
  /-- The ring map `a ↦ φ_a` into `K{τ}` (Mathlib's `SkewPolynomial K`, twist `frobenius K p`). -/
  toRingHom : letI := MulSemiringAction.compHom K (powersHom (K →+* K) (frobenius K p))
    A →+* SkewPolynomial K
  /-- `φ` is an embedding. -/
  injective : Function.Injective toRingHom
  /-- The constant term of `φ_a` is the image of `a` in `K`. -/
  coeff_zero (a : A) : (toRingHom a).coeff 0 = algebraMap A K a
  /-- `φ` is nontrivial: some `φ_a` has a nonzero coefficient of `τⁿ`, `n ≠ 0`. -/
  nontrivial : ∃ a n, n ≠ 0 ∧ (toRingHom a).coeff n ≠ 0

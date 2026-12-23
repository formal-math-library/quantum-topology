import Canon.RingTheory.FormalGroup.Deformation
import Canon.RingTheory.FormalGroup.Logarithm
import Canon.RingTheory.FormalGroup.OneDimensional
import Canon.RingTheory.FormalGroup.PTypical
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order

noncomputable section

universe u

open IsLocalRing

namespace FormalGroup

variable {k : Type*} [Field k]

/-- The height `ht(α) ∈ ℕ ∪ {∞}` of a homomorphism `α` between formal group laws `F` and `G`
over a field `k` of characteristic `p`: the largest `r` such that `α(X) = β(X^{p^r})` for a
power series `β` (`PowerSeries.expand`), and `∞` for `α = 0`, where every `r` qualifies.
See more: Hazewinkel, Formal Groups and Applications, (18.3.2).
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.5, unnumbered.
Catalogue: ht-def-height-of-a-homomorphism-of-formal-group-laws. -/
def Hom.height {F G : FormalGroup k} (α : F.Hom G) (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ℕ∞ :=
  ⨆ (r : ℕ) (_ : ∃ β : PowerSeries k,
    α.toPowerSeries = PowerSeries.expand (p ^ r) (pow_ne_zero r hp.out.ne_zero) β), (r : ℕ∞)

/-- The height of a formal group law `F` over a field `k` of characteristic `p`:
`h` if the first nonzero coefficient of the `p`-series `[p]_F(X)` is in degree `p ^ h`, and `∞`
if `[p]_F(X) = 0`; defined as the largest `h` with `p ^ h ≤ ord [p]_F(X)`.
See more: Hazewinkel, Formal Groups and Applications, Remark (3.2.11).
See more: Hazewinkel, Formal Groups and Applications, (18.3.3).
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.5, unnumbered.
Catalogue: ht-def-height-of-a-formal-group-law-over-a-field-of-characteristic. -/
def height (F : FormalGroup k) (p : ℕ) [Fact p.Prime] [CharP k p] : ℕ∞ :=
  ⨆ (h : ℕ) (_ : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nSeries p).order), (h : ℕ∞)

/-- The groupoid of lifts of a formal group law `Γ` over the residue field `k = R/𝔪` of a complete
noetherian local ring `R`: a lift is a law `F` over `R` with `F̄ = Γ`; a morphism `F → G` is a
`⋆`-isomorphism, an isomorphism `α` with `α(X) ≡ X mod 𝔪`, and lifts are `⋆`-isomorphic when a
morphism exists. It is the fibre of Rezk's `Def_Γ(R)` over `i = id : R/𝔪 → R/𝔪`.
See more: Hazewinkel, Formal Groups and Applications, (18.5.14) Formal moduli.
Catalogue: ht-def-deformation-lift-of-a-formal-group-law. -/
abbrev Lift (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (Γ : FGL (ResidueField R)) : Type _ :=
  Def.Fiber Γ R (RingHom.id (ResidueField R))

/-- The Lubin–Tate logarithm `f(X) = X + ϖ⁻¹X^q + ϖ⁻²X^{q²} + ⋯` over a field `K`: the coefficient
of `Xⁿ` is `ϖ^{-i}` if `n = qⁱ` and `0` otherwise. For `q ≤ 1` (never the size of a residue
field) it is `f(X) = X`.
See more: Hazewinkel, Formal Groups and Applications, §1.6, (1.6.8).
Catalogue: ht-con-lubin-tate-formal-group-law-4. -/
def lubinTateLog {K : Type*} [Field K] (ϖ : K) (q : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ if q ^ Nat.log q n = n then ϖ⁻¹ ^ Nat.log q n else 0

/-- The Lubin–Tate formal group law `F(X, Y) = f⁻¹(f(X) + f(Y))` of a discrete valuation ring `A`
with residue field of `q` elements, fraction field `K` and uniformizer `π`, for
`f = lubinTateLog π q`: a law over `K` (`FGL.ofLogarithm`).
See more: Hazewinkel, Formal Groups and Applications, §1.6, (1.6.8).
Catalogue: ht-con-lubin-tate-formal-group-law-4. -/
def FGL.lubinTate (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (π : A)
    (_hπ : Irreducible π) : FGL K :=
  FGL.ofLogarithm (lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A)))
    (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lubinTateLog, PowerSeries.coeff_mk,
        Nat.log_zero_right, pow_zero, if_neg one_ne_zero])
    (by rw [lubinTateLog, PowerSeries.coeff_mk, Nat.log_one_right, pow_zero, pow_zero, if_pos rfl])

/-- The series `[a]_F(X) = f⁻¹(a f(X))`, `a ∈ A`, of the Lubin–Tate law
`F = FGL.lubinTate A K π hπ`, `f⁻¹` the compositional inverse of `f` (over `K`).
See more: Hazewinkel, Formal Groups and Applications, §1.6, (1.6.8).
Catalogue: ht-con-lubin-tate-formal-group-law-4. -/
def FGL.lubinTateSMul (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (π : A)
    (_hπ : Irreducible π) (a : A) : PowerSeries K :=
  have hu : IsUnit (PowerSeries.coeff 1
      (lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A)))) := by
    rw [lubinTateLog, PowerSeries.coeff_mk, Nat.log_one_right, pow_zero, pow_zero, if_pos rfl]
    exact isUnit_one
  (PowerSeries.substInvOfIsUnit _ hu).subst
    (PowerSeries.C (algebraMap A K a) * lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A)))

/-- `F_v(X, Y)`, for a prime `p`, a ring `B` and a sequence `v = (v₁, v₂, …)` in `B`: the formal
group law over `B` obtained from the universal `p`-typical formal group law `F_V(X, Y)` over
`ℤ[V]` (`FGL.hazewinkelV p`) by substituting `vᵢ` for `Vᵢ`, i.e. its base change along
`Vᵢ ↦ vᵢ`.
See more: Hazewinkel, Formal Groups and Applications, §22.1, unnumbered (opening paragraph).
Catalogue: ht-not-notation-f-v-x-y-for-a-specialization-of-the-universal-p-typ. -/
def FGL.hazewinkelVAt (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] (v : ℕ+ → B) : FGL B :=
  (FGL.baseChange (MvPolynomial.eval₂Hom (Int.castRingHom B) v)).obj (FGL.hazewinkelV p)

end FormalGroup

namespace MvFormalGroup

variable {k : Type*} [Field k] {n : ℕ}

open Classical in
/-- The subalgebra `k[[H₁(X), …, Hₙ(X)]] ⊆ k[[X₁, …, Xₙ]]`, `(H₁, …, Hₙ) = [p]_F(X)` the
`p`-series of an `n`-dimensional law `F` over `k`: the image of `g ↦ g(H(X))`. `H(0) = 0`, so the
substitution is defined and the branch `⊥` is never taken.
See more: Hazewinkel, Formal Groups and Applications, (18.3.8) Definition of height (higher
dimensional case).
Catalogue: ht-def-height-of-a-formal-group-law-2. -/
def pSeriesSubalgebra (F : MvFormalGroup k n) (p : ℕ) : Subalgebra k (MvPowerSeries (Fin n) k) :=
  if h : MvPowerSeries.HasSubst (F.nsmulSeries p) then (MvPowerSeries.substAlgHom h).range else ⊥

/-- An `n`-dimensional formal group law `F` over a field `k` of characteristic `p` has finite
height if `k[[X₁, …, Xₙ]]` is a finitely generated module over `k[[H₁(X), …, Hₙ(X)]]`.
See more: Hazewinkel, Formal Groups and Applications, (18.3.8) Definition of height (higher
dimensional case).
Catalogue: ht-def-height-of-a-formal-group-law-2. -/
def IsFiniteHeight (F : MvFormalGroup k n) (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  Module.Finite (F.pSeriesSubalgebra p) (MvPowerSeries (Fin n) k)

open Classical in
/-- The height of an `n`-dimensional law `F` over a field of characteristic `p`: if `F` has finite
height, `k[[X]]` is free of rank `p ^ r` over `k[[H(X)]]` and the height is `r = log_p` of that
rank; otherwise it is `∞`.
See more: Hazewinkel, Formal Groups and Applications, (18.3.8) Definition of height (higher
dimensional case).
Catalogue: ht-def-height-of-a-formal-group-law-2. -/
def height (F : MvFormalGroup k n) (p : ℕ) [Fact p.Prime] [CharP k p] : ℕ∞ :=
  if F.IsFiniteHeight p then
    (Nat.log p (Module.finrank (F.pSeriesSubalgebra p) (MvPowerSeries (Fin n) k)) : ℕ∞)
  else ⊤

/-- The height of an `n`-dimensional law `F` over a local ring `A` of characteristic zero whose
residue field `k` has characteristic `p`: the height of the reduction `F̄` over `k`, the law whose
components are those of `F` with coefficients reduced modulo `𝔪` (the infimum runs over that
single law).
See more: Hazewinkel, Formal Groups and Applications, (18.3.10).
Catalogue: ht-def-height-of-a-formal-group-law-3. -/
def heightOfReduction {A : Type*} [CommRing A] [IsLocalRing A] [CharZero A]
    (F : MvFormalGroup A n) (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p] : ℕ∞ :=
  ⨅ (G : MvFormalGroup (ResidueField A) n)
    (_ : ∀ i, G.toFun i = MvPowerSeries.map (residue A) (F.toFun i)), G.height p

end MvFormalGroup

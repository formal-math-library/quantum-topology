import Canon.RepresentationTheory.Smooth.SphericalHecke.Unramified
import Canon.RepresentationTheory.Hecke.QAnalog

noncomputable section

open Polynomial

namespace Subgroup

variable {G : Type*} [Group G] (K N : Subgroup G)

/-- The Jacquet integral `Φ(f)(g) = ∫_N f(ug) Ψ⁻¹(u) du`, `vol(N(O)) = 1`: the sum over the right
cosets `(N ∩ K) u` of `N` (the integrand is left `N ∩ K`-invariant when `f` is left `K`-invariant
and `Ψ` is trivial on `N ∩ K`).
See more: fgkv-geometric-whittaker, §5.3, formula (5.3), p. 20.
Catalogue: rt-con-jacquet-integral. -/
def jacquetIntegral {R : Type*} [CommRing R] (Ψ : N →* Rˣ) (f : G → R) (g : G) : R :=
  ∑ᶠ u : Quotient (QuotientGroup.rightRel (K.subgroupOf N)),
    f ((u.out : G) * g) * ((Ψ u.out)⁻¹ : Rˣ)

variable {R : Type*} [Field R]

/-- The element `a = (Θ ∘ Φ)(ch_K) = Θ(φ₀)` of `H(G, K)`, `Θ(φ)(g) = ∫_K φ(kg) dk` (`vol(K) = 1`):
the average of `φ₀ = Φ(ch_K)` over the cosets `xK ⊆ KgK`, each of measure `1/|KgK/K|`.
See more: fgkv-geometric-whittaker, §6.1, prose, p. 23.
Catalogue: rt-con-hecke-algebra-element. -/
def averagedBasicWhittaker (Ψ : N →* Rˣ) (g : G) : R :=
  (Nat.card {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K} : R)⁻¹ *
    ∑ᶠ y : {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K},
      K.jacquetIntegral N Ψ ((K : Set G).indicator 1) y.1.out

/-- The volume of `N\NgK` for the measure on `N\G` induced by `vol(K) = 1` and `vol(N ∩ K) = 1`:
`1/vol_N(N ∩ gKg⁻¹) = [N ∩ K : H ∩ K] / [H : H ∩ K]`, `H = N ∩ gKg⁻¹`.
See more: fgkv-geometric-whittaker, §5.4, formula (5.7), p. 21.
Catalogue: rt-con-linear-functional-s. -/
def doubleCosetVolume (g : G) : R :=
  ((N ⊓ K.map (MulAut.conj g).toMonoidHom).relIndex (N ⊓ K) : R) /
    (N ⊓ K).relIndex (N ⊓ K.map (MulAut.conj g).toMonoidHom)

/-- The functional `s_γ(φ) = ∫_{N\G} W_γ(g) φ(g) dg` for `W = W_γ`: the sum over `N\G/K` of
`W(g) φ(g) vol(N\NgK)` (`Wφ` is left `N`-, right `K`-invariant).
See more: fgkv-geometric-whittaker, §5.4, formula (5.7), p. 21.
Catalogue: rt-con-linear-functional-s. -/
def whittakerFunctional (W φ : G → R) : R :=
  ∑ᶠ q : DoubleCoset.Quotient (N : Set G) K, W q.out * φ q.out * K.doubleCosetVolume N q.out

end Subgroup

/-- The series `L_γ = Σ_λ Tr(γ, V(λ)) H_λ` as its family of terms `λ ↦ χ_γ(H_λ) H_λ`
(`Tr(γ, V(λ)) = χ_γ(H_λ)`, FGKV Remark 5.1), for the basis `H_λ` and the character `χ_γ`; its
convergence is a statement about this family.
See more: fgkv-geometric-whittaker, §6.4, formula (6.12), p. 25.
Catalogue: rt-con-series-l. -/
def heckeTraceSeries {G R Λ : Type*} [CommRing R] (χ : (G → R) → R) (H : Λ → G → R) :
    Λ → G → R :=
  fun l => χ (H l) • H l

/-- `Q(t) = ∏_i (1 - t^{m_i+1})/(1 - t) = ∏_i Σ_{j ≤ m_i} t^j` for the exponents `m_i`; `Q(q⁻¹)`
is its value at `t = q⁻¹`, and `Q(q) = #G/B(F_q)`.
See more: fgkv-geometric-whittaker, §6.4, formula (6.14) and surrounding prose, p. 26.
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
def Polynomial.exponentPoincare {ι : Type*} [Fintype ι] (m : ι → ℕ) : ℤ[X] :=
  ∏ i, ∑ j ∈ Finset.range (m i + 1), X ^ j

/-- `s^μ_γ(q⁻¹)`: the coefficient of `c_μ` in `S_γ = Σ_μ s^μ_γ c_μ`, i.e. `S_γ(μ(ϖ))`.
See more: fgkv-geometric-whittaker, §6.4, formula (6.14) and surrounding prose, p. 26.
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
def sphericalCoefficient {G R F : Type*} [Monoid G] [Monoid F] (S : G → R) (μ : Fˣ →* G)
    (ϖ : Fˣ) : R :=
  S (μ ϖ)

/-- `s̃^μ_γ(q⁻¹) = s^μ_γ(q⁻¹) / Q(q⁻¹)`, for the exponents `m` and the residue cardinality `q`.
See more: fgkv-geometric-whittaker, §6.4, formula (6.14) and surrounding prose, p. 26.
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
def normalizedSphericalCoefficient {G R F ι : Type*} [Monoid G] [Field R] [Monoid F] [Fintype ι]
    (m : ι → ℕ) (q : R) (S : G → R) (μ : Fˣ →* G) (ϖ : Fˣ) : R :=
  sphericalCoefficient S μ ϖ / aeval q⁻¹ (Polynomial.exponentPoincare m)

namespace RootPairing

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- `e_λ = Σ_{x ∈ W p_λ W} x ∈ ℤ[Ŵ]`, each element of the double coset once.
See more: lusztig-asterisque-101-q-analog, (6.2), p. 213.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
def weylDoubleCosetSum (l : M) : MonoidAlgebra ℤ P.ExtendedAffineWeylGroup :=
  ∑ᶠ x ∈ P.translationDoubleCoset l, MonoidAlgebra.of ℤ _ x

/-- `K¹ = {x ∈ ℤ[Ŵ] : (Σ_{w ∈ W} w) x = x (Σ_{w ∈ W} w) = |W| x}`.
See more: lusztig-asterisque-101-q-analog, (6.2), p. 213.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
def weylSymmetricLattice : Submodule ℤ (MonoidAlgebra ℤ P.ExtendedAffineWeylGroup) :=
  LinearMap.ker (LinearMap.mulLeft ℤ (∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ _ (.inr w)) -
      (Nat.card P.weylGroup : ℤ) • LinearMap.id) ⊓
    LinearMap.ker (LinearMap.mulRight ℤ (∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ _ (.inr w)) -
      (Nat.card P.weylGroup : ℤ) • LinearMap.id)

/-- Lusztig's `K_λ = Σ_{x ∈ W p_λ W} T_x` in an algebra `H` with elements `T_x`, `x ∈ Ŵ`.
See more: lusztig-asterisque-101-q-analog, (6.4)-(6.5), p. 213.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
def qDoubleCosetSum {H : Type*} [Ring H] (T : P.ExtendedAffineWeylGroup → Hˣ) (l : M) : H :=
  ∑ᶠ x ∈ P.translationDoubleCoset l, (T x : H)

namespace Base

variable {P} (b : P.Base)

/-- `ε_λ = (Σ_{w ∈ W} (-1)^{ℓ(w)} w) p_λ (Σ_{w ∈ W} w)`, `ℓ(w) = |N(w)|`, for `λ ∈ P⁺⁺ + ρ`.
See more: lusztig-asterisque-101-q-analog, (6.2), p. 213.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
def weylAlternatingElement (l : M) : MonoidAlgebra ℤ P.ExtendedAffineWeylGroup :=
  (∑ᶠ w : P.weylGroup, ((-1) ^ (b.inversionSet w).ncard : ℤ) • MonoidAlgebra.of ℤ _ (.inr w)) *
    MonoidAlgebra.of ℤ _ (.inl (Multiplicative.ofAdd l)) *
      ∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ _ (.inr w)

/-- `J¹ = {y ∈ ℤ[Ŵ] : (Σ_{w ∈ W} (-1)^{ℓ(w)} w) y = y (Σ_{w ∈ W} w) = |W| y}`.
See more: lusztig-asterisque-101-q-analog, (6.2), p. 213.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
def weylAlternatingLattice : Submodule ℤ (MonoidAlgebra ℤ P.ExtendedAffineWeylGroup) :=
  LinearMap.ker (LinearMap.mulLeft ℤ (∑ᶠ w : P.weylGroup,
      ((-1) ^ (b.inversionSet w).ncard : ℤ) • MonoidAlgebra.of ℤ _ (.inr w)) -
      (Nat.card P.weylGroup : ℤ) • LinearMap.id) ⊓
    LinearMap.ker (LinearMap.mulRight ℤ (∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ _ (.inr w)) -
      (Nat.card P.weylGroup : ℤ) • LinearMap.id)

variable {A H : Type*} [CommRing A] [Ring H] [Algebra A H] (v : A)
  (T : P.ExtendedAffineWeylGroup → Hˣ)

/-- Lusztig's `K = {x ∈ H : (Σ_w T_w) x = x (Σ_w T_w) = P x}`, `P = Σ_{w ∈ W} q^{ℓ(w)}`,
`q = v²`, the sums over the finite Weyl group `W`.
See more: lusztig-asterisque-101-q-analog, (6.4)-(6.5), p. 213.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
def qSymmetricSubmodule : Submodule A H :=
  LinearMap.ker (LinearMap.mulLeft A (∑ᶠ w : P.weylGroup, (T (.inr w) : H)) -
      (∑ᶠ w : P.weylGroup, v ^ (2 * (b.inversionSet w).ncard)) • LinearMap.id) ⊓
    LinearMap.ker (LinearMap.mulRight A (∑ᶠ w : P.weylGroup, (T (.inr w) : H)) -
      (∑ᶠ w : P.weylGroup, v ^ (2 * (b.inversionSet w).ncard)) • LinearMap.id)

/-- Lusztig's `J = {y ∈ H : (Σ_w (-q)^{ℓ(w)} T_w⁻¹) y = y (Σ_w T_w) = P y}`.
See more: lusztig-asterisque-101-q-analog, (6.4)-(6.5), p. 213.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
def qAlternatingSubmodule : Submodule A H :=
  LinearMap.ker (LinearMap.mulLeft A (∑ᶠ w : P.weylGroup,
      (-v ^ 2) ^ (b.inversionSet w).ncard • (((T (.inr w))⁻¹ : Hˣ) : H)) -
      (∑ᶠ w : P.weylGroup, v ^ (2 * (b.inversionSet w).ncard)) • LinearMap.id) ⊓
    LinearMap.ker (LinearMap.mulRight A (∑ᶠ w : P.weylGroup, (T (.inr w) : H)) -
      (∑ᶠ w : P.weylGroup, v ^ (2 * (b.inversionSet w).ncard)) • LinearMap.id)

open Classical in
/-- Lusztig's `J_λ = (Σ_w (-q)^{ℓ(w)} T_w⁻¹) T_{p_λ} (Σ_w T_w)` for `λ` strictly dominant
(`P⁺⁺ + ρ`); for other `λ`, `(-1)^{ℓ(w)} J_{wλ}` if some `wλ` is strictly dominant, else `0`.
See more: lusztig-asterisque-101-q-analog, (6.4)-(6.5), p. 213.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
def qAlternatingElement (l : M) : H :=
  if h : ∃ w : P.weylGroup, ∀ i ∈ b.support, 0 < P.coroot' i (w • l) then
    ((-1 : A) ^ (b.inversionSet h.choose).ncard) •
      ((∑ᶠ w : P.weylGroup, (-v ^ 2) ^ (b.inversionSet w).ncard • (((T (.inr w))⁻¹ : Hˣ) : H)) *
        (T (.inl (Multiplicative.ofAdd (h.choose • l))) : H) *
          ∑ᶠ w : P.weylGroup, (T (.inr w) : H))
  else 0

end Base

end RootPairing

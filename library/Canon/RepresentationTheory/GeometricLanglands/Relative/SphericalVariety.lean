import Canon.RepresentationTheory.GeometricLanglands.Relative
import Mathlib.Algebra.Ring.Action.Field
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Valuation.Basic

noncomputable section

universe u

namespace SphericalVariety

variable (k K : Type*) {G : Type*} [Field k] [Field K] [Algebra k K] [Group G]
  [MulSemiringAction G K]

/-- The `B`-eigenfunctions `K^(B)`: the units `f` of the function field `K` with `b • f = χ(b) f`
for a character `χ : B → k^×`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.4.3, unnumbered notation.
Catalogue: rt-not-d-g-valuations-g-stable-prime-divisors. -/
def eigenfunctions (B : Subgroup G) : Subgroup Kˣ where
  carrier := {f | ∃ χ : B →* kˣ, ∀ b : B, (b : G) • (f : K) = (χ b : k) • (f : K)}
  one_mem' := ⟨1, fun b => by simp only [Units.val_one, smul_one, MonoidHom.one_apply, one_smul]⟩
  mul_mem' := by
    rintro f g ⟨χ, hχ⟩ ⟨ψ, hψ⟩
    refine ⟨χ * ψ, fun b => ?_⟩
    rw [Units.val_mul, smul_mul', hχ, hψ, smul_mul_smul_comm, MonoidHom.mul_apply, Units.val_mul]
  inv_mem' := by
    rintro f ⟨χ, hχ⟩
    refine ⟨χ⁻¹, fun b => ?_⟩
    rw [Units.val_inv_eq_inv_val, smul_inv'', hχ, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    simp only [Algebra.smul_def, mul_inv, map_inv₀]

/-- The character lattice `X^*(A_X)`: `B`-eigenfunctions modulo the nonzero constants `k^×`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.4.3, unnumbered notation.
Catalogue: rt-not-d-g-valuations-g-stable-prime-divisors. -/
abbrev WeightLattice (B : Subgroup G) : Type _ :=
  eigenfunctions k K B ⧸
    (Units.map (algebraMap k K : k →* K)).range.subgroupOf (eigenfunctions k K B)

/-- The cocharacter lattice `X_*(A_X) = Hom(X^*(A_X), ℤ)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.4.3, unnumbered notation.
Catalogue: rt-not-d-g-valuations-g-stable-prime-divisors. -/
abbrev CocharacterLattice (B : Subgroup G) : Type _ := Additive (WeightLattice k K B) →+ ℤ

variable {K}

/-- `v` is the valuation of a prime divisor of `X = Spec A`: surjective onto `ℤᵐ⁰`, at most `1` on
`A`, with centre `{a | v a < 1}` a prime of `A` of height one.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.4.3, unnumbered notation.
Catalogue: rt-not-d-g-valuations-g-stable-prime-divisors. -/
def IsPrimeDivisorValuation (A : Type*) [CommRing A] [Algebra A K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) : Prop :=
  Function.Surjective v ∧ (∀ a : A, v (algebraMap A K a) ≤ 1) ∧
    ∃ p : Ideal A, p.IsPrime ∧ p.height = 1 ∧ ∀ a : A, v (algebraMap A K a) < 1 ↔ a ∈ p

variable (K)

/-- `D^G(X) ⊆ X_*(A_X)`: the valuations of the `G`-stable prime divisors of `X = Spec A`
(equivalently, `G`-invariant prime-divisor valuations), restricted to `K^(B)`: `φ(f) = ord(f)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.4.3, unnumbered notation.
Catalogue: rt-not-d-g-valuations-g-stable-prime-divisors. -/
def invariantDivisorValuations (A : Type*) [CommRing A] [Algebra A K] [IsFractionRing A K]
    [SMulCommClass G k K] (B : Subgroup G) : Set (CocharacterLattice k K B) :=
  {φ | ∃ v : Valuation K (WithZero (Multiplicative ℤ)), IsPrimeDivisorValuation A v ∧
    (∀ (g : G) (f : K), v (g • f) = v f) ∧
    ∀ f : eigenfunctions k K B, v ((f : Kˣ) : K) = WithZero.exp (-φ (Additive.ofMul ↑f))}

/-- The wavefront property: the restriction `q : X_*(T) → X_*(A_X)` maps the antidominant chamber
of `G` onto the valuation cone, given by its lattice points `V`; that is, `v ∈ V` iff some
positive multiple of `v` is `q y` with `⟨y, α⟩ ≤ 0` for every simple root `α`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2.2, unnumbered prose.
Catalogue: rt-def-wavefront-spherical-variety. -/
def IsWavefront {ι Λ Λv N : Type*} [AddCommGroup Λ] [AddCommGroup Λv] [AddCommGroup N]
    (P : RootPairing ι ℤ Λ Λv) (b : P.Base) (q : Λv →ₗ[ℤ] N) (V : Set N) : Prop :=
  ∀ v : N, v ∈ V ↔ ∃ n : ℕ, 0 < n ∧ ∃ y : Λv, (∀ i ∈ b.support, P.root' i y ≤ 0) ∧ q y = n • v

/-- The data virtual colors are defined from, in `N = X_*(A_X)`: the colors' valuations, `W_X`,
the roots `γ` of `G` that are simple coroots of `Ǧ_X` with `γ̌` and `⟨2ρ̌, γ⟩`, and
`2ρ - 2ρ_{L(X)}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.3.5, unnumbered (recalling [Sak13, §7.1]),
eqs. (9.11)-(9.12).
Catalogue: rt-def-virtual-colors. -/
structure VirtualColorDatum (ι N : Type*) [AddCommGroup N] where
  /-- The valuations `v̌_D` of the colors `D`, with multiplicity. -/
  colors : Multiset N
  /-- The little Weyl group `W_X` acting on `N`. -/
  weylGroup : Subgroup (N ≃ₗ[ℤ] N)
  /-- The roots `γ`, as characters of `A_X`. -/
  root : ι → Module.Dual ℤ N
  /-- The coroot `γ̌ ∈ N` of `γ`. -/
  coroot : ι → N
  root_coroot : ∀ i, root i (coroot i) = 2
  /-- `⟨2ρ̌, γ⟩`. -/
  twoRhoCheck : ι → ℤ
  /-- `2ρ - 2ρ_{L(X)}` on `N`. -/
  shift : Module.Dual ℤ N
  reflection_mem : ∀ i, Module.reflection (root_coroot i) ∈ weylGroup

namespace VirtualColorDatum

variable {ι N : Type*} [AddCommGroup N] [DecidableEq N] (D : VirtualColorDatum ι N)

/-- The partner `(⟨2ρ̌, γ⟩ - 2r_θ, -w_γ θ)` of `(2r_θ, θ)` for the simple reflection `w_γ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.3.5, unnumbered (recalling [Sak13, §7.1]),
eqs. (9.11)-(9.12).
Catalogue: rt-def-virtual-colors. -/
def partner (i : ι) (p : ℤ × N) : ℤ × N :=
  (D.twoRhoCheck i - p.1, -Module.reflection (D.root_coroot i) p.2)

/-- `m` (multiplicities of pairs `(2r_θ, θ)`) satisfies the closure rules of `D^v`: (a) it
contains the colors `(⟨v̌_D, 2ρ - 2ρ_{L(X)}⟩, v̌_D)`; (b) a pair with `⟨θ, γ⟩ > 0` has its
partner, as a second copy when the partner is the pair itself.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.3.5, unnumbered (recalling [Sak13, §7.1]),
eqs. (9.11)-(9.12).
Catalogue: rt-def-virtual-colors. -/
def IsClosed (m : ℤ × N → ℕ) : Prop :=
  (∀ θ, D.colors.count θ ≤ m (D.shift θ, θ)) ∧
    ∀ i (p : ℤ × N), 0 < m p → 0 < D.root i p.2 →
      1 ≤ m (D.partner i p) ∧ (D.partner i p = p → 2 ≤ m p)

/-- The virtual colors `D^v`: the multiplicity of `(2r_θ, θ)` in the least multiset closed under
the rules (a) and (b), i.e. the pointwise infimum over all closed multiplicity functions.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.3.5, unnumbered (recalling [Sak13, §7.1]),
eqs. (9.11)-(9.12).
Catalogue: rt-def-virtual-colors. -/
def virtualColors (p : ℤ × N) : ℕ := sInf ((fun m => m p) '' {m | D.IsClosed m})

/-- `m` (multiplicities of pairs `(2r_θ, θ)`) is `W_X`- and `(±1)`-stable in `θ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.3.5, unnumbered (recalling [Sak13, §7.1]),
eqs. (9.11)-(9.12).
Catalogue: rt-def-virtual-colors. -/
def IsWeylSignStable (m : ℤ × N → ℕ) : Prop :=
  (∀ w ∈ D.weylGroup, ∀ p : ℤ × N, m (p.1, w p.2) = m p) ∧ ∀ p : ℤ × N, m (p.1, -p.2) = m p

/-- The multiset of weights of `Θ`: the multiplicity of `(2r_θ, θ)` in the least `W_X`- and
`(±1)`-stable multiset containing the virtual colors `D^v`, i.e. the pointwise infimum over all
stable multiplicity functions that dominate `virtualColors`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.3.5, unnumbered (recalling [Sak13, §7.1]),
eqs. (9.11)-(9.12).
Catalogue: rt-def-virtual-colors. -/
def thetaWeights (p : ℤ × N) : ℕ :=
  sInf ((fun m => m p) '' {m | D.IsWeylSignStable m ∧ D.virtualColors ≤ m})

end VirtualColorDatum

end SphericalVariety

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (i : ι)

/-- The index `ε_{α,G}`: the positive generator of the image of `⟨α, -⟩ : X_*(T) → ℤ`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered, p. 20.
Catalogue: rt-def-index-g-root. -/
def rootIndex : ℕ := (Submodule.IsPrincipal.generator (LinearMap.range (P.root' i))).natAbs

/-- The dual index `ε^∨_{α,G} = ε_{α^∨, ^LG}`: the index of `α^∨` in the dual root datum.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered, p. 20.
Catalogue: rt-def-index-g-root. -/
def dualRootIndex : ℕ := P.flip.rootIndex i

end RootPairing

namespace HopfAlgebra.SplitReductiveGroup

open AlgebraicGeometry

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι Λ Λv : Type*} [Finite ι] [AddCommGroup Λ] [AddCommGroup Λv] [Module.Finite ℤ Λ]
  [Module.Finite ℤ Λv] (G : SplitReductiveGroup k H ι Λ Λv)

/-- The bracket `dim G + γ - dim X` of `β_X` (it is `β_X` of (3.37)), for a `G`-variety `X` whose
eigenmeasure `ω` has `G_gr`-weight `γ`: `(g, λ)^* ω = η(g) λ^γ ω`. `dim X` is the Krull dimension
of `X` as a natural number (junk value `0` if `X` is empty or infinite-dimensional).
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (10.3).
Catalogue: rt-con-quantity-x. -/
def betaInvariant (X : Scheme.{u}) (γ : ℤ) : ℤ :=
  (G.dim : ℤ) + γ - ((topologicalKrullDim X).unbotD 0).toNat

/-- `β_X = (g - 1)(dim G + γ_X - dim X)` for a curve `Σ` of genus `g`, the normalizing shift of
the period sheaf.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (10.3).
Catalogue: rt-con-quantity-x. -/
def globalBetaInvariant (genus : ℕ) (X : Scheme.{u}) (γ : ℤ) : ℤ :=
  ((genus : ℤ) - 1) * G.betaInvariant X γ

end HopfAlgebra.SplitReductiveGroup

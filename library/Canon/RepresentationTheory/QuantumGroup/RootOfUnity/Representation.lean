import Canon.RepresentationTheory.Modular.AlcoveSign
import Canon.RepresentationTheory.Modular.Graded

noncomputable section

open CategoryTheory

universe w

/-- `M = ⊕_λ M_λ` is weight-compatible: `u⁰` acts on `M_λ` through the character `χ λ`, the analogue
of the `T_k`-grading of a `G_kT_k`-module. This is the Cartan half of the compatibility only; the
root-vector half `U_ν M_μ ⊆ M_{μ+ν}` and the decomposition live in `GradedModuleCat`. The character
`χ` is a free datum; the print takes `χ μ = π ∘ μ̃`.
See more: Andersen–Jantzen–Soergel, §2.3, (D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def Module.IsWeightGrading {X R U L : Type*} [CommRing R] [Ring U] [Algebra R U] [AddCommGroup L]
    [Module R L] [Module U L] (u0 : Subalgebra R U) (χ : X → u0 →ₐ[R] R)
    (grading : X → Submodule R L) : Prop :=
  ∀ ν (x : L), x ∈ grading ν → ∀ h : u0, (h : U) • x = χ ν h • x

/-- The `X`-graded `u`-modules (the analogue of `G_kT_k`-modules): the finitely generated
`X`-graded `u`-modules (the field `finite` of `GradedModuleCat`) on which `u⁰` acts on `M_λ` by
`χ λ`. The category is its `FullSubcategory`. A schema in `U`, `𝒜`, `u⁰` and `χ`; the printed
category is its instance at `u_p`, its Cartan part and `χ μ = π ∘ μ̃`.
See more: Andersen–Jantzen–Soergel, §2.3, (C)-(D), p. 20.
Catalogue: rt-def-category-x-graded-u-p-modules. -/
def GradedModuleCat.weightGraded {X R U : Type*} [DecidableEq X] [AddMonoid X] [CommRing R] [Ring U]
    [Algebra R U] (𝒜 : X → Submodule R U) [GradedAlgebra 𝒜] (u0 : Subalgebra R U)
    (χ : X → u0 →ₐ[R] R) : ObjectProperty (GradedModuleCat.{w} 𝒜) :=
  fun M => Module.IsWeightGrading u0 χ M.grading

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- The indicator `α(λ)`: `1` if `⟨λ, α^∨⟩ < 0`, and `0` otherwise.
See more: Andersen–Jantzen–Soergel, A.1, eq. (1).
Catalogue: rt-not-indicator-function. -/
def negIndicator (α : ι) (ν : M) : ℕ := if P.coroot' α ν < 0 then 1 else 0

/-- Auxiliary: the bracket `h α + n` for any `h : ι → K` in any field `K`; the printed Case 1
bracket is `fracCartanBracket`.
See more: Andersen–Jantzen–Soergel, A.2, eqs. (1)-(2) (auxiliary; the printed notion is
`fracCartanBracket`).
Catalogue: rt-def-function-d. -/
def cartanBracket {K : Type*} [Field K] (h : ι → K) (α : ι) (n : ℤ) : K := h α + n

/-- The Case 2 bracket `[K_α; n] = (K_α v_α^n - K_α⁻¹ v_α^{-n}) / (v_α - v_α⁻¹)` in a field `K`,
`κ α` the image of `K_α` and `v α` that of `v_α`.
See more: Andersen–Jantzen–Soergel, A.2, eqs. (1)-(2).
Catalogue: rt-def-function-d. -/
def quantumBracket {K : Type*} [Field K] (κ v : ι → Kˣ) (α : ι) (n : ℤ) : K :=
  (((κ α * v α ^ n : Kˣ) : K) - ((κ α * v α ^ n)⁻¹ : Kˣ)) / ((v α : K) - ((v α)⁻¹ : Kˣ))

/-- The Case 1 bracket `[H_α + n] = H_α + n` in the fraction field of `U⁰ = S(𝔥_k)`, `𝔥_k = k ⊗ N`,
`S(𝔥_k)` written as the polynomials over `k` in the coordinates of a `ℤ`-basis of `N`, and `H_α`
the image of `1 ⊗ α^∨`. Not claimed: that `k` has characteristic `p` (a parameter of the lemmas).
See more: Andersen–Jantzen–Soergel, A.2, eq. (1); §1.2.
Catalogue: rt-def-function-d. -/
def fracCartanBracket (k : Type*) [Field k] [Module.Free ℤ N] (α : ι) (n : ℤ) :
    FractionRing (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k) :=
  cartanBracket (fun β ↦ algebraMap (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k) _
    (Finsupp.linearCombination ℤ MvPolynomial.X
      ((Module.Free.chooseBasis ℤ N).repr (P.coroot β)))) α n

/-- The integers `d_α` of the root system, on every root: `d_α ⟨β, α^∨⟩ = d_β ⟨α, β^∨⟩` for all
roots `α, β` (the matrix `(d_α ⟨β, α^∨⟩)` is symmetric), and every root `α` has `⟨α, β^∨⟩ ≠ 0` for
a root `β` with `d_β = 1` (so each indecomposable component has a root with `d = 1`). The print
gives `d` on the simple roots `S`; it is read here on all of `R`, where `[K_α; n]` takes it.
Not claimed: that `d` takes values in `{1, 2, 3}`, nor that it is unique.
See more: Andersen–Jantzen–Soergel, §1.1, p. 11.
Catalogue: rt-def-function-d. -/
structure RootSymmetriser where
  /-- The integer `d_α`. -/
  d : ι → ℕ
  symm : ∀ α β, (d α : ℤ) * P.pairing β α = d β * P.pairing α β
  exists_one : ∀ α, ∃ β, P.pairing α β ≠ 0 ∧ d β = 1

/-- The Case 2 bracket `[K_α; n] = (K_α v_α^n - K_α⁻¹ v_α^{-n}) / (v_α - v_α⁻¹)`,
`v_α = ζ^{d_α}` with `d` the integers `d_α` of the root system (`RootSymmetriser`), computed in
the fraction field of `k[X]` (the Laurent polynomials in the coordinates of a `ℤ`-basis of
`X = M`), `K_α = e^α`; `U⁰ = k[ℤR]` lies in `k[X]`, the type is the fraction field of `k[X]`;
the values lie in its subfield, the fraction field of `U⁰` (not proved here). Not claimed: that `ζ`
is a primitive `p`-th root of unity (a parameter of the lemmas).
See more: Andersen–Jantzen–Soergel, A.2, eq. (2); §1.3.
Catalogue: rt-def-function-d. -/
def fracQuantumBracket (k : Type*) [Field k] [Module.Free ℤ M] (ζ : kˣ) (d : P.RootSymmetriser)
    (α : ι) (n : ℤ) :
    FractionRing (AddMonoidAlgebra k (Module.Free.ChooseBasisIndex ℤ M →₀ ℤ)) :=
  quantumBracket (fun β ↦ Units.mk0 (algebraMap
      (AddMonoidAlgebra k (Module.Free.ChooseBasisIndex ℤ M →₀ ℤ)) _ (AddMonoidAlgebra.single
        ((Module.Free.chooseBasis ℤ M).repr (P.root β)) 1))
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero)))
    (fun β ↦ Units.map (algebraMap k _).toMonoidHom (ζ ^ d.d β)) α n

namespace Base

variable {P} [Fintype ι] (b : P.Base)

/-- Auxiliary: the scheme `[μ]^{α(μ-λ)} / [λ]^{α(μ-λ)}`, `[ν] = br α ⟨ν + ρ, α^∨⟩`, for any
bracket `br` in any field `K`; `d` is `fracCartanRatio` in Case 1 and `fracQuantumRatio` in
Case 2 (there for any `ζ`).
See more: Andersen–Jantzen–Soergel, A.2, eqs. (1)-(2) (auxiliary; the printed notion is
`fracCartanRatio`, `fracQuantumRatio`).
Catalogue: rt-def-function-d. -/
def bracketRatio {K : Type*} [Field K] (br : ι → ℤ → K) (μ ν : M) (α : ι) : K :=
  (br α (b.shiftedPairing μ α) / br α (b.shiftedPairing ν α)) ^ P.negIndicator α (μ - ν)

/-- `d(μ, λ, α)` in Case 1: `[H_α + ⟨μ + ρ, α^∨⟩]^{α(μ-λ)} / [H_α + ⟨λ + ρ, α^∨⟩]^{α(μ-λ)}` in the
fraction field of `U⁰ = S(𝔥_k)`.
See more: Andersen–Jantzen–Soergel, A.2, eq. (1).
Catalogue: rt-def-function-d. -/
def fracCartanRatio (k : Type*) [Field k] [Module.Free ℤ N] (μ ν : M) (α : ι) :
    FractionRing (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k) :=
  b.bracketRatio (P.fracCartanBracket k) μ ν α

/-- `d(μ, λ, α)` in Case 2: `[K_α; ⟨μ + ρ, α^∨⟩]^{α(μ-λ)} / [K_α; ⟨λ + ρ, α^∨⟩]^{α(μ-λ)}` with
`v_α = ζ^{d_α}`, `d` the integers `d_α` of the root system (`RootSymmetriser`), in the fraction
field of `k[X] ⊇ U⁰`. Not claimed: that `ζ` is a primitive `p`-th root of unity.
See more: Andersen–Jantzen–Soergel, A.2, eq. (2).
Catalogue: rt-def-function-d. -/
def fracQuantumRatio (k : Type*) [Field k] [Module.Free ℤ M] (ζ : kˣ) (d : P.RootSymmetriser)
    (μ ν : M) (α : ι) :
    FractionRing (AddMonoidAlgebra k (Module.Free.ChooseBasisIndex ℤ M →₀ ℤ)) :=
  b.bracketRatio (P.fracQuantumBracket k ζ d) μ ν α

/-- The orbit of `ν` under the group generated by the dot reflections `s_{β,rp}`, `r ∈ ℤ`.
See more: Andersen–Jantzen–Soergel, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def rankOneDotOrbit (p : ℕ) (β : ι) (ν : M) : Set M :=
  {μ | ∃ w ∈ Subgroup.closure (Set.range fun r : ℤ ↦
    P.affineReflection β (r * p - b.rhoPairing β)), w ν = μ}

open scoped Pointwise in
/-- `ν` is an extremal weight of `L` (weight spaces `wt`): an element `w` of the Weyl group that
permutes the weights of `L` moves the weight `ν` to the highest weight of `L`, the one above all
others in the order given by `ℕΣ`. In the source all of `W` permutes the weights (§7.5), so that
the extremal weights are the conjugates of the highest weight; if `W` does not permute them, a
conjugate of the highest weight need not be extremal here.
See more: Andersen–Jantzen–Soergel, §11.1; §7.5.
Catalogue: rt-con-rank-one-translation-setup. -/
def IsExtremalWeight {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (wt : M → Submodule R L) (ν : M) : Prop :=
  wt ν ≠ ⊥ ∧ ∃ w : MulAction.stabilizer P.weylGroup {ν' | wt ν' ≠ ⊥}, ∀ ν', wt ν' ≠ ⊥ →
    w • ν - ν' ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))

/-- The data of §11: `β > 0`, `λ, μ`, situation (A) (`rankOne = false`: `W = {1}`) or (B) (`W`
generated by the `s_{β,rp}`, `μ` in the closure of the facet of `λ`), a module `L` of `C_k`
(finite-dimensional over the field `R`, `L = ⊕_ν L_ν` with `𝒜_α L_ν ⊆ L_{α+ν}` for the `X`-grading
`𝒜` of `U` and `u⁰` acting on `L_ν` by `χ ν`) of extremal weight `μ - λ` with `L_{μ-λ}`
one-dimensional, and `0 ≠ e ∈ L_{μ-λ}` (a basis vector). The character `χ` of `compatible` is a
free datum, not tied to the print's `π ∘ ν̃`. Not asked either: that the Weyl group permutes the
weights of `L`, as it does for the simple modules from which the source takes `L` (§7.5). Where it
does, `μ - λ` is the only weight of `L` that carries `λ` into the orbit of `μ`; otherwise there can
be others.
See more: Andersen–Jantzen–Soergel, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
structure RankOneTranslationSetup [DecidableEq M] {R U : Type*} [Field R] [Ring U]
    [Algebra R U] (𝒜 : M → Submodule R U) [GradedAlgebra 𝒜] (u0 : Subalgebra R U)
    (χ : M → u0 →ₐ[R] R) (p : ℕ) (L : Type*) [AddCommGroup L] [Module R L] [Module U L]
    [IsScalarTower R U L] [Module.Finite R L] where
  /-- The positive root `β`. -/
  β : ι
  isPos : b.IsPos β
  /-- The weights `λ` and `μ`. -/
  lam : M
  mu : M
  /-- Situation (B) (`true`) or (A) (`false`). -/
  rankOne : Bool
  facet : rankOne = true → ∀ n : ℤ,
    (b.shiftedPairing lam β < n * p → b.shiftedPairing mu β ≤ n * p) ∧
    (n * p < b.shiftedPairing lam β → n * p ≤ b.shiftedPairing mu β) ∧
    (b.shiftedPairing lam β = n * p → b.shiftedPairing mu β = n * p)
  /-- The weight spaces of `L`. -/
  wt : M → Submodule R L
  /-- `L = ⊕_ν L_ν`. -/
  [decomposition : DirectSum.Decomposition wt]
  /-- `𝒜_α L_ν ⊆ L_{α+ν}`. -/
  [gradedSMul : SetLike.GradedSMul 𝒜 wt]
  compatible : Module.IsWeightGrading u0 χ wt
  extremal : b.IsExtremalWeight wt (mu - lam)
  finrank_wt : Module.finrank R (wt (mu - lam)) = 1
  /-- The fixed vector `e ∈ L_{μ-λ}`. -/
  e : L
  e_mem : e ∈ wt (mu - lam)
  e_ne_zero : e ≠ 0

/-- The orbits `(Ω, Γ)` of the setup: `({λ}, {μ})` in (A), `(W·λ, W·μ)` in (B).
See more: Andersen–Jantzen–Soergel, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def RankOneTranslationSetup.orbits [DecidableEq M] {R U : Type*} [Field R] [Ring U]
    [Algebra R U] {𝒜 : M → Submodule R U} [GradedAlgebra 𝒜] {u0 : Subalgebra R U}
    {χ : M → u0 →ₐ[R] R} {p : ℕ} {L : Type*} [AddCommGroup L] [Module R L] [Module U L]
    [IsScalarTower R U L] [Module.Finite R L] (S : b.RankOneTranslationSetup 𝒜 u0 χ p L) :
    Set M × Set M :=
  if S.rankOne then (b.rankOneDotOrbit p S.β S.lam, b.rankOneDotOrbit p S.β S.mu)
  else ({S.lam}, {S.mu})

end Base

end RootPairing

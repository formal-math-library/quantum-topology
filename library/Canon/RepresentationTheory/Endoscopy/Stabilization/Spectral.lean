import Canon.RepresentationTheory.Endoscopy.SpectralTransfer
import Canon.NumberTheory.Automorphic.TraceFormula.InvariantLocal
import Canon.NumberTheory.Automorphic.TraceFormula.WeightedInvariant

noncomputable section

open MeasureTheory ComplexConjugate

namespace Representation

variable {H Rep Z : Type*} [AddCommGroup H] [Module ℂ H] [Group Z]

/-- `Π(G_V, ζ_V)`: the irreducible representations `π` whose central character `ω π` on `Z_V` equals
`ζ_V` (not `ζ_V⁻¹`: the functions of `H(G_V, ζ_V)` are `ζ_V⁻¹`-equivariant).
See more: arthur-intro-trace-formula, p. 205, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 205, prose).
Catalogue: nt-def-the-space-of-invariant-distributions-f-g-v-v-and-the-set-g-v. -/
def centralCharacterFiber (ω : Rep → Z →* ℂˣ) (ζ : Z →* ℂˣ) : Set Rep :=
  {π | ω π = ζ}

/-- `F(G_V, ζ_V)`: the span in `H(G_V, ζ_V)^*` of the characters `Θ π = (f ↦ f_G(π))`,
`π ∈ Π(G_V, ζ_V)`.
See more: arthur-intro-trace-formula, p. 205, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 205, prose).
Catalogue: nt-def-the-space-of-invariant-distributions-f-g-v-v-and-the-set-g-v. -/
def characterDistributions (Θ : Rep → Module.Dual ℂ H) (ω : Rep → Z →* ℂˣ) (ζ : Z →* ℂˣ) :
    Submodule ℂ (Module.Dual ℂ H) :=
  Submodule.span ℂ (Set.range fun π : centralCharacterFiber ω ζ => Θ π)

/-- The virtual character `Θ(D, ·)` of `D = Σ_π c_π Θ π` in `F(G, ζ)` (the span, as in
`characterDistributions`): `Σ_π c_π θ_π`, for `θ π : G → ℂ` the locally integrable character
function of `π` (`f_G(π) = ∫ f θ_π`); the `c_π` are the coordinates of `D` in the basis `hΘ`.
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-con-virtual-character. -/
def virtualCharacter {G : Type*} {Θ : Rep → Module.Dual ℂ H} {ω : Rep → Z →* ℂˣ} {ζ : Z →* ℂˣ}
    (hΘ : LinearIndependent ℂ fun π : centralCharacterFiber ω ζ => Θ π) (θ : Rep → G → ℂ) :
    Submodule.span ℂ (Set.range fun π : centralCharacterFiber ω ζ => Θ π) →ₗ[ℂ] G → ℂ :=
  Finsupp.linearCombination ℂ (fun π : centralCharacterFiber ω ζ => θ π) ∘ₗ hΘ.repr

variable {F Γ 𝔤 : Type*} [Field F] [Monoid Γ] [AddCommGroup 𝔤] [Module F 𝔤] [FiniteDimensional F 𝔤]

/-- The normalized character `I(D, γ) = |D^G(γ)|^{1/2} Θ(D, γ)`, `D^G` the Weyl discriminant of the
adjoint action `Ad` (`weylDiscriminant`), `|·| = absv` the normalised absolute value of `k`, and
`ΘD = Θ(D, ·)` (`virtualCharacter`).
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-con-the-normalized-character-i-d-and-its-elliptic-part-i-ell-d. -/
def normalizedCharacter (Ad : Representation F Γ 𝔤) (absv : F →*₀ NNReal) (ΘD : Γ → ℂ)
    (γ : Γ) : ℂ :=
  ((NNReal.sqrt (absv (Ad.weylDiscriminant γ)) : ℝ) : ℂ) * ΘD γ

/-- The elliptic part `I_ell(D, γ)`: `I(D, γ)` for `γ` in the elliptic set `ell = Γ_reg,ell(G)`, `0`
otherwise.
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-con-the-normalized-character-i-d-and-its-elliptic-part-i-ell-d. -/
def ellipticNormalizedCharacter (Ad : Representation F Γ 𝔤) (absv : F →*₀ NNReal) (ell : Set Γ)
    (ΘD : Γ → ℂ) : Γ → ℂ :=
  Set.indicator ell (normalizedCharacter Ad absv ΘD)

end Representation

namespace TraceFormula

variable {H Pt Γr Δ : Type*} [AddCommGroup H] [Module ℂ H]

/-- The pairing `f_G ↦ f_G(D)` on `I(G_V, ζ_V) = temperedCharacterSpace Θ` (`Θ` the characters of
`Π_temp(G_V, ζ_V)`) of a distribution `D` supported on characters (`hD`): `f_G(D) = D(f)`.
See more: arthur-intro-trace-formula, pp. 205-206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 205, prose).
Catalogue: nt-def-the-invariant-hecke-algebra-i-g-v-v-and-the-pairing-f-g-d. -/
def invariantPairing (Θ : Pt → Module.Dual ℂ H) (D : Module.Dual ℂ H)
    (hD : LinearMap.ker (LinearMap.pi Θ) ≤ LinearMap.ker D) :
    Module.Dual ℂ (temperedCharacterSpace Θ) :=
  invariantFourierTransform (LinearMap.pi Θ).rangeRestrict (LinearMap.surjective_rangeRestrict _)
    D fun _ hf => hD (LinearMap.mem_ker.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hf)))

/-- `SI(G_V, ζ_V)`: the functions `f^G : δ ↦ f^G(δ) = SO δ f` on `Δ_reg`, `f ∈ H(G_V, ζ_V)`.
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-def-the-stable-subspaces-sd-g-v-v-sf-g-v-v-and-the-algebra-si-g. -/
def stableInvariantSpace (SO : Δ → Module.Dual ℂ H) : Submodule ℂ (Δ → ℂ) :=
  LinearMap.range (LinearMap.pi SO)

/-- `SD(G_V, ζ_V)` (`W = D(G_V, ζ_V)`) and `SF(G_V, ζ_V)` (`W = F(G_V, ζ_V)`): the `D ∈ W` that are
stable, i.e. vanish on every `f` all of whose stable orbital integrals `SO δ f` vanish.
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-def-the-stable-subspaces-sd-g-v-v-sf-g-v-v-and-the-algebra-si-g. -/
def stableSubspace (SO : Δ → Module.Dual ℂ H) (W : Submodule ℂ (Module.Dual ℂ H)) :
    Submodule ℂ (Module.Dual ℂ H) :=
  W ⊓ (LinearMap.ker (LinearMap.pi SO)).dualAnnihilator

/-- `I_cusp(G, ζ)`: the functions `γ ↦ f_G(γ) = O γ f` of `I(G, ζ)` supported on the elliptic set
`ell = Γ_reg,ell(G)` of `Γ_reg(G)`.
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-def-the-cuspidal-subspaces-i-cusp-g-si-cusp-g-and-h-cusp-g. -/
def cuspidalInvariantSpace (O : Γr → Module.Dual ℂ H) (ell : Set Γr) : Submodule ℂ (Γr → ℂ) :=
  LinearMap.range (LinearMap.pi O) ⊓
    LinearMap.ker (LinearMap.funLeft ℂ ℂ ((↑) : (ellᶜ : Set Γr) → Γr))

/-- `H_cusp(G, ζ)`: the preimage of `I_cusp(G, ζ)` under `f ↦ f_G` in `H(G, ζ)`.
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-def-the-cuspidal-subspaces-i-cusp-g-si-cusp-g-and-h-cusp-g. -/
def cuspidalHeckeSpace (O : Γr → Module.Dual ℂ H) (ell : Set Γr) : Submodule ℂ H :=
  (cuspidalInvariantSpace O ell).comap (LinearMap.pi O)

/-- `SI_cusp(G, ζ)`: the image of `I_cusp(G, ζ)` in `SI(G, ζ)`, i.e. the `f^G` for
`f ∈ H_cusp(G, ζ)`.
See more: arthur-intro-trace-formula, p. 206, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 206, prose).
Catalogue: nt-def-the-cuspidal-subspaces-i-cusp-g-si-cusp-g-and-h-cusp-g. -/
def cuspidalStableSpace (O : Γr → Module.Dual ℂ H) (SO : Δ → Module.Dual ℂ H) (ell : Set Γr) :
    Submodule ℂ (Δ → ℂ) :=
  (cuspidalHeckeSpace O ell).map (LinearMap.pi SO)

variable [MeasurableSpace Δ]

/-- `Φ_2(G, ζ)` (`= Φ`) indexes a family of functions `S_ell(φ, ·)` on the stable classes
`Δ = Δ_{G-reg,ell}(G)` whose products `n(δ) S_ell(φ, δ)` are an orthogonal basis of `SI_cusp(G, ζ)`;
`n(δ) ≥ 1` is the number of conjugacy classes in `δ`. The measure `μ` on `Δ` represents `dδ` on
`Δ_reg,ell(G/Z)`, for example `μ` concentrated on a fundamental domain for `Z`.

An integral `∫ a(γ) dγ` over conjugacy classes is that of `Σ_{γ ∈ δ} a(γ)` for `dδ`, so the image of
`dγ` is `n(δ) dδ`. The functions `S_ell(φ, ·)` are orthogonal for this measure, as stable characters
are: a stable class counts as often as it has conjugacy classes. They are square-integrable for it
(`memLp`), so that the Bochner integral in `orthogonal`, which is `0` on non-integrable integrands,
is their inner product.

The source also counts `S_ell(φ, ·)` itself among the members of `SI_cusp(G, ζ)`. This is left out:
the member of `SI_cusp(G, ζ)` that belongs to a stable character is the product, the sum of its
values over the conjugacy classes in `δ`.
See more: arthur-intro-trace-formula, p. 208, prose.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, prose).
Catalogue: nt-con-the-stable-discrete-series-indexing-set-2-g. -/
structure StableEllipticBasis (SIcusp : Submodule ℂ (Δ → ℂ)) (n : Δ → ℕ+) (μ : Measure Δ)
    (Φ : Type*) where
  /-- `S_ell(φ, ·)`. -/ S : Φ → Δ → ℂ
  /-- The basis of `SI_cusp(G, ζ)`. -/ basis : Module.Basis Φ ℂ SIcusp
  /-- Its vectors are the products `n(δ) S_ell(φ, δ)`. -/
  basis_apply : ∀ φ, (basis φ : Δ → ℂ) = fun δ => ((n δ : ℕ) : ℂ) * S φ δ
  /-- `S_ell(φ, ·)` is square-integrable for `n(δ) dδ`. -/
  memLp : ∀ φ, MemLp (fun δ => ((√(n δ : ℕ) : ℝ) : ℂ) * S φ δ) 2 μ
  /-- Orthogonality for `n(δ) dδ`. -/
  orthogonal : Pairwise fun φ φ' => ∫ δ, ((n δ : ℕ) : ℂ) * (S φ δ * conj (S φ' δ)) ∂μ = 0

/-- (28.1) `f^G(φ) = ∫_{Δ_reg,ell(G/Z)} f^G(δ) S_ell(φ, δ) dδ`, `f^G(δ) = SO δ f`, `ell` the
elliptic stable classes (`f ∈ H_cusp(G, ζ)` is the hypothesis of use). As in
`StableEllipticBasis`, the measure `μ` on `Δ` represents `dδ` on `Δ_reg,ell(G/Z)`, for example `μ`
concentrated on a fundamental domain for `Z`; the integral is the Bochner integral, `0` when the
integrand is not integrable.
See more: arthur-intro-trace-formula, equation (28.1), p. 208.
See more: clay-harmonic-analysis-trace-formula, Formula (28.1).
Catalogue: nt-con-the-pairing-f-g-f-g-s-ell-d. -/
def StableEllipticBasis.stableTransform {SIcusp : Submodule ℂ (Δ → ℂ)} {n : Δ → ℕ+}
    {μ : Measure Δ} {Φ : Type*} (B : StableEllipticBasis SIcusp n μ Φ) (ell : Set Δ)
    (SO : Δ → Module.Dual ℂ H) (f : H) (φ : Φ) : ℂ :=
  ∫ δ in ell, SO δ f * B.S φ δ ∂μ

end TraceFormula

namespace Endoscopy

variable {V Φ' Rep Z : Type*} [AddCommGroup V] [Module ℂ V] [Group Z]

/-- (28.4) `Δ_G(φ', π)`: the coordinates of `f'(φ') = tr φ' ∈ F(G, ζ)` (the span, as in
`Representation.characterDistributions`) in the basis `Π(G, ζ)` of characters,
`f'(φ') = Σ_{π ∈ Π(G, ζ)} Δ_G(φ', π) f_G(π)`.
See more: arthur-intro-trace-formula, Remark after Theorem 28.1, p. 210, equations (28.3)-(28.4).
Catalogue: nt-con-spectral-transfer-factors-g-relative-to-the-character-basis. -/
def characterTransferFactor {Θ : Rep → Module.Dual ℂ V} {ω : Rep → Z →* ℂˣ} {ζ : Z →* ℂˣ}
    (hΘ : LinearIndependent ℂ fun π : Representation.centralCharacterFiber ω ζ => Θ π)
    (tr : Φ' → Module.Dual ℂ V)
    (htr : ∀ φ', tr φ' ∈
      Submodule.span ℂ (Set.range fun π : Representation.centralCharacterFiber ω ζ => Θ π))
    (φ' : Φ') :
    Representation.centralCharacterFiber ω ζ →₀ ℂ :=
  spectralTransferFactor (fun π : Representation.centralCharacterFiber ω ζ => Θ π) hΘ tr htr φ'

/-- `S_ell(φ, γ)`: the stable character `S(φ, γ) = Σ_π d_φ(π) I(π, γ)` for `γ` in the regular
elliptic set `ell`, `0` otherwise, where `I(π, ·) = |D^G(·)|^{1/2} Θ(π, ·)` is the normalized
character of `π` (`Representation.normalizedCharacter`). `Θ π` is to be instantiated by `I(π, ·)`,
not by the character `Θ(π, ·)` itself. The source uses these functions for `φ ∈ Φ_2(G, ζ)`.
See more: arthur-intro-trace-formula, §28, pp. 211-212, prose (`S(φ, δ)` p. 211, `S_ell(φ, δ)`
p. 212).
Catalogue: nt-con-the-basis-sell-of-sicusp-g. -/
def StableMultiplicity.ellipticStableCharacter {W L : Type*} [Group W] [TopologicalSpace W]
    [Group L] [TopologicalSpace L] {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {ρG : W →* MulAut Ghat} {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))}
    {X : Set (LanglandsParameters ρG pr irr)} {Pt Γr : Type*} {Pt₂ : Set Pt} {Θ : Pt → Γr → ℂ}
    {st : Γr → Γr → Prop} (m : StableMultiplicity X Pt₂ Θ st) (ell : Set Γr)
    (φ : ↥(temperedParameters ρG pr irr ∩ X)) : Γr → ℂ :=
  Set.indicator ell fun γ => (m.d φ).sum fun π k => (k : ℂ) * Θ π γ

end Endoscopy

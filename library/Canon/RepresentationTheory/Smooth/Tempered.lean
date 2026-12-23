import Canon.RepresentationTheory.Smooth.Character
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp

universe w

noncomputable section

open Filter Topology

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- `Rσ` is a Knapp–Stein R-group of the class `σ` (on which `W = W(L)` acts) for the normalized
intertwining operators `R w = R_Q(w, σ)` of `ρ = I_Q(σ)`: `Rσ` lies in the stabilizer of `σ`, and
the `R r`, `r ∈ Rσ`, form a basis of the intertwining operators `End_G(I_Q(σ))`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 207, prose).
See more: arthur-intro-trace-formula, p. 207, prose.
Catalogue: nt-def-knapp-stein-r-group. -/
def IsKnappSteinRGroup {W X : Type*} [Group W] [MulAction W X] (ρ : Representation ℂ G V)
    (R : W → Module.End ℂ V) (σ : X) (Rσ : Subgroup W) : Prop :=
  Rσ ≤ MulAction.stabilizer W σ ∧ LinearIndependent ℂ (fun r : Rσ => R r) ∧
    Submodule.span ℂ (Set.range fun r : Rσ => R r) = (ρ.linHom ρ).invariants

/-- `π` is in general position: the unnormalized operators `J q λ = J_{q|P}(π_λ)` are analytic
(weakly: each `λ ↦ w (J_{q|P}(π_λ) v)`) at every `λ ∈ i a_M^*`, for every `q ∈ P(M)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 214).
Catalogue: nt-def-representation-in-general-position-for-intertwining-operator. -/
def IsInGeneralPosition {Q ι : Type*} [Fintype ι] (J : Q → (ι → ℂ) → Module.End ℂ V) : Prop :=
  ∀ (q : Q) (ν : ι → ℂ), (∀ i, (ν i).re = 0) → ∀ (v : V) (w : Module.Dual ℂ V),
    AnalyticAt ℂ (fun ν' => w (J q ν' v)) ν

/-- Langlands' normalizing factor
`r_{Q|P}(π_λ) = L(0, π_λ, ρ_{Q|P}) (ε(0, π_λ, ρ_{Q|P}^∨, ψ) L(1, π_λ, ρ_{Q|P}))⁻¹`, where
`L λ s = L(s, π_λ, ρ_{Q|P})` and `ε λ s = ε(s, π_λ, ρ_{Q|P}^∨, ψ)`: the `ε`-factor is divided by,
like `L(1)`. The `L`- and `ε`-functions are given, as in the source.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.12).
See more: arthur-intro-trace-formula, §28, eq. (28.12), unnumbered.
Catalogue: nt-con-langlands-shahidi-normalizing-factor. -/
def normalizingFactor {ι : Type*} (L ε : (ι → ℂ) → ℂ → ℂ) (ν : ι → ℂ) : ℂ :=
  L ν 0 * (ε ν 0 * L ν 1)⁻¹

/-- The `(G, M)`-family `M_Q(Λ, π, P) = µ_Q(Λ, π, P) J_Q(Λ, π, P)` (eq. 28.13), with
`µ_Q(Λ, π, P) = µ_{Q|P}(π)⁻¹ µ_{Q|P}(π_{Λ/2})` and `J_Q(Λ, π, P) = J_{Q|P}(π)⁻¹ J_{Q|P}(π_Λ)`,
for `J q λ = J_{q|P}(π_λ)` and `µ q λ = µ_{q|P}(π_λ)` (`J_{Q|P}(π)⁻¹` is `Ring.inverse`).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.13-28.15).
See more: arthur-intro-trace-formula, §28, eq. (28.14)-(28.15), unnumbered.
Catalogue: nt-con-normalized-weighted-character-2. -/
def muFamily {Q ι : Type*} (J : Q → (ι → ℂ) → Module.End ℂ V) (μ : Q → (ι → ℂ) → ℂ) (q : Q)
    (Λ : ι → ℂ) : Module.End ℂ V :=
  ((μ q 0)⁻¹ * μ q ((1 / 2 : ℂ) • Λ)) • (Ring.inverse (J q 0) * J q Λ)

/-- The `µ`-normalized weighted character `J_M^µ(π, f) = tr(M_M(π, P) I_P(π, f))`,
`M_M(π, P) = lim_{Λ→0} Σ_{Q ∈ P(M)} M_Q(Λ, π, P) θ_Q(Λ)⁻¹`, for `A = I_P(π, f)`: the limit of
`Σ_Q θ_Q(Λ)⁻¹ tr(M_Q(Λ, π, P) A)` as `Λ → 0` in `i a_M^*` off the zeros of the `θ_Q`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.13-28.15).
See more: arthur-intro-trace-formula, §28, eq. (28.14)-(28.15), unnumbered.
Catalogue: nt-con-normalized-weighted-character-2. -/
def muWeightedCharacter {Q ι : Type*} [Fintype Q] (J : Q → (ι → ℂ) → Module.End ℂ V)
    (μ θ : Q → (ι → ℂ) → ℂ) (A : Module.End ℂ V) : ℂ :=
  limUnder (𝓝[{Λ | (∀ i, (Λ i).re = 0) ∧ ∀ q, θ q Λ ≠ 0}] 0) fun Λ =>
    ∑ q, (θ q Λ)⁻¹ * LinearMap.rangeTrace (muFamily J μ q Λ * A)

/-- The radical of `ρ` (`ρ = I_P(π_{M,λ})` in the source): the sum of the proper `ρ`-invariant
subspaces, i.e. the unique maximal proper subrepresentation when there is one.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.9).
See more: arthur-intro-trace-formula, §28, eq. (28.9), unnumbered.
Catalogue: nt-con-langlands-quotient. -/
def langlandsRadical (ρ : Representation ℂ G V) : Submodule ℂ V :=
  sSup {W | (∀ g, W ≤ W.comap (ρ g)) ∧ W ≠ ⊤}

/-- The Langlands quotient of `ρ = I_P(π_{M,λ})`, `λ ∈ (a_M^*)^+_P`: the representation on
`V ⧸ rad ρ`, its unique irreducible quotient. The packet `Π_φ` is `langlandsPacket`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.9).
See more: arthur-intro-trace-formula, §28, eq. (28.9), unnumbered.
Catalogue: nt-con-langlands-quotient. -/
def langlandsQuotient (ρ : Representation ℂ G V) : Representation ℂ G (V ⧸ langlandsRadical ρ) :=
  Representation.quotient ρ (langlandsRadical ρ) fun g =>
    sSup_le fun _ hW => (hW.1 g).trans (Submodule.comap_mono (le_sSup hW))

/-- The packet `Π_φ` of a general parameter `φ`: the representations isomorphic to a Langlands
quotient of some `I x = I_P(π_{M,λ})`, `x = π_M` running over `Π_{φ_M}` (`packet`). `Π_φ` is a
set of representations up to equivalence, so the set is closed under isomorphism in `Rep ℂ G`:
membership does not depend on the carrier of the representation.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.9).
See more: arthur-intro-trace-formula, §28, eq. (28.9), unnumbered.
Catalogue: nt-con-langlands-quotient. -/
def langlandsPacket {X : Type*} (I : X → Rep.{w} ℂ G) (packet : Set X) : Set (Rep.{w} ℂ G) :=
  {π | ∃ x ∈ packet, Nonempty (π ≅ Rep.of (langlandsQuotient (I x).ρ))}

/-- The pairs `(σ, r)` with `σ ∈ Π_{φ_M}` (`packet`) and `r` in the R-group `R σ` of `σ` in
`W(M)`: the representatives of the triples `(M, σ, r)` of `T_φ`, `M` the Levi of `φ` (fixed).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.6, 28.7).
See more: arthur-intro-trace-formula, §28, unnumbered (p. 212).
Catalogue: nt-con-the-basis-ttemp-g-and-packets-t-of-triplets-m-r. -/
def rGroupPairs {X W : Type*} [Group W] (packet : Set X) (R : X → Subgroup W) : Set (X × W) :=
  {τ | τ.1 ∈ packet ∧ τ.2 ∈ R τ.1}

/-- The packet `T_φ ⊆ T_temp(G, ζ)`: the classes of the pairs `rGroupPairs packet R` under
`w · (σ, r) = (w • σ, w r w⁻¹)`, `w ∈ W(M)` (`R_φ` may permute `Π_{φ_M}`).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.6, 28.7).
See more: arthur-intro-trace-formula, §28, unnumbered (p. 212).
Catalogue: nt-con-the-basis-ttemp-g-and-packets-t-of-triplets-m-r. -/
def rGroupPacket {X W : Type*} [Group W] [MulAction W X] (packet : Set X) (R : X → Subgroup W) :
    Set (Quot fun τ τ' : X × W => ∃ w : W, (w • τ.1, w * τ.2 * w⁻¹) = τ') :=
  Quot.mk _ '' rGroupPairs packet R

/-- The twist `Θ(τ_λ, γ) = Θ(τ, γ) e^{λ(H_G(γ))}` of a character by `λ ∈ a_{G,ℂ}^*` (likewise
`S_ell(φ_λ, δ) = S_ell(φ, δ) e^{λ(H_G(δ))}`).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, prose).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, display).
See more: arthur-intro-trace-formula, p. 208, prose.
Catalogue: nt-def-t-temp-ell-g-and-its-nontempered-twist-t-ell-g,
nt-con-the-sets-temp-2-g-2-g-temp-g-g. -/
def twistCharacter {ι : Type*} [Fintype ι] (H : G → ι → ℝ) (ν : ι → ℂ) (Θ : G → ℂ) : G → ℂ :=
  fun γ => Θ γ * Complex.exp (∑ i, ν i * H γ i)

/-- `T_{temp,ell}(G) = ⋃_ζ T_ell(G, ζ)` (likewise `Φ_{temp,2}(G) = ⋃_ζ Φ_2(G, ζ)`).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, prose).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, display).
See more: arthur-intro-trace-formula, p. 208, prose.
Catalogue: nt-def-t-temp-ell-g-and-its-nontempered-twist-t-ell-g,
nt-con-the-sets-temp-2-g-2-g-temp-g-g. -/
def temperedEllipticSet {Z X : Type*} (T : Z → Set X) : Set X :=
  {τ | ∃ ζ, τ ∈ T ζ}

/-- `T_ell(G) = {τ_λ | τ ∈ T, λ ∈ a_{G,ℂ}^*}` for `T = T_{temp,ell}(G)` (likewise `Φ_2(G)` from
`Φ_{temp,2}(G)`), as characters.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, prose).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, display).
See more: arthur-intro-trace-formula, p. 208, prose.
Catalogue: nt-def-t-temp-ell-g-and-its-nontempered-twist-t-ell-g,
nt-con-the-sets-temp-2-g-2-g-temp-g-g. -/
def ellipticTwistSet {ι : Type*} [Fintype ι] (H : G → ι → ℝ) (T : Set (G → ℂ)) : Set (G → ℂ) :=
  {Θ' | ∃ Θ ∈ T, ∃ ν, Θ' = twistCharacter H ν Θ}

/-- `⊔_{M} S(M)/W(M)`: over the Levi classes `M ∈ ℳ`, the `W(M)`-orbit spaces of `S(M) ⊆ X(M)`:
`T_temp(G)`, `T(G)` for `S(M) = T_{temp,ell}(M)`, `T_ell(M)`; `Φ_temp(G)`, `Φ(G)` for
`Φ_{temp,2}(M)`, `Φ_2(M)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, prose and display).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, display).
See more: arthur-intro-trace-formula, p. 208, prose.
Catalogue: nt-def-t-temp-g-and-t-g-built-from-levi-subgroups,
nt-con-the-sets-temp-2-g-2-g-temp-g-g. -/
def LeviOrbitUnion {ℳ : Type*} (W X : ℳ → Type*) [∀ M, Group (W M)] [∀ M, MulAction (W M) (X M)]
    (S : ∀ M, Set (X M)) : Type _ :=
  Σ M, Quot fun x y : S M => ∃ w : W M, w • (x : X M) = y

/-- `T(G, ζ) ⊆ F(G, ζ)` built from Levi subgroups: the union over the Levi classes `M` of the
images of `T_ell(M, ζ)` under induction `ind M` to `F(G, ζ)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 208, prose).
Catalogue: nt-def-the-basis-t-g-of-f-g. -/
def inducedEllipticSet {ℳ D : Type*} {X : ℳ → Type*} (ind : ∀ M, X M → D) (T : ∀ M, Set (X M)) :
    Set D :=
  ⋃ M, ind M '' T M

/-- `f_G(τ) = tr(R_Q(r, σ) I_Q(σ, f))` for `τ = (L, σ, r)`, with `R r = R_Q(r, σ)` and
`I f = I_Q(σ, f)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 207, prose).
See more: arthur-intro-trace-formula, p. 207, prose.
Catalogue: nt-con-the-distribution-f-g-attached-to-t-ell-g. -/
def ellipticDistribution {W H : Type*} (R : W → Module.End ℂ V) (I : H → Module.End ℂ V) (r : W)
    (f : H) : ℂ :=
  LinearMap.rangeTrace (R r * I f)

end Representation

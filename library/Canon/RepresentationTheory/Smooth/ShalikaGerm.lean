import Canon.RepresentationTheory.Smooth.InvariantDistribution
import Mathlib.LinearAlgebra.Semisimple

noncomputable section

open MeasureTheory Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable (K : Type*) [NormedField K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤]
  [Module.Finite K 𝔤] [TopologicalSpace 𝔤] (G : Type*) [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G 𝔤]

/-- The canonical Shalika germs `Γ_i` of the nilpotent orbits `O_i = Ad(G) N_i`. This is a
family of functions on `𝔤` (zero off `𝔤_rs`) with the following properties. For every
`f ∈ C_c^∞(𝔤)`, `O_X(f) = Σ_i μ_i(f) Γ_i(X)` for all regular `X` near `0`, where `μ_i` is the
orbital integral of `N_i` (Theorem 17.1). Also `Γ_i(X) = |α|^{d_i} Γ_i(α²X)` for all
`α ∈ F^×` and `X ∈ 𝔤_rs`, with `d_i = dim 𝔤 − dim 𝔤_{N_i} = dim O_i` (Lemma 17.3). The germ
`Γ_i` depends on the measures `μ` (for `O_X`) and `ν` (for `μ_i`).
See more: clay-harmonic-analysis-trace-formula, §17.8, following Lemma 17.3.
Catalogue: nt-def-shalika-germ. -/
structure ShalikaGerms (𝒯 : Set (Subgroup G)) (μ : ∀ T : 𝒯, QuotientHaarData G (T : Subgroup G))
    {ι : Type*} [Fintype ι] (N : ι → 𝔤)
    (ν : ∀ i, QuotientHaarData G (MulAction.stabilizer G (N i))) where
  /-- The germ `Γ_i : 𝔤 → ℂ` of the orbit of `N i`. -/
  germ : ι → 𝔤 → ℂ
  /-- `Γ_i` vanishes off `𝔤_rs` (the source's `Γ_i` is defined on `𝔤_rs` only). -/
  germ_eq_zero : ∀ i X, ¬IsRegular K X → germ i X = 0
  /-- The Shalika germ expansion of `O_X(f)` near `0`. -/
  expansion : ∀ f ∈ smoothCompactSupport 𝔤, ∀ᶠ X in 𝓝 0, IsRegular K X →
    MulAction.regularSemisimpleOrbitalIntegral 𝒯 μ X f =
      ∑ i, (ν i).orbitalIntegral (N i) f * germ i X
  /-- The homogeneity `Γ_i(X) = |α|^{d_i} Γ_i(α²X)`, `d_i = dim 𝔤 − dim 𝔤_{N i}`. -/
  homogeneous : ∀ i (α : K) X, α ≠ 0 → IsRegular K X →
    germ i X = ((‖α‖ ^ (finrank K 𝔤 - finrank K (LinearMap.ker (ad K 𝔤 (N i)))) : ℝ) : ℂ) *
      germ i (α ^ 2 • X)

variable {K G}

/-- The normalized Shalika germ `Γ̄_i(X) = |D(X)|^{1/2} Γ_i(X)`, where `D` is the Weyl
discriminant and `|·|` the normalised absolute value (the norm of `K`). Theorem 17.1 and its
variants hold with `O_X, Γ_i` replaced by `I_X, Γ̄_i`.
See more: clay-harmonic-analysis-trace-formula, §17.11, unnumbered.
Catalogue: nt-def-normalized-shalika-germ. -/
def ShalikaGerms.normalizedGerm {𝒯 : Set (Subgroup G)}
    {μ : ∀ T : 𝒯, QuotientHaarData G (T : Subgroup G)} {ι : Type*} [Fintype ι] {N : ι → 𝔤}
    {ν : ∀ i, QuotientHaarData G (MulAction.stabilizer G (N i))}
    (Γ : ShalikaGerms K G 𝒯 μ N ν) (i : ι) (X : 𝔤) : ℂ :=
  (√‖weylDiscriminant K X‖ : ℂ) * Γ.germ i X

variable (K G)

/-- Descent data for a germ expansion about a semisimple `S ∈ 𝔤` (§17.10). `H = G_S` and
`𝔥 = 𝔤_S` are embedded in `G` and `𝔤` by `φ` and `j`, with `φ` onto `stabilizer G S` and
`j` onto `ker(ad S)`, and `j` equivariant. The `Y i` are representatives, each appearing
exactly once, of the nilpotent `H`-orbits in `𝔥` (nilpotence through `ρ`). Finally
`Γ^H_i = germs.germ i` are canonical Shalika germs of `H` on `𝔥`. The orbital integrals `µ_{S+Y_i}`
over the `G`-orbits of `S + Y i` are `QuotientHaarData.jordanOrbitalIntegral S (j (Y i))`.
See more: clay-harmonic-analysis-trace-formula, §17.10, unnumbered.
Catalogue: nt-con-descent-data-for-a-germ-expansion-about-a-semisimple-element. -/
structure GermDescentData {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : 𝔤 →ₗ⁅K⁆ Module.End K W) (S : 𝔤) {H 𝔥 : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [LieRing 𝔥] [LieAlgebra K 𝔥] [Module.Finite K 𝔥]
    [TopologicalSpace 𝔥] [MulAction H 𝔥] (φ : H →* G) (j : 𝔥 →ₗ⁅K⁆ 𝔤)
    (𝒯H : Set (Subgroup H)) (μH : ∀ T : 𝒯H, QuotientHaarData H (T : Subgroup H))
    {ι : Type*} [Fintype ι] (Y : ι → 𝔥)
    (νH : ∀ i, QuotientHaarData H (MulAction.stabilizer H (Y i))) where
  /-- `S` is semisimple. -/
  isSemisimple : (ρ S).IsSemisimple
  /-- `φ : H → G` is injective. -/
  injective_φ : Function.Injective φ
  /-- `φ` is a topological embedding. -/
  isEmbedding_φ : IsEmbedding φ
  /-- `φ(H) = G_S`. -/
  range_φ : φ.range = MulAction.stabilizer G S
  /-- `j : 𝔥 → 𝔤` is injective. -/
  injective_j : Function.Injective j
  /-- `j` is a topological embedding. -/
  isEmbedding_j : IsEmbedding j
  /-- `j(𝔥) = 𝔤_S = ker(ad S)`. -/
  range_j : LinearMap.range (j : 𝔥 →ₗ[K] 𝔤) = LinearMap.ker (ad K 𝔤 S)
  /-- `j(Ad(h) Z) = Ad(φ h) j(Z)`. -/
  map_smul : ∀ (h : H) (Z : 𝔥), j (h • Z) = φ h • j Z
  /-- Each `Y i` is nilpotent. -/
  isNilpotent : ∀ i, IsNilpotent (ρ (j (Y i)))
  /-- Each nilpotent `Z ∈ 𝔥` is `H`-conjugate to `Y i` for exactly one `i`. -/
  existsUnique : ∀ Z : 𝔥, IsNilpotent (ρ (j Z)) → ∃! i, ∃ h : H, h • Y i = Z
  /-- The canonical Shalika germs `Γ^H_i` of `H` on `𝔥`. -/
  germs : ShalikaGerms K H 𝒯H μH Y νH

end LieAlgebra

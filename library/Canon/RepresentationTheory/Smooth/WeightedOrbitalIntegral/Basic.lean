import Canon.RepresentationTheory.Smooth.OrthogonalSet
import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic

noncomputable section

open MeasureTheory Set

variable {G : Type*} [Group G] [MeasurableSpace G]

namespace MeasureTheory.Measure

/-- The kernel `K(x,y) = ∫_G f₁(g) f₂(x⁻¹gy) dg` of the local trace formula on the group, for a
measure `dg` on `G` (the source: a Haar measure, `f₁, f₂ ∈ C_c^∞(G)`).
See more: clay-harmonic-analysis-trace-formula, §8.1, equations 8.1.1–8.1.2.
Catalogue: nt-con-kernel-function-k-x-y-and-its-diagonal-restriction-k-x-on-th. -/
def localTraceKernel (dg : Measure G) (f₁ f₂ : G → ℂ) (x y : G) : ℂ :=
  ∫ g, f₁ g * f₂ (x⁻¹ * g * y) ∂dg

/-- The diagonal restriction `K(x) = K(x,x) = ∫_G f₁(g) f₂(x⁻¹gx) dg` of the kernel.
See more: clay-harmonic-analysis-trace-formula, §8.1, equations 8.1.1–8.1.2.
Catalogue: nt-con-kernel-function-k-x-y-and-its-diagonal-restriction-k-x-on-th. -/
def localTraceKernelDiag (dg : Measure G) (f₁ f₂ : G → ℂ) (x : G) : ℂ :=
  dg.localTraceKernel f₁ f₂ x x

/-- The kernel `K(x) = ∫_𝔤 f₁(Y) f₂(x⁻¹Yx) dY` on `G` built from functions on the Lie algebra `𝔤`,
`x⁻¹Yx = x⁻¹ • Y` the adjoint action (the source: `dY` Haar, `f₁, f₂ ∈ C_c^∞(𝔤)`).
See more: clay-harmonic-analysis-trace-formula, §8.2, equation 8.2.1.
Catalogue: nt-con-kernel-function-k-x-on-the-lie-algebra. -/
def lieLocalTraceKernel {V : Type*} [MeasurableSpace V] [MulAction G V] (dY : Measure V)
    (f₁ f₂ : V → ℂ) (x : G) : ℂ :=
  ∫ Y, f₁ Y * f₂ (x⁻¹ • Y) ∂dY

end MeasureTheory.Measure

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (b : P.Base) (K : Subgroup G) (ϖ : Multiplicative N →* G) (μ : N)

/-- Arthur's truncation set `G_µ = ⋃ K π^ν K`, over the dominant `ν ∈ X_*(A)` with `ν ≤ µ`
(`ν ↦ π^ν` is `ϖ`). Under the Cartan decomposition it is a finite union of double cosets.
See more: clay-harmonic-analysis-trace-formula, §8.3, equation 8.3.2 and surrounding text.
Catalogue: nt-con-arthur-s-truncation. -/
def truncationSet : Set G :=
  ⋃ (ν : N) (_ : b.IsDominantCocharacter ν ∧ b.CocharacterLE ν μ),
    DoubleCoset.doubleCoset (ϖ (Multiplicative.ofAdd ν)) (K : Set G) (K : Set G)

/-- The truncation function `u_µ = 1_{G_µ} : G → ℝ`, the characteristic function of `G_µ`.
See more: clay-harmonic-analysis-trace-formula, §8.3, equation 8.3.2 and surrounding text.
Catalogue: nt-con-arthur-s-truncation. -/
def truncationFunction : G → ℝ :=
  (b.truncationSet K ϖ μ).indicator 1

/-- The truncated pairing `K^µ(f₁,f₂) = ∫_G u_µ(g) (∫_𝔤 f₁(Y) f₂(g⁻¹Yg) dY) dg` of
`f₁, f₂ : 𝔤 → ℂ` (the source: `dg` the Haar measure giving `K` measure `1`).
See more: clay-harmonic-analysis-trace-formula, §8.3, equation 8.3.2 and surrounding text.
Catalogue: nt-con-arthur-s-truncation. -/
def truncatedKernel {V : Type*} [MeasurableSpace V] [MulAction G V] (dg : Measure G)
    (dY : Measure V) (f₁ f₂ : V → ℂ) : ℂ :=
  ∫ g, (b.truncationFunction K ϖ μ g : ℂ) * dY.lieLocalTraceKernel f₁ f₂ g ∂dg

/-- The weight factor `u_M(h,g;µ) = ∫_{A_M} u_µ(h⁻¹ a g) da` on `G × G`, for a measure `da` on the
split component `A = A_M` (the source: the Haar measure giving `A_M ∩ K` measure `1`). It is left
`(A_M × A_M)`-invariant.
See more: clay-harmonic-analysis-trace-formula, equations (8.4.1)-(8.4.3), unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20.5 (20.5.1).
Catalogue: nt-con-the-weight-factor-u-m-h-g-mu-and-its-weyl-integration-rewrit,
nt-def-the-weight-factor-u-m-h-g-mu-and-its-m-x-m-invariant-majoran. -/
def truncatedWeightFactor (A : Subgroup G) (da : Measure A) (h g : G) : ℝ :=
  ∫ a, b.truncationFunction K ϖ μ (h⁻¹ * a * g) ∂da

/-- The `(M × M)`-invariant majorant `ū_M(h,g;µ) = |{ν ∈ Λ_M | ∃ m ∈ M, H_M(m) = ν, h⁻¹mg ∈ G_µ}|`
of `u_M`, for `H_M : M → Λ_M` (written multiplicatively); `⊤` if that set is infinite.
See more: clay-harmonic-analysis-trace-formula, §20.5 (20.5.1).
Catalogue: nt-def-the-weight-factor-u-m-h-g-mu-and-its-m-x-m-invariant-majoran. -/
def truncatedWeightMajorant (Mₗ : Subgroup G) {Λ : Type*} [AddCommGroup Λ] (H : Mₗ →* Multiplicative Λ)
    (h g : G) : ℕ∞ :=
  (H '' {m : Mₗ | h⁻¹ * m * g ∈ b.truncationSet K ϖ μ}).encard

end RootPairing.Base

namespace MeasureTheory.QuotientHaarData

variable [TopologicalSpace G] [BorelSpace G] {V : Type*} [MulAction G V]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Arthur's weighted orbital integral `WO_X(f) = ∫_{A_M\G} f(g⁻¹Xg) v_M(g) dġ`, with
`v_M = P.leviWeightFactor L Mₗ K U H e` Arthur's weight factor for the Levi `M` (roots `L`) and
`μ` quotient Haar data on the right cosets `A\G`, `A = A_M` (the source: `X ∈ 𝔱_reg`, `A_T = A_M`).
See more: clay-harmonic-analysis-trace-formula, §12.7, equation (12.7.1).
Catalogue: nt-def-weighted-orbital-integral-4. -/
def weightedOrbitalIntegral (P : RootPairing ι ℤ M N) (L : Set ι) (Mₗ K : Subgroup G)
    (U : Set ι → Subgroup G) (H : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L)))
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℤ (P.leviCorootKernel L)) {A : Subgroup G}
    (μ : QuotientHaarData G A) (X : V) (f : V → ℂ) : ℂ :=
  ∫ q, f (q.out⁻¹ • X) * ((P.leviWeightFactor L Mₗ K U H e q.out).toReal : ℂ) ∂μ.quot

end MeasureTheory.QuotientHaarData

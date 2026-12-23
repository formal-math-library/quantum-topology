import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic
import Canon.RepresentationTheory.Smooth.NilpotentOrbit
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilRepresentation
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The finite topology on `V* = Hom(V, R)`, viewed as a projective limit of discrete duals of
finite-dimensional pieces of `V`: the initial topology of the evaluations `φ ↦ φ(v)` into
discrete `R`.
See more: clay-harmonic-analysis-trace-formula, §26.3, unnumbered.
Catalogue: nt-def-weak-finite-topology-on-the-dual-of-a-vector-space. -/
@[instance_reducible]
def Module.Dual.finiteTopology (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V] :
    TopologicalSpace (Module.Dual R V) :=
  ⨅ v : V, TopologicalSpace.induced (fun φ : Module.Dual R V => φ v) ⊥

namespace SmoothCompactSupport

variable {X : Type*} [TopologicalSpace X]

/-- The support of a distribution `T ∈ C_c^∞(X)^*`: the points `x` such that every neighbourhood
`U ∋ x` carries some `f ∈ C_c^∞(X)` with `supp f ⊆ U` and `T(f) ≠ 0`.
See more: clay-harmonic-analysis-trace-formula, §26.1, unnumbered (prose).
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
def support (T : Module.Dual ℂ (smoothCompactSupport X)) : Set X :=
  {x | ¬ ∃ U ∈ 𝓝 x, ∀ f : smoothCompactSupport X, Function.support (f : X → ℂ) ⊆ U → T f = 0}

/-- The distributions supported in `S ⊆ X`: `supp T ⊆ S`.
See more: clay-harmonic-analysis-trace-formula, §26.1, unnumbered (prose).
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
def supportedIn (S : Set X) : Submodule ℂ (Module.Dual ℂ (smoothCompactSupport X)) where
  carrier := {T | support T ⊆ S}
  zero_mem' := fun _ hx => (hx ⟨Set.univ, Filter.univ_mem, fun f _ => LinearMap.zero_apply f⟩).elim
  add_mem' {T T'} hT hT' := by
    intro x hx
    by_contra hxS
    obtain ⟨U, hU, h⟩ := not_not.1 (Set.notMem_subset hT hxS)
    obtain ⟨U', hU', h'⟩ := not_not.1 (Set.notMem_subset hT' hxS)
    exact hx ⟨U ∩ U', Filter.inter_mem hU hU', fun f hf => by
      rw [LinearMap.add_apply, h f (hf.trans Set.inter_subset_left),
        h' f (hf.trans Set.inter_subset_right), add_zero]⟩
  smul_mem' c T hT := by
    intro x hx
    by_contra hxS
    obtain ⟨U, hU, h⟩ := not_not.1 (Set.notMem_subset hT hxS)
    exact hx ⟨U, hU, fun f hf => by rw [LinearMap.smul_apply, h f hf, smul_zero]⟩

/-- Notation plumbing: `T ∈ supportedIn S` iff `supp T ⊆ S`.
See more: clay-harmonic-analysis-trace-formula, §26.1, unnumbered (prose).
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
@[simp] theorem mem_supportedIn {S : Set X} {T : Module.Dual ℂ (smoothCompactSupport X)} :
    T ∈ supportedIn S ↔ support T ⊆ S := Iff.rfl

end SmoothCompactSupport

namespace MulAction

variable (G : Type*) [Group G] {𝔤 : Type*} [MulAction G 𝔤] [TopologicalSpace 𝔤]

/-- `T ∈ C_c^∞(𝔤)^*` is invariant: `T(f^g) = T(f)` for `g ∈ G`, `f ∈ C_c^∞(𝔤)`, `f^g = f ∘ Ad(g)`.
See more: clay-harmonic-analysis-trace-formula, §2.2, footnote 3.
Catalogue: nt-def-invariant-distribution-3. -/
def IsInvariantDistribution (T : Module.Dual ℂ (smoothCompactSupport 𝔤)) : Prop :=
  ∀ (g : G) (f f' : smoothCompactSupport 𝔤),
    (∀ X, (f' : 𝔤 → ℂ) X = (f : 𝔤 → ℂ) (g • X)) → T f' = T f

variable (𝔤) in
/-- `D(𝔤)^G`: the invariant distributions on `𝔤` (topology induced by `finiteTopology`).
See more: clay-harmonic-analysis-trace-formula, §27.1, unnumbered (prose).
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
def invariantDistributions : Submodule ℂ (Module.Dual ℂ (smoothCompactSupport 𝔤)) where
  carrier := {T | IsInvariantDistribution G T}
  zero_mem' _ _ _ _ := rfl
  add_mem' hT hT' g f f' h := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hT g f f' h, hT' g f f' h]
  smul_mem' c T hT g f f' h := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hT g f f' h]

/-- Notation plumbing: `T ∈ D(𝔤)^G` iff `T` is invariant.
See more: clay-harmonic-analysis-trace-formula, §27.1, unnumbered (prose).
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
@[simp] theorem mem_invariantDistributions {T : Module.Dual ℂ (smoothCompactSupport 𝔤)} :
    T ∈ invariantDistributions G 𝔤 ↔ IsInvariantDistribution G T := Iff.rfl

/-- `J(V)`: the invariant distributions on `𝔤` whose support is contained in `V` (in the source
`V` is invariant and bounded modulo conjugation).
See more: clay-harmonic-analysis-trace-formula, §26.1, unnumbered (prose).
Catalogue: nt-def-j-v-invariant-distributions-supported-in-v. -/
def invariantDistributionsSupportedIn (V : Set 𝔤) :
    Submodule ℂ (Module.Dual ℂ (smoothCompactSupport 𝔤)) :=
  invariantDistributions G 𝔤 ⊓ SmoothCompactSupport.supportedIn V

/-- `J(ω)`: the invariant distributions on `𝔤` supported in the closure of the `G`-saturation
`ᴳω = ⋃_g Ad(g) ω` of `ω ⊆ 𝔤`.
See more: clay-harmonic-analysis-trace-formula, §2.2, prose.
Catalogue: nt-def-space-of-invariant-distributions-supported-on-the-closure-of. -/
def invariantDistributionsOnSaturation (ω : Set 𝔤) :
    Submodule ℂ (Module.Dual ℂ (smoothCompactSupport 𝔤)) :=
  invariantDistributionsSupportedIn G (closure ((Set.univ : Set G) • ω))

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- `D(𝔤)_orb`: the span of the orbital integrals `O_X`, `X ∈ 𝔤`, taken with the quotient
measures `μ X` on `G_X \ G`; a linear form counts as `O_X` if it agrees with `O_X` on `C_c^∞(𝔤)`.
See more: clay-harmonic-analysis-trace-formula, §27.1, unnumbered (prose).
Catalogue: nt-def-d-g-g-and-d-g-orb. -/
def orbitalDistributions (μ : ∀ X : 𝔤, QuotientHaarData G (stabilizer G X)) :
    Submodule ℂ (Module.Dual ℂ (smoothCompactSupport 𝔤)) :=
  Submodule.span ℂ {T | ∃ X, ∀ f : smoothCompactSupport 𝔤, T f = (μ X).orbitalIntegral X f}

/-- `J(N)`: the span of the nilpotent orbital integrals `μ_O`, i.e. of the `O_X` with `X`
nilpotent, nilpotence being read through the representation `ρ` (`ρ(X)` nilpotent).
See more: clay-harmonic-analysis-trace-formula, §2.3.3, prose.
Catalogue: nt-def-space-of-invariant-distributions-spanned-by-nilpotent-orbita. -/
def nilpotentOrbitalDistributions {k W : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup W] [Module k W] (ρ : 𝔤 →ₗ⁅k⁆ Module.End k W)
    (μ : ∀ X : 𝔤, QuotientHaarData G (stabilizer G X)) :
    Submodule ℂ (Module.Dual ℂ (smoothCompactSupport 𝔤)) :=
  Submodule.span ℂ {T | ∃ X, IsNilpotent (ρ X) ∧
    ∀ f : smoothCompactSupport 𝔤, T f = (μ X).orbitalIntegral X f}

end MulAction

namespace LieAlgebra

/-- The Fourier transform on `𝔤`: `f̂(X) = ∫_𝔤 f(Y) Λ(B(Y, X)) dY`, for a measure `dY` (Haar), a
bilinear form `B` (nondegenerate, symmetric, invariant) and an additive character `Λ` of `k`.
See more: clay-harmonic-analysis-trace-formula, §2.2, prose.
Catalogue: nt-con-fourier-transform-lie-algebra-via-an-additive-character. -/
def fourierTransform {k 𝔤 : Type*} [CommRing k] [AddCommGroup 𝔤] [Module k 𝔤]
    [MeasurableSpace 𝔤] (Λ : AddChar k Circle) (B : LinearMap.BilinForm k 𝔤) (dY : Measure 𝔤)
    (f : 𝔤 → ℂ) : 𝔤 → ℂ :=
  VectorFourier.fourierIntegral Λ dY (-B) f

/-- `μ̂_H(f) = μ_H(f̂)` for `H ∈ 𝔥' = 𝔥 ∩ 𝔤_rs` (`𝔥` a Cartan subalgebra in the source) and
`f ∈ C_c^∞(𝔤)`, with `μ_H` the orbital integral for the quotient measure `μ` on `T \ G`.
See more: clay-harmonic-analysis-trace-formula, §2.2, eq. (*).
Catalogue: nt-con-the-map-h-f-h-f-on-h-cc-g. -/
def fourierOrbitalIntegral {k 𝔤 G : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [Module.Finite k 𝔤] [Module.Free k 𝔤] [TopologicalSpace 𝔤] [MeasurableSpace 𝔤] [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MulAction G 𝔤] {T : Subgroup G}
    (𝔥 : LieSubalgebra k 𝔤) (μ : QuotientHaarData G T) (Λ : AddChar k Circle)
    (B : LinearMap.BilinForm k 𝔤) (dY : Measure 𝔤)
    (H : {H : 𝔤 // H ∈ 𝔥 ∧ LieAlgebra.IsRegular k H}) (f : smoothCompactSupport 𝔤) : ℂ :=
  μ.orbitalIntegral (H : 𝔤) (fourierTransform Λ B dY f)

end LieAlgebra

/-- The depth of a character `χ` of `k^×` relative to a valuation subring `R` with maximal ideal
`℘`: the least `d` with `χ` trivial on `1 + ℘^{d+1}` (`⊤` if none); so depth `m − 1` (`m > 1`)
iff `χ` is trivial on `1 + ℘^m` but not on `1 + ℘^{m−1}`.
See more: clay-harmonic-analysis-trace-formula, §2.1, prose.
Catalogue: nt-def-depth-of-a-character. -/
def ValuationSubring.characterDepth {k : Type*} [Field k] (R : ValuationSubring k)
    (χ : kˣ →* ℂˣ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∀ u : kˣ, (∃ y ∈ IsLocalRing.maximalIdeal R ^ (d + 1), (u : k) = 1 + y) →
    χ u = 1), (d : ℕ∞)

/-- The distribution `Θ_χ(f) = ∫ χ(x) f(x) dx` on `C_c^∞(M)` attached to a continuous character
`χ` of `M` (`M = k^×` in the source), for a measure `dx` finite on compacts (a Haar measure).
See more: clay-harmonic-analysis-trace-formula, §2.1, prose.
Catalogue: nt-def-distribution-associated-to-a-multiplicative-character-of-k. -/
def MonoidHom.characterDistribution {M : Type*} [Group M] [TopologicalSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (χ : M →* ℂˣ) (hχ : Continuous χ) : Module.Dual ℂ (smoothCompactSupport M) where
  toFun f := ∫ x, (χ x : ℂ) * (f : M → ℂ) x ∂μ
  map_add' f g := by
    have hint : ∀ h : smoothCompactSupport M,
        Integrable (fun x => (χ x : ℂ) * (h : M → ℂ) x) μ := fun h =>
      ((Units.continuous_val.comp hχ).mul h.2.1.continuous).integrable_of_hasCompactSupport
        h.2.2.mul_left
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (hint f) (hint g)
  map_smul' c f := by
    show ∫ x, (χ x : ℂ) * (c * (f : M → ℂ) x) ∂μ = c * ∫ x, (χ x : ℂ) * (f : M → ℂ) x ∂μ
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

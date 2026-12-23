import Canon.RepresentationTheory.Smooth.Distribution
import Canon.RepresentationTheory.Smooth.Measure
import Mathlib.Analysis.Fourier.FourierTransform

open MeasureTheory
open scoped Topology

namespace TdDistribution

variable {X : Type*} [TopologicalSpace X]

/-- The support of a distribution `T` on `X`: the points `x` such that every neighbourhood `U`
of `x` carries a test function `f ∈ C_c^∞(X)` with `supp f ⊆ U` and `T f ≠ 0`, i.e. the
complement of the biggest open set on which (the restriction of) `T` is zero.
See more: clay-harmonic-analysis-trace-formula, §25.1, unnumbered.
Catalogue: nt-def-support-of-a-distribution. -/
def support (T : Module.Dual ℂ (smoothCompactSupport X)) : Set X :=
  {x | ∀ U ∈ 𝓝 x,
    ∃ f : smoothCompactSupport X, Function.support (f : X → ℂ) ⊆ U ∧ T f ≠ 0}

/-- `J(ω)`: the subspace of distributions on `X` whose support is contained in `ω`; for `X = k`
a `p`-adic field and `ω = ℘^m` this is `J(℘^m)`.
See more: clay-harmonic-analysis-trace-formula, §2.1, prose (p. 524).
Catalogue: nt-def-space-of-distributions-on-k-supported-in-m. -/
def supportedIn (S : Set X) : Submodule ℂ (Module.Dual ℂ (smoothCompactSupport X)) where
  carrier := {T | support T ⊆ S}
  zero_mem' := by
    intro x hx
    obtain ⟨f, -, hf⟩ := hx Set.univ Filter.univ_mem
    exact absurd (LinearMap.zero_apply f) hf
  add_mem' {a b} ha hb := by
    intro x hx
    by_contra hxS
    have h1 : x ∉ support a := fun h => hxS (ha h)
    have h2 : x ∉ support b := fun h => hxS (hb h)
    simp only [support, Set.mem_ofPred_eq] at h1 h2
    push Not at h1 h2
    obtain ⟨U, hU, hUa⟩ := h1
    obtain ⟨V, hV, hVb⟩ := h2
    obtain ⟨f, hf, hab⟩ := hx (U ∩ V) (Filter.inter_mem hU hV)
    exact hab (by rw [LinearMap.add_apply, hUa f (hf.trans Set.inter_subset_left),
      hVb f (hf.trans Set.inter_subset_right), add_zero])
  smul_mem' c a ha := by
    intro x hx
    refine ha fun U hU => ?_
    obtain ⟨f, hf, hca⟩ := hx U hU
    exact ⟨f, hf, fun h => hca (by rw [LinearMap.smul_apply, h, smul_zero])⟩

/-- The Dirac distribution `δ_x : f ↦ f(x)` on `C_c^∞(X)`; at `x = 0 ∈ k` this is `μ_0`.
See more: clay-harmonic-analysis-trace-formula, §2.1, prose (p. 524).
Catalogue: nt-def-evaluation-at-0-distribution-0-on-cc-k. -/
def dirac (x : X) : Module.Dual ℂ (smoothCompactSupport X) where
  toFun f := (f : X → ℂ) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {𝕜 V : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  (e : AddChar 𝕜 Circle) (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
  (B : LinearMap.BilinForm 𝕜 V)

/-- The Fourier transform `f ↦ f̂`, `f̂(Y) = ∫_V f(X) ψ(B(X, Y)) dX`, on `C_c^∞(V)`, for a
continuous character `ψ = e`, a continuous bilinear form `B` and a measure `dX = μ`, given that
`f̂ ∈ C_c^∞(V)` for every `f ∈ C_c^∞(V)` (`hF`; a theorem in the source's setting).
See more: clay-harmonic-analysis-trace-formula, Introduction, unnumbered, prose, p. 396.
See more: clay-harmonic-analysis-trace-formula, equation (10.4.3), §10.4.
Catalogue: nt-def-fourier-transform-of-a-distribution. -/
noncomputable def testFunctionFourier (he : Continuous e)
    (hB : Continuous fun p : V × V => B p.1 p.2)
    (hF : ∀ f ∈ smoothCompactSupport V,
      VectorFourier.fourierIntegral e μ (-B) f ∈ smoothCompactSupport V) :
    smoothCompactSupport V →ₗ[ℂ] smoothCompactSupport V where
  toFun f := ⟨VectorFourier.fourierIntegral e μ (-B) f, hF _ f.2⟩
  map_add' f g := Subtype.ext <| by
    have hB' : Continuous fun p : V × V => (-B) p.1 p.2 := continuous_neg.comp hB
    simp only [Submodule.coe_add]
    exact VectorFourier.fourierIntegral_add he hB'
      (f.2.1.continuous.integrable_of_hasCompactSupport (μ := μ) f.2.2)
      (g.2.1.continuous.integrable_of_hasCompactSupport (μ := μ) g.2.2)
  map_smul' c f := Subtype.ext <| by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    exact VectorFourier.fourierIntegral_const_smul e μ (-B) _ c

/-- The Fourier transform `T ↦ T̂` of distributions on `V`, `T̂(f) = T(f̂)` for
`f ∈ C_c^∞(V)`, the transpose of the Fourier transform `testFunctionFourier` of test functions.
See more: clay-harmonic-analysis-trace-formula, Introduction, unnumbered, prose, p. 396.
See more: clay-harmonic-analysis-trace-formula, equation (10.4.3), §10.4.
Catalogue: nt-def-fourier-transform-of-a-distribution,
nt-def-fourier-transform-of-a-distribution-2. -/
noncomputable def fourierTransform (he : Continuous e)
    (hB : Continuous fun p : V × V => B p.1 p.2)
    (hF : ∀ f ∈ smoothCompactSupport V,
      VectorFourier.fourierIntegral e μ (-B) f ∈ smoothCompactSupport V) :
    Module.Dual ℂ (smoothCompactSupport V) →ₗ[ℂ] Module.Dual ℂ (smoothCompactSupport V) :=
  (testFunctionFourier e μ B he hB hF).dualMap

end TdDistribution

namespace LinearMap.BilinForm

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The Pontryagin dual lattice `L^⊥` of `L`: identifying `V` with its Pontryagin dual through
`Y ↦ (X ↦ ψ(B(X, Y)))`, the elements `Y` whose character is trivial on `L`, i.e.
`ψ(B(X, Y)) = 1` for all `X ∈ L`.
See more: clay-harmonic-analysis-trace-formula, §26.2, unnumbered (prose).
Catalogue: nt-def-pontryagin-dual-lattice. -/
def pontryaginDualLattice (B : LinearMap.BilinForm k V) (ψ : AddChar k ℂ) (L : AddSubgroup V) :
    AddSubgroup V where
  carrier := {Y | ∀ X ∈ L, ψ (B X Y) = 1}
  zero_mem' X _ := by simp only [map_zero, AddChar.map_zero_eq_one]
  add_mem' {Y Y'} hY hY' X hX := by
    rw [map_add, AddChar.map_add_eq_mul, hY X hX, hY' X hX, one_mul]
  neg_mem' {Y} hY X hX := by
    have h := hY X hX
    rw [map_neg]
    calc ψ (-(B X Y)) = ψ (B X Y) * ψ (-(B X Y)) := by rw [h, one_mul]
      _ = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

end LinearMap.BilinForm

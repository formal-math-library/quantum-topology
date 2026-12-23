/-
Infinitesimal gauge transformations and parallel sections of the adjoint bundle.
-/
import Canon.Gauge.TwistedCohomology
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Parallel sections of the adjoint bundle

Let `M` be a smooth manifold and `G` a group of matrices with Lie algebra `𝔤`, given as a submonoid
of a real normed algebra `𝔸`.  The adjoint bundle of the trivial principal `G`-bundle over `M` is
the product of `M` and `𝔤`, so that its sections are the smooth maps from `M` to `𝔤`, the
infinitesimal gauge transformations.  A connection `A` gives the covariant derivative
`d_A f = df + [A, f]` of sections and the covariant exterior derivative of forms.  The sections with
`d_A f = 0`, the parallel ones, form the Lie algebra of the group of the gauge transformations that
fix `A`.

## Main definitions

* `Published2.GaugeTheory.infinitesimalGauge I M G`: the infinitesimal gauge transformations.
* `Published2.GaugeTheory.IsCovariantlyClosed A η`: the form `η` is smooth and `d_A η = 0`.
* `Published2.GaugeTheory.parallelSections A`: the parallel sections of the adjoint bundle.
-/

noncomputable section

namespace Published2.GaugeTheory

open Gauge
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The real vector space of the **infinitesimal gauge transformations** of the trivial principal
`G`-bundle over the manifold `M`, for a group `G` of matrices: the smooth maps from `M` to the Lie
algebra of `G`, that is, the smooth sections of the adjoint bundle.

See more: cmr-classical-bv-theories p.34
See more: freed-classical-chern-simons p.24
Convention: the values lie in the real span of `Gauge.lieAlgebra G`, which is that set itself when it is a real subspace, as for `SU(n)`. -/
def infinitesimalGauge (G : Submonoid 𝔸) : Submodule ℝ (M → 𝔸) where
  carrier := {f | ContMDiff I 𝓘(ℝ, 𝔸) ∞ f ∧ ∀ x, f x ∈ Submodule.span ℝ (lieAlgebra G)}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x => add_mem (hf.2 x) (hg.2 x)⟩
  zero_mem' := ⟨contMDiff_const, fun _ => zero_mem _⟩
  smul_mem' c _ hf := ⟨(c • ContinuousLinearMap.id ℝ 𝔸).contMDiff.comp hf.1,
    fun x => Submodule.smul_mem _ c (hf.2 x)⟩

variable {I M} {G : Submonoid 𝔸}

private theorem mdifferentiableAt_of_mem {f : M → 𝔸} (hf : f ∈ infinitesimalGauge I M G) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, 𝔸) f x :=
  (hf.1 x).mdifferentiableAt (by simp)

variable [IsManifold I ∞ M]

/-- The form `η` with values in the algebra `𝔸` is **covariantly closed** for the connection `A`:
it is smooth and its covariant exterior derivative `d_A η = dη + [A ∧ η]` vanishes.  The covariantly
closed one-forms with values in the Lie algebra are the infinitesimal deformations of a flat
connection `A` among the flat connections.

See more: andersen-asymptotic-faithfulness p.5
See more: andersen-asymptotic-faithfulness p.5
See more: teleman-five-lectures-tft p.7
Convention: for forms of every degree with values in `𝔸`; the source takes one-forms with values in the adjoint bundle, that is, in the Lie algebra of `G`. -/
def IsCovariantlyClosed (A : Connection I M G) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) : Prop :=
  Manifold.IsSmoothForm I η ∧ A.covariantExtDeriv η = 0

/-- The real vector space of the **parallel sections** of the adjoint bundle for a connection `A` on
the trivial principal `G`-bundle over the manifold `M`: the smooth maps `f` from `M` to the Lie
algebra of `G` with `d_A f = df + [A, f] = 0`.

See more: standard textbooks
See more: andersen-asymptotic-faithfulness p.5
See more: teleman-five-lectures-tft p.7
Convention: the derivative `df` is that of `f` as a map to the algebra `𝔸`, whose commutator is the bracket. -/
def parallelSections (A : Connection I M G) : Submodule ℝ (M → 𝔸) where
  carrier := {f | f ∈ infinitesimalGauge I M G ∧
    ∀ (x : M) (v : TangentSpace I x), mvfderiv I f x v + (A x ![v] * f x - f x * A x ![v]) = 0}
  add_mem' := fun {f g} hf hg => ⟨add_mem hf.1 hg.1, fun x v => by
    have h : mvfderiv I (f + g) x v = mvfderiv I f x v + mvfderiv I g x v := by
      rw [mvfderiv_add (mdifferentiableAt_of_mem hf.1 x) (mdifferentiableAt_of_mem hg.1 x)]
      rfl
    rw [h, Pi.add_apply, mul_add, add_mul]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) (hf.2 x v) (hg.2 x v)).trans (add_zero 0))
    abel⟩
  zero_mem' := ⟨zero_mem _, fun x v => by
    rw [mvfderiv_zero, zero_apply, Pi.zero_apply, mul_zero, zero_mul, sub_zero, add_zero]⟩
  smul_mem' := fun c f hf => ⟨Submodule.smul_mem _ c hf.1, fun x v => by
    have h : mvfderiv I (c • f) x v = c • mvfderiv I f x v := by
      have h1 := (mdifferentiableAt_of_mem hf.1 x).hasMFDerivAt.const_smul c
      show NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) (c • f) x v) = _
      rw [h1.mfderiv]
      rfl
    rw [h, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add, hf.2 x v,
      smul_zero]⟩

end Published2.GaugeTheory

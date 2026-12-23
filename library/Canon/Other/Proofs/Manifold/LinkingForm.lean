import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The linking form of an oriented 3-manifold

Two torsion classes in the first homology are represented by a knot `K` and a closed curve `γ`
disjoint from it. In the complement of `K` a nonzero multiple `k γ` is homologous to a multiple
`m μ` of the meridian of `K`, and the classes link to `m / k` modulo `1`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open FundamentalGroup in
/-- The class of a closed curve in the first homology at `x₀`, carried there along a path. -/
def curveHomologyClass {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : C(Circle, X))
    (p : Path (γ 1) x₀) : AbelianizedFundamentalGroup X x₀ :=
  abelianizedClass (fundamentalGroupMulEquivOfPath p (curveClass γ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : ManifoldOrientation I M} {K : Set M} {τ : Circle × ℂ → M}

/-- The core of an oriented tube, as a closed curve. -/
def IsOrientedTube.core (hτ : IsOrientedTube o K τ) : C(Circle, M) :=
  ⟨fun z => τ (z, 0), hτ.isOpenEmbedding.continuous.comp (by fun_prop)⟩

/-- The meridian `w ↦ τ (1, w)` of an oriented tube, in the complement of its knot. -/
def IsOrientedTube.meridian (hτ : IsOrientedTube o K τ) : C(Circle, ↥Kᶜ) :=
  ⟨fun w => ⟨τ (1, (w : ℂ)), hτ.notMem (Circle.coe_ne_zero w)⟩,
    (hτ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The pairing `lk` on the torsion of the first homology is the linking form of the oriented
3-manifold: whenever the core of an oriented tube about `K` represents `b`, a closed curve `γ` off
`K` represents `a`, and `k γ` is homologous to `m` meridians in the complement of `K`, with `k`
nonzero, the value `lk a b` is `m / k` modulo `1`.

-/
def IsLinkingForm (o : ManifoldOrientation I M) (x₀ : M)
    (lk : Submodule.torsion ℤ (AbelianizedFundamentalGroup M x₀) →+
      Submodule.torsion ℤ (AbelianizedFundamentalGroup M x₀) →+ AddCircle (1 : ℚ)) : Prop :=
  ∀ (a b : Submodule.torsion ℤ (AbelianizedFundamentalGroup M x₀)) (K : Set M) (τ : Circle × ℂ → M)
    (hτ : IsOrientedTube o K τ) (γ : C(Circle, ↥Kᶜ)) (p : Path (γ 1 : M) x₀)
    (q : Path (hτ.core 1) x₀) (r : Path (γ 1) (hτ.meridian 1)) (k m : ℤ),
    curveHomologyClass ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M)).comp γ) p = a →
    curveHomologyClass hτ.core q = b → k ≠ 0 →
    k • curveHomologyClass γ r = m • abelianizedClass (curveClass hτ.meridian) →
    lk a b = ((m / k : ℚ) : AddCircle (1 : ℚ))

end Canon

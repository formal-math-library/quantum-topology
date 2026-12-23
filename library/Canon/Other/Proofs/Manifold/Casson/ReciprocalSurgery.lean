import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Surgery with coefficient `1 / n` on a knot in an oriented 3-manifold

A knot is given with an oriented tubular neighbourhood `τ : S¹ × ℂ → M` whose longitude is
null-homologous in the complement of the knot. The surgered manifold is the open gluing of that
complement with a new open solid torus, by a map which sends the meridian of the new torus to
the curve `μ + n λ`.
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- Coordinates `(t, x, y) ↦ (exp (i t), x + i y)` on the open solid torus. -/
def solidTorusCoord (v : EuclideanSpace ℝ (Fin 3)) : Circle × ℂ :=
  (Circle.exp (v 0), ⟨v 1, v 2⟩)

/-- An oriented tube of a knot `K` in an oriented 3-manifold: a smooth open embedding of
`S¹ × ℂ` carrying `S¹ × {0}` onto `K` and preserving orientation.

-/
structure IsOrientedTube (o : ManifoldOrientation I X) (K : Set X) (τ : Circle × ℂ → X) :
    Prop where
  isOpenEmbedding : IsOpenEmbedding τ
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ
  range_core : Set.range (fun z : Circle => τ (z, 0)) = K
  orientation : ∀ v : EuclideanSpace ℝ (Fin 3), ∃ h : finrank ℝ E = 3,
    IsPositiveFrame (o.orient (τ (solidTorusCoord v))) fun i =>
      differential (𝓡 3) I (τ ∘ solidTorusCoord) v (EuclideanSpace.single (Fin.cast h i) 1)

variable {o : ManifoldOrientation I X} {K : Set X} {τ : Circle × ℂ → X}

lemma IsOrientedTube.notMem (hτ : IsOrientedTube o K τ) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    τ p ∉ K := by
  rw [← hτ.range_core]
  rintro ⟨z, hz⟩
  exact hp (congrArg Prod.snd (hτ.isOpenEmbedding.injective hz)).symm

/-- The longitude `z ↦ τ (z, 1)` of an oriented tube, in the complement of its knot. -/
def IsOrientedTube.longitude (hτ : IsOrientedTube o K τ) : C(Circle, ↥Kᶜ) :=
  ⟨fun z => ⟨τ (z, 1), hτ.notMem one_ne_zero⟩,
    (hτ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- An oriented tube is Seifert framed when its longitude is null-homologous in the complement
of the knot, that is, when it is a preferred longitude.
-/
def IsSeifertFramedTube (o : ManifoldOrientation I X) (K : Set X) (τ : Circle × ℂ → X) :
    Prop :=
  ∃ hτ : IsOrientedTube o K τ, IsNullHomologousCurve hτ.longitude

/-- The change of coordinates `(z, x) ↦ (z u⁻ⁿ, x)`, with `u = x / |x|`, on the open solid torus
without its core: it carries the curve `u ↦ (uⁿ, u)`, which is `μ + n λ`, to the meridian. -/
def reciprocalTwist (n : ℤ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1 * Circle.exp p.2.arg ^ (-n), p.2)

/-- The maps `τ`, `σ` and `ψ` exhibit the oriented manifold `N` as the result of surgery with
coefficient `1 / n` on the knot `K` in the oriented manifold `M`: `τ` is a Seifert-framed tube of
`K`, `ψ` carries the complement of `K` diffeomorphically and preserving orientation onto the
complement of the core of the open solid torus `σ`, and `τ (z, x)` goes to `σ (z u⁻ⁿ, x)`, with
`u = x / |x|`.

-/
structure IsReciprocalGluing (o : ManifoldOrientation (𝓡 3) M) (o' : ManifoldOrientation (𝓡 3) N)
    (K : Set M) (n : ℤ) (τ : Circle × ℂ → M) (σ : Circle × ℂ → N) (ψ : M → N) : Prop where
  tube : IsSeifertFramedTube o K τ
  newTube_isOpenEmbedding : IsOpenEmbedding σ
  newTube_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ Kᶜ
  injOn : Set.InjOn ψ Kᶜ
  image_compl : ψ '' Kᶜ = (Set.range fun z : Circle => σ (z, 0))ᶜ
  orientation : ∀ p ∉ K, PreservesOrientation (differential (𝓡 3) (𝓡 3) ψ p).toLinearMap
    (o.orient p) (o'.orient (ψ p))
  gluing : ∀ (z : Circle) (x : ℂ), x ≠ 0 → ψ (τ (z, x)) = σ (reciprocalTwist n (z, x))

/-- The oriented manifold `N` is the result of surgery with coefficient `1 / n` on the knot `K`
in the oriented manifold `M`: some maps exhibit it as such.

-/
def IsReciprocalSurgery (o : ManifoldOrientation (𝓡 3) M) (o' : ManifoldOrientation (𝓡 3) N)
    (K : Set M) (n : ℤ) : Prop :=
  ∃ τ σ ψ, IsReciprocalGluing o o' K n τ σ ψ

end Canon

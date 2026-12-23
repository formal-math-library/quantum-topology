/-
Canonical neighbourhoods in a Ricci flow with surgery.
-/
import Canon.Published5.RicciSurgery.Cap
import Canon.Published5.RicciSurgery.SectionalCurvatures
import Canon.Published5.RicciSurgery.StrongNeck
import Canon.Riemannian.Ball
import Canon.Riemannian.VolumeMeasure
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Canonical neighbourhoods

* `Published5.RicciSurgery.SurgeryFlow.IsCanonicalNeighbourhood F ε C j t x U`: the set `U` is a
  canonical neighbourhood of the point `x` at the time `t` of the Ricci flow with surgery `F`.
-/

open scoped Manifold ContDiff
open Metric Set

universe u

namespace Published5.RicciSurgery

open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The subset `U` is an `ε`-round component of the three-manifold with metric `g`: after scaling,
`g` is within `ε` there of a metric `k` of constant sectional curvature one. -/
def IsRound {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (ε : ℝ) (g : RiemannianMetric 3 M) (U : Set M) : Prop :=
  IsClopen U ∧ IsConnected U ∧ ∃ k : RiemannianMetric 3 M,
    (∀ y ∈ U, sectionalCurvatures k y ⊆ {1}) ∧
    ∃ c ∈ Ioi (0 : ℝ), ∀ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, e.source ⊆ U →
      IsCloseOn ε (chartMetric k.inner e) (fun y => c • chartMetric g.inner e y) e.target

namespace SurgeryFlow

/-- The set `U` is of one of the three kinds of canonical neighbourhoods of the point `x`, at the
time `t` of the Ricci flow with surgery `F`, that need not be round: it is a strong `ε`-neck with
centre `x`, an `ε`-cap with `x` in its core, or a component that is diffeomorphic to the
three-sphere or the real projective three-space and has sectional curvatures more than `R / C` for
the scalar curvature `R` at `x`. -/
def IsCanonicalPiece (F : SurgeryFlow.{u}) (ε C : ℝ) (j : Fin (F.card + 1))
    (t : Icc (F.start j) (F.finish j)) (x : F.carrier j) (U : Set (F.carrier j)) : Prop :=
  (∃ e, F.IsStrongNeck ε j t x e ∧ e.source = U) ∨
    (∃ V e, IsCap ε (F.metric j t) x V e ∧ V ∪ e.source = U) ∨
      ∃ π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → F.carrier j,
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π ∧ range π = U ∧
          (Function.Injective π ∨ ∀ p q, π p = π q ↔ q = p ∨ q = -p) ∧
          ∀ y ∈ U, sectionalCurvatures (F.metric j t) y ⊆
            Ioi (scalarCurvature (F.metric j t) x / C)

/-- The set `U` is a canonical neighbourhood, with the constants `ε` and `C`, of the point `x` at
the time `t` of the Ricci flow with surgery `F`, on the manifold number `j`. Let `R` be the scalar
curvature at `x`.

* The set `U` is a strong `ε`-neck with centre `x`, an `ε`-cap with `x` in its core, or a component
  that is diffeomorphic to the three-sphere or the real projective three-space and has sectional
  curvatures more than `R / C`, and its volume is more than `R ^ (-3 / 2) / C`; or it is a component
  of constant positive sectional curvature, up to `ε`.
* It lies between two balls about `x` of radii `σ` and `2 σ`, where `σ < C R ^ (-1 / 2)`.
* In `U` the scalar curvature is between `R / C` and `C R`.
* At `x` the derivatives of the scalar curvature are at most `C R ^ (3 / 2)` in space and `C R ^ 2`
  in time.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, 1.5
See more: Morgan, Tian (2007), Ricci Flow and the Poincaré Conjecture, ε-round component
Convention: C is larger than both constants C₁ and C₂ of Perelman; in an ancient solution a round component has exactly constant curvature, and near one, as in a flow with surgery, up to ε. -/
structure IsCanonicalNeighbourhood (F : SurgeryFlow.{u}) (ε C : ℝ) (j : Fin (F.card + 1))
    (t : Icc (F.start j) (F.finish j)) (x : F.carrier j) (U : Set (F.carrier j)) : Prop where
  /-- The neighbourhood is of one of four kinds; if it is not round, its volume is not small. -/
  isCanonical : F.IsCanonicalPiece ε C j t x U ∧
      Riemannian.volumeMeasure (F.metric j t) U ∈
        Ioi (ENNReal.ofReal ((√(scalarCurvature (F.metric j t) x))⁻¹ ^ 3 / C)) ∨
    IsRound ε (F.metric j t) U
  /-- It lies between two balls about `x`. -/
  exists_ball : ∃ σ ∈ Ioo 0 (C * (√(scalarCurvature (F.metric j t) x))⁻¹),
    Riemannian.ball (F.metric j t) x σ ⊆ U ∧ U ⊆ Riemannian.ball (F.metric j t) x (σ + σ)
  /-- In the neighbourhood the scalar curvature is comparable to that at `x`. -/
  scalarCurvature_mem (y : F.carrier j) : y ∈ U → scalarCurvature (F.metric j t) y ∈
    Ioo (scalarCurvature (F.metric j t) x / C) (C * scalarCurvature (F.metric j t) x)
  /-- At `x` the scalar curvature has a small gradient … -/
  abs_mfderiv_le (v : TangentSpace (𝓡 3) x) :
    abs (α := ℝ) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (scalarCurvature (F.metric j t)) x v) ≤
      C * √(scalarCurvature (F.metric j t) x) ^ 3 * √((F.metric j t).inner x v v)
  /-- … and changes slowly. -/
  abs_derivWithin_le :
    |derivWithin (fun s => scalarCurvature (F.metric j s) x) (Icc (F.start j) (F.finish j)) t| ≤
      C * scalarCurvature (F.metric j t) x ^ 2

end SurgeryFlow

end Published5.RicciSurgery

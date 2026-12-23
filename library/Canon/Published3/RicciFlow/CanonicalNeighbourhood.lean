/-
Canonical neighbourhoods in Riemannian three-manifolds.
-/
import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.RicciFlow.Neck
import Canon.Published3.Riemannian.Diameter
import Canon.Published3.Riemannian.LaplaceBeltrami
import Canon.Published3.Riemannian.MetricCloseness
import Canon.Published3.Riemannian.RicciNorm
import Canon.Published3.Riemannian.SectionalCurvatureIn
import Canon.Riemannian.Ball
import Canon.Riemannian.VolumeMeasure
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Canonical neighbourhoods

At points of large scalar curvature a Ricci flow on a closed three-manifold looks like a neck, like
a cap that closes off a neck, or like a closed manifold of positive curvature.

* `Published3.RicciFlow.IsCap g ε C U φ`: the open set `U` is an `(ε, C)`-cap, the end of which is
  the neck `φ`.
* `Published3.RicciFlow.IsCapPoint g ε C x`: the point `x` lies in the core of an `(ε, C)`-cap.
* `Published3.RicciFlow.IsPositiveComponentPoint g C x`: the component of `x` is a `C`-component, a
  three-sphere or projective space of positive curvature and bounded geometry.
* `Published3.RicciFlow.IsRoundComponentPoint g ε x`: the component of `x` is `ε`-round.
* `Published3.RicciFlow.IsCanonicalAt g ε C x`: the point `x` has an `(ε, C)`-canonical
  neighbourhood.
* `Published3.RicciFlow.HasCanonicalNeighbourhoods g ε C r`: so has every point of scalar curvature
  at least `r⁻²`.
-/

open scoped Manifold ContDiff
open Bundle TopologicalSpace

namespace Published3.RicciFlow

open _root_.Riemannian (ball scaleMetric volumeMeasure)
open Published3.Riemannian (IsMetricWithin SectionalCurvatureIn diameter gradientNormSqAt
  laplaceBeltrami ricciNormSqAt scalarCurvatureAt)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The connected component of the point `x` of a manifold, as an open submanifold. -/
def component (x : M) : Opens M where
  carrier := connectedComponent x
  is_open' :=
    haveI := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    isOpen_connectedComponent

variable [IsManifold (𝓡 3) ∞ M]

/-- The part of a cap `U` outside of its end, the neck `φ`: the closure of the core. -/
def closedCapCore (ε : ℝ) (U : Opens M) (φ : EuclideanSpace ℝ (Fin 3) → M) : Set M :=
  U \ φ '' standardNeck ε

/-- The **core** of a cap `U` whose end is the neck `φ`: the interior of the part of `U` outside of
the neck. -/
def capCore (ε : ℝ) (U : Opens M) (φ : EuclideanSpace ℝ (Fin 3) → M) : Set M :=
  interior (closedCapCore ε U φ)

/-- The open subset `U` of the three-manifold is an **`(ε, C)`-cap** of the metric `g`, and the map
`φ` parametrises its end. Let `R` be the scalar curvature and `S` its supremum on `U`.

* `U` is diffeomorphic to the open ball or to projective space without a point.
* The end is an `ε`-neck in `U`, and the rest of `U` is a compact manifold with boundary. Its
  boundary is the middle sphere of an `ε`-neck in `U`, and its interior is the **core** of the cap.
* On `U` the scalar curvature is positive and the quotients `R(y) / R(z)` are bounded by a number
  less than `C`, the diameter of `U` is less than `C S^{-1/2}` and its volume less than
  `C S^{-3/2}`.
* For each point `y` of the core there is a radius `r` such that `r⁻²` is the supremum of `R` on the
  ball `B(y, r)`. This ball has compact closure in `U`, and its volume is at least `c r³` for a
  number `c > C⁻¹` that does not depend on `y`.
* `|∇R| R^{-3/2}` and `|ΔR + 2 |Ric|²| R⁻²` are bounded on `U` by a number less than `C`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9) -/
structure IsCap
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (ε C : ℝ) (U : Opens M) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The cap is an open ball or a punctured projective space. -/
  diffeomorphic : Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) ∨
    ∃ p : FinRealProjectiveSpace 3,
      Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens (FinRealProjectiveSpace 3)))
  /-- The end is a neck. -/
  exists_isNeck : ∃ Q, IsNeck g ε Q φ
  /-- The end lies in the cap. -/
  image_subset : φ '' standardNeck ε ⊆ U
  /-- The rest of the cap is compact. -/
  isCompact_closedCapCore : IsCompact (closedCapCore ε U φ)
  /-- It is the closure of the core. -/
  closure_capCore : closure (capCore ε U φ) = closedCapCore ε U φ
  /-- The boundary of the core is the middle sphere of a neck. -/
  exists_frontier_eq : ∃ (Q : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M), IsNeck g ε Q ψ ∧
    ψ '' standardNeck ε ⊆ U ∧ frontier (closedCapCore ε U φ) = ψ '' Metric.sphere 0 1
  /-- The scalar curvature is positive. -/
  curvature_pos : ∀ y ∈ U, 0 < scalarCurvatureAt g y
  /-- The diameter is bounded. -/
  diameter_lt : diameter g U < ENNReal.ofReal (C / √(sSup (scalarCurvatureAt g '' U)))
  /-- The scalar curvatures of two points are comparable. -/
  curvature_le : ∃ c < C, ∀ y ∈ U, ∀ z ∈ U, scalarCurvatureAt g y ≤ c * scalarCurvatureAt g z
  /-- The volume is bounded. -/
  volume_lt :
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    volumeMeasure g U < ENNReal.ofReal (C / √(sSup (scalarCurvatureAt g '' U)) ^ 3)
  /-- The core is not collapsed on the scale of its curvature. -/
  le_volume :
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    ∃ c > C⁻¹, ∀ y ∈ capCore ε U φ, ∃ r > 0,
      sSup (scalarCurvatureAt g '' ball g y r) = (r ^ 2)⁻¹ ∧ IsCompact (closure (ball g y r)) ∧
      closure (ball g y r) ⊆ U ∧ ENNReal.ofReal (c * r ^ 3) ≤ volumeMeasure g (ball g y r)
  /-- The derivatives of the scalar curvature are bounded. -/
  derivative_le : ∃ c ∈ Set.Ico 0 C, ∀ y ∈ U,
    gradientNormSqAt g (scalarCurvatureAt g) y ≤ c ^ 2 * scalarCurvatureAt g y ^ 3 ∧
      |laplaceBeltrami g (scalarCurvatureAt g) y + 2 * ricciNormSqAt g y| ≤
        c * scalarCurvatureAt g y ^ 2

/-- The point `x` lies in the core of an **`(ε, C)`-cap** of the metric `g`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9)
Convention: the core of a cap is open, as Morgan and Tian define it: the interior of the compact part. -/
def IsCapPoint
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (ε C : ℝ) (x : M) : Prop :=
  ∃ (U : Opens M) (φ : EuclideanSpace ℝ (Fin 3) → M), IsCap g ε C U φ ∧ x ∈ capCore ε U φ

/-- The connected component of `x` is a **`C`-component** of the metric `g`: it is diffeomorphic to
the three-sphere or to projective space, its sectional curvatures are positive and larger than
`C⁻¹ S`, where `S` is the supremum of the scalar curvature `R` on the component, and its diameter
lies between `C⁻¹` times the supremum of `R^{-1/2}` and `C` times its infimum.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9) -/
structure IsPositiveComponentPoint
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (C : ℝ) (x : M) : Prop where
  /-- The component is a sphere or a projective space. -/
  diffeomorphic : Nonempty (component x ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
    Nonempty (component x ≃ₘ⟮𝓡 3, 𝓡 3⟯ FinRealProjectiveSpace 3)
  /-- The sectional curvatures are positive. -/
  curvature_pos : SectionalCurvatureIn g (component x) (Set.Ioi 0)
  /-- The sectional curvatures are not small in comparison with the scalar curvature. -/
  lt_curvature : SectionalCurvatureIn g (component x)
    (Set.Ioi (C⁻¹ * sSup (scalarCurvatureAt g '' component x)))
  /-- The diameter is not small in comparison with the curvature. -/
  lt_diameter :
    (⨆ y ∈ component x, ENNReal.ofReal (C⁻¹ / √(scalarCurvatureAt g y))) < diameter g (component x)
  /-- The diameter is not large in comparison with the curvature. -/
  diameter_lt :
    diameter g (component x) < ⨅ y ∈ component x, ENNReal.ofReal (C / √(scalarCurvatureAt g y))

/-- The connected component of `x` is **`ε`-round** for the metric `g`: it is compact, and for some
`c > 0` the metric `c g` is within `ε`, in the `C^{[1/ε]}` topology, of a metric of constant
sectional curvature one on the component.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9)
Convention: the source compares the metrics on a round manifold that is diffeomorphic to the component; here the round metric is carried to the component. -/
def IsRoundComponentPoint
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (ε : ℝ) (x : M) : Prop :=
  IsCompact (component x : Set M) ∧
    ∃ (c : ℝ) (h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)), 0 < c ∧ SectionalCurvatureIn h (component x) {1} ∧
        IsMetricWithin h (scaleMetric g c) (component x) ⌊1 / ε⌋₊ ε

/-- The point `x` has an **`(ε, C)`-canonical neighbourhood** for the metric `g`: it is the centre
of an `ε`-neck, or it lies in the core of an `(ε, C)`-cap, or its component is a `C`-component or
`ε`-round.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9)
Convention: the condition concerns one metric, so necks are those of the metric, not strong necks of a flow. -/
def IsCanonicalAt
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (ε C : ℝ) (x : M) : Prop :=
  IsNeckCentre g ε x ∨ IsCapPoint g ε C x ∨ IsPositiveComponentPoint g C x ∨
    IsRoundComponentPoint g ε x

/-- The metric `g` satisfies the **canonical neighbourhood assumption** with the parameters `ε` and
`C` on the scale `r`: every point of scalar curvature at least `r⁻²` has an `(ε, C)`-canonical
neighbourhood.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 4)
Convention: the threshold r⁻² itself is included; at r = 0 it reads 0. -/
def HasCanonicalNeighbourhoods
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (ε C r : ℝ) : Prop :=
  ∀ x, (r ^ 2)⁻¹ ≤ scalarCurvatureAt g x → IsCanonicalAt g ε C x

end Published3.RicciFlow

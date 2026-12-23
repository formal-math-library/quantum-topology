/-
The Chern form of a spin-c structure and the chambers of perturbations.
-/
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.AlgebraicTopology.BettiNumber
import Canon.EulerStructure.Smooth
import Canon.Manifold.HodgeStar
import Canon.Manifold.Orientation
import Canon.Manifold.Period
import Canon.SeibergWitten.Count

/-!
# Chern forms of spin-c structures and chambers of perturbations

In the frame model of Seiberg-Witten theory on a three-manifold `M`, the spin-c structure of a
nowhere vanishing vector field `u` has determinant line bundle `u^⊥`, and the curvature of the
base gauge field is `-i` times the pull-back of the area form of the unit sphere by the unit
vector field `n = u / |u|` read in the frame.  The plane field `u^⊥` is the pull-back by `n` of
the tangent bundle of the sphere, whose Euler class is the class of the area form divided by
`2π`: the sphere has area `4π` and Euler characteristic `2`.  Hence `c₁(det S)` is the class of
the closed two-form `n^* (area form) / 2π`, and `c₁(det S) / 2` is the class of half this form,
the pull-back of the generator of `H²` of the sphere.

## Main definitions

* `SeibergWitten.detChernForm he u`: the two-form `n^* (area form) / 2π`.
* `SeibergWitten.IsHalfChernClass.halfChernForm he u`: half of it, the two-form
  `n^* (area form) / 4π`.
* `SeibergWitten.chamber.SameComponent he u k η η'`: the perturbations `η` and `η'` lie in the
  same component of the space of restricted perturbations.
* `SeibergWitten.chamber he u k μ η₀ s`: when the first Betti number is one, the positive
  (`s = 1`) and the negative (`s = -1`) chamber for the orientation of the second cohomology
  given by the closed two-form `μ`: the component of the space of restricted perturbations
  which contains `η₀ + μ`, for a point `η₀` of the wall, and its complement.
* `SeibergWitten.IsLimitInvariant g o φ S n`: when the first Betti number is one, `n` is the
  count of monopoles of the spin-c structure `S` for the perturbations `r ⋆η`, `r` large, for the
  one-form `η = φ^* (dθ / 2π)` of a map `φ` to the circle.
* `SeibergWitten.IsChamberCount o S μ η₀ s n`: when the first Betti number is one, `n` is the
  count of monopoles of the spin-c structure `S` for the suitable perturbations in the chamber
  of sign `s`, for the orientation of the second cohomology given by `μ` and the point `η₀` of
  the wall.
-/

universe u

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace SeibergWitten

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The two-form `n^* (area form) / 2π` on the three-manifold `M`, for the unit vector field
`n = u / |u|` read in the frame `e` (`SeibergWitten.direction`), a map from `M` to the unit
sphere of `ℝ³`: its value on tangent vectors `v, w` at `x` is the triple product
`n · (dn v × dn w)` divided by `2π`.  It is written as the sum over `i` of
`n i • (d (n (i+1)) ∧ d (n (i+2)))`, indices modulo three, divided by `2π`.  The plane field
`u^⊥` is the pull-back by `n` of the tangent bundle of the unit sphere, and the area form of the
sphere divided by `2π` represents the Euler class of that bundle: the sphere has area `4π` and
Euler characteristic `2`.  So this closed form represents the Euler class of `u^⊥`, which is the
first Chern class of the determinant line bundle `u^⊥` of the spin-c structure of `u`; it is
`i / 2π` times the curvature of the base gauge field of the frame model. -/
def detChernForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin 2]→L[ℝ] ℝ from
    (2 * Real.pi)⁻¹ • ∑ i : Fin 3, direction he u x i •
      wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
          (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
          (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x))

/-- Half of the two-form `n^* (area form) / 2π` of `SeibergWitten.detChernForm`: the two-form
`n^* (area form) / 4π`, for the unit vector field `n = u / |u|` read in the frame `e`.  As the
form of `SeibergWitten.detChernForm` represents the first Chern class `c₁(det S)` of the
determinant line bundle of the spin-c structure of `u`, this closed form represents
`c₁(det S) / 2`; it is the pull-back by `n` of the form of integral one on the unit sphere. -/
def IsHalfChernClass.halfChernForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin 2]→L[ℝ] ℝ from (2 : ℝ)⁻¹ • detChernForm he u x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- The perturbations `η` and `η'` lie in the same component of the space `P_k (σ)` of restricted
perturbations (`SeibergWitten.restrictedPerturbations`) for the spin-c structure `σ` of the
vector field `u`.  The complement of `P_k (σ)` in the space of closed two-forms of class `L²_k`,
the wall, is an affine subspace, so the components of `P_k (σ)` are the classes of perturbations
which can be joined by a polygonal path in `P_k (σ)`; this is how the condition is written: `η`
and `η'` are related by the transitive closure of the relation: every point
`(1 - s) η₁ + s η₂`, `0 ≤ s ≤ 1`, of the segment from `η₁` to `η₂` lies in `P_k (σ)`.  Both
forms are then restricted perturbations.  On a three-manifold with first Betti number one the
wall is an affine hyperplane, there are two components, the two open half-spaces, and two
perturbations lie in one of them exactly when the segment joining them does not meet the wall;
when the wall has codimension at least two, a segment may meet it although its ends lie in the
one component, whence the polygonal paths. -/
def chamber.SameComponent (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ) (η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  Relation.TransGen (fun η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ =>
    ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • η₁ + s • η₂ ∈ restrictedPerturbations he u k) η η'

/-- The positive chamber `P^+_k (σ)`, for `s = 1`, and the negative chamber `P^-_k (σ)`, for
`s = -1`, of the space `P_k (σ)` of restricted perturbations
(`SeibergWitten.restrictedPerturbations`) for the spin-c structure `σ` of the vector field `u` on
a three-manifold with first Betti number one, for the orientation of the second cohomology
induced by the closed two-form `μ` and for a point `η₀` of the wall `W_k (σ)`, the complement
of `P_k (σ)` in the space of closed two-forms of class `L²_k`.  The positive chamber is the
component of `P_k (σ)` which contains `η₀ + μ`, the set of the perturbations which lie in the
same component as `η₀ + μ` (`SeibergWitten.chamber.SameComponent`), and the negative chamber is
the complement of the positive chamber in `P_k (σ)`.  In the source the class of `μ` is not zero,
so that `η₀ + μ` does not lie on the wall; here this is asked of `μ` and `η₀`.  When the first
Betti number is one the wall is an affine hyperplane, and the two chambers are the two open
half-spaces bounded by it.

See more: bohn-intro-sw-3-manifolds p.77
Convention: real `η` stands for `i η`; `s = 1` is the positive and `s = -1` the negative chamber; the orientation is given by the form `μ` inducing it; components of `P_k (σ)` by polygonal paths; any first Betti number; both sets are empty unless `η₀` lies on the wall and `η₀ + μ` off it. -/
def chamber (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (k : ℕ)
    (μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ) :
    Set ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  {η | η₀ ∈ closedTwoForms he k ∧ η₀ ∉ restrictedPerturbations he u k ∧
    η₀ + μ ∈ restrictedPerturbations he u k ∧ η ∈ restrictedPerturbations he u k ∧
    (chamber.SameComponent he u k (η₀ + μ) η ↔ s = 1)}

end Form

section LimitInvariant

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]

/-- The perturbation `r ⋆η₁` of the Seiberg-Witten equations on an oriented Riemannian
three-manifold: the real number `r` times the Hodge star (`Manifold.hodgeStar`), for the metric
`g` and the orientation `o`, of the one-form `η₁`.  For a positively oriented orthonormal frame
`e₀, e₁, e₂` with dual coframe `θ` it is `r` times the sum of the
`η₁ (e i) • θ^(i+1) ∧ θ^(i+2)`, indices modulo three: its value on `(e₁, e₂)` is
`r • η₁ (e₀)`. -/
def IsLimitInvariant.perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (r : ℝ) (η₁ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  r • Manifold.hodgeStar g o 2 η₁

/-- The perturbation `r ⋆η` of a circle-valued map `F`, for its angular form `η = F^* (dθ / 2π)`
(`Manifold.angularForm`): the perturbation `SeibergWitten.IsLimitInvariant.perturbation` of `η`.
-/
def IsLimitInvariant.mapPerturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (r : ℝ) (F : M → ℂ) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  IsLimitInvariant.perturbation g o r (Manifold.angularForm I F)

/-- The two-form `η'` is within `ε` of the perturbation `r ⋆η` of the circle-valued map `F`
(`SeibergWitten.IsLimitInvariant.mapPerturbation`) in the frame `e`: almost everywhere for the
volume of `e` their values on each two fields of the frame differ by less than `ε`. -/
def IsLimitInvariant.IsNear
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (F : M → ℂ) (e : Fin 3 → (x : M) → TangentSpace I x)
    (r ε : ℝ) (η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ᵐ x ∂frameVolume e, ∀ i j : Fin 3,
    |η' x ![e i x, e j x] - IsLimitInvariant.mapPerturbation g o r F x ![e i x, e j x]| < ε

/-- The Seiberg-Witten invariant of the spin-c structure `S` on the closed oriented Riemannian
three-manifold `(M, g)` with first Betti number one, as the limit for large perturbations in the
direction of the one-form `η = φ^* (dθ / 2π)` of the smooth map `φ` from `M` to the unit circle,
whose class in `H¹(M; ℤ)` is not zero: the integer `n` is the number of monopoles, counted with
sign, for the perturbation `r ⋆η`, for all large real numbers `r`.  Here `⋆` is the Hodge star of
`g`, and `η` is `Manifold.angularForm` of `φ`, the form `dφ` for the circle `ℝ / ℤ`.  Closed
means Hausdorff, compact and without boundary, charted over any model with corners of `ℝ³`.

As `r ⋆η` itself need not be suitable, the number of monopoles at `r ⋆η` is read as the count for
the suitable perturbations arbitrarily near it: those in its component of the space of restricted
perturbations (`SeibergWitten.chamber.SameComponent`) which are within a given `ε` of it in the
frame (`SeibergWitten.IsLimitInvariant.IsNear`).  The equations are written in a global frame
`e`, positively oriented and orthonormal for `g`, and for a smooth nowhere vanishing field `u` of
class `S`, with perturbations of every Sobolev class `L²_k`.  For each such `e` and
`u` there is `r₀` such that for every `r ≥ r₀` these counts are `n` once `ε` is small; and for
some `e` and `u` there are arbitrarily large `r` with such perturbations of count `n` for every
`ε`.

See more: hutchings-lee-circle-valued-morse-sw p.31
See more: hutchings-lee-circle-valued-morse-sw p.28
See more: bohn-intro-sw-3-manifolds p.78
Convention: `-i r ⋆η` stands on the other side, so it is `η' = r ⋆η` in the model's `⋆(F_A + i η') = q(ψ)/2`; the count at a perturbation is that of suitable ones arbitrarily near it in its chamber; `⋆η` must be closed (η harmonic, p.31), else no restricted perturbation and no value; none unless `b₁ = 1` and `[η] ≠ 0`. -/
def IsLimitInvariant [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (φ : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (S : SmoothEulerStructure I M) (n : ℤ) : Prop :=
  CompactSpace M ∧ AlgebraicTopology.bettiNumber 1 M = 1 ∧
  (∃ α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ,
    AlgebraicTopology.IsWindingHom (fun x => (φ x : ℂ)) α ∧ α ≠ 0) ∧
  (∀ (e : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : SmoothEulerStructure.IsRelativeVectorField I u),
    (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) →
    SmoothEulerStructure.mk u hu = S →
    ∃ r₀ : ℝ, ∀ r ≥ r₀, ∃ ε > 0, ∀ η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k, chamber.SameComponent he u k (IsLimitInvariant.mapPerturbation g o r
        fun x => (φ x : ℂ)) η') →
      IsLimitInvariant.IsNear g o (fun x => (φ x : ℂ)) e r ε η' →
      (∀ k, IsSuitable he u k η') → ∀ n', IsMonopoleCount he u η' n' → n' = n) ∧
  ∃ (e : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : SmoothEulerStructure.IsRelativeVectorField I u),
    (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
    SmoothEulerStructure.mk u hu = S ∧
    ∀ r₀ : ℝ, ∃ r ≥ r₀, ∀ ε > 0, ∃ η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k, chamber.SameComponent he u k (IsLimitInvariant.mapPerturbation g o r
        fun x => (φ x : ℂ)) η') ∧
      IsLimitInvariant.IsNear g o (fun x => (φ x : ℂ)) e r ε η' ∧
      (∀ k, IsSuitable he u k η') ∧ IsMonopoleCount he u η' n

end LimitInvariant

section ChamberCount

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]

/-- On the closed oriented three-manifold `M` with first Betti number one, the integer `n` is the
Seiberg-Witten invariant `sw^+ (σ)`, for `s = 1`, or `sw^- (σ)`, for `s = -1`, of the spin-c
structure `S`, for the orientation of the second cohomology induced by the closed two-form `μ`:
the count `sw_η (σ; g)` of monopoles for a Riemannian metric `g` and a suitable perturbation `η`
in the positive chamber `P^+ (σ)`, respectively in the negative chamber `P^- (σ)`, which depends
neither on `g` nor on `η`.  The positive chamber is the component of the space of restricted
perturbations which contains `η₀ + μ`, for the point `η₀` of the wall, and the negative chamber
is its complement (`SeibergWitten.chamber`).  For `μ = -η₀` the positive chamber is the chamber
which contains `η = 0`, the chamber of small perturbations.

In detail, `M` is Hausdorff, compact and without boundary, charted over any model with corners
of `ℝ³`, the half-space or `ℝ³` itself; spin-c structures are smooth Euler structures, a metric
`g` comes with a positively oriented orthonormal global frame `e`, and `u` is a smooth nowhere
vanishing vector field of class `S`.  Perturbations are taken in all Sobolev classes `L²_k` at
once.  For all such data every perturbation which lies in the chamber of sign `s` and is suitable
(`SeibergWitten.IsSuitable`), for every `k`, has count `n`; and for some such data there is such
a perturbation with count `n`.

See more: bohn-intro-sw-3-manifolds p.78
Convention: `s = 1` is `sw^+ (σ)`, `s = -1` is `sw^- (σ)`; the orientation is given by the form `μ` inducing it, the chambers are taken at the wall point `η₀`; real `η` stands for `i η`; any first Betti number; a relation with at most one `n`: no value unless the counts in the chamber agree and `M` is compact. -/
def IsChamberCount [T2Space M] (o : Manifold.Orientation I M) (S : SmoothEulerStructure I M)
    (μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ) (n : ℤ) : Prop :=
  CompactSpace M ∧
  (∀ (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (e : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : SmoothEulerStructure.IsRelativeVectorField I u),
    (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) →
    SmoothEulerStructure.mk u hu = S →
    ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k, η ∈ chamber he u k μ η₀ s) → (∀ k, IsSuitable he u k η) →
      ∀ n', IsMonopoleCount he u η n' → n' = n) ∧
  ∃ (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (e : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
    SmoothEulerStructure.mk u hu = S ∧
    (∀ k, η ∈ chamber he u k μ η₀ s) ∧ (∀ k, IsSuitable he u k η) ∧ IsMonopoleCount he u η n

end ChamberCount

end SeibergWitten

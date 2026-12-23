/-
The Seiberg-Witten invariant of a three-manifold as a function of smooth Euler structures.
-/
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.AlgebraicTopology.BettiNumber
import Canon.EulerStructure.Smooth
import Canon.Manifold.Orientation
import Canon.Manifold.Period
import Canon.SeibergWitten.Chamber

/-!
# The Seiberg-Witten invariant of a smooth Euler structure

On a closed oriented three-manifold `M` the spin-c structures correspond to the smooth Euler
structures, the classes of nowhere vanishing vector fields (Turaev).  For a Riemannian metric, a
positively oriented orthonormal global frame and a vector field of the class turn the
Seiberg-Witten equations into equations for functions, and a suitable perturbation has a signed
count of monopoles.  A Seiberg-Witten invariant of a smooth Euler structure is the count for
some metric and some suitable perturbation; when the first Betti number is one, the perturbation
is taken in one chamber.  These are relations between Euler structures and integers: they choose
no metric and no perturbation, and they assert neither that a count exists nor that two counts
agree.

The manifold `M` is a three-manifold without boundary over any model with corners `I` of `ℝ³`:
the half-space, over which the manifolds that may have a boundary are charted, or `ℝ³` itself,
as for the flat three-torus.

## Main definitions

* `SeibergWitten.IsCount o ε η n`: the integer `n` is a count of monopoles of the smooth Euler
  structure `ε` for the perturbation `η`, computed with some metric, a positively oriented
  orthonormal frame and some smooth vector field of the class `ε`.
* `SeibergWitten.IsInvariant o ε n`: the manifold is closed with first Betti number at least two
  and the integer `n` is a count of `ε` for some suitable perturbation.
* `SeibergWitten.IsChamberInvariant.OrientsCohomology t`: the first Betti number is one and the
  homology class `t` has infinite order, so that it orients the second cohomology.
* `SeibergWitten.IsChamberInvariant.positiveChamber o he u k t`: the positive chamber of the
  space of restricted perturbations, for the orientation of the second cohomology given by the
  homology class `t`.
* `SeibergWitten.IsChamberInvariant.IsPositiveCount o ε t η n`: the integer `n` is a count of
  monopoles of `ε` for the perturbation `η` of the positive chamber.
* `SeibergWitten.IsChamberInvariant o ε t n`: the first Betti number is one and the integer `n`
  is a count of `ε` in the chamber selected by `t`.
-/

universe u

open scoped Manifold ContDiff
open Set Module

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]

/-- The integer `n` is a Seiberg-Witten count `sw_η (σ; g)` of the smooth Euler structure `ε` on
the oriented three-manifold `M` for the perturbation `η`: there are a Riemannian metric `g`, a
positively oriented global frame `e` which is orthonormal for `g`, a smooth nowhere vanishing
vector field `u` of the class `ε`, with its spin-c structure `σ`, such that `η` is a suitable
perturbation of every Sobolev class `L²_k`, as a smooth closed form is, and `n` is its count of
monopoles. -/
def IsCount (o : Manifold.Orientation I M) (ε : SmoothEulerStructure I M)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) : Prop :=
  ∃ (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (e : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : SmoothEulerStructure.IsRelativeVectorField I u),
    (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
    SmoothEulerStructure.mk u hu = ε ∧ (∀ k : ℕ, IsSuitable he u k η) ∧
    IsMonopoleCount he u η n

/-- The integer `n` is a Seiberg-Witten invariant `sw(σ) = sw_η (σ; g)` of the closed oriented
three-manifold `M` with first Betti number at least two and the spin-c structure `σ` given by
the smooth Euler structure `ε`: the manifold `M`, which has no boundary, is compact and
Hausdorff, and `n` is the signed count of monopoles for some Riemannian metric `g` and some
suitable perturbation `η` with respect to `g` (`SeibergWitten.IsCount`).

Bohn's Theorem (III, 3.2) says that all these counts agree, so that `sw(σ)` is a number.  The
relation does not contain this theorem: it selects no metric and no perturbation, and that it
holds of exactly one integer is a claim to be stated where it is made.

See more: bohn-intro-sw-3-manifolds p.73
See more: mark-torsion-tqft-sw p.9
Convention: a relation met by every count `sw_η (σ; g)`, choosing no `(g, η)`; no value unless `b₁ > 1`, `M` compact; a source's `SW(e, ω)` is this up to a sign; `η` smooth off null sets, in every `L²_k` (Mark p.9; Bohn fixes `k ≥ 2`); spin-c structures are smooth Euler structures, read in positive frames. -/
def IsInvariant [T2Space M] (o : Manifold.Orientation I M) (ε : SmoothEulerStructure I M)
    (n : ℤ) : Prop :=
  CompactSpace M ∧ 1 < AlgebraicTopology.bettiNumber 1 M ∧
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, IsCount o ε η n

/-- The homology class `t` orients the second cohomology of a closed manifold `M` with first
Betti number one: the first Betti number is one and `t` has infinite order.  Then `H₁(M; ℝ)`,
which is `H²(M; ℝ)` by Poincaré duality, is a line, the image of `t` is not zero, and the
classes dual to the positive multiples of `t` are the positive half of the line. -/
def IsChamberInvariant.OrientsCohomology
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) : Prop :=
  AlgebraicTopology.bettiNumber 1 M = 1 ∧ ¬ IsOfFinAddOrder t

/-- The positive chamber `P⁺_k (σ)` of the space of restricted perturbations, for the metric of
the frame `e` and the spin-c structure `σ` of the vector field `u`, for the orientation of the
second cohomology given by the homology class `t`: the perturbations `η` which lie in the
positive chamber `SeibergWitten.chamber he u k μ η₀ 1`, the component of the space of
restricted perturbations which contains `η₀ + μ`, for some point `η₀` of the wall and some
closed two-form `μ` of class `L²_k` whose class is Poincaré dual to a positive multiple of `t`
(`Manifold.IsPeriodDual`), so that `μ` induces the orientation given by `t`.  Such forms exist
on compact manifolds only. -/
def IsChamberInvariant.positiveChamber [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M) {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    Set ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  {η | ∃ (μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ),
    0 < r ∧ μ ∈ closedTwoForms he k ∧ Manifold.IsPeriodDual I o μ r t ∧
      η ∈ chamber he u k μ η₀ 1}

/-- The integer `n` is a count `sw_η (σ; g)` of monopoles of the smooth Euler structure `ε` in
the positive chamber for the class `t`: there are a Riemannian metric `g`, a positively oriented
global frame `e` orthonormal for `g`, a smooth nowhere vanishing vector field `u` of the class
`ε`, with its spin-c structure `σ`, such that for every Sobolev order `k` the perturbation `η`
lies in the positive chamber (`SeibergWitten.IsChamberInvariant.positiveChamber`) and is
suitable (`SeibergWitten.IsSuitable`), and `n` is its count
(`SeibergWitten.IsMonopoleCount`). -/
def IsChamberInvariant.IsPositiveCount [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M) (ε : SmoothEulerStructure I M)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) : Prop :=
  ∃ (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (e : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : SmoothEulerStructure.IsRelativeVectorField I u),
    (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
    SmoothEulerStructure.mk u hu = ε ∧
    (∀ k : ℕ, η ∈ IsChamberInvariant.positiveChamber o he u k t) ∧
    (∀ k : ℕ, IsSuitable he u k η) ∧ IsMonopoleCount he u η n

/-- On the closed oriented three-manifold `M` with first Betti number one, the integer `n` is a
Seiberg-Witten invariant `sw⁺(σ) = sw_η (σ; g)` of the spin-c structure `σ` given by the smooth
Euler structure `ε`, for the orientation of the second cohomology given by the homology class
`t`, of infinite order: `n` is the signed count of monopoles for some Riemannian metric `g` and
some suitable perturbation `η` of the positive chamber `P⁺ (σ)`
(`SeibergWitten.IsChamberInvariant.IsPositiveCount`).

Bohn's Proposition (III, 4.2) says that all these counts agree; the relation does not contain
it.  The invariant `sw⁻(σ)` of the negative chamber is `sw⁺(σ)` for the opposite orientation,
the one given by `-t`: with first Betti number one the two chambers are the two sides of the
wall.

See more: bohn-intro-sw-3-manifolds p.78
Convention: a relation met by every count `sw_η (σ; g)`, `η ∈ P⁺`; no value unless `b₁ = 1`, `M` compact; `t ∈ H₁` of infinite order orients `H²` (duals of `r t`, `r > 0`, positive); `sw⁻`: this at `-t`; real `η` is `i η`, of every `L²_k` (Mark p.9; Bohn fixes `k`); `σ` smooth Euler, read in an oriented frame. -/
def IsChamberInvariant [T2Space M] [SigmaCompactSpace M] (o : Manifold.Orientation I M)
    (ε : SmoothEulerStructure I M)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (n : ℤ) : Prop :=
  CompactSpace M ∧ IsChamberInvariant.OrientsCohomology t ∧
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      IsChamberInvariant.IsPositiveCount o ε t η n

end SeibergWitten

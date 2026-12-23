/-
Tangencies and multiple points of plane curves, and the degenerations of codimension two that
several branches form.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Degenerations of plane curves with several branches

A plane curve is a smooth map `f : N → F` from a one-dimensional manifold `N`, such as the line or
a union of circles, to a plane `F`; a branch of it is its germ at a point of `N`.  Among curves in
a generic family with one parameter, a cusp, a tangency of two branches or a triple point occurs
at isolated times.  A higher contact, a fourth branch through a triple point, a third branch
through a point of tangency and two such events at the same time have codimension two.

## Main definitions

* `Published3.PlaneCurve.HasContact J f n x y`: the branches at `x` and `y` have contact of order
  at least `n`.
* `Published3.PlaneCurve.IsTangency`, `Published3.PlaneCurve.IsOsculation`: two branches have
  contact of order at least one, or at least two.
* `Published3.PlaneCurve.IsMultiplePoint`, `Published3.PlaneCurve.IsQuadruplePoint`: several
  branches, or four, pass through one point.
* `Published3.PlaneCurve.IsSingularPoint`: the velocity of a branch vanishes.
* `Published3.PlaneCurve.IsTangencyOnBranch`: a third branch passes through a point of tangency.
* `Published3.PlaneCurve.HasTwoTangencies`, `Published3.PlaneCurve.HasTangencyAndTriplePoint`,
  `Published3.PlaneCurve.HasCuspAndTangency`, `Published3.PlaneCurve.HasCuspAndTriplePoint`: two
  events occur at once.
-/

open scoped Manifold ContDiff

namespace Published3.PlaneCurve

section MultiplePoint

variable {N F : Type*}

/-- The curve `f` has a **multiple point** at the points `x 0, …, x (k - 1)` of `N`: these are
pairwise different and `f` takes them to one point, through which `k` branches pass at least.  It
is a triple point for `k = 3`.

See more: standard textbooks -/
def IsMultiplePoint {k : ℕ} (f : N → F) (x : Fin k → N) : Prop :=
  Function.Injective x ∧ ∀ i j, f (x i) = f (x j)

/-- The curve `f` has a **quadruple point** at the points `x 0, …, x 3` of `N`: four branches pass
through one point.

Original citation: Arnold, Plane curves, their invariants, perestroikas and classifications.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, Definition 2.17 and the discussion after it; §5.2 (after Arnold, 1994) -/
def IsQuadruplePoint (f : N → F) (x : Fin 4 → N) : Prop :=
  IsMultiplePoint f x

end MultiplePoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The branches of the curve `f : N → F` at the points `x` and `y` of `N` have **contact of order
at least `n`**: they have regular smooth parametrisations `f ∘ φ` and `f ∘ ψ`, with `φ 0 = x` and
`ψ 0 = y`, whose derivatives of orders `0, …, n` at `0` agree.

See more: standard textbooks
Convention: `N` is any manifold and `F` any real normed space; the sources have a union of lines and circles and a plane. -/
def HasContact (f : N → F) (n : ℕ) (x y : N) : Prop :=
  ∃ φ ψ : ℝ → N, φ 0 = x ∧ ψ 0 = y ∧ ContMDiffAt 𝓘(ℝ, ℝ) J ∞ φ 0 ∧ ContMDiffAt 𝓘(ℝ, ℝ) J ∞ ψ 0 ∧
    ContDiffAt ℝ ∞ (f ∘ φ) 0 ∧ ContDiffAt ℝ ∞ (f ∘ ψ) 0 ∧
    deriv (f ∘ φ) 0 ≠ 0 ∧ deriv (f ∘ ψ) 0 ≠ 0 ∧
    ∀ m ≤ n, iteratedDeriv m (f ∘ φ) 0 = iteratedDeriv m (f ∘ ψ) 0

/-- The curve `f : N → F` has a **tangency** (a self-tangency) at the points `x` and `y` of `N`:
these are different, and the branches of `f` there are regular, pass through one point and have
the same tangent line at it, that is, they have contact of order at least one.

Original citation: Arnold, Plane curves, their invariants, perestroikas and classifications.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, Definition 2.17 and the discussion after it; §5.2 (after Arnold, 1994) -/
def IsTangency (f : N → F) (x y : N) : Prop :=
  x ≠ y ∧ HasContact J f 1 x y

/-- The curve `f : N → F` has an **osculation** at the points `x` and `y` of `N`, a tangency of
higher order: these are different, and the branches of `f` there have contact of order at least
two.

Original citation: Arnold, Plane curves, their invariants, perestroikas and classifications.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, Definition 2.17 and the discussion after it; §5.2 (after Arnold, 1994) -/
def IsOsculation (f : N → F) (x y : N) : Prop :=
  x ≠ y ∧ HasContact J f 2 x y

/-- The curve `f : N → F` is **singular** at the point `x` of `N`, where it has a cusp or something
worse: it is smooth near `x` and its differential vanishes at `x`.

See more: standard textbooks -/
def IsSingularPoint (f : N → F) (x : N) : Prop :=
  ContMDiffAt J 𝓘(ℝ, F) ∞ f x ∧ mvfderiv J f x = 0

/-- The curve `f : N → F` has a **tangency on a branch**, or a triple point with a tangency, at the
points `x 0`, `x 1` and `x 2` of `N`: the three branches pass through one point, and the first two
are tangent there.

Original citation: Arnold, Plane curves, their invariants, perestroikas and classifications.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, Definition 2.17 and the discussion after it; §5.2 (after Arnold, 1994) -/
def IsTangencyOnBranch (f : N → F) (x : Fin 3 → N) : Prop :=
  IsMultiplePoint f x ∧ IsTangency J f (x 0) (x 1)

/-- The curve `f : N → F` has **two tangencies** at four different points of `N`: the branches at
`x 0` and `x 1` are tangent, and so are those at `x 2` and `x 3`.

Original citation: Carter, Saito, Knotted Surfaces and Their Diagrams.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, §2, discussion after Definition 2.17; §5.1; Petrunin and Zamora Barrera, What is
differential geometry: curves and surfaces, arXiv:2012.11814
Convention: the two points of tangency may coincide in the plane. -/
def HasTwoTangencies (f : N → F) (x : Fin 4 → N) : Prop :=
  Function.Injective x ∧ IsTangency J f (x 0) (x 1) ∧ IsTangency J f (x 2) (x 3)

/-- The curve `f : N → F` has a **tangency and a triple point** at five different points of `N`:
the branches at `x 0` and `x 1` are tangent, and those at `x 2`, `x 3` and `x 4` pass through one
point.

Original citation: Carter, Saito, Knotted Surfaces and Their Diagrams.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, §2, discussion after Definition 2.17; §5.1; Petrunin and Zamora Barrera, What is
differential geometry: curves and surfaces, arXiv:2012.11814
Convention: the point of tangency and the triple point may coincide in the plane. -/
def HasTangencyAndTriplePoint (f : N → F) (x : Fin 5 → N) : Prop :=
  Function.Injective x ∧ IsTangency J f (x 0) (x 1) ∧ IsMultiplePoint f ![x 2, x 3, x 4]

/-- The curve `f : N → F` has a **cusp and a tangency** at three different points of `N`: it is
singular at `x 0`, and the branches at `x 1` and `x 2` are tangent.

Original citation: Carter, Saito, Knotted Surfaces and Their Diagrams.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, §2, discussion after Definition 2.17; §5.1; Petrunin and Zamora Barrera, What is
differential geometry: curves and surfaces, arXiv:2012.11814
Convention: the cusp and the point of tangency may coincide in the plane. -/
def HasCuspAndTangency (f : N → F) (x : Fin 3 → N) : Prop :=
  Function.Injective x ∧ IsSingularPoint J f (x 0) ∧ IsTangency J f (x 1) (x 2)

/-- The curve `f : N → F` has a **cusp and a triple point** at four different points of `N`: it is
singular at `x 0`, and the branches at `x 1`, `x 2` and `x 3` pass through one point.

Original citation: Carter, Saito, Knotted Surfaces and Their Diagrams.
See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, §2, discussion after Definition 2.17; §5.1; Petrunin and Zamora Barrera, What is
differential geometry: curves and surfaces, arXiv:2012.11814
Convention: the cusp and the triple point may coincide in the plane. -/
def HasCuspAndTriplePoint (f : N → F) (x : Fin 4 → N) : Prop :=
  Function.Injective x ∧ IsSingularPoint J f (x 0) ∧ IsMultiplePoint f ![x 1, x 2, x 3]

end Published3.PlaneCurve

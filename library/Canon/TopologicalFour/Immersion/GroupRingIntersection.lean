/-
Intersection and self-intersection numbers in the integral group ring of the fundamental group.
-/
import Canon.Manifold.Intersection
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Intersection numbers in the group ring of the fundamental group

Let `f : A → M` and `g : B → M` be maps of simply connected oriented manifolds of complementary
dimension into an oriented manifold `M`, and let paths, the whiskers, join a base point `x` of
`M` to `f a₀` and to `g b₀`.  Each pair `(a, b)` with `f a = g b` gives an element of `π₁(M, x)`:
the class of the loop out along the whisker and the image of `f`, back along the image of `g` and
the other whisker.  The sum of these classes, each with the sign of its pair, is Wall's
intersection number in `ℤ[π₁(M, x)]`.

## Main definitions

* `TopologicalFour.groupRingIntersection`: the intersection number `λ(f, g)`.
* `TopologicalFour.groupRingSelfIntersection`: the symmetrised self-intersection number.
-/

open scoped Manifold

noncomputable section

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A] [SimplyConnectedSpace A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B] [SimplyConnectedSpace B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]

/-- The class of the loop of a common point `f a = g b`: the whisker `w` and the image under `f`
of a path from `a₀` to `a`, then the image under `g` of a path from `b` to `b₀` and the whisker
`v` backwards.  As `A` and `B` are simply connected, the two paths do not matter. -/
def crossingLoop {x : M} (f : C(A, M)) (g : C(B, M)) {a₀ : A} {b₀ : B} (w : Path x (f a₀))
    (v : Path x (g b₀)) {a : A} {b : B} (h : f a = g b) : FundamentalGroup M x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((w.trans ((PathConnectedSpace.somePath a₀ a).map f.continuous)).trans
      ((((PathConnectedSpace.somePath b₀ b).map g.continuous).symm.trans v.symm).cast h rfl)))

open scoped Classical in
/-- The **intersection number in the group ring** `λ(f, g) ∈ ℤ[π₁(M, x)]` of two maps of simply
connected oriented manifolds into an oriented manifold, with whiskers `w` from `x` to `f a₀` and
`v` from `x` to `g b₀`: the sum, over the pairs `(a, b)` with `f a = g b`, of the sign of the
pair times the class of the loop that leaves `x` along `w` and `f` and returns along `g` and `v`.

See more: standard textbooks
Convention: Wall's λ for transverse maps of compact manifolds of complementary dimension; whiskers are data; a loop goes out along `f`, back along `g`; `p * q` runs `q` first; elsewhere the integral number's defaults: a pair not transverse counts 0, infinitely many nonzero terms give 0. -/
def groupRingIntersection (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
    (oM : Manifold.Orientation IM M) {x : M} (f : C(A, M)) (g : C(B, M)) {a₀ : A} {b₀ : B}
    (w : Path x (f a₀)) (v : Path x (g b₀)) : MonoidAlgebra ℤ (FundamentalGroup M x) :=
  ∑ᶠ p : A × B,
    if h : f p.1 = g p.2 then
      MonoidAlgebra.single (crossingLoop f g w v h)
        (Manifold.intersectionSign oA oB oM f g p.1 p.2)
    else 0

open scoped Classical in
/-- The **symmetrised self-intersection number in the group ring** of a map `f` of a simply
connected oriented manifold into an oriented manifold of twice the dimension, with whisker `w`:
the sum, over the ordered pairs of different points with the same image, of the sign of the pair
times the class of its loop.  When the dimension of the source is even, as for a surface in a
4-manifold, each double point of a generic immersion gives `σ g + σ g⁻¹`, so that the sum is
`μ(f) + μ(f)‾` for Wall's self-intersection number `μ(f)`, and it vanishes exactly when `μ(f)`
does in `ℤ[π₁ M] / ⟨g - g⁻¹⟩`.

See more: standard textbooks
Convention: for even-dimensional sources Wall's μ is given as its symmetrisation `μ + μ‾`, which determines it, `μ` modulo `g = g⁻¹` mapping injectively; for odd ones the sum is `μ - μ‾`; defaults as for `λ`: a pair not transverse counts 0, infinitely many nonzero terms give 0. -/
def groupRingSelfIntersection (oA : Manifold.Orientation IA A)
    (oM : Manifold.Orientation IM M) {x : M} (f : C(A, M)) {a₀ : A} (w : Path x (f a₀)) :
    MonoidAlgebra ℤ (FundamentalGroup M x) :=
  ∑ᶠ p : {p : A × A // p.1 ≠ p.2},
    if h : f p.1.1 = f p.1.2 then
      MonoidAlgebra.single (crossingLoop f f w w h)
        (Manifold.intersectionSign oA oA oM f f p.1.1 p.1.2)
    else 0

end TopologicalFour

end

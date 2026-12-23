/-
Planar models of surfaces cut along families of disjoint annuli.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Planar models of cut surfaces and moves of the punctured plane

Let `e i : Circle × ℝ → S` be annuli in a surface `S`.  The core of the annulus `e i` is the circle
`e i (·, 0)`, and cutting `S` along all cores leaves two ends for each annulus, one on each side.
A planar model identifies the complement of the cores with the plane minus the points
`0, 1, …, n - 1` of the real axis, in such a way that each side of an annulus becomes polar
coordinates about one of these punctures or about infinity.

## Main definitions

* `Surface.coreComplement e`: what is left after removing the cores of a family of annuli;
* `Surface.sideLoop he b`: the boundary loop of an annulus at height `±1`;
* `Surface.puncturedPlane n`: the plane minus `0, 1, …, n - 1`, with the base point `-i`;
* `Surface.PlanarModel I e n`: planar models, and `Surface.PlanarModel.comparisonHom`, the map
  they induce on fundamental groups;
* `Surface.PlaneMove n`: compactly supported diffeomorphisms of the plane which permute the
  punctures, and `Surface.PlaneMove.hom`, their action on the fundamental group.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Surface

/-- The **complement of the cores** of a family of annuli `e i : Circle × ℝ → X`: the points that
lie on no core circle `e i (·, 0)`.

See more: standard textbooks -/
def coreComplement {ι X : Type*} (e : ι → Circle × ℝ → X) : Set X :=
  (⋃ i, range fun z : Circle => e i (z, 0))ᶜ

/-- The **boundary loop of a side** of an annulus `e`: once round the circle at height `1` for the
side `true`, at height `-1` for the side `false`, starting at angle zero and running anticlockwise
in the first coordinate.

See more: standard textbooks
Convention: each side is represented by its circle at distance one from the core. -/
def sideLoop {X : Type*} [TopologicalSpace X] {e : Circle × ℝ → X} (he : Continuous e) (b : Bool) :
    Path (e (1, bif b then 1 else -1)) (e (1, bif b then 1 else -1)) where
  toFun t := e (Circle.exp (2 * Real.pi * t), bif b then 1 else -1)
  continuous_toFun :=
    he.comp ((Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)).prodMk
      continuous_const)
  source' := by simp
  target' := by simp

/-- The **punctured plane** with `n` punctures: the complex plane without the points
`0, 1, …, n - 1`.

See more: standard textbooks
Convention: the punctures sit at the first `n` natural numbers. -/
def puncturedPlane (n : ℕ) : Set ℂ := (range fun k : Fin n => ((k : ℕ) : ℂ))ᶜ

/-- The **base point** `-i` of the punctured plane, below all the punctures.

See more: standard textbooks
Convention: the base point is `-i`. -/
def puncturedPlaneBase (n : ℕ) : puncturedPlane n :=
  ⟨-Complex.I, fun ⟨_, h⟩ => by simpa using congrArg Complex.im h⟩

/-- The point at angle `w` at distance `r` from the puncture `j` for the end `some j`, and at
distance `r⁻¹` from the origin for the end `none` at infinity. -/
def endPoint {n : ℕ} (l : Option (Fin n)) (r : ℝ) (w : Circle) : ℂ :=
  l.elim ((r⁻¹ : ℝ) * (w : ℂ)) fun j => ((j : ℕ) : ℂ) + r * (w : ℂ)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {ι : Type*}

/-- A **planar model** of a surface `S`, with model `I`, for a family `e` of annuli smoothly
embedded in `S` with disjoint images, with `n` punctures.  It is a diffeomorphism `chart` from the
plane without `n` punctures onto the complement of the cores, together with a bijection `endEquiv`
from the sides of the annuli to the `n + 1` ends of the punctured plane (the punctures and infinity)
and a sense `sign k = ±1` for each side: for small `r > 0` the point of angle `w ^ sign k` at radius
`r` at the end of the side `k = (i, b)` goes to `e i (w, r)` for `b = true` and to `e i (w, -r)` for
`b = false`.

The model `I` is any model with corners; the surfaces are the case `I = 𝓡 2`.

See more: standard textbooks
Convention: the radius at infinity is the inverse of the distance from the origin, and angles at every end, infinity included, are measured anticlockwise in the plane. -/
structure PlanarModel (I : ModelWithCorners ℝ E H) (e : ι → Circle × ℝ → S) (n : ℕ) where
  /-- The end of the punctured plane at which each side lies. -/
  endEquiv : ι × Bool ≃ Option (Fin n)
  /-- The identification of the punctured plane with the complement of the cores. -/
  chart : PartialEquiv ℂ S
  /-- The sense in which each side runs round its end. -/
  sign : ι × Bool → ℤˣ
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞ (e i)
  source_chart : chart.source = puncturedPlane n
  target_chart : chart.target = coreComplement e
  contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ chart chart.source
  contMDiffOn_chart_symm : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ chart.symm chart.target
  eventually_chart_endPoint : ∀ k : ι × Bool, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w : Circle,
    chart (endPoint (endEquiv k) r (w ^ (sign k : ℤ))) = e k.1 (w, bif k.2 then r else -r)
  pairwise_disjoint : Pairwise (Disjoint on fun i => range (e i))

namespace PlanarModel

variable {I : ModelWithCorners ℝ E H} {e : ι → Circle × ℝ → S} {n : ℕ} (M : PlanarModel I e n)

/-- The chart as a continuous map out of the punctured plane. -/
def chartMap : C(puncturedPlane n, S) :=
  ⟨fun z => M.chart z, M.contMDiffOn_chart.continuousOn.comp_continuous continuous_subtype_val
    fun z => M.source_chart.symm ▸ z.2⟩

/-- The **comparison homomorphism** of a planar model: the homomorphism from the fundamental
group of the punctured plane at `-i` to that of the whole surface at the image of `-i`, induced by
the chart.

See more: standard textbooks -/
def comparisonHom :
    FundamentalGroup (puncturedPlane n) (puncturedPlaneBase n) →*
      FundamentalGroup S (M.chart (puncturedPlaneBase n)) :=
  FundamentalGroup.map M.chartMap (puncturedPlaneBase n)

end PlanarModel

/-- A **plane move** of `n` punctures: a diffeomorphism of the plane which is the identity outside
some compact set, fixes `-i`, and maps the punctures to one another by the permutation `perm`,
being near the puncture `k` a rigid motion: the rotation about `k` by `rotation k` followed by
the translation carrying `k` to `perm k`.

See more: standard textbooks
Convention: besides being rigid near each puncture, a move fixes the base point `-i` of the punctured plane. -/
structure PlaneMove (n : ℕ) where
  /-- The diffeomorphism of the plane. -/
  toDiffeomorph : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ
  /-- The permutation of the punctures. -/
  perm : Equiv.Perm (Fin n)
  /-- The rotation that is the differential at each puncture. -/
  rotation : Fin n → Circle
  eventually_eq_id : ∀ᶠ z in cocompact ℂ, toDiffeomorph z = z
  apply_base : toDiffeomorph (-Complex.I) = -Complex.I
  eventually_eq_near : ∀ k : Fin n, ∀ᶠ z in 𝓝 ((k : ℕ) : ℂ), toDiffeomorph z =
    ((perm k : ℕ) : ℂ) + (rotation k : ℂ) * (z - ((k : ℕ) : ℂ))

namespace PlaneMove

variable {n : ℕ} (h : PlaneMove n)

theorem apply_puncture (k : Fin n) : h.toDiffeomorph ((k : ℕ) : ℂ) = ((h.perm k : ℕ) : ℂ) := by
  simpa using (h.eventually_eq_near k).self_of_nhds

theorem mapsTo_puncturedPlane :
    MapsTo h.toDiffeomorph (puncturedPlane n) (puncturedPlane n) := by
  rintro z hz ⟨j, hj⟩
  refine hz ⟨h.perm.symm j, h.toDiffeomorph.injective ?_⟩
  exact (h.apply_puncture _).trans ((by rw [Equiv.apply_symm_apply] :
    ((h.perm (h.perm.symm j) : ℕ) : ℂ) = ((j : ℕ) : ℂ)).trans hj)

/-- A move as a continuous self-map of the punctured plane. -/
def puncturedMap : C(puncturedPlane n, puncturedPlane n) :=
  ⟨h.mapsTo_puncturedPlane.restrict, h.toDiffeomorph.continuous.restrict h.mapsTo_puncturedPlane⟩

/-- The **action of a plane move** on the fundamental group of the punctured plane at `-i`, which
the move fixes.

See more: standard textbooks -/
def hom : FundamentalGroup (puncturedPlane n) (puncturedPlaneBase n) →*
    FundamentalGroup (puncturedPlane n) (puncturedPlaneBase n) :=
  FundamentalGroup.mapOfEq h.puncturedMap (Subtype.ext h.apply_base)

end PlaneMove

end Surface

end

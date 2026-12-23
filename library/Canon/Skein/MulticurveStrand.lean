/-
Strands of a multicurve near a point of a surface with marked points.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Strands of a multicurve near a point

Let `Σ` be a surface with a set `M` of marked points, and let `X` be a multicurve in `(Σ, M)`: a
finite family of immersed arcs and loops, the arcs ending at marked points. Near a point `p` of
`Σ` the multicurve looks like finitely many short pieces of curve through `p`, one for every
passage of a member of `X` through `p`. These pieces are the strands of `X` near `p`. They are
cut out by a small closed coordinate disc `D` about `p`: a strand is a connected component,
passing through `p`, of the part of a member of `X` which lies in `D`.

## Main definitions

* `Skein.MulticurveStrand.IsCurve I M J x`: the map `x : C → F` is a curve in the surface `F`
  with the set `M` of marked points.
* `Skein.MulticurveStrand.IsCoordinateDisc I p D`: the set `D` is a closed coordinate disc
  about the point `p` of `F`.
* `Skein.MulticurveStrand.IsStrand I M J x p D i K`: the set `K` of parameters of the `i`-th
  member of the multicurve `x` is a strand of `x` near `p`, cut out by the small disc `D`.
-/

open scoped Manifold ContDiff

namespace Skein.MulticurveStrand

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The map `x : C → F` is a curve in the surface `F` with the set `M` of marked points: the
model vector space of `C` is a line, `x` is smooth, its differential is injective at every point
of `C`, the boundary points of `C` go to marked points and the interior points of `C` do not. -/
def IsCurve (M : Set F) {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {C : Type*} [TopologicalSpace C]
    [ChartedSpace H' C] (x : C → F) : Prop :=
  Module.finrank ℝ E' = 1 ∧ ContMDiff J I ∞ x ∧ (∀ c, Function.Injective (mfderiv J I x c)) ∧
    (∀ c ∈ J.boundary C, x c ∈ M) ∧ ∀ c ∈ J.interior C, x c ∉ M

/-- The set `D` is a closed coordinate disc about the point `p` of `F`: for some chart `e` of the
smooth structure of `F` whose domain contains `p` and some radius `r > 0`, the part in the model
domain of the closed ball of radius `r` about the coordinates of `p` lies in the image of `e`,
and `D` is the set of the points of the domain of `e` with coordinates in that ball. -/
def IsCoordinateDisc (p : F) (D : Set F) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas I ∞ F, p ∈ e.source ∧ ∃ r : ℝ, 0 < r ∧
    Metric.closedBall (I (e p)) r ∩ Set.range I ⊆ I '' e.target ∧
    D = e.source ∩ (fun q => I (e q)) ⁻¹' Metric.closedBall (I (e p)) r

/-- A **strand** near the point `p` of a multicurve in the surface `Σ` with the set `M` of
marked points, cut out by the closed coordinate disc `D`.

The multicurve `X` is a family of curves `x j : C j → Σ` indexed by a finite type: each `C j` is
a compact connected Hausdorff one-dimensional manifold, with or without end points, and `x j` is
an immersion which sends the end points of `C j`, and no other point, to marked points. The index
type has no order and one curve may stand at several indices, which then count separately.

The disc `D` is a closed coordinate disc about `p`, at a boundary point or a corner the part of
such a disc in `Σ`, and it is small for `X` and `p`: for every member `x j` and every point `c`
with `x j c = p`, the connected component of `c` in the preimage `x j ⁻¹' D` has no point other
than `c` over `p`.

Then the set `K ⊆ C i` is a strand of `X` near `p` when it is a connected component of
`x i ⁻¹' D` which contains a point over `p`; the strand is the curve `x i` restricted to `K`.
So the strands near `p` correspond to the pairs of an index `j` and a point of `C j` over `p`,
and a smaller disc gives shorter strands in the same correspondence.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.8
Convention: a strand is given by the index `i` of its curve and its set `K` of parameters in `C i`. The surface is any Hausdorff smooth manifold over a model with corners on a plane, not asked to be connected; a closed coordinate disc is the part in the model domain of a closed ball about the coordinates of `p`, read in a chart of the smooth structure. No strand is cut out by a set `D` which is not such a disc or is not small, or of a family which is not a multicurve. -/
def IsStrand [T2Space F] [IsManifold I ∞ F] (M : Set F) {ι : Type*} [Finite ι] {E' H' : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (J : ∀ i, ModelWithCorners ℝ (E' i) (H' i)) {C : ι → Type*} [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
    [∀ i, ChartedSpace (H' i) (C i)] [∀ i, IsManifold (J i) ∞ (C i)] (x : ∀ i, C i → F)
    (p : F) (D : Set F) (i : ι) (K : Set (C i)) : Prop :=
  Module.finrank ℝ E = 2 ∧ (∀ j, IsCurve I M (J j) (x j)) ∧ IsCoordinateDisc I p D ∧
    (∀ j c, x j c = p → ∀ c' ∈ connectedComponentIn (x j ⁻¹' D) c, x j c' = p → c' = c) ∧
    ∃ c, x i c = p ∧ K = connectedComponentIn (x i ⁻¹' D) c

end Skein.MulticurveStrand

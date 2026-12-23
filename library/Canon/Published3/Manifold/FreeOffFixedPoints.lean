/-
Semifree group actions on manifolds with finitely many fixed points, linear near these.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Semifree actions with isolated linear fixed points

An action of a group is semifree if every point is fixed either by the whole group or by the unit
alone. The quotient of a manifold by a semifree action of a finite group with finitely many fixed
points is a manifold outside these points, and near each of them it is the cone on a quotient of a
sphere.

## Main definition

* `Published3.IsFreeOffFixedPoints n k G P`: the group `G` acts semifreely on a manifold of
  dimension `n`, with the finite set `P` of fixed points, and linearly near them.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The group `G` acts on the manifold `M` of dimension `n` and class `C^k` **semifreely with the
finite set `P` of fixed points, and linearly near these**:

* every element of `G` acts by a `C^k` map;
* `P` is finite;
* around every point `x` of `P` there is a chart `φ` with `φ x = 0` and with a domain invariant
  under `G`, in which `G` acts by an orthogonal representation `ρ`; so `G` fixes `x`;
* no element of `G` but the unit fixes a point outside `P`.

See more: standard notion (A. Edmonds, survey of group actions on four-manifolds)
Convention: `k = ∞` for smooth actions and `k = 0` for locally linear ones on topological manifolds. Generalisation: any dimension and any group; in the source `n = 4` and `G` is finite. -/
structure IsFreeOffFixedPoints (n : ℕ) (k : WithTop ℕ∞) (G : Type*) {M : Type*} [Group G]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MulAction G M] (P : Set M) :
    Prop where
  /-- The group acts by maps of class `C^k`. -/
  contMDiff_smul (g : G) : ContMDiff (𝓡 n) (𝓡 n) k fun x : M => g • x
  /-- There are finitely many fixed points. -/
  finite : P.Finite
  /-- Near its fixed points the action is linear and orthogonal. -/
  exists_chart (x : M) (hx : x ∈ P) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 n) k M, x ∈ φ.source ∧ φ x = 0 ∧
    ∃ ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ g, ∀ y ∈ φ.source, g • y ∈ φ.source ∧ φ (g • y) = ρ g (φ y)
  /-- Elsewhere the action is free. -/
  eq_one_of_smul_eq (g : G) (x : M) (hx : x ∉ P) (h : g • x = x) : g = 1

end Published3

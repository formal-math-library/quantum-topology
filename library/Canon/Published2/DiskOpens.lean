/-
Open subsets of a manifold that are finite disjoint unions of disks.
-/
import Canon.Published3.FactorizationHomology.DiskUnions
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Finite disjoint unions of disks in a manifold

## Main definitions

* `Published2.DiskOpens.diskUnions n M`: the partially ordered set `Disj(M)` of the open subsets
  of a space `M` homeomorphic to a finite disjoint union of copies of `ℝⁿ`.
* `Published2.DiskOpens.smoothDiskUnions I n M`: the open subsets of a smooth manifold `M`
  diffeomorphic to a finite disjoint union of copies of `ℝⁿ`.
-/

open TopologicalSpace
open scoped Manifold ContDiff

namespace Published2.DiskOpens

/-- The partially ordered set `Disj(M)` of disjoint unions of disks in `M`: the open subsets `U`
of `M` that are disk unions, homeomorphic to `S × ℝⁿ` for some finite set `S`, ordered by inclusion.

See more: lurie-ha p.972
Convention: `M` may be any topological space, and the finite set `S` is `Fin k`, where `k ≥ 0` is the number of disks, so the empty set belongs to `Disj(M)`; the order is that of `Opens M`. -/
def diskUnions (n : ℕ) (M : Type*) [TopologicalSpace M] : Set (Opens M) :=
  {U | Published3.IsDiskUnion n U}

/-- The open subsets `U` of a smooth manifold `M` that are diffeomorphic to a disjoint union of
finitely many copies of `ℝⁿ`: those which are the union of finitely many pairwise disjoint open
subsets, each of them diffeomorphic to `ℝⁿ`.

See more: ayala-francis-primer p.24 ; ayala-francis-tanaka-stratified p.16
Convention: the number of copies is finite and may be zero; the manifold `M` may have a boundary and corners. -/
def smoothDiskUnions {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Set (Opens M) :=
  {U | ∃ (k : ℕ) (V : Fin k → Opens M), Pairwise (Function.onFun Disjoint V) ∧ ⨆ i, V i = U ∧
    ∀ i, Nonempty (V i ≃ₘ⟮I, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))}

end Published2.DiskOpens

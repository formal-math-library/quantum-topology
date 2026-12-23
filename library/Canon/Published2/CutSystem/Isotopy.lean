/-
Isotopic systems of curves on a surface.
-/
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Isotopic cut systems

A cut system of a surface is a collection of disjoint simple closed curves, taken up to isotopy.
Two collections give the same cut system when one isotopy of the surface carries all the curves of
the first onto the curves of the second; the curves are not numbered.

## Main definition

* `Published2.CutSystem.IsIsotopic J C D`: the systems of curves `C` and `D` are isotopic.
-/

open scoped Manifold

namespace Published2.CutSystem

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {ι κ : Type*}

/-- The systems `C` and `D` of curves on the surface `S`, given by subsets `C i` and `D j`, are
*isotopic*: for some numbering of the curves of `D` by those of `C`, a single ambient isotopy of `S`
with compact support carries every curve `C i` onto the corresponding curve of `D`.  A cut system
is a class of systems of curves under this relation.

See more: standard textbooks
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: the isotopy is smooth and moves all the curves at once; the curves carry no orientation and no number, and the relation is defined for all families of subsets. -/
def IsIsotopic (C : ι → Set S) (D : κ → Set S) : Prop :=
  ∃ (F : AmbientIsotopy J S) (σ : ι ≃ κ), F.IsCompactlySupportedIn Set.univ ∧
    ∀ i, F.stage 1 '' C i = D (σ i)

end Published2.CutSystem

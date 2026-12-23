/-
The parts of a product neighbourhood of a two-sided surface.
-/
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Slabs in a product neighbourhood

A two-sided surface `Σ` in a 3-manifold `N` has a product neighbourhood `Σ × ℝ` in `N`. Cutting `N`
along `Σ` removes the part `Σ × (-1, 1)` of it and leaves two copies `Σ × {±1}` of the surface.

## Main definitions

* `Published3.Bicollar.slab C R`: the part `Σ × R` of the product neighbourhood `C`.
-/

namespace Published3.Bicollar

open Set

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)}

/-- The **slab** `F × R` of a product neighbourhood `F × ℝ` of `F` in `M`: its points with a height
in the set `R` of real numbers. For a surface `Σ` in a 3-manifold the slab over `(-1, 1)` is the
open product neighbourhood `νΣ`, and the slab over `{-1, 1}` consists of the two copies `Σ⁺` and
`Σ⁻` of the surface in the boundary of the complement of `νΣ`.

See more: friedl-vidussi-twisted-alexander-fibered p.15
Convention: the product neighbourhood is a bicollar of a map, an open embedding of `F × ℝ`; the source has the sets `[-1, 1]`, `(-1, 1)` and `{±1}` for `R`. -/
def slab (C : f.Bicollar) (R : Set ℝ) : Set M :=
  C.toFun '' (univ ×ˢ R)

end Published3.Bicollar

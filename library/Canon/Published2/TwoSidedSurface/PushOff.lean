/-
Push-offs of a two-sided surface into its complement.
-/
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Push-offs of a two-sided surface

A two-sided surface `F` of a 3-manifold `M` has a product neighbourhood `F × ℝ`, a bicollar. It
can be pushed off itself to the level `s` of the bicollar, for every `s ≠ 0`: to its positive side
for `s > 0` and to its negative side for `s < 0`. The two maps that these push-offs induce on
homology or on the fundamental group describe how `M` is glued from `M` cut along `F`.

## Main definition

* `Published2.TwoSidedSurface.pushOff C hs`: the push-off at the level `s` of the bicollar `C`.
-/

open Set

namespace Published2.TwoSidedSurface

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)}

/-- The **push-off** of the two-sided surface `F` of `M` into its complement, at the level `s ≠ 0`
of the bicollar `C : F × ℝ → M`: the point `x` of `F` is moved to `C (x, s)`.

See more: friedl-vidussi-twisted-alexander-fibered p.15
Convention: the source's maps `ι₊` and `ι₋` are those at the levels `1` and `-1`, into the complement of the open neighbourhood `F × (-1, 1)`; here the level is any real number other than 0, and the map goes to the complement of the surface. -/
def pushOff (C : f.Bicollar) {s : ℝ} (hs : s ≠ 0) : C(F, ↥(range f)ᶜ) where
  toFun x := ⟨C.toFun (x, s), fun ⟨y, hy⟩ => hs (Prod.ext_iff.1 (C.isOpenEmbedding.injective
    ((C.zero y).trans hy))).2.symm⟩
  continuous_toFun := (C.toFun.continuous.comp (by fun_prop)).subtype_mk _

end Published2.TwoSidedSurface

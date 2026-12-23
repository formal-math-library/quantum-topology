/-
The homology of the levels of the knot filtration.
-/
import Canon.FloerAnalysis.TensorV

/-!
# The homology of the levels of a filtered complex

The knot filtration `⋯ ⊆ F_m ⊆ F_{m+1} ⊆ ⋯` of the hat complex `C` of the three-sphere gives the
invariant `τ` of the knot: the least `m` for which the map `H_*(F_m) → H_*(C)` induced by the
inclusion is not zero.

## Main definitions

* `Published2.KnotFiltration.levelHomology C m e`: the homology of the level `F_m` in Maslov
  degree `e`.
* `Published2.KnotFiltration.levelInclusion C m e`: the map from it to the homology of `C`.
-/

namespace Published2.KnotFiltration

open GridConcordance

/-- The homology `H_e(F_m)` of the level `F_m` of the filtered complex `C`, a subcomplex, in Maslov
degree `e`: the cycles of this degree in `F_m` modulo the boundaries of the chains of degree `e + 1`
in `F_m`.

See more: manolescu-ozsvath-sarkar-combinatorial p.18 ; ozsvath-szabo-knot-floer-homology p.10
Convention: coefficients in the field with two elements; the source takes all Maslov degrees together. -/
noncomputable def levelHomology (C : FilteredComplex) (m e : ℤ) : ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2) (Submodule.subquotient
    ((C.grading e ⊓ LinearMap.ker C.d) ⊓ C.filtration m)
    ((C.grading (e + 1) ⊓ C.filtration m).map C.d))

/-- The map `ι^m : H_e(F_m) → H_e(C)` **induced on homology by the inclusion** of the level `F_m` of
the filtered complex `C`, in Maslov degree `e`: the class of a cycle of `F_m` goes to its class in
the homology of `C`.

For the hat complex of the three-sphere with the filtration of a knot, `τ` of the knot is the least
`m` for which this map is not zero in some degree.

See more: manolescu-ozsvath-sarkar-combinatorial p.18 ; ozsvath-szabo-knot-floer-homology p.10
Convention: coefficients in the field with two elements; the source takes all Maslov degrees together. -/
noncomputable def levelInclusion (C : FilteredComplex) (m e : ℤ) :
    levelHomology C m e →ₗ[ZMod 2] FloerAnalysis.degreeHomology C e :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) fun _ hx =>
    Submodule.map_mono inf_le_left hx

end Published2.KnotFiltration

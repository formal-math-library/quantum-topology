import Canon.KnotFloer.MappingCone

/-!
# Maps of the subquotients of a knot complex

A map of knot complexes over `F₂[U]` extends to the full complexes. If it raises neither of the two
levels, it induces a map of the subquotient complexes `C{S}` for every convex set `S` of levels.

## Main definitions

* `Published3.regionMap C C' hS f`: the map from `C{S}` to `C'{S}` induced by `f`.
-/

namespace Published3

open Finsupp KnotFloer

variable {G G' : Type*}

/-- The map from `C{S}` to `C'{S}` **induced by a map** `f` of knot complexes: if `f` sends `x` to a
sum of terms `U ^ k · y`, it sends the basis element `[x, a]` to the sum of those `[y, a - k]` that
lie in `S`.

See more: standard notion (P. Ozsváth and Z. Szabó, Knot Floer homology and integer surgeries)
Convention: over the field with two elements; defined for every linear map, and a chain map when `f` is one that raises neither level. -/
noncomputable def regionMap (C : KnotComplex G) (C' : KnotComplex G') {S : Set (ℤ × ℤ)}
    (hS : S.OrdConnected)
    (f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    (region C S hS).Chain →ₗ[ZMod 2] (region C' S hS).Chain :=
  lsubtypeDomain (region C' S hS).basis ∘ₗ
    linearCombination (ZMod 2) fun p => toInfinity p.1.2 (f (single p.1.1 1))

end Published3

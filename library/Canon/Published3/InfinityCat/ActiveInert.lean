/-
The active–inert factorisation of maps of multi-simplices.
-/
import Canon.Published3.InfinityCat.MultiSimplexMaps

/-!
# The active–inert factorisation

A map of the simplex category is inert when it is the inclusion of an interval, and active when it
preserves the first and the last vertex.  Every map is an active map followed by an inert one, in
exactly one way: the object between them is the interval from the image of the first vertex to the
image of the last one.  In the `n`-fold product `Δⁿ` of the simplex category, the category of
multi-simplices, the same holds in each coordinate.

## Main definitions

* `Published3.MultiSimplex.spannedInterval f`: the object between the two maps.
* `Published3.MultiSimplex.activePart f`: the active map.
* `Published3.MultiSimplex.inertPart f`: the inert map.
-/

open CategoryTheory Simplicial

namespace Published3.MultiSimplex

variable {n : ℕ} {X Y : Fin n → SimplexCategory} (f : X ⟶ Y)

/-- The **middle object** of the active–inert factorisation of a map `f : X ⟶ Y` of multi-simplices:
in each coordinate it is the interval of `Y` from the image of the first vertex of `X` to the image
of the last one, with its vertices numbered from `0`.

See more: gepner-haugseng-enriched p.19
Convention: the source has one coordinate, `n = 1`; for every `n` the coordinates are factorised separately. -/
def spannedInterval : Fin n → SimplexCategory :=
  fun k => ⦋((f k).toOrderHom (Fin.last _) : ℕ) - (f k).toOrderHom 0⦌

/-- The **active part** of a map `f : X ⟶ Y` of multi-simplices, the first map of its active–inert
factorisation: it sends a vertex `x` to the vertex `f x` of the interval that the image of `f`
spans.

See more: gepner-haugseng-enriched p.19
Convention: the source has one coordinate, `n = 1`; in the opposite category, which it considers, the inert map comes first. -/
def activePart : X ⟶ spannedInterval f := fun k => SimplexCategory.mkHom
  { toFun x := ⟨(f k).toOrderHom x - (f k).toOrderHom 0, by
      have h1 : ((f k).toOrderHom x : ℕ) ≤ (f k).toOrderHom (Fin.last _) :=
        (f k).toOrderHom.monotone (Fin.le_last x)
      have h2 := ((f k).toOrderHom (Fin.last _)).is_le
      omega⟩
    monotone' _ _ h := Nat.sub_le_sub_right ((f k).toOrderHom.monotone h) _ }

/-- The **inert part** of a map `f : X ⟶ Y` of multi-simplices, the second map of its active–inert
factorisation: the inclusion into `Y` of the interval that the image of `f` spans.

See more: gepner-haugseng-enriched p.19
Convention: the source has one coordinate, `n = 1`; in the opposite category, which it considers, the inert map comes first. -/
def inertPart : spannedInterval f ⟶ Y := fun k =>
  SimplexCategory.subinterval ((f k).toOrderHom 0) _ <| by
    have h1 : ((f k).toOrderHom 0 : ℕ) ≤ (f k).toOrderHom (Fin.last _) :=
      (f k).toOrderHom.monotone (Fin.zero_le _)
    have h2 := ((f k).toOrderHom (Fin.last _)).is_le
    omega

end Published3.MultiSimplex

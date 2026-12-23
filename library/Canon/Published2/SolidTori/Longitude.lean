/-
Longitudes of a family of disjoint solid tori.
-/
import Canon.Published2.SolidTori.Meridian

/-!
# Longitudes of solid tori

A parametrisation `S¹ × D² → V` of a solid torus is a framing of it: it singles out the curves
`S¹ × {u}` on the boundary torus, which run once along the core.  For a tubular neighbourhood of a
link they are the parallels of its components.

## Main definitions

* `Published2.SolidTori.longitude h i u`: the longitude of the `i`-th solid torus through the point
  `u` of the boundary of the disc, as a loop in the complement of all the cores.
-/

open Metric

namespace Published2.SolidTori

variable {X ι : Type*} [TopologicalSpace X] {ν : ι → Circle × closedBall (0 : ℂ) 1 → X}

/-- The longitude of the `i`-th solid torus of a disjoint family through the point `u` of the unit
circle: the curve `z ↦ ν i (z, u)` on the boundary torus, which is parallel to the core, as a loop
in the complement of all the cores.

See more: purcell-hyperbolic-knot-theory p.159
Convention: a solid torus has many longitudes, and this one is that of the given framing `ν i`, run in the direction of the core; the source has `u = 1`. -/
def longitude (h : IsDisjointFamily ν) (i : ι) (u : Circle) : C(Circle, coresComplement ν) where
  toFun z := ⟨ν i (z, ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩),
    h.mem_coresComplement i z fun hu => Circle.coe_ne_zero u (congrArg Subtype.val hu)⟩
  continuous_toFun := ((h.isEmbedding i).continuous.comp (by fun_prop)).subtype_mk _

end Published2.SolidTori

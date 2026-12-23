import Canon.Published3.Hyperbolic.LightCone

/-!
# Horospheres and horoballs in the hyperboloid model

The vectors of the open positive light cone of Minkowski space correspond to the horospheres of
hyperbolic space. This file gives the horosphere of a vector and the horoball that it bounds.

## Main definitions

* `Published3.HyperboloidModel.horosphere v`: the horosphere of the null vector `v`.
* `Published3.HyperboloidModel.horoball v`: the open horoball of the null vector `v`.
-/

namespace Published3.HyperboloidModel

open Hyperboloid

/-- The **horosphere of a null vector** `v` in the hyperboloid model of hyperbolic `n`-space: the
points `x` of the upper sheet with `⟨x, v⟩ = -1`. Through this correspondence the vectors of the
open positive light cone are identified with the horospheres.

See more: penner-cell-decomposition-compactification p.7
See more: fock-goncharov-moduli-local-systems p.167
Convention: the sources treat horocycles of the hyperbolic plane, the case `n = 2`; the form is negative on the first coordinate, the one of the second source has the other sign. -/
def horosphere {n : ℕ} (v : lightCone n) : Set (upperSheet n) :=
  {x | minkowskiForm x.1 v.1 = -1}

/-- The **horoball of a null vector** `v` in the hyperboloid model of hyperbolic `n`-space: the set
of the points `x` of the upper sheet with `-⟨x, v⟩ < 1`. It is the open horoball bounded by the
horosphere `⟨x, v⟩ = -1`, and it touches the sphere at infinity at the point on the ray of `v`.

See more: Epstein and Penner (1988), Euclidean decompositions of noncompact hyperbolic manifolds
Convention: the form is negative on the first coordinate, so `⟨x, v⟩` is negative for a point `x` of the upper sheet and a vector `v` of the open positive light cone; the bounding horosphere is left out. -/
def horoball {n : ℕ} (v : lightCone n) : Set (upperSheet n) :=
  {x | -minkowskiForm x.1 v.1 < 1}

end Published3.HyperboloidModel

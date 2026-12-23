/-
Spheres that meet a knot in meridian discs.
-/
import Canon.Knot.Tube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Spheres that meet a knot in meridian discs

A sphere in a 3-manifold that crosses a knot transversely can be moved so that it meets the solid
torus around the knot in meridian discs. What is left of it in the exterior of the knot is then a
meridional planar surface, a sphere with holes whose boundary circles are meridians. A level sphere
of a height function on the 3-sphere gives one.

## Main definitions

* `Published3.IsMeridionalSphere T n S`: the set `S` is a sphere that meets the solid torus `T`
  around a knot in `n` meridian discs.
-/

open Metric Topology
open scoped Manifold

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The set `S` in the 3-manifold `M` is an embedded **sphere that meets the knot `K` in `n`
meridian discs**: its common part with the closed tubular neighbourhood `T` of `K` consists of the
discs `{z} × D²` over `n` points `z` of the knot. The rest of `S`, in the exterior of `K`, is then a
planar surface whose `n` boundary circles are meridians of `K`.

See more: scharlemann-thin-position p.13 ; scharlemann-thin-position p.16
Convention: any knot in a 3-manifold, where the source has the 3-sphere; an embedded sphere is the middle level of an open embedding of `S² × ℝ`; for `n = 0` the sphere misses the solid torus. -/
def IsMeridionalSphere (T : Knot.Tube K) (n : ℕ) (S : Set M) : Prop :=
  (∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
    IsOpenEmbedding c ∧ S = c '' {x | x.2 = 0}) ∧
  ∃ Z : Finset Circle, Z.card = n ∧
    S ∩ T.closedTube = T 0 '' {x | Circle.exp x.1 ∈ Z ∧ ‖x.2‖ ≤ 1}

end Published3

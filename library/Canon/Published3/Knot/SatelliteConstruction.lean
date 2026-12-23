/-
The satellite construction for knots given as subsets, and the patterns of the cables.
-/
import Canon.Knot.Peripheral

/-!
# The satellite construction

The model solid torus is `S¹ × D²`, the product of the unit circle with the closed unit disc of the
complex plane, and its core is the circle `S¹ × {0}`.  A pattern `P` is a knot in the model solid
torus, a companion `C` a knot in a 3-manifold, both given as subsets.  A tube of the companion, an
embedding of the solid torus onto a closed neighbourhood of `C` that maps the core onto `C`, maps
the pattern onto a knot: the satellite of `C` with the pattern `P` along this tube.

## Main definitions

* `Published3.IsSatelliteOf P C K`: the subset `K` is a satellite of `C` with the pattern `P`.
* `Published3.cablePattern p q`: the torus curve of slope `p / q` in the solid torus, the pattern
  of the `(p, q)`-cables.
-/

namespace Published3

/-- The subset `K` of the space `M` (in the source: a knot of the 3-sphere) is a *satellite* of the
companion `C` with the pattern `P`: some tube `e` of `C` (`Knot.IsTube`), an embedding of the
solid torus `S¹ × D²` onto a closed neighbourhood of `C` that maps the core circle onto `C`, maps
the subset `P` of the solid torus onto `K`.

This is the construction alone.  Neither is `C` asked to be knotted, nor is `P` asked to be
essential in the solid torus, so every tame knot is a satellite of itself with the core as its
pattern.  With these conditions it gives the satellite knots, `Knot.IsSatellite`.

See more: schultens-additivity-bridge p.2
Convention: knots and patterns are arbitrary subsets, of any space and of the model solid torus `S¹ × D²`, the source's case being knots of the 3-sphere; the tube is any topological one, so a satellite with a given pattern depends on the number of twists of the tube. -/
def IsSatelliteOf {M : Type*} [TopologicalSpace M]
    (P : Set (Circle × Metric.closedBall (0 : ℂ) 1)) (C K : Set M) : Prop :=
  ∃ e : Circle × Metric.closedBall (0 : ℂ) 1 → M, Knot.IsTube C e ∧ e '' P = K

/-- The *cable pattern* of slope `p / q` in the model solid torus `S¹ × D²`: the image of the
closed curve `z ↦ (z ^ q, z ^ p / 2)` of the unit circle.  It lies on the boundary torus of the
concentric solid torus of radius `1 / 2`; it runs `q` times along the solid torus and turns `p`
times around its core.  For coprime `p` and `q` it is a simple closed curve, the `(p, q)` torus
knot of the solid torus, and its image under a tube of a knot that maps the longitude
`S¹ × {1}` to the longitude of the knot is the `(p, q)`-cable of the knot.

See more: kalfagianni-tran-knot-cabling p.4
Convention: the concentric solid torus has radius `1 / 2`; the slope `p / q` means `p` meridians plus `q` longitudes, as for `Knot.IsCable`; the curve is defined for all integers `p` and `q`, the source's being coprime. -/
def cablePattern (p q : ℤ) : Set (Circle × Metric.closedBall (0 : ℂ) 1) :=
  {x | ∃ z : Circle, x.1 = z ^ q ∧ (x.2 : ℂ) = (z : ℂ) ^ p / 2}

end Published3

/-
Satellites of a knot.
-/
import Canon.Knot.Tube

/-!
# Satellites of a knot

A tube of a knot `K` embeds a solid torus `S¹ × D²` around `K`.  It carries a link in the solid
torus, the pattern, to a link near `K`: the satellite of `K` that is decorated with the pattern.

## Main definitions

* `Published2.BraidSatellite.IsSatellite T Q S`: the link `S` is the satellite with the pattern `Q`.
-/

open scoped Manifold ContDiff

namespace Published2.BraidSatellite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m : ℕ}

/-- The link `S` is the **satellite** `K * Q` of the knot `K` that is decorated with the pattern
`Q`: the image of the pattern under the tube `T` of `K`.  The pattern is a link in the solid torus
`S¹ × D²`.  Its component `i` is the closed curve `t ↦ Q i t = (θ, w)` with the angle `θ`, modulo
`2π`, and the place `w` in the open disc.  With the imaginary part of `w` as height, the pattern has
a diagram in the annulus `S¹ × (-1, 1)`, and the tube carries this annulus to the annular
neighbourhood of `K` that frames it.

That `S` is a link says that the curves `Q i` close up in the solid torus, that their velocities do
not vanish, and that they neither meet themselves nor each other.

See more: morton-manchon-geometrical-relations-plethysms p.13
See more: morton-manchon-geometrical-relations-plethysms p.15
Convention: the pattern is a link in the solid torus, over its diagram in the annulus; the circle is `ℝ` modulo `2π`; the companion is framed by the annulus of the real places in its tube; the ambient space is any 3-manifold; a tube that reverses orientation shows the mirror image of the pattern. -/
structure IsSatellite {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) (Q : Fin m → ℝ → ℝ × ℂ)
    (S : Knot.Link (𝓡 3) M m) : Prop where
  /-- The components of the pattern are smooth. -/
  contDiff_pattern (i : Fin m) : ContDiff ℝ ∞ (Q i)
  /-- The pattern lies in the open solid torus. -/
  norm_place_lt_one (i : Fin m) (t : ℝ) : ‖(Q i t).2‖ < 1
  /-- The components of the link are the images of the components of the pattern. -/
  apply_eq (i : Fin m) (t : ℝ) : S i t = T 0 (Q i t)

end Published2.BraidSatellite

import Canon.Published3.Surface.AnnularNeighbourhood
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Winding a longitude around a meridian

A knot has a Heegaard diagram in which one of the circles `α i` is a meridian of the knot. The
diagrams of the surgeries on the knot arise from it when a longitude takes the place of the meridian
and is wound around it in an annulus.

## Main definitions

* `Published3.IsWindingRegion α β m l W`: the map `W` parametrises a winding region for the meridian
  `α m` and the longitude `l`.
* `Published3.windingFamily W α m l n`: the circles `α` with the longitude, wound `n` times around
  the meridian, in the place of the meridian.
-/

open Set

namespace Published3

variable {S : Type*} {g : ℕ}

/-- The map `W` parametrises a **winding region** for the meridian `α m` and the longitude `l` in
the Heegaard diagram with the circles `α` and `β` on the surface `S`. The region is the image of
`S¹ × [-1, 1]`, an annulus around the meridian, which is the circle at the height `0`.

The longitude is a simple closed curve; it crosses the region in one radius, at the angle `1`, and
misses the circles `α i` other than the meridian. So it crosses the meridian once. The circles `β`
meet the region in other radii.

See more: lot-bordered-heegaard-floer p.144 ; ozsvath-szabo-knot-floer-rational-surgeries p.24
Convention: the source has a longitude of framing 0 and one radius on the circles `β`; here the framing and the number of the radii are arbitrary. The map `W` is defined on `S¹ × ℝ`, so that the region has a collar. -/
structure IsWindingRegion [TopologicalSpace S] (α β : Fin g → Circle → S) (m : Fin g)
    (l : Circle → S) (W : Circle × ℝ → S) : Prop where
  /-- The region is an annulus around the meridian. -/
  isAnnularNeighbourhood : IsAnnularNeighbourhood (α m) W
  /-- The other circles `α i` miss the region. -/
  notMem_alpha : ∀ i ≠ m, ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, W (z, t) ∉ range (α i)
  /-- The circles `β i` meet the region in radii. -/
  mem_beta_iff : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, W (z, t) ∈ range (β i) ↔ α m z ∈ range (β i)
  /-- The longitude is a simple closed curve. -/
  isEmbedding : Topology.IsEmbedding l
  /-- The longitude meets the region in the radius at `1`. -/
  mem_longitude_iff : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, W (z, t) ∈ range l ↔ z = 1
  /-- The circles `β i` do not meet this radius. -/
  notMem_beta : ∀ i, α m 1 ∉ range (β i)
  /-- The longitude misses the other circles `α i`. -/
  disjoint : ∀ i ≠ m, Disjoint (range l) (range (α i))

/-- The circles `α` with the longitude `l`, **wound `n` times around the meridian**, in the place of
the meridian `α m`. In the winding region parametrised by `W`, which the longitude crosses in the
radius of the points `W (1, t)` with `-1 ≤ t ≤ 1`, this radius is replaced by the spiral of the
points `W (exp (π i n (1 + t)), t)`; outside the region the longitude is kept.

See more: lot-bordered-heegaard-floer p.144 ; ozsvath-szabo-knot-floer-rational-surgeries p.24
Convention: the wound longitude takes the place of the meridian, as in the diagrams of the surgeries on the knot; the first source, which describes the complement of the knot, keeps both curves. -/
noncomputable def windingFamily (W : Circle × ℝ → S) (α : Fin g → Circle → S) (m : Fin g)
    (l : Circle → S) (n : ℤ) : Fin g → Circle → S :=
  Function.update α m (Function.extend (fun t : Icc (-1 : ℝ) 1 => W (1, t))
    (fun t => W (Circle.exp (Real.pi * n * (1 + t)), t)) id ∘ l)

end Published3

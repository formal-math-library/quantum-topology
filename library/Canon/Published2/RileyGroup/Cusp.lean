/-
The cusp of the complement of the figure-eight knot.
-/
import Canon.Published2.Cusp.Parabolic

/-!
# The cusp of the figure-eight knot

Riley's group acts on the upper half-space, and the elements that fix the point `∞` are the
isometries of the peripheral torus of the figure-eight knot. They are horizontal translations: the
meridian translates by `1` and the longitude by `±2 √3 i`.

## Main definitions

* `Published2.RileyGroup.longitude σ`: the complex number by which the longitude translates.
* `Published2.RileyGroup.peripheral σ`: the isometries of the peripheral torus.
-/

noncomputable section

open Hyperbolic

namespace Published2.RileyGroup

/-- The translation of the **longitude** of the figure-eight knot: the complex number `2 + 4 σ`, for
a primitive cube root of unity `σ`. On the horospheres about the cusp of the knot complement the
longitude acts as the translation by this number, if the meridian acts as the translation by `1`. It
is `2 √3 i` or `-2 √3 i`.

See more: wong-yang-volume-conjecture-hyperbolic p.21
Convention: the two cube roots of unity belong to the two orientations of the complement; other numbers `σ` are outside the source. -/
def longitude (σ : ℂ) : ℂ :=
  2 + 4 * σ

/-- The **peripheral isometries** of the figure-eight knot: for the meridian `m` and the longitude
`l`, the isometry of hyperbolic 3-space that belongs to the curve `p m + q l` on the peripheral
torus is the translation of the upper half-space by `p + q (2 + 4 σ)`.

See more: wong-yang-volume-conjecture-hyperbolic p.21
Convention: the pairs of integers are written multiplicatively, as the isometries are composed; the horosphere at the height one is the boundary of the maximal cusp. -/
def peripheral (σ : ℂ) : Multiplicative (ℤ × ℤ) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  .mk' (fun x => Parabolic.cuspTranslation 1 (x.toAdd.1 + x.toAdd.2 * longitude σ)) fun x y => by
    simp only [Parabolic.cuspTranslation, inv_one, mul_one, ← map_mul]
    refine congrArg moebius (Subtype.ext ?_)
    change 1 * _ = 1 * _ * (1 * _)
    simp
    ring

end Published2.RileyGroup

end

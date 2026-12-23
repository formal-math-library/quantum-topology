/-
The curve `Φ₄` on the boundary of the thickened twice-punctured disc and its operator on the
skein module.
-/
import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourKnot

/-!
# The curve `Φ₄` and its operator

Besides the boundary curves `Φ₀`, …, `Φ₃` of the bands over the standard arcs, Lê uses one more
closed curve `Φ₄` on the boundary of the thickened twice-punctured disc `D × [-1, 1]`.  It goes
once around the left hole, half of it on the upper face and half of it on the lower face, and
changes faces along the wall of the right hole and along the outer wall.

A closed curve on the boundary acts on the Kauffman bracket skein module of the thickened disc:
the curve is pushed a little into the thickened disc, framed parallel to the boundary, and
added to a link that has first been moved away from the boundary.  The operator of `Φ₄` is
written with the same letter.

## Main definitions

* `Skein.TwicePuncturedDisc.phiFourCurve`: the curve `Φ₄` on the boundary of `D × [-1, 1]`.
* `Skein.TwicePuncturedDisc.phiFourBand`: the curve pushed into the thickened disc, as a band.
* `Skein.TwicePuncturedDisc.phiFourInsert`: the framed link with the curve inserted next to a
  framed link.
* `Skein.TwicePuncturedDisc.phiFour R A`: the operator `Φ₄` on the skein module.
-/

open Set TopologicalSpace

open scoped Manifold

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The curve `Φ₄` on the boundary of the thickened twice-punctured disc `D × [-1, 1]`: the
points of this boundary that lie over the circle of radius `5 / 2` about `(-3 / 2, 0)`, at the
height `1` over the half of the circle in the upper half plane and at the height `-1` over the
half in the lower half plane.  The circle lies in `D`, goes around the left hole, and touches
the circle of the right hole at `(1, 0)` and the outer circle at `(-4, 0)`; the curve changes
faces along the vertical segments over these two points, on the wall of the right hole and on
the outer wall.

See more: le-roots-of-unity p.13
Convention: the source draws the curve in a figure and uses of it that the operator is linear over `ℂ[x₁]`, raises the double degree by at most one and has `Φ₄(x₂) = (1 - ξ⁴) y + ξ⁻² x₁ x₂` (proof of its Lemma 6.6 for `k = 1`); accordingly the curve here, pushed into the thickened disc, is parallel to the loop `x₁` and linked once with the loop `x₂`, and on the boundary it does not meet `Φ₂` and meets `Φ₁` in one segment of the outer wall; points are pairs `(p, t)` of a point of the plane and a height, as for `arcBoundaryCurve`, and the boundary of `D × [-1, 1]` is its frontier. -/
def phiFourCurve : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) ∩
    {q | dist q.1 !₂[-3 / 2, 0] = 5 / 2 ∧ (0 < q.1 1 → q.2 = 1) ∧ (q.1 1 < 0 → q.2 = -1)}

/-- The band of the curve `Φ₄` pushed into the thickened twice-punctured disc: the knot over the
circle of radius `39 / 16` about `(-3 / 2, 0)`, at the height `2 sin θ` over the point of angle
`θ`, with the vertical framing.  The half of the circle over the upper half plane is at positive
heights and the other half at negative heights; near the two points of the circle on the
horizontal axis, next to the wall of the right hole and next to the outer wall, the knot passes
from the one to the other. -/
def phiFourBand : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand
    (fun t => toDisc !₂[-3 / 2 + 39 / 16 * Real.cos (angle t), 39 / 16 * Real.sin (angle t)])
    (fun t => 2 * Real.sin (angle t)) (1 / 4)

/-- The point of the plane under a point of the band. -/
theorem coe_phiFourBand_fst (t s : ℝ) :
    ((phiFourBand (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-3 / 2 + 39 / 16 * Real.cos (2 * Real.pi * t), 39 / 16 * Real.sin (2 * Real.pi * t)] :=
  coe_verticalKnot_phiFourCircle_fst _ t s

/-- The band of the pushed-in curve is a family of bands with one member. -/
theorem isBandFamily_phiFourBand :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => phiFourBand :=
  isBandFamily_phiFourCircle (by unfold angle; fun_prop)
    fun t => by simp only [angle, mul_add, mul_one, Real.sin_add_two_pi]

/-- The range of the shrinking does not meet the pushed-in curve: the curve comes close to the
height `0` only next to the two walls, where the shrinking has made room. -/
theorem disjoint_range_phiFourShrink :
    Disjoint (range phiFourShrink) (bandSet fun _ : Fin 1 => phiFourBand) :=
  disjoint_range_phiFourShrink_of_height fun t ht => by
    rw [abs_lt] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]

/-- The framed link obtained by inserting the curve `Φ₄` next to the framed link `L`: the union
of the shrunk copy `phiFourShrink '' L` of the link with the band of the pushed-in curve. -/
def phiFourInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨phiFourShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
      bandSet fun _ : Fin 1 => phiFourBand,
    L.exists_coe_eq_image_union contMDiff_phiFourShrink injective_phiFourShrink
      preserves_phiFourShrink isBandFamily_phiFourBand disjoint_range_phiFourShrink⟩

/-- The underlying set of the framed link with the curve inserted. -/
theorem coe_phiFourInsert
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    (phiFourInsert L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiFourShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiFourBand :=
  rfl

section

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Inserting the curve `Φ₄` next to isotopic framed links gives framed links with the same
class. -/
theorem mk_phiFourInsert_eq_of_isotopic
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : L.IsotopicB L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert L) =
      SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert L') :=
  SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.IsotopicB.of_image_union contMDiff_phiFourShrink injective_phiFourShrink
      preserves_phiFourShrink isBandFamily_phiFourBand disjoint_range_phiFourShrink h _ _
      (coe_phiFourInsert L) (coe_phiFourInsert L'))

/-- Inserting the curve `Φ₄` next to the three framed links of a skein triple gives a skein
triple, so that the classes satisfy the skein relation. -/
theorem mk_phiFourInsert_skeinTriple
    {Lp L0 Li : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation orientation) Lp L0 Li) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert Lp) =
      (A : R) • SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert L0) +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert Li) :=
  SkeinModule.mk_skeinTriple _ R A
    (h.of_image_union contMDiff_phiFourShrink injective_phiFourShrink preserves_phiFourShrink
      isBandFamily_phiFourBand disjoint_range_phiFourShrink (coe_phiFourInsert Lp)
      (coe_phiFourInsert L0) (coe_phiFourInsert Li))

/-- Inserting the curve `Φ₄` next to a framed link and next to its union with a trivial framed
knot gives a framed link and its union with a trivial framed knot, so that the classes satisfy
the relation of the trivial knot. -/
theorem mk_phiFourInsert_trivialUnion
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation orientation) L L') :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert L') =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert L)) :=
  SkeinModule.mk_trivialUnion _ R A
    (h.of_image_union contMDiff_phiFourShrink injective_phiFourShrink preserves_phiFourShrink
      disjoint_range_phiFourShrink (coe_phiFourInsert L) (coe_phiFourInsert L'))

end

/-- The operator `Φ₄` on the Kauffman bracket skein module of the thickened twice-punctured
disc, over the commutative ring `R` at the unit `A`: the linear map which sends the class of a
framed link `L` to the class of the framed link `phiFourInsert L`, the union of the shrunk copy
`phiFourShrink '' L` of the link with the framed knot swept out by the band `phiFourBand`.
This assignment respects isotopy and the skein relations, and the operator is the map that it
induces on the skein module.

The shrinking squeezes all heights into the interval `(-1 / 4, 1 / 4)` and pushes the points
near `(1, 0)` and near `(-4, 0)` away from the walls; it is isotopic to the identity, so that
the shrunk copy has the class of `L`.  The knot is the curve `Φ₄` pushed into the thickened disc
and framed parallel to the boundary: the circle of radius `39 / 16` about `(-3 / 2, 0)`, at the
height `2 sin θ` over its point of angle `θ`, with the vertical framing.  It does not meet the
range of the shrinking: over the upper half plane it runs above the shrunk link and over the
lower half plane below it, and it passes from the one to the other next to the two walls.

See more: le-roots-of-unity p.13
Convention: the thickened disc is the product of the interior of the disc with the line of heights, as for `generator`, and the collar of its boundary is the part outside the range of `phiFourShrink`; the ring `R` and the unit `A` are arbitrary, the source having `ℂ` and `ξ`. -/
def phiFour (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra orientation R A →ₗ[R] SkeinAlgebra orientation R A :=
  SkeinModule.lift (thickenedOrientation orientation) R A
    (fun L => SkeinModule.mk (thickenedOrientation orientation) R A (phiFourInsert L))
    (fun _ _ h => mk_phiFourInsert_eq_of_isotopic R A h)
    (fun _ _ _ h => mk_phiFourInsert_skeinTriple R A h)
    (fun _ _ h => mk_phiFourInsert_trivialUnion R A h)

end Skein.TwicePuncturedDisc

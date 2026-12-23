/-
Tests for the operators of the curves `Φ₀`, `Φ₁`, `Φ₃`.
-/
import Canon.Skein.TwicePuncturedDisc.ArcBoundaryOperators
import Canon.Skein.TwicePuncturedDisc.ArcBoundaryCurves.Sanity
import Canon.Skein.TwicePuncturedDisc.Lambda.Sanity
import Canon.Skein.TwicePuncturedDisc.PhiFour.Sanity
import Canon.Lemmas.Skein.TwicePuncturedDisc.OuterLinear
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcUnit
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiHomotopy
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiOneLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiOneOuterLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiThreeLinear
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiThreeOuterLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiZeroLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.RightBoxLinear

/-!
# Tests for the operators of the curves `Φ₀`, `Φ₁`, `Φ₃`

Each operator sends the class of a framed link to the class of the union of its shrunk copy and
the inserted knot, which is written out in coordinates; it is the homomorphism
`[L] ↦ [j(L) ∪ K]` of the library; the inserted knot is the boundary curve `Φ_i` of the band
over the arc `α_i`, pushed into the thickened disc; and the operator sends the unit to
`-(A² + A⁻²) = λ₀`, the inserted knot being trivial.

The core of the inserted knot is an ellipse in a plane through the arc.  The shrunk thickened
disc lies above this plane on one side of the arc and below it on the other, and it meets the
plane over the arc only inside the ellipse: a strand of the shrunk link that crosses the arc
passes through the flat disc bounded by the core.

A link that does not meet the band over the arc passes through the operator.  The operator
`Φ₃` commutes with the multiplication by the loops `x₁`, `x₂` around the holes, `Φ₁` with the
multiplication by `x₂`, and `Φ₀` with the multiplication by the loop `y` around both holes; so
the monomials `x₁ᵃ x₂ᵇ` are eigenvectors of `Φ₃`, the powers of `x₂` eigenvectors of `Φ₁` and the
powers of `y` eigenvectors of `Φ₀`, with the eigenvalue `-(A² + A⁻²)`.

A loop that crosses the arc is encircled by the inserted curve.  In `ℝ³` the skeins `Φ₀(x₁)`,
`Φ₀(x₂)`, `Φ₁(x₁)` and `Φ₁(y)` are Hopf links, with the value of the linking functional that
`λ₁` times the loop has, and for `A² = -1` they are not `-(A² + A⁻²)` times the loop: the
operators `Φ₀`, `Φ₁` are not the multiplication by a scalar, `Φ₁` differs from `Φ₃` on `x₁`
and from `Φ₀` on `y`.  The loop `y` crosses the arc `α₃` twice, in opposite directions: in `ℝ³`
the skein `Φ₃(y)` is a pair of unknots that are not linked, and `Φ₁` differs from `Φ₃` on `y`
as well.  At `A = -1`, where the class of a link depends only on the homotopy classes of its
components, each of the three operators is the multiplication by `-2`.
-/

noncomputable section

namespace Skein.TwicePuncturedDisc.ArcBoundaryOperatorsSanity

open Set Real TopologicalSpace ArcBoundaryCurvesSanity
open scoped Manifold ContDiff

/-- The interior of the twice punctured disc is a Hausdorff space.  The instance is found once
here, so that the searches for the algebra structures stay short. -/
local instance : T2Space (Opens.interior twicePuncturedDisc) := inferInstance

/-! ### The operators on classes of links -/

section Operators

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The framed knot of the curve `Φ₀` pushed into the thickened disc. -/
def phiZeroKnot : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨bandSet fun _ : Fin 1 => phiZeroBand, 1, _, isBandFamily_phiZeroBand, rfl⟩

/-- The framed knot of the curve `Φ₁` pushed into the thickened disc. -/
def phiOneKnot : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨bandSet fun _ : Fin 1 => phiOneBand, 1, _, isBandFamily_phiOneBand, rfl⟩

/-- The framed knot of the curve `Φ₃` pushed into the thickened disc. -/
def phiThreeKnot : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨bandSet fun _ : Fin 1 => phiThreeBand, 1, _, isBandFamily_phiThreeBand, rfl⟩

/-- The operator `Φ₀` sends the class of a framed link `L` to the class of any framed link that
is the union of the shrunk copy of `L` and the pushed-in curve. -/
theorem phiZero_mk {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiZeroShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiZeroBand) :
    phiZero R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K :=
  (SkeinModule.lift_mk _ R A _ _ _ _ L).trans (mk_phiZeroInsert_of_coe_eq R A hK)

/-- The operator `Φ₁` sends the class of a framed link `L` to the class of any framed link that
is the union of the shrunk copy of `L` and the pushed-in curve. -/
theorem phiOne_mk {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiOneShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiOneBand) :
    phiOne R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K :=
  (SkeinModule.lift_mk _ R A _ _ _ _ L).trans (mk_phiOneInsert_of_coe_eq R A hK)

/-- The operator `Φ₃` sends the class of a framed link `L` to the class of any framed link that
is the union of the shrunk copy of `L` and the pushed-in curve. -/
theorem phiThree_mk
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiThreeShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiThreeBand) :
    phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K :=
  (SkeinModule.lift_mk _ R A _ _ _ _ L).trans (mk_phiThreeInsert_of_coe_eq R A hK)

/-- The operator `Φ₀` is the homomorphism `[L] ↦ [j(L) ∪ K]` of the library, for the shrinking
`j = phiZeroShrink` and the pushed-in curve `K`. -/
theorem phiZero_eq_unionRight :
    phiZero R A = SkeinModule.unionRight (thickenedOrientation orientation)
      (thickenedOrientation orientation) R A phiZeroShrink phiZeroKnot := by
  refine SkeinModule.hom_ext (thickenedOrientation orientation) R A fun L => ?_
  rw [SkeinModule.unionRight_mk contMDiff_phiZeroShrink injective_phiZeroShrink
    preserves_phiZeroShrink disjoint_range_phiZeroShrink]
  exact phiZero_mk R A (FramedLink.coe_map_union contMDiff_phiZeroShrink injective_phiZeroShrink
    preserves_phiZeroShrink L disjoint_range_phiZeroShrink)

/-- The operator `Φ₁` is the homomorphism `[L] ↦ [j(L) ∪ K]` of the library, for the shrinking
`j = phiOneShrink` and the pushed-in curve `K`. -/
theorem phiOne_eq_unionRight :
    phiOne R A = SkeinModule.unionRight (thickenedOrientation orientation)
      (thickenedOrientation orientation) R A phiOneShrink phiOneKnot := by
  refine SkeinModule.hom_ext (thickenedOrientation orientation) R A fun L => ?_
  rw [SkeinModule.unionRight_mk contMDiff_phiOneShrink injective_phiOneShrink
    preserves_phiOneShrink disjoint_range_phiOneShrink]
  exact phiOne_mk R A (FramedLink.coe_map_union contMDiff_phiOneShrink injective_phiOneShrink
    preserves_phiOneShrink L disjoint_range_phiOneShrink)

/-- The operator `Φ₃` is the homomorphism `[L] ↦ [j(L) ∪ K]` of the library, for the shrinking
`j = phiThreeShrink` and the pushed-in curve `K`. -/
theorem phiThree_eq_unionRight :
    phiThree R A = SkeinModule.unionRight (thickenedOrientation orientation)
      (thickenedOrientation orientation) R A phiThreeShrink phiThreeKnot := by
  refine SkeinModule.hom_ext (thickenedOrientation orientation) R A fun L => ?_
  rw [SkeinModule.unionRight_mk contMDiff_phiThreeShrink injective_phiThreeShrink
    preserves_phiThreeShrink disjoint_range_phiThreeShrink]
  exact phiThree_mk R A (FramedLink.coe_map_union contMDiff_phiThreeShrink injective_phiThreeShrink
    preserves_phiThreeShrink L disjoint_range_phiThreeShrink)

/-- The operator `Φ₀` sends the unit of the skein algebra, the class of the empty link, to the
class of the pushed-in curve alone. -/
theorem phiZero_one_eq_mk :
    phiZero R A 1 = SkeinModule.mk (thickenedOrientation orientation) R A phiZeroKnot := by
  rw [SkeinAlgebra.one_def]
  refine phiZero_mk R A ?_
  rw [FramedLink.coe_empty, image_empty, empty_union]
  rfl

/-- The operator `Φ₁` sends the unit of the skein algebra to the class of the pushed-in curve
alone. -/
theorem phiOne_one_eq_mk :
    phiOne R A 1 = SkeinModule.mk (thickenedOrientation orientation) R A phiOneKnot := by
  rw [SkeinAlgebra.one_def]
  refine phiOne_mk R A ?_
  rw [FramedLink.coe_empty, image_empty, empty_union]
  rfl

/-- The operator `Φ₃` sends the unit of the skein algebra to the class of the pushed-in curve
alone. -/
theorem phiThree_one_eq_mk :
    phiThree R A 1 = SkeinModule.mk (thickenedOrientation orientation) R A phiThreeKnot := by
  rw [SkeinAlgebra.one_def]
  refine phiThree_mk R A ?_
  rw [FramedLink.coe_empty, image_empty, empty_union]
  rfl

/-- **The operator `Φ₀` sends the unit to `-(A² + A⁻²)`**: the curve inserted next to the empty
link bounds a disc in the thickened disc. -/
theorem phiZero_one :
    phiZero R A 1 = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      (1 : SkeinAlgebra orientation R A)) := by
  rw [SkeinAlgebra.one_def]
  exact (SkeinModule.lift_mk _ R A _ _ _ _ ∅).trans (mk_phiZeroInsert_empty R A)

/-- **The operator `Φ₁` sends the unit to `-(A² + A⁻²)`.** -/
theorem phiOne_one :
    phiOne R A 1 = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      (1 : SkeinAlgebra orientation R A)) := by
  rw [SkeinAlgebra.one_def]
  exact (SkeinModule.lift_mk _ R A _ _ _ _ ∅).trans (mk_phiOneInsert_empty R A)

/-- **The operator `Φ₃` sends the unit to `-(A² + A⁻²)`.** -/
theorem phiThree_one :
    phiThree R A 1 = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      (1 : SkeinAlgebra orientation R A)) := by
  rw [SkeinAlgebra.one_def]
  exact (SkeinModule.lift_mk _ R A _ _ _ _ ∅).trans (mk_phiThreeInsert_empty R A)

/-! ### The operators in coordinates -/

/-- **The operator `Φ₀` in coordinates.**  The class of a framed link `L` goes to the class
of any framed link `K` made of two kinds of points: for each point of `L`, at the height `z`
over `p`, the point at the height `arctan z / (2π)` over the push of `p` along the horizontal
axis; and the points at the heights `2 sin θ + s / 4`, `|s| ≤ 1`, over the points
`(15 / 16 cos θ, 1 / 4 sin θ)` of an ellipse about the origin.
The default value of `toDisc` does not enter. -/
theorem phiZero_mk_of_coordinates
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : ∀ q : Opens.interior twicePuncturedDisc × ℝ, q ∈ K ↔
      (∃ p ∈ L, (q.1 : EuclideanSpace ℝ (Fin 2)) =
            stripPush phiZeroProfile (1, p.1) ∧
          q.2 = arctan p.2 / (2 * π)) ∨
        ∃ t s : ℝ, |s| ≤ 1 ∧
          (q.1 : EuclideanSpace ℝ (Fin 2)) =
            !₂[15 / 16 * cos (2 * π * t), 1 / 4 * sin (2 * π * t)] ∧
          q.2 = 2 * sin (2 * π * t) + 1 / 4 * s) :
    phiZero R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K := by
  refine phiZero_mk R A (Set.ext fun q => ?_)
  rw [SetLike.mem_coe, hK]
  constructor
  · rintro (⟨p, hp, h1, h2⟩ | ⟨t, s, hs, h1, h2⟩)
    · exact Or.inl ⟨p, hp, Prod.ext (Subtype.ext ((coe_phiZeroShrink_fst p).trans h1.symm))
        ((phiZeroShrink_snd p).trans ((heightSquash_one _).trans h2.symm))⟩
    · exact Or.inr ⟨0, t, s, hs, Prod.ext (Subtype.ext ((coe_phiZeroBand_fst t s).trans h1.symm))
        ((phiZeroBand_snd t s).trans h2.symm)⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨i, t, s, hs, rfl⟩)
    · exact Or.inl ⟨p, hp, coe_phiZeroShrink_fst p,
        (phiZeroShrink_snd p).trans (heightSquash_one _)⟩
    · exact Or.inr ⟨t, s, hs, coe_phiZeroBand_fst t s, phiZeroBand_snd t s⟩

/-- **The operator `Φ₁` in coordinates.**  The class of a framed link `L` goes to the class
of any framed link `K` made of two kinds of points: for each point of `L`, at the height `z`
over `p`, the point at the height `arctan z / (2π)` over the push of `p` along the horizontal
axis; and the points at the heights `2 sin θ + s / 4`, `|s| ≤ 1`, over the points
`(-7 / 2 + 7 / 16 cos θ, 1 / 8 sin θ)` of an ellipse about `(-7 / 2, 0)`.
The default value of `toDisc` does not enter. -/
theorem phiOne_mk_of_coordinates
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : ∀ q : Opens.interior twicePuncturedDisc × ℝ, q ∈ K ↔
      (∃ p ∈ L, (q.1 : EuclideanSpace ℝ (Fin 2)) =
            stripPush phiOneProfile (1, p.1) ∧
          q.2 = arctan p.2 / (2 * π)) ∨
        ∃ t s : ℝ, |s| ≤ 1 ∧
          (q.1 : EuclideanSpace ℝ (Fin 2)) =
            !₂[-7 / 2 + 7 / 16 * cos (2 * π * t), 1 / 8 * sin (2 * π * t)] ∧
          q.2 = 2 * sin (2 * π * t) + 1 / 4 * s) :
    phiOne R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K := by
  refine phiOne_mk R A (Set.ext fun q => ?_)
  rw [SetLike.mem_coe, hK]
  constructor
  · rintro (⟨p, hp, h1, h2⟩ | ⟨t, s, hs, h1, h2⟩)
    · exact Or.inl ⟨p, hp, Prod.ext (Subtype.ext ((coe_phiOneShrink_fst p).trans h1.symm))
        ((phiOneShrink_snd p).trans ((heightSquash_one _).trans h2.symm))⟩
    · exact Or.inr ⟨0, t, s, hs, Prod.ext (Subtype.ext ((coe_phiOneBand_fst t s).trans h1.symm))
        ((phiOneBand_snd t s).trans h2.symm)⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨i, t, s, hs, rfl⟩)
    · exact Or.inl ⟨p, hp, coe_phiOneShrink_fst p,
        (phiOneShrink_snd p).trans (heightSquash_one _)⟩
    · exact Or.inr ⟨t, s, hs, coe_phiOneBand_fst t s, phiOneBand_snd t s⟩

/-- **The operator `Φ₃` in coordinates.**  The class of a framed link `L` goes to the class
of any framed link `K` made of two kinds of points: for each point of `L`, at the height `z`
over `p`, the point at the height `arctan z / (2π)` over the push of `p` along the vertical
axis; and the points at the heights `2 cos θ + s / 4`, `|s| ≤ 1`, over the points
`(1 / 4 cos θ, 63 / 16 sin θ)` of an ellipse about the origin.
The default value of `toDisc` does not enter. -/
theorem phiThree_mk_of_coordinates
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : ∀ q : Opens.interior twicePuncturedDisc × ℝ, q ∈ K ↔
      (∃ p ∈ L, (q.1 : EuclideanSpace ℝ (Fin 2)) =
            coordSwap (stripPush phiThreeProfile (1, coordSwap p.1)) ∧
          q.2 = arctan p.2 / (2 * π)) ∨
        ∃ t s : ℝ, |s| ≤ 1 ∧
          (q.1 : EuclideanSpace ℝ (Fin 2)) =
            !₂[1 / 4 * cos (2 * π * t), 63 / 16 * sin (2 * π * t)] ∧
          q.2 = 2 * cos (2 * π * t) + 1 / 4 * s) :
    phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K := by
  refine phiThree_mk R A (Set.ext fun q => ?_)
  rw [SetLike.mem_coe, hK]
  constructor
  · rintro (⟨p, hp, h1, h2⟩ | ⟨t, s, hs, h1, h2⟩)
    · exact Or.inl ⟨p, hp, Prod.ext (Subtype.ext ((coe_phiThreeShrink_fst p).trans h1.symm))
        ((phiThreeShrink_snd p).trans ((heightSquash_one _).trans h2.symm))⟩
    · exact Or.inr ⟨0, t, s, hs, Prod.ext (Subtype.ext ((coe_phiThreeBand_fst t s).trans h1.symm))
        ((phiThreeBand_snd t s).trans h2.symm)⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨i, t, s, hs, rfl⟩)
    · exact Or.inl ⟨p, hp, coe_phiThreeShrink_fst p,
        (phiThreeShrink_snd p).trans (heightSquash_one _)⟩
    · exact Or.inr ⟨t, s, hs, coe_phiThreeBand_fst t s, phiThreeBand_snd t s⟩

/-! ### The inserted knots are the boundary curves, pushed in -/

/-- **The knot that `Φ₀` inserts is the curve `Φ₀` pushed into the thickened disc.**  Projecting
a point of the knot to the horizontal axis, stretching by the factor `16 / 15` and replacing its
height by the sign of its height gives a point of the curve `Φ₀`: a point over the arc `α₀` on
the upper face, on the lower face, or the midpoint of a vertical segment over an end of the
arc. -/
theorem phiZeroBand_push_mem_arcBoundaryCurve (t : ℝ) :
    ((!₂[16 / 15 * ((phiZeroBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0, 0] :
        EuclideanSpace ℝ (Fin 2)),
      ((SignType.sign (phiZeroBand (t, 0)).2 : SignType) : ℝ)) ∈ arcBoundaryCurve 0 := by
  have e : ((phiZeroBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 15 / 16 * cos (2 * π * t) := by
    rw [coe_phiZeroBand_fst]
    rfl
  rw [e, phiZeroBand_snd, mul_zero, add_zero, mk_mem_arcBoundaryCurve_zero_iff]
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  have hc1 := neg_one_le_cos (2 * π * t)
  have hc2 := cos_le_one (2 * π * t)
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy (sin (2 * π * t)) 0 with hs | hs | hs
  · refine Or.inl ⟨⟨by linarith, by linarith⟩, Or.inl ?_⟩
    rw [sign_neg (by linarith)]
    simp
  · rw [hs, mul_zero, _root_.sign_zero]
    have hc : cos (2 * π * t) ^ 2 = 1 := by rw [hs] at hcs; linarith
    have hc' : cos (2 * π * t) = -1 ∨ cos (2 * π * t) = 1 := by
      have h0 : (cos (2 * π * t) + 1) * (cos (2 * π * t) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine Or.inr ⟨?_, by norm_num, by norm_num⟩
    rcases hc' with h | h
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr (by rw [h]; norm_num)
  · refine Or.inl ⟨⟨by linarith, by linarith⟩, Or.inr ?_⟩
    rw [sign_pos (by linarith)]
    simp

/-- **The operator `Φ₀` inserts the curve `Φ₀`.**  The operator sends the class of a framed
link to the class of the union of its shrunk copy with a band, and the core of this band,
pushed to the boundary of the thickened disc as in the test before, lies on the curve
`arcBoundaryCurve 0`. -/
theorem phiZero_mk_arcBoundaryCurve :
    (∀ L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        phiZeroShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
          bandSet (fun _ : Fin 1 => phiZeroBand) →
      phiZero R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
        SkeinModule.mk (thickenedOrientation orientation) R A K) ∧
    ∀ t : ℝ, ((!₂[16 / 15 * ((phiZeroBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0, 0] :
        EuclideanSpace ℝ (Fin 2)),
      ((SignType.sign (phiZeroBand (t, 0)).2 : SignType) : ℝ)) ∈ arcBoundaryCurve 0 :=
  ⟨fun _ _ hK => phiZero_mk R A hK, phiZeroBand_push_mem_arcBoundaryCurve⟩

/-- **The knot that `Φ₁` inserts is the curve `Φ₁` pushed into the thickened disc.**  Projecting
a point of the knot to the horizontal axis, stretching by the factor `8 / 7` about `(-7 / 2, 0)`
and replacing its height by the sign of its height gives a point of the curve `Φ₁`. -/
theorem phiOneBand_push_mem_arcBoundaryCurve (t : ℝ) :
    ((!₂[-7 / 2 + 8 / 7 * (((phiOneBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 + 7 / 2), 0] :
        EuclideanSpace ℝ (Fin 2)),
      ((SignType.sign (phiOneBand (t, 0)).2 : SignType) : ℝ)) ∈ arcBoundaryCurve 1 := by
  have e : ((phiOneBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 =
      -7 / 2 + 7 / 16 * cos (2 * π * t) := by
    rw [coe_phiOneBand_fst]
    rfl
  rw [e, phiOneBand_snd, mul_zero, add_zero, mk_mem_arcBoundaryCurve_one_iff]
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  have hc1 := neg_one_le_cos (2 * π * t)
  have hc2 := cos_le_one (2 * π * t)
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy (sin (2 * π * t)) 0 with hs | hs | hs
  · refine Or.inl ⟨⟨by linarith, by linarith⟩, Or.inl ?_⟩
    rw [sign_neg (by linarith)]
    simp
  · rw [hs, mul_zero, _root_.sign_zero]
    have hc : cos (2 * π * t) ^ 2 = 1 := by rw [hs] at hcs; linarith
    have hc' : cos (2 * π * t) = -1 ∨ cos (2 * π * t) = 1 := by
      have h0 : (cos (2 * π * t) + 1) * (cos (2 * π * t) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine Or.inr ⟨?_, by norm_num, by norm_num⟩
    rcases hc' with h | h
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr (by rw [h]; norm_num)
  · refine Or.inl ⟨⟨by linarith, by linarith⟩, Or.inr ?_⟩
    rw [sign_pos (by linarith)]
    simp

/-- **The operator `Φ₁` inserts the curve `Φ₁`.**  The operator sends the class of a framed
link to the class of the union of its shrunk copy with a band, and the core of this band,
pushed to the boundary of the thickened disc as in the test before, lies on the curve
`arcBoundaryCurve 1`. -/
theorem phiOne_mk_arcBoundaryCurve :
    (∀ L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        phiOneShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
          bandSet (fun _ : Fin 1 => phiOneBand) →
      phiOne R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
        SkeinModule.mk (thickenedOrientation orientation) R A K) ∧
    ∀ t : ℝ,
      ((!₂[-7 / 2 + 8 / 7 * (((phiOneBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 + 7 / 2), 0] :
        EuclideanSpace ℝ (Fin 2)),
      ((SignType.sign (phiOneBand (t, 0)).2 : SignType) : ℝ)) ∈ arcBoundaryCurve 1 :=
  ⟨fun _ _ hK => phiOne_mk R A hK, phiOneBand_push_mem_arcBoundaryCurve⟩

/-- **The knot that `Φ₃` inserts is the curve `Φ₃` pushed into the thickened disc.**  Projecting
a point of the knot to the vertical axis, stretching by the factor `64 / 63` and replacing its
height by the sign of its height gives a point of the curve `Φ₃`. -/
theorem phiThreeBand_push_mem_arcBoundaryCurve (t : ℝ) :
    ((!₂[0, 64 / 63 * ((phiThreeBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1] :
        EuclideanSpace ℝ (Fin 2)),
      ((SignType.sign (phiThreeBand (t, 0)).2 : SignType) : ℝ)) ∈ arcBoundaryCurve 3 := by
  have e : ((phiThreeBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1 =
      63 / 16 * sin (2 * π * t) := by
    rw [coe_phiThreeBand_fst]
    rfl
  rw [e, phiThreeBand_snd, mul_zero, add_zero, mk_mem_arcBoundaryCurve_three_iff]
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  have hs1 := neg_one_le_sin (2 * π * t)
  have hs2 := sin_le_one (2 * π * t)
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy (cos (2 * π * t)) 0 with hc | hc | hc
  · refine Or.inl ⟨⟨by linarith, by linarith⟩, Or.inl ?_⟩
    rw [sign_neg (by linarith)]
    simp
  · rw [hc, mul_zero, _root_.sign_zero]
    have hs : sin (2 * π * t) ^ 2 = 1 := by rw [hc] at hcs; linarith
    have hs' : sin (2 * π * t) = -1 ∨ sin (2 * π * t) = 1 := by
      have h0 : (sin (2 * π * t) + 1) * (sin (2 * π * t) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine Or.inr ⟨?_, by norm_num, by norm_num⟩
    rcases hs' with h | h
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr (by rw [h]; norm_num)
  · refine Or.inl ⟨⟨by linarith, by linarith⟩, Or.inr ?_⟩
    rw [sign_pos (by linarith)]
    simp

/-- **The operator `Φ₃` inserts the curve `Φ₃`.**  The operator sends the class of a framed
link to the class of the union of its shrunk copy with a band, and the core of this band,
pushed to the boundary of the thickened disc as in the test before, lies on the curve
`arcBoundaryCurve 3`. -/
theorem phiThree_mk_arcBoundaryCurve :
    (∀ L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        phiThreeShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
          bandSet (fun _ : Fin 1 => phiThreeBand) →
      phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
        SkeinModule.mk (thickenedOrientation orientation) R A K) ∧
    ∀ t : ℝ, ((!₂[0, 64 / 63 * ((phiThreeBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1] :
        EuclideanSpace ℝ (Fin 2)),
      ((SignType.sign (phiThreeBand (t, 0)).2 : SignType) : ℝ)) ∈ arcBoundaryCurve 3 :=
  ⟨fun _ _ hK => phiThree_mk R A hK, phiThreeBand_push_mem_arcBoundaryCurve⟩

/-! ### The inserted curves go around the strands that cross the arcs -/

/-- **The curve that `Φ₀` inserts goes around the strands that cross the arc.**  The operator
sends the class of a framed link to the class of the union of its shrunk copy with a band.  The
core of the band is an ellipse in the plane `z = 8 y`, which contains the arc `α₀`.  A point of
the shrunk thickened disc in this plane, over a point `(x, y)` with `|x| < 2`, lies inside the
ellipse; and the shrunk thickened disc lies above the plane where `y ≤ -1 / 32` and below it
where `1 / 32 ≤ y`.  So a strand of the shrunk link that goes from one side of the arc to the
other between the two holes passes through the flat disc bounded by the core of the band. -/
theorem phiZero_mk_encircles :
    (∀ L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        phiZeroShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
          bandSet (fun _ : Fin 1 => phiZeroBand) →
      phiZero R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
        SkeinModule.mk (thickenedOrientation orientation) R A K) ∧
    (∀ t : ℝ,
      (phiZeroBand (t, 0)).2 = 8 * ((phiZeroBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (16 / 15 * ((phiZeroBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        (4 * ((phiZeroBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1) ∧
    ∀ q : Opens.interior twicePuncturedDisc × ℝ,
      ((phiZeroShrink q).2 = 8 * ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 →
        |((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0| < 2 →
        (16 / 15 * ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
          (4 * ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 < 1) ∧
      (((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 ≤ -1 / 32 →
        8 * ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 < (phiZeroShrink q).2) ∧
      (1 / 32 ≤ ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 →
        (phiZeroShrink q).2 < 8 * ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨fun _ _ hK => phiZero_mk R A hK, fun t => ?_, fun q => ?_⟩
  · rw [coe_phiZeroBand_fst, phiZeroBand_snd]
    have hcs := sin_sq_add_cos_sq (2 * π * t)
    refine ⟨?_, ?_⟩
    · show 2 * sin (2 * π * t) + 1 / 4 * 0 = 8 * (1 / 4 * sin (2 * π * t))
      ring
    · show (16 / 15 * (15 / 16 * cos (2 * π * t))) ^ 2 + (4 * (1 / 4 * sin (2 * π * t))) ^ 2 = 1
      linarith
  · have hz := abs_lt.1 (abs_phiZeroShrink_snd_lt q)
    have hx := coe_phiZeroShrink_fst q
    refine ⟨fun h1 h2 => ?_, fun h => by linarith [hz.1], fun h => by linarith [hz.2]⟩
    have hy : |stripPush phiZeroProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1| ≤ 5 / 8 := by
      rw [← hx, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    obtain ⟨n1, n2⟩ := stripPush_phiZeroProfile_notMem q.1.2 hy
    rw [← hx] at n1 n2
    rw [abs_lt] at h2
    have hx1 : ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 < 3 / 4 := by
      by_contra hc
      exact n1 ⟨not_lt.1 hc, h2.2⟩
    have hx2 : -3 / 4 < ((phiZeroShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 := by
      by_contra hc
      exact n2 ⟨h2.1, not_lt.1 hc⟩
    nlinarith [hz.1, hz.2]

/-- **The curve that `Φ₁` inserts goes around the strands that cross the arc.**  The operator
sends the class of a framed link to the class of the union of its shrunk copy with a band.  The
core of the band is an ellipse in the plane `z = 16 y`, which contains the arc `α₁`.  A point of
the shrunk thickened disc in this plane, over a point `(x, y)` with `x ≤ -3`, lies inside the
ellipse; and the shrunk thickened disc lies above the plane where `y ≤ -1 / 64` and below it
where `1 / 64 ≤ y`.  So a strand of the shrunk link that goes from one side of the arc to the
other between the outer circle and the left hole passes through the flat disc bounded by the
core of the band. -/
theorem phiOne_mk_encircles :
    (∀ L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        phiOneShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
          bandSet (fun _ : Fin 1 => phiOneBand) →
      phiOne R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
        SkeinModule.mk (thickenedOrientation orientation) R A K) ∧
    (∀ t : ℝ,
      (phiOneBand (t, 0)).2 = 16 * ((phiOneBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (16 / 7 * (((phiOneBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 + 7 / 2)) ^ 2 +
        (8 * ((phiOneBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1) ∧
    ∀ q : Opens.interior twicePuncturedDisc × ℝ,
      ((phiOneShrink q).2 = 16 * ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 →
        ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 ≤ -3 →
        (16 / 7 * (((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 + 7 / 2)) ^ 2 +
          (8 * ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 < 1) ∧
      (((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 ≤ -1 / 64 →
        16 * ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 < (phiOneShrink q).2) ∧
      (1 / 64 ≤ ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1 →
        (phiOneShrink q).2 < 16 * ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨fun _ _ hK => phiOne_mk R A hK, fun t => ?_, fun q => ?_⟩
  · rw [coe_phiOneBand_fst, phiOneBand_snd]
    have hcs := sin_sq_add_cos_sq (2 * π * t)
    refine ⟨?_, ?_⟩
    · show 2 * sin (2 * π * t) + 1 / 4 * 0 = 16 * (1 / 8 * sin (2 * π * t))
      ring
    · show (16 / 7 * (-7 / 2 + 7 / 16 * cos (2 * π * t) + 7 / 2)) ^ 2 +
        (8 * (1 / 8 * sin (2 * π * t))) ^ 2 = 1
      linarith
  · have hz := abs_lt.1 (abs_phiOneShrink_snd_lt q)
    have hx := coe_phiOneShrink_fst q
    refine ⟨fun h1 h2 => ?_, fun h => by linarith [hz.1], fun h => by linarith [hz.2]⟩
    have hy : |stripPush phiOneProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1| ≤ 5 / 8 := by
      rw [← hx, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    obtain ⟨n1, n2⟩ := stripPush_phiOneProfile_notMem q.1.2 hy
    rw [← hx] at n1 n2
    have hx1 : -15 / 4 < ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 := not_le.1 n1
    have hx2 : ((phiOneShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 < -13 / 4 := by
      by_contra hc
      exact n2 ⟨not_lt.1 hc, h2⟩
    nlinarith [hz.1, hz.2]

/-- **The curve that `Φ₃` inserts goes around the strands that cross the arc.**  The operator
sends the class of a framed link to the class of the union of its shrunk copy with a band.  The
core of the band is an ellipse in the plane `z = 8 x`, which contains the arc `α₃`.  Every point
of the shrunk thickened disc in this plane lies inside the ellipse; and the shrunk thickened
disc lies above the plane where `x ≤ -1 / 32` and below it where `1 / 32 ≤ x`.  So a strand of
the shrunk link that goes from one side of the arc to the other passes through the flat disc
bounded by the core of the band. -/
theorem phiThree_mk_encircles :
    (∀ L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        phiThreeShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
          bandSet (fun _ : Fin 1 => phiThreeBand) →
      phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
        SkeinModule.mk (thickenedOrientation orientation) R A K) ∧
    (∀ t : ℝ,
      (phiThreeBand (t, 0)).2 = 8 * ((phiThreeBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 ∧
      (4 * ((phiThreeBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        (16 / 63 * ((phiThreeBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1) ∧
    ∀ q : Opens.interior twicePuncturedDisc × ℝ,
      ((phiThreeShrink q).2 = 8 * ((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 →
        (4 * ((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
          (16 / 63 * ((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 < 1) ∧
      (((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 ≤ -1 / 32 →
        8 * ((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 < (phiThreeShrink q).2) ∧
      (1 / 32 ≤ ((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0 →
        (phiThreeShrink q).2 < 8 * ((phiThreeShrink q).1 : EuclideanSpace ℝ (Fin 2)) 0) := by
  refine ⟨fun _ _ hK => phiThree_mk R A hK, fun t => ?_, fun q => ?_⟩
  · rw [coe_phiThreeBand_fst, phiThreeBand_snd]
    have hcs := sin_sq_add_cos_sq (2 * π * t)
    refine ⟨?_, ?_⟩
    · show 2 * cos (2 * π * t) + 1 / 4 * 0 = 8 * (1 / 4 * cos (2 * π * t))
      ring
    · show (4 * (1 / 4 * cos (2 * π * t))) ^ 2 + (16 / 63 * (63 / 16 * sin (2 * π * t))) ^ 2 = 1
      linarith
  · have hz := abs_lt.1 (abs_phiThreeShrink_snd_lt q)
    have hx := coe_phiThreeShrink_fst q
    refine ⟨fun h1 => ?_, fun h => by linarith [hz.1], fun h => by linarith [hz.2]⟩
    have hy : |coordSwap (stripPush phiThreeProfile
        (1, coordSwap (q.1 : EuclideanSpace ℝ (Fin 2)))) 0| ≤ 5 / 8 := by
      rw [← hx, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    obtain ⟨n1, n2⟩ := swapPush_phiThreeProfile_notMem q.1.2 hy
    rw [← hx] at n1 n2
    have hx1 := not_le.1 n1
    have hx2 := not_le.1 n2
    nlinarith [hz.1, hz.2]

/-! ### The operator `Φ₃` and the loop around the left hole -/

/-- **A link next to the left hole passes through the operator `Φ₃`.**  Let `L₀` be a framed
link over the box `[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]` about the left hole, which the arc `α₃`
does not meet.  The operator commutes with the multiplication by the class of `L₀` on the
left. -/
theorem phiThree_mk_mul_mk
    {L₀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) := by
  have hK : ∀ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
        (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
          phiThreeShrink '' (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
            bandSet fun _ : Fin 1 => phiThreeBand := fun L' =>
    ⟨(L'.map phiThreeShrink).union phiThreeKnot, FramedLink.coe_map_union
      contMDiff_phiThreeShrink injective_phiThreeShrink preserves_phiThreeShrink L'
      disjoint_range_phiThreeShrink⟩
  obtain ⟨K₁, hK₁⟩ := hK (L₀.stack L)
  obtain ⟨K₂, hK₂⟩ := hK ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (Opens.interior twicePuncturedDisc × ℝ)).stack L)
  have e2 : phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K₂ := by
    rw [← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A L),
      SkeinAlgebra.one_def, SkeinAlgebra.mk_mul_mk]
    exact phiThree_mk R A hK₂
  rw [e2, SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk, phiThree_mk R A hK₁,
    ← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A K₁), SkeinAlgebra.one_def,
    SkeinAlgebra.mk_mul_mk]
  exact mk_stack_phiThree_eq R A hL₀ hK₁ hK₂

/-- **The operator `Φ₃` commutes with the multiplication by the loop `x₁`**, which the arc `α₃`
does not meet: `Φ₃(x₁ E) = x₁ Φ₃(E)` for every element `E`. -/
theorem phiThree_generator_zero_mul (E : SkeinAlgebra orientation R A) :
    phiThree R A (generator R A 0 * E) = generator R A 0 * phiThree R A E := by
  induction E using SkeinModule.induction_on with
  | hmk L =>
    refine phiThree_mk_mul_mk R A fun q hq => ?_
    obtain ⟨_, t, s, -, rfl⟩ := hq
    have e : ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
        !₂[-2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)] :=
      coe_toDisc (circle_neg_two_mem_interior_twicePuncturedDisc _)
    have e0 : ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 =
        -2 + 5 / 4 * cos (2 * π * t) := by rw [e]; rfl
    have e1 : ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 =
        5 / 4 * sin (2 * π * t) := by rw [e]; rfl
    have hc := neg_one_le_cos (2 * π * t)
    have hc' := cos_le_one (2 * π * t)
    have hs := neg_one_le_sin (2 * π * t)
    have hs' := sin_le_one (2 * π * t)
    change ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
      ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)
    rw [e0, e1]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]

/-- **The powers of the loop `x₁` are eigenvectors of `Φ₃`** with the eigenvalue
`-(A² + A⁻²)`: the arc `α₃` separates the two holes and the curve `Φ₃` is not linked with a
loop around one hole. -/
theorem phiThree_generator_zero_pow (n : ℕ) :
    phiThree R A (generator R A 0 ^ n) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • generator R A 0 ^ n) := by
  induction n with
  | zero => rw [pow_zero, phiThree_one]
  | succ n ih =>
    rw [pow_succ', phiThree_generator_zero_mul, ih, mul_neg, mul_smul_comm]

/-! ### The operators `Φ₃`, `Φ₁` and the loop around the right hole -/

/-- **A link next to the right hole passes through the operator `Φ₃`.**  Let `L₀` be a framed
link over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]` about the right hole, which the arc `α₃`
does not meet.  The operator commutes with the multiplication by the class of `L₀` on the
left. -/
theorem phiThree_mk_mul_mk_right
    {L₀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) := by
  have hK : ∀ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
        (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
          phiThreeShrink '' (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
            bandSet fun _ : Fin 1 => phiThreeBand := fun L' =>
    ⟨(L'.map phiThreeShrink).union phiThreeKnot, FramedLink.coe_map_union
      contMDiff_phiThreeShrink injective_phiThreeShrink preserves_phiThreeShrink L'
      disjoint_range_phiThreeShrink⟩
  obtain ⟨K₁, hK₁⟩ := hK (L₀.stack L)
  obtain ⟨K₂, hK₂⟩ := hK ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (Opens.interior twicePuncturedDisc × ℝ)).stack L)
  have e2 : phiThree R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K₂ := by
    rw [← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A L),
      SkeinAlgebra.one_def, SkeinAlgebra.mk_mul_mk]
    exact phiThree_mk R A hK₂
  rw [e2, SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk, phiThree_mk R A hK₁,
    ← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A K₁), SkeinAlgebra.one_def,
    SkeinAlgebra.mk_mul_mk]
  exact mk_stack_phiThree_right_eq R A hL₀ hK₁ hK₂

/-- **A link next to the right hole passes through the operator `Φ₁`.**  Let `L₀` be a framed
link over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]` about the right hole, which is far from
the arc `α₁`.  The operator commutes with the multiplication by the class of `L₀` on the
left. -/
theorem phiOne_mk_mul_mk_right
    {L₀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    phiOne R A (SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        phiOne R A (SkeinModule.mk (thickenedOrientation orientation) R A L) := by
  have hK : ∀ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
        (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
          phiOneShrink '' (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
            bandSet fun _ : Fin 1 => phiOneBand := fun L' =>
    ⟨(L'.map phiOneShrink).union phiOneKnot, FramedLink.coe_map_union
      contMDiff_phiOneShrink injective_phiOneShrink preserves_phiOneShrink L'
      disjoint_range_phiOneShrink⟩
  obtain ⟨K₁, hK₁⟩ := hK (L₀.stack L)
  obtain ⟨K₂, hK₂⟩ := hK ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (Opens.interior twicePuncturedDisc × ℝ)).stack L)
  have e2 : phiOne R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K₂ := by
    rw [← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A L),
      SkeinAlgebra.one_def, SkeinAlgebra.mk_mul_mk]
    exact phiOne_mk R A hK₂
  rw [e2, SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk, phiOne_mk R A hK₁,
    ← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A K₁), SkeinAlgebra.one_def,
    SkeinAlgebra.mk_mul_mk]
  exact mk_stack_phiOne_right_eq R A hL₀ hK₁ hK₂

/-- The loop `x₂` lies over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]` about the right hole. -/
theorem secondLoop_mem_box (t s : ℝ) :
    ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
      ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4) := by
  have e : ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)] :=
    coe_toDisc (circle_two_mem_interior_twicePuncturedDisc _)
  have e0 : ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 =
      2 + 5 / 4 * cos (2 * π * t) := by rw [e]; rfl
  have e1 : ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 =
      5 / 4 * sin (2 * π * t) := by rw [e]; rfl
  have hc := neg_one_le_cos (2 * π * t)
  have hc' := cos_le_one (2 * π * t)
  have hs := neg_one_le_sin (2 * π * t)
  have hs' := sin_le_one (2 * π * t)
  rw [e0, e1]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **The operator `Φ₃` commutes with the multiplication by the loop `x₂`**, which the arc `α₃`
does not meet: `Φ₃(x₂ E) = x₂ Φ₃(E)` for every element `E`. -/
theorem phiThree_generator_one_mul (E : SkeinAlgebra orientation R A) :
    phiThree R A (generator R A 1 * E) = generator R A 1 * phiThree R A E := by
  induction E using SkeinModule.induction_on with
  | hmk L =>
    refine phiThree_mk_mul_mk_right R A fun q hq => ?_
    obtain ⟨_, t, s, -, rfl⟩ := hq
    exact secondLoop_mem_box t s
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]

/-- **The operator `Φ₁` commutes with the multiplication by the loop `x₂`**, which is far from
the arc `α₁`: `Φ₁(x₂ E) = x₂ Φ₁(E)` for every element `E`. -/
theorem phiOne_generator_one_mul (E : SkeinAlgebra orientation R A) :
    phiOne R A (generator R A 1 * E) = generator R A 1 * phiOne R A E := by
  induction E using SkeinModule.induction_on with
  | hmk L =>
    refine phiOne_mk_mul_mk_right R A fun q hq => ?_
    obtain ⟨_, t, s, -, rfl⟩ := hq
    exact secondLoop_mem_box t s
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]

/-- **The monomials `x₁ᵃ x₂ᵇ` are eigenvectors of `Φ₃`** with the eigenvalue `-(A² + A⁻²)`:
the arc `α₃` separates the two holes, and the curve `Φ₃` is not linked with the loops around
them. -/
theorem phiThree_generator_zero_pow_mul_generator_one_pow (a b : ℕ) :
    phiThree R A (generator R A 0 ^ a * generator R A 1 ^ b) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (generator R A 0 ^ a * generator R A 1 ^ b)) := by
  have hb : phiThree R A (generator R A 1 ^ b) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • generator R A 1 ^ b) := by
    induction b with
    | zero => rw [pow_zero, phiThree_one]
    | succ n ih => rw [pow_succ', phiThree_generator_one_mul, ih, mul_neg, mul_smul_comm]
  induction a with
  | zero => rw [pow_zero, one_mul, hb]
  | succ n ih =>
    rw [pow_succ', mul_assoc, phiThree_generator_zero_mul, ih, mul_neg, mul_smul_comm]

/-- **The powers of the loop `x₂` are eigenvectors of `Φ₁`** with the eigenvalue
`-(A² + A⁻²)`: the curve `Φ₁` is not linked with the loop around the right hole. -/
theorem phiOne_generator_one_pow (n : ℕ) :
    phiOne R A (generator R A 1 ^ n) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • generator R A 1 ^ n) := by
  induction n with
  | zero => rw [pow_zero, phiOne_one]
  | succ n ih => rw [pow_succ', phiOne_generator_one_mul, ih, mul_neg, mul_smul_comm]

/-! ### The operator `Φ₀` and the loop around both holes -/

/-- **A link next to the outer wall passes through the operator `Φ₀`.**  Let `L₀` be a framed
link over the part of the disc at distance at least `7 / 2` from the centre, which the arc `α₀`
between the two holes does not meet.  The operator commutes with the multiplication by the
class of `L₀` on the left. -/
theorem phiZero_mk_mul_mk_outer
    {L₀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (7 / 2 : ℝ) ^ 2 ≤ (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) :
    phiZero R A (SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        phiZero R A (SkeinModule.mk (thickenedOrientation orientation) R A L) := by
  have hK : ∀ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
        (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
          phiZeroShrink '' (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
            bandSet fun _ : Fin 1 => phiZeroBand := fun L' =>
    ⟨(L'.map phiZeroShrink).union phiZeroKnot, FramedLink.coe_map_union
      contMDiff_phiZeroShrink injective_phiZeroShrink preserves_phiZeroShrink L'
      disjoint_range_phiZeroShrink⟩
  obtain ⟨K₁, hK₁⟩ := hK (L₀.stack L)
  obtain ⟨K₂, hK₂⟩ := hK ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (Opens.interior twicePuncturedDisc × ℝ)).stack L)
  have e2 : phiZero R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K₂ := by
    rw [← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A L),
      SkeinAlgebra.one_def, SkeinAlgebra.mk_mul_mk]
    exact phiZero_mk R A hK₂
  rw [e2, SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk, phiZero_mk R A hK₁,
    ← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A K₁), SkeinAlgebra.one_def,
    SkeinAlgebra.mk_mul_mk]
  exact mk_stack_phiZero_outer_eq R A hL₀ hK₁ hK₂

/-- **The operator `Φ₀` commutes with the multiplication by the loop `y`**, which the arc `α₀`
does not meet: `Φ₀(y E) = y Φ₀(E)` for every element `E`. -/
theorem phiZero_generator_two_mul (E : SkeinAlgebra orientation R A) :
    phiZero R A (generator R A 2 * E) = generator R A 2 * phiZero R A E := by
  induction E using SkeinModule.induction_on with
  | hmk L =>
    refine phiZero_mk_mul_mk_outer R A fun q hq => ?_
    obtain ⟨_, t, s, -, rfl⟩ := hq
    have e0 : ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 =
        15 / 4 * cos (2 * π * t) := by rw [coe_outerLoop]; exact zero_add _
    have e1 : ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 =
        15 / 4 * sin (2 * π * t) := by rw [coe_outerLoop]; rfl
    have hcs := sin_sq_add_cos_sq (2 * π * t)
    change (7 / 2 : ℝ) ^ 2 ≤ ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2
    rw [e0, e1]
    nlinarith
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]

/-- **The powers of the loop `y` are eigenvectors of `Φ₀`** with the eigenvalue
`-(A² + A⁻²)`: the curve `Φ₀` is not linked with a loop around both holes. -/
theorem phiZero_generator_two_pow (n : ℕ) :
    phiZero R A (generator R A 2 ^ n) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • generator R A 2 ^ n) := by
  induction n with
  | zero => rw [pow_zero, phiZero_one]
  | succ n ih => rw [pow_succ', phiZero_generator_two_mul, ih, mul_neg, mul_smul_comm]

/-! ### The curve `Φ₀` is linked with the loops around the holes -/

/-- The loop `x₁` is the class of the framed knot at the height `0` over the circle of radius
`7 / 4` about the centre `(-2, 0)` of the left hole. -/
theorem generator_zero_eq_mk_leftSideBand
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => leftSideBand) :
    generator R A 0 = SkeinModule.mk (thickenedOrientation orientation) R A L := by
  rw [GeneratorsSanity.generator_zero_eq_thread_circle (R := R) (A := A) (ρ := 7 / 4)
    (r := 1 / 4) (h := fun _ => 0) (by norm_num) (by norm_num) (by norm_num) contDiff_const
    (fun _ => rfl)]
  exact thread_X (thickenedOrientation orientation) A isBandFamily_leftSideBand L hL

/-- **In `ℝ³` the skein `Φ₀(x₂)` is a Hopf link.**  The loop `x₂` crosses the arc `α₀` once, and
the curve `Φ₀` passes above it on one side of the horizontal axis and below it on the other
side.  For `A ^ 12 = 1` the linking functional of `ℝ³`, which is `(-A² - A⁻²) ^ c (-A³) ^ σ` on
a framed link with `c` components and total self-linking number `σ`, takes on `Φ₀(x₂)` the value
`(-A² - A⁻²) ^ 2 * A ^ 6` of two untwisted unknots that are linked once. -/
theorem linking_phiZero_generator_one (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (phiZero R A (generator R A 1))) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  rw [PhiFourSanity.generator_one_eq_mk_sideBand R A
      (L := ⟨bandSet fun _ : Fin 1 => sideBand, 1, _, isBandFamily_sideBand, rfl⟩) rfl,
    phiZero_mk R A (K := ⟨bandSet phiZeroPair, _, _, isBandFamily_phiZeroPair, rfl⟩)
      bandSet_phiZeroPair]
  exact linkingFunctional_mk_phiZeroPair R A hA rfl

/-- **In `ℝ³` the skein `Φ₀(x₁)` is a Hopf link**: the loop `x₁` crosses the arc `α₀` once, on
the other side. -/
theorem linking_phiZero_generator_zero (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (phiZero R A (generator R A 0))) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  rw [generator_zero_eq_mk_leftSideBand R A
      (L := ⟨bandSet fun _ : Fin 1 => leftSideBand, 1, _, isBandFamily_leftSideBand, rfl⟩) rfl,
    phiZero_mk R A (K := ⟨bandSet phiZeroLeftPair, _, _, isBandFamily_phiZeroLeftPair, rfl⟩)
      bandSet_phiZeroLeftPair]
  exact linkingFunctional_mk_phiZeroLeftPair R A hA rfl

/-- **The operator `Φ₀` is not the multiplication by `-(A² + A⁻²)`**: the curve `Φ₀` is not a
trivial knot next to the link, it encircles the strands that cross the arc `α₀`.  For
`A² = -1` in a ring in which `8 ≠ 0`, as for `A = i` in `ℂ`, the skein `Φ₀(x)` of a loop
`x = x₁` or `x = x₂` around one hole is not `-(A² + A⁻²) x`: the linking functional of `ℝ³`
takes the value `-4` on the former and `4` on the latter. -/
theorem phiZero_generator_ne {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h8 : (8 : R) ≠ 0) {i : Fin 3}
    (hi : i ≠ 2) :
    phiZero R A (generator R A i) ≠
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • generator R A i) := by
  intro h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e1 : linkingFunctional R A hA12
      (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
        R A toSpace (phiZero R A (generator R A i))) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
    fin_cases i
    · exact linking_phiZero_generator_zero R A hA12
    · exact linking_phiZero_generator_one R A hA12
    · exact absurd rfl hi
  have e2 := GeneratorsSanity.linking_generator A hA12 i
  rw [h, map_neg, map_smul, map_neg, map_smul, e2, hB] at e1
  exact h8 (by
    linear_combination e1 +
      (4 * (A : R) ^ 8 - 4 * (A : R) ^ 6 + 4 * (A : R) ^ 4 - 8 * (A : R) ^ 2 + 8) * hA)

/-! ### The curve `Φ₁` is linked with the loop around the left hole -/

/-- The loop `x₁` is the class of the framed knot swept out by the band `firstLoop`, at the
height `0` over the circle of radius `5 / 4` about the centre `(-2, 0)` of the left hole. -/
theorem generator_zero_eq_mk_firstLoop
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => firstLoop) :
    generator R A 0 = SkeinModule.mk (thickenedOrientation orientation) R A L := by
  rw [GeneratorsSanity.generator_eq_thread_X A 0]
  exact thread_X (thickenedOrientation orientation) A isBandFamily_firstLoop L hL

/-- **In `ℝ³` the skein `Φ₁(x₁)` is a Hopf link.**  The loop `x₁` crosses the arc `α₁` once, and
the curve `Φ₁` passes above it on one side of the horizontal axis and below it on the other
side.  For `A ^ 12 = 1` the linking functional of `ℝ³` takes on `Φ₁(x₁)` the value
`(-A² - A⁻²) ^ 2 * A ^ 6` of two untwisted unknots that are linked once. -/
theorem linking_phiOne_generator_zero (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (phiOne R A (generator R A 0))) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  rw [generator_zero_eq_mk_firstLoop R A
      (L := ⟨bandSet fun _ : Fin 1 => firstLoop, 1, _, isBandFamily_firstLoop, rfl⟩) rfl,
    phiOne_mk R A (K := ⟨bandSet phiOnePair, _, _, isBandFamily_phiOnePair, rfl⟩)
      bandSet_phiOnePair]
  exact linkingFunctional_mk_phiOnePair R A hA rfl

/-- **The operator `Φ₁` is not the multiplication by `-(A² + A⁻²)`**: the curve `Φ₁` encircles
the strands that cross the arc `α₁`.  For `A² = -1` in a ring in which `8 ≠ 0`, as for `A = i`
in `ℂ`, the skein `Φ₁(x₁)` is not `-(A² + A⁻²) x₁`: the linking functional of `ℝ³` takes the
value `-4` on the former and `4` on the latter. -/
theorem phiOne_generator_zero_ne {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h8 : (8 : R) ≠ 0) :
    phiOne R A (generator R A 0) ≠
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • generator R A 0) := by
  intro h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e1 := linking_phiOne_generator_zero R A hA12
  have e2 := GeneratorsSanity.linking_generator A hA12 (0 : Fin 3)
  rw [h, map_neg, map_smul, map_neg, map_smul, e2, hB] at e1
  exact h8 (by
    linear_combination e1 +
      (4 * (A : R) ^ 8 - 4 * (A : R) ^ 6 + 4 * (A : R) ^ 4 - 8 * (A : R) ^ 2 + 8) * hA)

/-- **The operators `Φ₁` and `Φ₃` are different.**  The loop `x₁` crosses the arc `α₁` and does
not meet the arc `α₃`: for `A² = -1` in a ring in which `8 ≠ 0` the operator `Φ₃` multiplies
`x₁` by `-(A² + A⁻²)` and the operator `Φ₁` does not. -/
theorem phiOne_generator_zero_ne_phiThree {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h8 : (8 : R) ≠ 0) :
    phiOne R A (generator R A 0) ≠ phiThree R A (generator R A 0) := by
  intro h
  refine phiOne_generator_zero_ne R hA h8 ?_
  have e := phiThree_generator_zero_mul R A 1
  rw [mul_one, phiThree_one, mul_neg, mul_smul_comm, mul_one] at e
  rw [h, e]

/-! ### The curve `Φ₁` is linked with the loop around both holes -/

/-- The loop `y` is the class of the framed knot swept out by the band `outerLoop`, at the
height `0` over the circle of radius `15 / 4` about the centre of the disc. -/
theorem generator_two_eq_mk_outerLoop
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => outerLoop) :
    generator R A 2 = SkeinModule.mk (thickenedOrientation orientation) R A L := by
  rw [GeneratorsSanity.generator_eq_thread_X A 2]
  exact thread_X (thickenedOrientation orientation) A isBandFamily_outerLoop L hL

/-- **In `ℝ³` the skein `Φ₁(y)` is a Hopf link.**  The loop `y` around both holes crosses the
arc `α₁` once.  For `A ^ 12 = 1` the linking functional of `ℝ³` takes on `Φ₁(y)` the value
`(-A² - A⁻²) ^ 2 * A ^ 6` of two untwisted unknots that are linked once. -/
theorem linking_phiOne_generator_two (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (phiOne R A (generator R A 2))) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  rw [generator_two_eq_mk_outerLoop R A
      (L := ⟨bandSet fun _ : Fin 1 => outerLoop, 1, _, isBandFamily_outerLoop, rfl⟩) rfl,
    phiOne_mk R A (K := ⟨bandSet phiOneOuterPair, _, _, isBandFamily_phiOneOuterPair, rfl⟩)
      bandSet_phiOneOuterPair]
  exact linkingFunctional_mk_phiOneOuterPair R A hA rfl

/-- **The operator `Φ₁` does not multiply the loop `y` by `-(A² + A⁻²)`**: the loop around
both holes crosses the arc `α₁` once.  For `A² = -1` in a ring in which `8 ≠ 0` the linking
functional of `ℝ³` takes the value `-4` on `Φ₁(y)` and `4` on `-(A² + A⁻²) y`. -/
theorem phiOne_generator_two_ne {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h8 : (8 : R) ≠ 0) :
    phiOne R A (generator R A 2) ≠
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • generator R A 2) := by
  intro h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e1 := linking_phiOne_generator_two R A hA12
  have e2 := GeneratorsSanity.linking_generator A hA12 (2 : Fin 3)
  rw [h, map_neg, map_smul, map_neg, map_smul, e2, hB] at e1
  exact h8 (by
    linear_combination e1 +
      (4 * (A : R) ^ 8 - 4 * (A : R) ^ 6 + 4 * (A : R) ^ 4 - 8 * (A : R) ^ 2 + 8) * hA)

/-- **The operators `Φ₀` and `Φ₁` are different.**  The loop `y` around both holes crosses the
arc `α₁` and does not meet the arc `α₀`: for `A² = -1` in a ring in which `8 ≠ 0` the operator
`Φ₀` multiplies `y` by `-(A² + A⁻²)` and the operator `Φ₁` does not. -/
theorem phiOne_generator_two_ne_phiZero {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h8 : (8 : R) ≠ 0) :
    phiOne R A (generator R A 2) ≠ phiZero R A (generator R A 2) := by
  intro h
  refine phiOne_generator_two_ne R hA h8 ?_
  have e := phiZero_generator_two_mul R A 1
  rw [mul_one, phiZero_one, mul_neg, mul_smul_comm, mul_one] at e
  rw [h, e]

/-! ### The curve `Φ₃` and the loop around both holes -/

/-- **In `ℝ³` the curve `Φ₃` is not linked with the loop `y`.**  The loop `y` around both holes
crosses the arc `α₃` twice, in opposite directions, so that it passes twice, in opposite senses,
through the flat disc bounded by the curve `Φ₃`.  For `A ^ 12 = 1` the linking functional of
`ℝ³` takes on `Φ₃(y)` the value `(-A² - A⁻²) ^ 2` of two untwisted unknots that are not
linked. -/
theorem linking_phiThree_generator_two (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (phiThree R A (generator R A 2))) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 := by
  rw [generator_two_eq_mk_outerLoop R A
      (L := ⟨bandSet fun _ : Fin 1 => outerLoop, 1, _, isBandFamily_outerLoop, rfl⟩) rfl,
    phiThree_mk R A (K := ⟨bandSet phiThreeOuterPair, _, _, isBandFamily_phiThreeOuterPair, rfl⟩)
      bandSet_phiThreeOuterPair]
  exact linkingFunctional_mk_phiThreeOuterPair R A hA rfl

/-- **The operators `Φ₁` and `Φ₃` differ on the loop `y`.**  The loop around both holes crosses
the arc `α₁` once and the arc `α₃` twice, in opposite directions: in `ℝ³` the skein `Φ₁(y)` is a
Hopf link and the skein `Φ₃(y)` a pair of unknots that are not linked.  For `A² = -1` in a ring
in which `8 ≠ 0` the linking functional of `ℝ³` takes the value `-4` on the former and `4` on
the latter. -/
theorem phiOne_generator_two_ne_phiThree {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h8 : (8 : R) ≠ 0) :
    phiOne R A (generator R A 2) ≠ phiThree R A (generator R A 2) := by
  intro h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e1 := linking_phiOne_generator_two R A hA12
  rw [h, linking_phiThree_generator_two R A hA12, hB] at e1
  exact h8 (by
    linear_combination e1 +
      (4 * (A : R) ^ 8 - 4 * (A : R) ^ 6 + 4 * (A : R) ^ 4 - 8 * (A : R) ^ 2 + 8) * hA)

end Operators

/-! ### The classical case `A = -1` -/

section Classical

variable (R : Type*) [CommRing R]

/-- The class of a trivial knot at `A = -1` is `-2`. -/
theorem neg_smul_one_mul (E : SkeinAlgebra orientation R (-1)) :
    -((((-1 : Rˣ) : R) * ((-1 : Rˣ) : R) + (((-1 : Rˣ)⁻¹ : Rˣ) : R) * (((-1 : Rˣ)⁻¹ : Rˣ) : R)) •
      SkeinModule.mk (thickenedOrientation orientation) R (-1) ∅) * E = (-2 : R) • E := by
  rw [← SkeinAlgebra.one_def, neg_mul, smul_mul_assoc, one_mul, ← neg_smul]
  congr 1
  simp only [inv_neg, inv_one, Units.val_neg, Units.val_one]
  ring

/-- **At `A = -1` the operator `Φ₀` is the multiplication by `-2`**, the class of a trivial knot:
at `A = -1` the class of a link depends only on the homotopy classes of its components, and the
inserted curve bounds a disc. -/
theorem phiZero_neg_one (E : SkeinAlgebra orientation R (-1)) :
    phiZero R (-1) E = (-2 : R) • E := by
  have h := unionRight_neg_one_eq_mul R (G := stripPush phiZeroProfile)
    (w := fun z => heightSquash (1, z)) (contDiff_stripPush contDiff_phiZeroProfile).continuous
    (stripPush_zero _) (fun u hu p hp => stripPush_phiZeroProfile_mem hu hp)
    contMDiff_phiZeroShrink injective_phiZeroShrink preserves_phiZeroShrink (K := phiZeroKnot)
    disjoint_range_phiZeroShrink E
  rw [phiZero_eq_unionRight]
  refine h.trans ?_
  rw [mk_phiZeroBand R (-1) rfl, neg_smul_one_mul]

/-- **At `A = -1` the operator `Φ₁` is the multiplication by `-2`.** -/
theorem phiOne_neg_one (E : SkeinAlgebra orientation R (-1)) :
    phiOne R (-1) E = (-2 : R) • E := by
  have h := unionRight_neg_one_eq_mul R (G := stripPush phiOneProfile)
    (w := fun z => heightSquash (1, z)) (contDiff_stripPush contDiff_phiOneProfile).continuous
    (stripPush_zero _) (fun u hu p hp => stripPush_phiOneProfile_mem hu hp)
    contMDiff_phiOneShrink injective_phiOneShrink preserves_phiOneShrink (K := phiOneKnot)
    disjoint_range_phiOneShrink E
  rw [phiOne_eq_unionRight]
  refine h.trans ?_
  rw [mk_phiOneBand R (-1) rfl, neg_smul_one_mul]

/-- **At `A = -1` the operator `Φ₃` is the multiplication by `-2`.** -/
theorem phiThree_neg_one (E : SkeinAlgebra orientation R (-1)) :
    phiThree R (-1) E = (-2 : R) • E := by
  have h := unionRight_neg_one_eq_mul R
    (G := fun q => coordSwap (stripPush phiThreeProfile (q.1, coordSwap q.2)))
    (w := fun z => heightSquash (1, z))
    (contDiff_coordSwap.comp ((contDiff_stripPush contDiff_phiThreeProfile).comp
      (contDiff_fst.prodMk (contDiff_coordSwap.comp contDiff_snd)))).continuous
    (fun p => by rw [stripPush_zero, coordSwap_coordSwap])
    (fun u hu p hp => swapPush_phiThreeProfile_mem hu hp)
    contMDiff_phiThreeShrink injective_phiThreeShrink preserves_phiThreeShrink
    (K := phiThreeKnot) disjoint_range_phiThreeShrink E
  rw [phiThree_eq_unionRight]
  refine h.trans ?_
  rw [mk_phiThreeBand R (-1) rfl, neg_smul_one_mul]

end Classical

/-! ### The eigenvalue `λ₀` -/

/-- The number `λ₀ = -(ξ² + ξ⁻²)` at a nonzero complex number `ξ`, in the form in which it
appears as the class of a trivial knot. -/
theorem lambda_zero_eq (ξ : ℂˣ) :
    lambda ξ 0 = -((ξ : ℂ) * (ξ : ℂ) + ((ξ⁻¹ : ℂˣ) : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ)) := by
  rw [LambdaSanity.lambda_zero, Units.val_inv_eq_inv_val, sq, mul_inv]

/-- **The operator `Φ₀` multiplies the unit by `λ₀`.** -/
theorem phiZero_one_eq_lambda (ξ : ℂˣ) :
    phiZero ℂ ξ 1 = lambda ξ 0 • (1 : SkeinAlgebra orientation ℂ ξ) := by
  rw [phiZero_one, lambda_zero_eq, neg_smul]

/-- **The operator `Φ₁` multiplies the unit by `λ₀`.** -/
theorem phiOne_one_eq_lambda (ξ : ℂˣ) :
    phiOne ℂ ξ 1 = lambda ξ 0 • (1 : SkeinAlgebra orientation ℂ ξ) := by
  rw [phiOne_one, lambda_zero_eq, neg_smul]

/-- **The operator `Φ₃` multiplies the unit by `λ₀`.** -/
theorem phiThree_one_eq_lambda (ξ : ℂˣ) :
    phiThree ℂ ξ 1 = lambda ξ 0 • (1 : SkeinAlgebra orientation ℂ ξ) := by
  rw [phiThree_one, lambda_zero_eq, neg_smul]

/-! ### The value `λ₁` on a loop crossing the arc, seen in `ℝ³` -/

/-- **The value `λ₁`, seen in `ℝ³`.**  For a twelfth root of unity `ξ` the linking functional of
`ℝ³` takes the same value on `Φ₀(x)` and on `λ₁ x`, for the loops `x = x₁` and `x = x₂` around
one hole, which cross the arc `α₀` once. -/
theorem linking_phiZero_generator_eq_lambda_one {ξ : ℂˣ} (hξ : ξ ^ 12 = 1) {i : Fin 3}
    (hi : i ≠ 2) :
    linkingFunctional ℂ ξ hξ
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ ξ toSpace (phiZero ℂ ξ (generator ℂ ξ i))) =
      linkingFunctional ℂ ξ hξ
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ ξ toSpace (lambda ξ 1 • generator ℂ ξ i)) := by
  have e1 : linkingFunctional ℂ ξ hξ
      (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
        ℂ ξ toSpace (phiZero ℂ ξ (generator ℂ ξ i))) =
      (-(ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (ξ : ℂ) ^ 6 := by
    fin_cases i
    · exact linking_phiZero_generator_zero ℂ ξ hξ
    · exact linking_phiZero_generator_one ℂ ξ hξ
    · exact absurd rfl hi
  have h12 : (ξ : ℂ) ^ 12 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hξ, Units.val_one]
  have hab : (ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hl : lambda ξ 1 = -((ξ : ℂ) ^ 4 + ((ξ⁻¹ : ℂˣ) : ℂ) ^ 4) := by
    unfold lambda
    rw [Units.val_inv_eq_inv_val]
    norm_num [zpow_neg]
  have hb2 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2 * (ξ : ℂ) ^ 6 = (ξ : ℂ) ^ 4 := by
    linear_combination ((ξ : ℂ) ^ 4 * ((ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) + 1)) * hab
  have hb4 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ 4 = (ξ : ℂ) ^ 8 := by
    linear_combination (-((ξ⁻¹ : ℂˣ) : ℂ) ^ 4) * h12 +
      (ξ : ℂ) ^ 8 * (((ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ)) ^ 3 + ((ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ)) ^ 2 +
        (ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) + 1) * hab
  rw [e1, map_smul, map_smul, GeneratorsSanity.linking_generator ξ hξ i, hl, smul_eq_mul]
  linear_combination ((ξ : ℂ) ^ 2 + ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) * hb2 -
    ((ξ : ℂ) ^ 2 + ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) * hb4

/-- **The value `λ₁` of `Φ₁`, seen in `ℝ³`.**  For a twelfth root of unity `ξ` the linking
functional of `ℝ³` takes the same value on `Φ₁(x₁)` and on `λ₁ x₁`, for the loop `x₁` around
the left hole, which crosses the arc `α₁` once. -/
theorem linking_phiOne_generator_zero_eq_lambda_one {ξ : ℂˣ} (hξ : ξ ^ 12 = 1) :
    linkingFunctional ℂ ξ hξ
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ ξ toSpace (phiOne ℂ ξ (generator ℂ ξ 0))) =
      linkingFunctional ℂ ξ hξ
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ ξ toSpace (lambda ξ 1 • generator ℂ ξ 0)) := by
  rw [linking_phiOne_generator_zero ℂ ξ hξ,
    ← linking_phiZero_generator_zero ℂ ξ hξ]
  exact linking_phiZero_generator_eq_lambda_one hξ (i := 0) (by decide)

/-- **The value `λ₁` of `Φ₁` on the loop around both holes, seen in `ℝ³`.**  For a twelfth root
of unity `ξ` the linking functional of `ℝ³` takes the same value on `Φ₁(y)` and on `λ₁ y`. -/
theorem linking_phiOne_generator_two_eq_lambda_one {ξ : ℂˣ} (hξ : ξ ^ 12 = 1) :
    linkingFunctional ℂ ξ hξ
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ ξ toSpace (phiOne ℂ ξ (generator ℂ ξ 2))) =
      linkingFunctional ℂ ξ hξ
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ ξ toSpace (lambda ξ 1 • generator ℂ ξ 2)) := by
  have h0 := linking_phiZero_generator_eq_lambda_one hξ (i := 0) (by decide)
  rw [linking_phiZero_generator_zero ℂ ξ hξ, map_smul, map_smul,
    GeneratorsSanity.linking_generator ξ hξ 0] at h0
  rw [linking_phiOne_generator_two ℂ ξ hξ, map_smul, map_smul,
    GeneratorsSanity.linking_generator ξ hξ 2]
  exact h0

end Skein.TwicePuncturedDisc.ArcBoundaryOperatorsSanity

end

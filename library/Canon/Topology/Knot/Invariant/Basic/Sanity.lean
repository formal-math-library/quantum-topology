import Canon.Topology.Knot.Invariant.Basic
import Canon.Topology.Knot.Invariant.Basic.Widening.ExampleBoxedHopfLink
import Canon.Lemmas.Knot.BridgeNumberCircle

/-!
# Tests for notions of `Canon.Topology.Knot.Invariant.Basic`

## Links as tangles

A knot as a tangle whose skeleton is one circle (the round bead of `FramedTangle.beadOnWire`,
without its wire), the Hopf link as a tangle whose skeleton is two circles, the skeleton of a
link, and the link of such a tangle, for which the box plays no role. Links and tangles without
ends are the same thing up to isotopy: equivalent tangles have isotopic links, and every link
type is the type of the link of a tangle.

## Rational knots

The trefoil and its mirror image are rational, the trivial knot is not; a knot type is rational
exactly when the bridge number of its curves is two, and exactly when it is knotted and one of
its closed curves has a projection to a line with two local maxima.
-/

namespace LinkAsTangleSanity

open Set

/-- The skeleton of an `n`-component link has `n` circles. -/
theorem ofLink_circles (n : ℕ) : (TangleSkeleton.ofLink n).circles = n :=
  rfl

/-- The skeleton of a link has no intervals and no boundary points, neither on the top nor on
the bottom. -/
theorem ofLink_isEmpty (n : ℕ) :
    IsEmpty (Fin (TangleSkeleton.ofLink n).arcs × Bool) ∧
      IsEmpty (Fin (TangleSkeleton.ofLink n).top ⊕ Fin (TangleSkeleton.ofLink n).bottom) :=
  ⟨⟨fun p => p.1.elim0⟩, ⟨fun p => p.elim Fin.elim0 Fin.elim0⟩⟩

/-- The points of the skeleton of an `n`-component link are those of `n` circles. -/
theorem ofLink_point (n : ℕ) :
    ∃ e : (TangleSkeleton.ofLink n).Point ≃ Fin n × Circle, ∀ p, e (Sum.inl p) = p :=
  ⟨{  toFun := Sum.elim id fun p => p.1.elim0
      invFun := Sum.inl
      left_inv := by
        rintro (p | p)
        · rfl
        · exact p.1.elim0
      right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- The link without components is empty: its skeleton has no point. -/
theorem isEmpty_point_ofLink_zero : IsEmpty (TangleSkeleton.ofLink 0).Point :=
  ⟨fun p => p.elim (fun q => q.1.elim0) fun q => q.1.elim0⟩

/-- A knot as a tangle whose skeleton is one circle: the round circle
`z ↦ (1 + Re z / 2, 2 Im z / 5, 1 / 2 + 3 Im z / 10)` in the box of width `2` and height `1`,
the bead of `FramedTangle.beadOnWire` without its wire. -/
noncomputable def bead : Tangle (TangleSkeleton.ofLink 1) where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ := FramedTangle.beadOnWire.circ
  arc j := j.elim0
  circ_contDiff := FramedTangle.beadOnWire.circ_contDiff
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero := FramedTangle.beadOnWire.circ_deriv_ne_zero
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (p | ⟨j, s⟩) (q | ⟨k, u⟩) hpq
    · exact congrArg Sum.inl
        (Sum.inl_injective (@FramedTangle.beadOnWire.injective (.inl p) (.inl q) hpq))
    · exact k.elim0
    · exact j.elim0
    · exact j.elim0
  topX := Fin.elim0
  bottomX := Fin.elim0
  topX_strictMono := fun k => k.elim0
  bottomX_strictMono := fun k => k.elim0
  topX_mem := fun k => k.elim0
  bottomX_mem := fun k => k.elim0
  arc_end := fun j => j.elim0
  circ_mem := FramedTangle.beadOnWire.circ_mem
  arc_mem := fun j => j.elim0

/-- The knot of the bead is the round circle itself, the box forgotten. -/
theorem bead_toParametrizedLink_apply (z : Circle) :
    bead.toParametrizedLink.toFun (0, z) =
      !₂[1 + (z : ℂ).re / 2, 2 * (z : ℂ).im / 5, 1 / 2 + 3 * (z : ℂ).im / 10] :=
  rfl

/-- The knot of the bead keeps the orientation of the tangle: at a quarter of a turn it passes
through `(1, 2/5, 4/5)`, and not through `(1, -2/5, 1/5)` as the reversed circle does. -/
theorem bead_toParametrizedLink_quarter :
    bead.toParametrizedLink.toFun (0, Circle.exp (Real.pi / 2)) = !₂[1, 2 / 5, 4 / 5] := by
  rw [bead_toParametrizedLink_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- The link of a tangle whose skeleton is `n` circles is the tangle on the points of its
circles. -/
theorem toParametrizedLink_toFun {n : ℕ} (T : Tangle (TangleSkeleton.ofLink n))
    (p : Fin n × Circle) : T.toParametrizedLink.toFun p = T.toFun (Sum.inl p) :=
  rfl

/-- The link of a tangle whose skeleton is `n` circles is the embedded union of circles
itself: it has the same image as the tangle. -/
theorem range_toParametrizedLink {n : ℕ} (T : Tangle (TangleSkeleton.ofLink n)) :
    range T.toParametrizedLink.toFun = T.image := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨Sum.inl p, rfl⟩
  · rintro ⟨p | p, rfl⟩
    · exact ⟨p, rfl⟩
    · exact p.1.elim0

/-- The box plays no role: the bead in a box of width `3` is another tangle with the same
knot. -/
theorem exists_width_ne_toParametrizedLink_eq :
    ∃ T T' : Tangle (TangleSkeleton.ofLink 1), T.width ≠ T'.width ∧
      T.toParametrizedLink = T'.toParametrizedLink := by
  refine ⟨bead, { bead with
    width := 3
    width_pos := by norm_num
    topX_mem := fun k => k.elim0
    bottomX_mem := fun k => k.elim0
    circ_mem := fun i z => ?_
    arc_mem := fun j => j.elim0 }, ?_, rfl⟩
  · obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := bead.circ_mem i z
    exact ⟨⟨h0, h0'.trans (by norm_num [bead])⟩, h1, h2⟩
  · show (2 : ℝ) ≠ 3
    norm_num

/-- The Hopf link as a tangle whose skeleton is two circles: the link of the tangle
`hopfTangle` has the link type of the Hopf link. -/
theorem linkType_hopfTangle :
    LinkType.mk BoxedHopfLinkExample.hopfTangle.toParametrizedLink =
      LinkType.mk ParametrizedLink.hopf :=
  BoxedHopfLinkExample.linkType_hopfTangle

/-- The link of the tangle `hopfTangle` keeps the numbering of the circles: its first circle
passes through `(3/2, 0, 1)`, its second through `(2, 0, 1)`. -/
theorem hopfTangle_toParametrizedLink_one :
    BoxedHopfLinkExample.hopfTangle.toParametrizedLink.toFun (0, 1) = !₂[3 / 2, 0, 1] ∧
      BoxedHopfLinkExample.hopfTangle.toParametrizedLink.toFun (1, 1) = !₂[2, 0, 1] :=
  ⟨BoxedHopfLinkExample.hopfTangle_components.1, BoxedHopfLinkExample.hopfTangle_components.2.1⟩

/-- The link type of the link of a tangle whose skeleton is `n` circles depends only on the
class of the tangle: equivalent tangles have isotopic links, since a smooth family of tangles
from one to the other gives a smooth family of links. -/
theorem linkType_toParametrizedLink_eq_of_equivalent {n : ℕ}
    {T T' : Tangle (TangleSkeleton.ofLink n)} (h : T.Equivalent T') :
    LinkType.mk T.toParametrizedLink = LinkType.mk T'.toParametrizedLink := by
  obtain ⟨H, h0, h1, hc, -⟩ := h
  refine Quot.sound ⟨univ, fun u => (H u).toParametrizedLink,
    fun i => ⟨ordConnected_univ, (hc i).contDiffOn⟩, 0, mem_univ _, 1, mem_univ _, ?_, ?_⟩
  · show (H 0).toParametrizedLink = _
    rw [h0]
  · show (H 1).toParametrizedLink = _
    rw [h1]

/-- A link is bounded: all its points have norm at most some `R ≥ 0`. -/
theorem exists_norm_toFun_le {n : ℕ} (L : ParametrizedLink n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p, ‖L.toFun p‖ ≤ R := by
  have h : ∀ i : Fin n, ∃ C : ℝ, ∀ z : Circle, ‖L.toFun (i, z)‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      (L.contDiff' i).continuous.continuousOn
    refine ⟨C, fun z => ?_⟩
    have hz := hC (Complex.arg (z : ℂ)) ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    rwa [Circle.exp_arg] at hz
  choose C hC using h
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun p => ?_⟩
  exact ((hC p.1 p.2).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ p.1))

/-- Every link is a tangle: every link type with `n` components is the type of the link of some
tangle whose skeleton is `n` circles. For a bound `R` of a link `L` of the given type, the links
`u • (1, 0, 1) + (1 + 2 R u²)⁻¹ • L` form a smooth family from `L` (at `u = 0`) to a link in the
open box `(0, 2) × (-1, 1) × (0, 2)` (at `u = 1`), and that link is the link of a tangle. -/
theorem exists_linkType_toParametrizedLink_eq {n : ℕ} (K : LinkType n) :
    ∃ T : Tangle (TangleSkeleton.ofLink n), LinkType.mk T.toParametrizedLink = K := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep K
  obtain ⟨R, hR0, hR⟩ := exists_norm_toFun_le L
  have ha : ∀ u : ℝ, (1 + u ^ 2 * (2 * R))⁻¹ ≠ 0 := fun u => by positivity
  let F : ℝ → ParametrizedLink n := fun u =>
    BoxedHopfLinkExample.scaleTranslate L (1 + u ^ 2 * (2 * R))⁻¹ (ha u)
      (u • BoxedHopfLinkExample.shift)
  have hF1 : ∀ p, (F 1).toFun p =
      BoxedHopfLinkExample.shift + (1 + 2 * R)⁻¹ • L.toFun p := fun p => by
    simp [F, BoxedHopfLinkExample.scaleTranslate]
  have hmem : ∀ p, (F 1).toFun p ∈ tangleBoxInterior 2 2 := fun p => by
    have hpos : (0 : ℝ) < 1 + 2 * R := by positivity
    have hk : ∀ k : Fin 3, |(1 + 2 * R)⁻¹ * L.toFun p k| < 1 / 2 := fun k => by
      have h1 : |L.toFun p k| ≤ R := (PiLp.norm_apply_le (L.toFun p) k).trans (hR p)
      rw [abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_lt_iff₀ hpos]
      linarith
    have h0 := abs_lt.1 (hk 0)
    have h1 := abs_lt.1 (hk 1)
    have h2 := abs_lt.1 (hk 2)
    rw [hF1]
    have e0 : (BoxedHopfLinkExample.shift + (1 + 2 * R)⁻¹ • L.toFun p) 0 =
        1 + (1 + 2 * R)⁻¹ * L.toFun p 0 := by
      simp [BoxedHopfLinkExample.shift]
    have e1 : (BoxedHopfLinkExample.shift + (1 + 2 * R)⁻¹ • L.toFun p) 1 =
        (1 + 2 * R)⁻¹ * L.toFun p 1 := by
      simp [BoxedHopfLinkExample.shift]
    have e2 : (BoxedHopfLinkExample.shift + (1 + 2 * R)⁻¹ • L.toFun p) 2 =
        1 + (1 + 2 * R)⁻¹ * L.toFun p 2 := by
      simp [BoxedHopfLinkExample.shift]
    refine ⟨?_, ?_, ?_⟩
    · rw [e0]
      exact ⟨by linarith, by linarith⟩
    · rw [e1]
      exact ⟨by linarith, by linarith⟩
    · rw [e2]
      exact ⟨by linarith, by linarith⟩
  refine ⟨
    { width := 2
      height := 2
      width_pos := two_pos
      height_pos := two_pos
      circ := fun i z => (F 1).toFun (i, z)
      arc := fun j => j.elim0
      circ_contDiff := (F 1).contDiff'
      arc_contDiff := fun j => j.elim0
      circ_deriv_ne_zero := (F 1).deriv_ne_zero'
      arc_deriv_ne_zero := fun j => j.elim0
      injective := by
        rintro (p | ⟨j, s⟩) (q | ⟨k, u⟩) hpq
        · exact congrArg Sum.inl ((F 1).injective' hpq)
        · exact k.elim0
        · exact j.elim0
        · exact j.elim0
      topX := Fin.elim0
      bottomX := Fin.elim0
      topX_strictMono := fun k => k.elim0
      bottomX_strictMono := fun k => k.elim0
      topX_mem := fun k => k.elim0
      bottomX_mem := fun k => k.elim0
      arc_end := fun j => j.elim0
      circ_mem := fun i z => hmem (i, z)
      arc_mem := fun j => j.elim0 }, ?_⟩
  refine Quot.sound ⟨univ, F, fun i => ⟨ordConnected_univ, ?_⟩, 1, mem_univ _, 0, mem_univ _,
    BoxedHopfLinkExample.parametrizedLink_ext rfl, BoxedHopfLinkExample.parametrizedLink_ext ?_⟩
  · have hg : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => L.toFun (i, Circle.exp p.2) :=
      (L.contDiff' i).comp contDiff_snd
    have hs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (1 + p.1 ^ 2 * (2 * R))⁻¹ :=
      (contDiff_const.add ((contDiff_fst.pow 2).mul contDiff_const)).inv fun p => by positivity
    have hc : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => p.1 • BoxedHopfLinkExample.shift :=
      contDiff_fst.smul contDiff_const
    exact (hc.add (hs.smul hg)).contDiffOn
  · funext p
    simp [F, BoxedHopfLinkExample.scaleTranslate]

end LinkAsTangleSanity

namespace KnotType

open scoped Manifold ContDiff

/-- The trefoil is a rational knot. -/
theorem isRational_trefoil : (mk ParametrizedKnot.trefoil).IsRational :=
  Knot.iInf_encard_isLocalMax_trefoil

/-- The mirror image of the trefoil is a rational knot. -/
theorem isRational_rightTrefoil : Knot.rightTrefoil.knotType.IsRational := by
  have h := Knot.iInf_encard_isLocalMax_eq_bridgeNumber Knot.rightTrefoil.toParametrizedKnot
  rw [Knot.Link.toParametrizedKnot_toLink, Knot.bridgeNumber_rightTrefoil] at h
  exact h

/-- The trivial knot is not rational: its bridge number is `1`. -/
theorem not_isRational_unknot : ¬ unknot.IsRational := fun h => by
  have h1 : (1 : ℕ∞) = 2 := Knot.iInf_encard_isLocalMax_unknot.symm.trans h
  exact absurd h1 (by decide)

/-- **Rational knots by the bridge number of curves.**  The type of a closed curve is rational
exactly when the bridge number of the curve, the least number of maxima of the height on a
Morse knot isotopic to it, is two. -/
theorem isRational_mk_iff (k : ParametrizedKnot) :
    (mk k).IsRational ↔ Knot.bridgeNumber k.toLink = 2 := by
  have h : (mk k).bridgeNumber = (Knot.bridgeNumber k.toLink : ℕ∞) :=
    Knot.iInf_encard_isLocalMax_eq_bridgeNumber k
  rw [IsRational, h]
  exact_mod_cast Iff.rfl

/-- **Rational knots are the knotted two-bridge knots.**  A knot type is rational exactly when
it is not the trivial one and one of its closed curves has a projection to a line with exactly
two local maxima. -/
theorem isRational_iff_exists (K : KnotType) :
    K.IsRational ↔ K ≠ unknot ∧ ∃ k : ParametrizedKnot, mk k = K ∧
      ∃ ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
        {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard = 2 := by
  obtain ⟨k₀, rfl⟩ := mk_surjective K
  have hb : (mk k₀).bridgeNumber = (Knot.bridgeNumber k₀.toLink : ℕ∞) :=
    Knot.iInf_encard_isLocalMax_eq_bridgeNumber k₀
  have hne : mk k₀ ≠ unknot ↔ Knot.bridgeNumber k₀.toLink ≠ 1 := by
    rw [← Knot.Link.knotType_toLink k₀, Ne, Knot.knotType_eq_unknot_iff,
      ← Knot.bridgeNumber_eq_one_iff]
  rw [isRational_mk_iff, hne]
  constructor
  · intro h
    refine ⟨by rw [h]; decide, ?_⟩
    obtain ⟨k, hiso, ℓ, hℓ, -, hcard⟩ := Knot.exists_encard_eq_bridgeNumber k₀.toLink
    refine ⟨k, mk_eq_mk_iff.2 (ParametrizedKnot.toLink_isotopicB_iff.1 hiso.symm), ℓ, hℓ, ?_⟩
    rw [hcard, h]
    rfl
  · rintro ⟨h1, k, hk, ℓ, hℓ, hcard⟩
    have hle : (Knot.bridgeNumber k₀.toLink : ℕ∞) ≤ 2 := by
      rw [← hb, ← hk, ← hcard]
      exact (Knot.iInf_encard_isLocalMax_eq_bridgeNumber k).le.trans
        (Knot.bridgeNumber_toLink_le_encard k hℓ)
    have hle' : Knot.bridgeNumber k₀.toLink ≤ 2 := by exact_mod_cast hle
    have hge := Knot.one_le_bridgeNumber k₀.toLink
    omega

end KnotType

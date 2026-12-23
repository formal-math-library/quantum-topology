/-
Tests for the Kauffman bracket skein module with half-integer framings.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.HalfFramed.Lift
import Canon.Lemmas.Skein.MoebiusTwist
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.PictureNonempty
import Canon.Lemmas.Skein.TwistCount
import Canon.Skein.HalfFramed
import Canon.Skein.Module.Sanity
import Canon.Skein.TwistedBand.Sanity

/-!
# Tests for the skein module with half-integer framings

* The half-twisted strip: it is the flat strip before the twist and the flat strip turned over
  after it, and half-way it stands upright, its edge of positive second coordinate on the side of
  the positive third coordinate, so that the turn is right-handed.
* Links with half-integer framings: a Möbius band in `ℝ³` is one, every framed link is one, the
  links are compact and no link is a point; only the empty link is ambient isotopic to the
  empty link.
* The links of the three relations: skein triples of framed links are skein triples, a skein
  triple, a half twist and a trivial knot exist in `ℝ³`, the links of a relation are not empty
  and live in dimension three, and no link is a half twist of itself.
* The skein module: its relations in terms of `Ā`, two half twists giving the framing relation
  with the factor `-A³`; the universal property; the classes of the links span it; the
  augmentation at a primitive cube root of unity and the coefficient of the empty link at a
  primitive sixteenth root of unity, which show that classes of links do not vanish; in
  dimensions other than three the module is free on the ambient isotopy classes.
* Values in `ℝ³`: the flat annulus has the class `-2 ∅` over `ℚ` at `Ā = 1` and the class `0`,
  different from that of the empty link, over the integers modulo `17` at `Ā = 3`; a Möbius band
  and the annulus it is a half twist of have opposite classes over the integers modulo `3` at
  `Ā = -1`; the Hopf link and its two smoothings satisfy `L₊ = -L₀ - L∞` over `ℚ` at `Ā = 1`.
-/

namespace Skein

namespace HalfSkeinModule

open scoped Manifold ContDiff

/-! ### The half-twisted strip -/

/-- Before the twist the half-twisted strip has not turned. -/
theorem halfTwistAngle_of_le : ∀ t : ℝ, t ≤ -1 → halfTwistAngle t = 0 := fun t h => by
  rw [halfTwistAngle, StripSurgery.twistAngle_of_le h, zero_div]

/-- After the twist the half-twisted strip has made half a turn. -/
theorem halfTwistAngle_of_ge : ∀ t : ℝ, 1 ≤ t → halfTwistAngle t = Real.pi := fun t h => by
  rw [halfTwistAngle, StripSurgery.twistAngle_of_ge h]
  ring

/-- In the middle of the twist the half-twisted strip has made a quarter of a turn. -/
theorem halfTwistAngle_zero : halfTwistAngle 0 = Real.pi / 2 := by
  have h : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [halfTwistAngle, twistAngle, h, Real.smoothTransition_half]
  ring

/-- Before the twist the half-twisted strip is the flat strip. -/
theorem halfTwistedStrip_of_le {t : ℝ} (h : t ≤ -1) (s : ℝ) :
    halfTwistedStrip (t, s) = flatStrip (t, s) := by
  simp [halfTwistedStrip, flatStrip, halfTwistAngle_of_le t h]

/-- After the twist the half-twisted strip is the flat strip turned over: the two edges of the
band are exchanged. -/
theorem halfTwistedStrip_of_ge : ∀ t s : ℝ, 1 ≤ t → halfTwistedStrip (t, s) = flatStrip (t, -s) :=
  fun t s h => by
    ext k
    fin_cases k
    · simp [halfTwistedStrip, flatStrip]
    · simp [halfTwistedStrip, flatStrip, halfTwistAngle_of_ge t h]
      ring
    · simp [halfTwistedStrip, flatStrip, halfTwistAngle_of_ge t h]

/-- Half-way the half-twisted strip stands upright, and the edge of positive second coordinate
of the flat strip has gone to the side of the positive third coordinate: seen along the first
axis the band turns from the second axis towards the third, which is a right-handed turn. -/
theorem halfTwistedStrip_zero :
    ∀ s : ℝ, halfTwistedStrip (0, s) = (!₂[0, 0, s / 4] : EuclideanSpace ℝ (Fin 3)) := fun s => by
  ext k
  fin_cases k <;> simp [halfTwistedStrip, halfTwistAngle_zero]

/-- Two half twists make a full twist: turning the cross-section of the half-twisted strip once
more about the first axis, by the angle of the half twist, gives the cross-section of the twisted
strip of the framing relation (`Skein.twistedStrip`), whose factor in the Kauffman bracket skein
module is `-A³`. -/
theorem twistedStrip_eq_rotate_halfTwistedStrip (t s : ℝ) :
    twistedStrip (t, s) = (!₂[t,
      halfTwistedStrip (t, s) 1 * Real.cos (halfTwistAngle t) -
        halfTwistedStrip (t, s) 2 * Real.sin (halfTwistAngle t),
      halfTwistedStrip (t, s) 1 * Real.sin (halfTwistAngle t) +
        halfTwistedStrip (t, s) 2 * Real.cos (halfTwistAngle t)] : EuclideanSpace ℝ (Fin 3)) := by
  have h : twistAngle t = 2 * halfTwistAngle t := by
    rw [halfTwistAngle]
    ring
  ext k
  fin_cases k
  · simp [twistedStrip]
  · simp only [twistedStrip, halfTwistedStrip, h, Real.cos_two_mul']
    simp
    ring
  · simp only [twistedStrip, halfTwistedStrip, h, Real.sin_two_mul]
    simp
    ring

/-- Away from the twist the half-twisted strip sweeps out the same subset as the flat strip, so
that it can replace a piece of a band. -/
theorem halfTwistedStrip_image_eq :
    halfTwistedStrip '' {p | p ∈ stripDomain ∧ 1 ≤ |p.1|} =
      flatStrip '' {p | p ∈ stripDomain ∧ 1 ≤ |p.1|} := by
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ⟨hs, ht⟩, rfl⟩
    rcases le_abs'.1 ht with h | h
    · exact ⟨(t, s), ⟨hs, ht⟩, (halfTwistedStrip_of_le h s).symm⟩
    · exact ⟨(t, -s), ⟨by simpa [stripDomain] using hs, ht⟩,
        (halfTwistedStrip_of_ge t s h).symm⟩
  · rintro ⟨⟨t, s⟩, ⟨hs, ht⟩, rfl⟩
    rcases le_abs'.1 ht with h | h
    · exact ⟨(t, s), ⟨hs, ht⟩, halfTwistedStrip_of_le h s⟩
    · refine ⟨(t, -s), ⟨by simpa [stripDomain] using hs, ht⟩, ?_⟩
      rw [halfTwistedStrip_of_ge t (-s) h, neg_neg]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-! ### Links with half-integer framings -/

/-- The Möbius band around the unit circle of `ℝ³` whose segment over the point of parameter `s`
makes the angle `s / 2` with the plane of the circle is a link with half-integer framings. -/
theorem exists_link_mobius :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (fun (_ : Fin 1) (x : ℝ × ℝ) =>
        (!₂[(1 + x.2 / 2 * Real.cos (x.1 / 2)) * Real.cos x.1,
          (1 + x.2 / 2 * Real.cos (x.1 / 2)) * Real.sin x.1, x.2 / 2 * Real.sin (x.1 / 2)] :
          EuclideanSpace ℝ (Fin 3))) :=
  ⟨⟨_, 1, _, isTwistedBandFamily_mobius, rfl⟩, rfl⟩

/-- Every framed link, a union of annuli, is a link with half-integer framings: the framings of
the Kauffman bracket skein module are among those of the present module. -/
theorem exists_link_eq_framedLink (L : FramedLink I M) :
    ∃ L' : Link I M, (L' : Set M) = L := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact ⟨⟨L.carrier, n, _, hb.isTwistedBandFamily, by rw [bandSet_comp_div_two_pi]; exact hL⟩, rfl⟩

/-- A link with half-integer framings is a compact subset of the manifold. -/
theorem Link.isCompact_coe (L : Link I M) : IsCompact (L : Set M) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  rw [hL]
  exact hb.isCompact_bandSet

/-- No link with half-integer framings is a single point: a band has more than one point. -/
theorem Link.coe_ne_singleton (L : Link I M) (x : M) : (L : Set M) ≠ {x} := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  intro h
  have hL' : bandSet b = {x} := by
    rw [← hL]
    exact h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx : x ∈ bandSet b := by
      rw [hL']
      rfl
    obtain ⟨i, -⟩ := hx
    exact i.elim0
  · have h0 : b ⟨0, hn⟩ (0, 0) ∈ bandSet b := ⟨_, 0, 0, by simp, rfl⟩
    have h1 : b ⟨0, hn⟩ (0, 1) ∈ bandSet b := ⟨_, 0, 1, by simp, rfl⟩
    rw [hL'] at h0 h1
    have hpi := Real.pi_pos
    have h2 := @hb.2.2.2.1 (⟨0, hn⟩, 0, 0) ⟨⟨le_rfl, by positivity⟩, by simp⟩
      (⟨0, hn⟩, 0, 1) ⟨⟨le_rfl, by positivity⟩, by simp⟩ (h0.trans h1.symm)
    simp at h2

/-- Only the empty link is ambient isotopic to the empty link. -/
theorem Link.ambientIsotopic_empty_iff (L : Link I M) :
    AmbientIsotopic I (L : Set M) ((∅ : Link I M) : Set M) ↔ L = ∅ := by
  constructor
  · intro h
    exact Link.ext (h.eq_empty_iff.2 rfl)
  · rintro rfl
    exact AmbientIsotopic.refl _

/-! ### The links of the three relations -/

/-- A skein triple of framed links is a skein triple of links with half-integer framings: the
crossing relation of the present module is that of the Kauffman bracket skein module. -/
theorem isSkeinTriple_of_framed {o : Manifold.Orientation I M}
    {Lp L0 Li : FramedLink I M} (h : Skein.IsSkeinTriple o Lp L0 Li) {Hp H0 Hi : Link I M}
    (hp : (Hp : Set M) = Lp) (h0 : (H0 : Set M) = L0) (hi : (Hi : Set M) = Li) :
    IsSkeinTriple o Hp H0 Hi := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, hover, hunder⟩, h1, h2, h3, h4, h5⟩ := h
  refine ⟨φ, hφ, ⟨n, _, hb.isTwistedBandFamily, ?_, hover.comp_div_two_pi,
    hunder.comp_div_two_pi⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hLp, bandSet_comp_div_two_pi]
  · rw [hp, h1]
  · rw [h0, h2]
  · rw [hi, h3]
  · rw [hp, h0, h4]
  · rw [hp, hi, h5]

/-- Skein triples exist: the Hopf link of `ℝ³` and its two smoothings form one. -/
theorem exists_isSkeinTriple_euclidean :
    ∃ Lp L0 Li : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li := by
  obtain ⟨Lp, L0, Li, h, -⟩ := ModuleSanity.exists_isSkeinTriple_euclidean
  obtain ⟨Hp, hp⟩ := exists_link_eq_framedLink Lp
  obtain ⟨H0, h0⟩ := exists_link_eq_framedLink L0
  obtain ⟨Hi, hi⟩ := exists_link_eq_framedLink Li
  exact ⟨Hp, H0, Hi, isSkeinTriple_of_framed h hp h0 hi⟩

/-- The three links of a skein triple are not empty. -/
theorem IsSkeinTriple.nonempty {o : Manifold.Orientation I M} {Lp L0 Li : Link I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    (Lp : Set M).Nonempty ∧ (L0 : Set M).Nonempty ∧ (Li : Set M).Nonempty := by
  obtain ⟨φ, -, -, hp, h0, hi, -, -⟩ := h
  exact ⟨nonempty_of_inter_image_eq hp crossingTangle_inter_standardBall_nonempty,
    nonempty_of_inter_image_eq h0 zeroSmoothing_inter_standardBall_nonempty,
    nonempty_of_inter_image_eq hi inftySmoothing_inter_standardBall_nonempty⟩

/-- The empty link is the first link of no skein triple. -/
theorem not_isSkeinTriple_empty (o : Manifold.Orientation I M) (L0 Li : Link I M) :
    ¬ IsSkeinTriple o ∅ L0 Li := fun h => by
  simpa using h.nonempty.1

/-- Skein triples exist only in dimension three. -/
theorem IsSkeinTriple.finrank_eq {o : Manifold.Orientation I M}
    {Lp L0 Li : Link I M} (h : IsSkeinTriple o Lp L0 Li) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  exact hφ.finrank_eq

/-- The half-twisted strip passes through the origin. -/
theorem halfTwistedStrip_zero_zero : halfTwistedStrip (0, 0) = 0 := by
  rw [halfTwistedStrip_zero]
  ext k
  fin_cases k <;> simp

/-- The two links of a half twist are not empty. -/
theorem IsHalfTwist.nonempty {o : Manifold.Orientation I M} {L L' : Link I M}
    (h : IsHalfTwist o L L') : (L : Set M).Nonempty ∧ (L' : Set M).Nonempty := by
  obtain ⟨φ, -, -, h1, h2, -⟩ := h
  exact ⟨nonempty_of_inter_image_eq h1 (strip_inter_standardBall_nonempty flatStrip_zero),
    nonempty_of_inter_image_eq h2 (strip_inter_standardBall_nonempty halfTwistedStrip_zero_zero)⟩

/-- The empty link has no half twist. -/
theorem not_isHalfTwist_empty (o : Manifold.Orientation I M) (L' : Link I M) :
    ¬ IsHalfTwist o ∅ L' := fun h => by
  simpa using h.nonempty.1

/-- A half twist changes the link: no link is obtained from itself by a positive half twist,
because the half-twisted strip leaves the plane of the flat strip. -/
theorem not_isHalfTwist_self (o : Manifold.Orientation I M) (L : Link I M) :
    ¬ IsHalfTwist o L L := by
  rintro ⟨φ, hφ, -, h1, h2, -⟩
  have hball : halfTwistedStrip (0, 1) ∈ standardBall := by
    rw [halfTwistedStrip_zero]
    intro k
    fin_cases k <;> norm_num
  have hmem : φ (halfTwistedStrip (0, 1)) ∈ φ '' (flatStrip '' stripDomain ∩ standardBall) := by
    rw [← h1, h2]
    exact ⟨_, ⟨⟨(0, 1), by simp [stripDomain], rfl⟩, hball⟩, rfl⟩
  obtain ⟨q, ⟨⟨p, -, rfl⟩, hq⟩, hqe⟩ := hmem
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hφ.2.2 hq hball hqe)
  simp [flatStrip, halfTwistedStrip_zero] at h3

/-- A half twist exists: in `ℝ³` a Möbius band is obtained from a flat annulus by one positive
half twist. -/
theorem exists_isHalfTwist_euclidean :
    ∃ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsHalfTwist (Manifold.Orientation.euclidean 3) L L' := by
  obtain ⟨b, b', φ, hb, hb', hφ, hcross, h1, h2, h3⟩ := MoebiusTwist.exists_halfTwist
  exact ⟨⟨bandSet b, 1, b, hb, rfl⟩, ⟨bandSet b', 1, b', hb', rfl⟩, φ, hφ,
    ⟨1, b, hb, rfl, hcross⟩, h1, h2, h3⟩

/-- The image of the standard flat annulus under an oriented coordinate ball is a trivial framed
knot: trivial framed knots exist in every oriented coordinate ball. -/
theorem exists_isTrivialKnot {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    ∃ T : Link I M, (T : Set M) = φ '' standardAnnulus ∧
      IsTrivialKnot o T := by
  obtain ⟨T, hT, -⟩ := exists_isTrivialUnion_empty hφ
  obtain ⟨T', hT'⟩ := exists_link_eq_framedLink T
  exact ⟨T', hT'.trans hT, φ, hφ, hT'.trans hT⟩

/-- The trivial component of the Kauffman bracket skein module, added to the empty link, is a
trivial framed knot of the present module. -/
theorem isTrivialKnot_of_trivialUnion {o : Manifold.Orientation I M} {T : FramedLink I M}
    (h : IsTrivialUnion o ∅ T) {T' : Link I M} (hT : (T' : Set M) = T) :
    IsTrivialKnot o T' := by
  obtain ⟨φ, hφ, -, h1⟩ := h
  refine ⟨φ, hφ, ?_⟩
  rw [hT, h1, FramedLink.coe_empty, Set.empty_union]

/-- A trivial framed knot is not empty. -/
theorem IsTrivialKnot.nonempty {o : Manifold.Orientation I M} {T : Link I M}
    (h : IsTrivialKnot o T) : (T : Set M).Nonempty := by
  obtain ⟨φ, -, hT⟩ := h
  rw [hT]
  exact standardAnnulus_nonempty.image φ

/-- The empty link is not a trivial framed knot. -/
theorem not_isTrivialKnot_empty (o : Manifold.Orientation I M) :
    ¬ IsTrivialKnot o (∅ : Link I M) := fun h => by
  simpa using h.nonempty

/-! ### The skein module -/

section Module

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (Ab : Rˣ)

/-- Ambient isotopic links have the same class in the skein module. -/
theorem mk_eq_mk_of_ambientIsotopic {L L' : Link I M}
    (h : AmbientIsotopic I (L : Set M) (L' : Set M)) : mk o R Ab L = mk o R Ab L' :=
  mk_eq_of_ambientIsotopic o R Ab h

/-- The crossing relation `[L₊] = A [L₀] + A⁻¹ [L∞]` in terms of the chosen root `Ā` of `-A`:
the coefficients are `A = -Ā²` and `A⁻¹ = -Ā⁻²`. -/
theorem mk_crossing {Lp L0 Li : Link I M} (h : IsSkeinTriple o Lp L0 Li) :
    mk o R Ab Lp = (-((Ab : R) ^ 2)) • mk o R Ab L0 +
      (-(((Ab⁻¹ : Rˣ) : R) ^ 2)) • mk o R Ab Li := by
  rw [mk_skeinTriple o R Ab h, coe_crossingUnit, coe_inv_crossingUnit, sq, sq]

/-- The half-twist relation: a positive half twist of a band multiplies the class by
`Ā³ = (√-A)³`. -/
theorem mk_positiveHalfTwist {L L' : Link I M} (h : IsHalfTwist o L L') :
    mk o R Ab L' = (Ab : R) ^ 3 • mk o R Ab L := by
  rw [mk_halfTwist o R Ab h]
  congr 1
  ring

/-- The value of the trivial framed knot: `[T₁] = (-A² - A⁻²) [∅]`, which in terms of `Ā` is
`-Ā⁴ - Ā⁻⁴`. -/
theorem mk_unknot {T : Link I M} (h : IsTrivialKnot o T) :
    mk o R Ab T = (-((Ab : R) ^ 4) - ((Ab⁻¹ : Rˣ) : R) ^ 4) • mk o R Ab ∅ := by
  rw [mk_trivialKnot o R Ab h, coe_crossingUnit, coe_inv_crossingUnit]
  congr 1
  ring

/-- Two positive half twists of a band multiply the class by `-A³`: the framing relation
`[L⁽¹⁾] = -A³ [L]` of the Kauffman bracket skein module. -/
theorem mk_two_halfTwists {L L' L'' : Link I M} (h : IsHalfTwist o L L')
    (h' : IsHalfTwist o L' L'') :
    mk o R Ab L'' = (-((crossingUnit Ab : R) ^ 3)) • mk o R Ab L := by
  rw [mk_halfTwist o R Ab h', mk_halfTwist o R Ab h, smul_smul, coe_crossingUnit]
  congr 1
  ring

/-- The square of the factor `Ā³` of a half twist is the factor `-A³` by which a full twist of
the framing multiplies the class of a framed link in the Kauffman bracket skein module. -/
theorem sq_halfTwistFactor : ∀ Ab : ℚˣ, ((Ab : ℚ) ^ 3) ^ 2 = -((crossingUnit Ab : ℚ) ^ 3) :=
  fun Ab => by
    rw [coe_crossingUnit]
    ring

/-- The classes of the links span the skein module. -/
theorem span_range_mk_eq_top : Submodule.span R (Set.range (mk o R Ab)) = ⊤ :=
  span_range_mk o R Ab

/-- **The universal property of the skein module.**  A function on links with half-integer
framings, with values in an `R`-module, which is constant on ambient isotopy classes and
satisfies the three relations is induced by exactly one linear map of the skein module. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module R N]
    (f : Link I M → N)
    (hiso : ∀ L L' : Link I M, AmbientIsotopic I (L : Set M) (L' : Set M) →
      f L = f L')
    (hskein : ∀ Lp L0 Li : Link I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (crossingUnit Ab : R) • f L0 + (((crossingUnit Ab)⁻¹ : Rˣ) : R) • f Li)
    (htwist : ∀ L L' : Link I M, IsHalfTwist o L L' →
      f L' = ((Ab : R) * (Ab : R) * (Ab : R)) • f L)
    (htriv : ∀ T : Link I M, IsTrivialKnot o T →
      f T = (-((crossingUnit Ab : R) * (crossingUnit Ab : R)) -
        (((crossingUnit Ab)⁻¹ : Rˣ) : R) * (((crossingUnit Ab)⁻¹ : Rˣ) : R)) • f ∅) :
    ∃! g : HalfSkeinModule o R Ab →ₗ[R] N, ∀ L, g (mk o R Ab L) = f L :=
  ⟨lift o R Ab f hiso hskein htwist htriv, lift_mk o R Ab f hiso hskein htwist htriv,
    fun g hg => hom_ext o R Ab fun L => by rw [hg, lift_mk]⟩

/-- **The augmentation.**  When `Ā² + Ā + 1 = 0`, as for a primitive cube root of unity, the
three relations have coefficient sum zero, and there is a linear functional on the skein module
with the value `1` on the class of every link. -/
theorem exists_linearMap_eq_one (h : (Ab : R) ^ 2 + (Ab : R) + 1 = 0) :
    ∃ ε : HalfSkeinModule o R Ab →ₗ[R] R, ∀ L, ε (mk o R Ab L) = 1 := by
  have hab : (Ab : R) * ((Ab⁻¹ : Rˣ) : R) = 1 := by simp
  have ha3 : (Ab : R) ^ 3 = 1 := by linear_combination ((Ab : R) - 1) * h
  have hb : ((Ab⁻¹ : Rˣ) : R) = (Ab : R) ^ 2 := by
    linear_combination (Ab : R) ^ 2 * hab - ((Ab⁻¹ : Rˣ) : R) * ha3
  refine ⟨lift o R Ab (fun _ => (1 : R)) (fun _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ => ?_) (fun _ _ => ?_), fun L => lift_mk o R Ab _ _ _ _ _ L⟩
  · rw [coe_crossingUnit, coe_inv_crossingUnit, hb, smul_eq_mul, smul_eq_mul]
    linear_combination h + (Ab : R) * ha3
  · rw [smul_eq_mul]
    linear_combination (-1 : R) * ha3
  · rw [coe_crossingUnit, coe_inv_crossingUnit, hb, smul_eq_mul]
    linear_combination h + ((Ab : R) + (Ab : R) ^ 2 * ((Ab : R) ^ 3 + 1)) * ha3

/-- At a primitive cube root of unity no link has the class zero. -/
theorem mk_ne_zero_of_augmentation [Nontrivial R] (h : (Ab : R) ^ 2 + (Ab : R) + 1 = 0)
    (L : Link I M) : mk o R Ab L ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_linearMap_eq_one o R Ab h
  intro h0
  have h1 := hε L
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

open Classical in
/-- **The coefficient of the empty link.**  When `Ā⁸ = -1`, the value `-A² - A⁻²` of the trivial
framed knot being then zero, there is a linear functional on the skein module with the value
`1` on the class of the empty link and `0` on the class of every other link. -/
theorem exists_linearMap_empty (h : (Ab : R) ^ 8 = -1) :
    ∃ ε : HalfSkeinModule o R Ab →ₗ[R] R, ε (mk o R Ab ∅) = 1 ∧
      ∀ L : Link I M, (L : Set M).Nonempty → ε (mk o R Ab L) = 0 := by
  have hab : (Ab : R) * ((Ab⁻¹ : Rˣ) : R) = 1 := by simp
  have hf : ∀ L : Link I M, (L : Set M).Nonempty →
      (if (L : Set M) = ∅ then (1 : R) else 0) = 0 := fun L hL =>
    if_neg hL.ne_empty
  refine ⟨lift o R Ab (fun L => if (L : Set M) = ∅ then (1 : R) else 0) (fun L L' hLL' => ?_)
    (fun Lp L0 Li hs => ?_) (fun L L' ht => ?_) (fun T hT => ?_), ?_, fun L hL => ?_⟩
  · simp only [hLL'.eq_empty_iff]
  · rw [hf Lp hs.nonempty.1, hf L0 hs.nonempty.2.1, hf Li hs.nonempty.2.2, smul_zero, smul_zero,
      add_zero]
  · rw [hf L ht.nonempty.1, hf L' ht.nonempty.2, smul_zero]
  · rw [hf T hT.nonempty, if_pos Link.coe_empty, coe_crossingUnit,
      coe_inv_crossingUnit, smul_eq_mul, mul_one]
    linear_combination ((Ab⁻¹ : Rˣ) : R) ^ 4 * h -
      (Ab : R) ^ 4 * (((Ab : R) * ((Ab⁻¹ : Rˣ) : R)) ^ 3 + ((Ab : R) * ((Ab⁻¹ : Rˣ) : R)) ^ 2 +
        (Ab : R) * ((Ab⁻¹ : Rˣ) : R) + 1) * hab
  · rw [lift_mk]
    exact if_pos Link.coe_empty
  · rw [lift_mk]
    exact hf L hL

/-- When `Ā⁸ = -1` the class of the empty link is not zero, while a trivial framed knot has
the class zero: the trivial framed knot and the empty link have different classes. -/
theorem mk_unknot_ne_mk_empty [Nontrivial R] (h : (Ab : R) ^ 8 = -1) {T : Link I M}
    (hT : IsTrivialKnot o T) : mk o R Ab T ≠ mk o R Ab ∅ := by
  obtain ⟨ε, h1, h0⟩ := exists_linearMap_empty o R Ab h
  intro h2
  have h3 := h0 T hT.nonempty
  rw [h2, h1] at h3
  exact one_ne_zero h3

/-- In a manifold whose dimension is not three there are no relations, and the skein module is
free on the ambient isotopy classes: two links have the same class exactly when they are
ambient isotopic.  The relations belong to dimension three, the dimension of the source. -/
theorem mk_eq_mk_iff_of_finrank_ne [Nontrivial R] (hE : Module.finrank ℝ E ≠ 3)
    (L L' : Link I M) :
    mk o R Ab L = mk o R Ab L' ↔ AmbientIsotopic I (L : Set M) (L' : Set M) := by
  refine ⟨fun h => ?_, mk_eq_of_ambientIsotopic o R Ab⟩
  have hrel : relators o R Ab = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ((⟨Lp, L0, Li, ⟨φ, hφ, -⟩, -⟩ | ⟨L, L', ⟨φ, hφ, -⟩, -⟩) | ⟨T, ⟨φ, hφ, -⟩, -⟩) <;>
      exact hE hφ.finrank_eq
  have h1 := (Submodule.Quotient.eq _).1 h
  rw [hrel, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero] at h1
  exact Link.ambientIsotopic_of_classOf_eq
    (Finsupp.single_left_injective (one_ne_zero (α := R)) h1)

end Module

end General

/-! ### Values in Euclidean space -/

/-- Over the rational numbers at `Ā = 1`, where `A = -1`, every trivial framed knot of `ℝ³` has
the class `-2` times the class of the empty link. -/
theorem mk_unknot_rat :
    ∀ T : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
        mk (Manifold.Orientation.euclidean 3) ℚ 1 T =
          (-2 : ℚ) • mk (Manifold.Orientation.euclidean 3) ℚ 1 ∅ := fun T hT => by
  rw [mk_unknot _ ℚ 1 hT]
  congr 1
  norm_num

/-- Over the integers modulo `3` at `Ā = -1`, a positive half twist of a band of a link of `ℝ³`
changes the sign of its class. -/
theorem mk_positiveHalfTwist_zmod_three :
    ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsHalfTwist (Manifold.Orientation.euclidean 3) L L' →
        mk (Manifold.Orientation.euclidean 3) (ZMod 3) (-1) L' =
          -mk (Manifold.Orientation.euclidean 3) (ZMod 3) (-1) L :=
  fun L L' h => by
    rw [mk_positiveHalfTwist _ (ZMod 3) (-1) h, ← neg_one_smul (ZMod 3)]
    congr 1

/-- Over the integers modulo `3` at `Ā = 1`, where `-A² - A⁻² = 1`, every trivial framed knot
of `ℝ³` has the class of the empty link. -/
theorem mk_unknot_zmod_three :
    ∀ T : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
        mk (Manifold.Orientation.euclidean 3) (ZMod 3) 1 T =
          mk (Manifold.Orientation.euclidean 3) (ZMod 3) 1 ∅ := fun T hT => by
  rw [mk_unknot _ (ZMod 3) 1 hT]
  have h : (-((1 : (ZMod 3)ˣ) : ZMod 3) ^ 4 - (((1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) ^ 4) =
      1 := by
    simp
    decide
  rw [h, one_smul]

/-- Over the integers modulo `3` at `Ā = 1` no link of `ℝ³` has the class zero: the skein
module of `ℝ³` is not zero. -/
theorem mk_ne_zero_zmod_three
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    mk (Manifold.Orientation.euclidean 3) (ZMod 3) 1 L ≠ 0 :=
  mk_ne_zero_of_augmentation _ (ZMod 3) 1 (by decide) L

/-- The flat annulus of the plane `z = 0` of `ℝ³` between the circles of radius `1` and `2`
is a link whose class over the rational numbers at `Ā = 1` is `-2` times the class of the empty
link. -/
theorem exists_mk_annulus_rat :
    ∃ T : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (T : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus ∧
        mk (Manifold.Orientation.euclidean 3) ℚ 1 T =
          (-2 : ℚ) • mk (Manifold.Orientation.euclidean 3) ℚ 1 ∅ := by
  obtain ⟨T, hT, h⟩ := exists_isTrivialKnot isOrientedBall_id
  exact ⟨T, by rw [hT, Set.image_id], mk_unknot_rat T h⟩

/-- In `ℝ³` there are an annulus and a Möbius band obtained from it by a positive half twist;
over the integers modulo `3` at `Ā = -1` their classes are opposite. -/
theorem exists_mk_halfTwist_zmod_three :
    ∃ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsHalfTwist (Manifold.Orientation.euclidean 3) L L' ∧
        mk (Manifold.Orientation.euclidean 3) (ZMod 3) (-1) L' =
          -mk (Manifold.Orientation.euclidean 3) (ZMod 3) (-1) L := by
  obtain ⟨L, L', h⟩ := exists_isHalfTwist_euclidean
  exact ⟨L, L', h, mk_positiveHalfTwist_zmod_three L L' h⟩

/-- The Hopf link of `ℝ³` and its two smoothings: over the rational numbers at `Ā = 1`, where
`A = -1`, the class of the first link of a skein triple is minus the sum of the classes of the
two others. -/
theorem exists_mk_skeinTriple_rat :
    ∃ Lp L0 Li : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li ∧
        mk (Manifold.Orientation.euclidean 3) ℚ 1 Lp =
          -mk (Manifold.Orientation.euclidean 3) ℚ 1 L0 -
            mk (Manifold.Orientation.euclidean 3) ℚ 1 Li := by
  obtain ⟨Lp, L0, Li, h⟩ := exists_isSkeinTriple_euclidean
  refine ⟨Lp, L0, Li, h, ?_⟩
  rw [mk_crossing _ ℚ 1 h]
  simp only [Units.val_one, inv_one, one_pow, neg_smul, one_smul]
  abel

/-- Over the integers modulo `17` at `Ā = 3`, where `Ā⁸ = -1` and so `-A² - A⁻² = 0`, the flat
annulus of `ℝ³` has the class zero, which is not the class of the empty link. -/
theorem exists_mk_annulus_zmod_seventeen :
    ∃ T : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (T : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus ∧
        mk (Manifold.Orientation.euclidean 3) (ZMod 17) (ZMod.unitOfCoprime 3 (by norm_num)) T =
          0 ∧
        mk (Manifold.Orientation.euclidean 3) (ZMod 17) (ZMod.unitOfCoprime 3 (by norm_num)) T ≠
          mk (Manifold.Orientation.euclidean 3) (ZMod 17) (ZMod.unitOfCoprime 3 (by norm_num))
            ∅ := by
  obtain ⟨T, hT, h⟩ := exists_isTrivialKnot isOrientedBall_id
  have h8 : ((ZMod.unitOfCoprime 3 (by norm_num) : (ZMod 17)ˣ) : ZMod 17) ^ 8 = -1 := by
    rw [ZMod.coe_unitOfCoprime]
    decide
  have : Fact (1 < 17) := ⟨by norm_num⟩
  have hne := mk_unknot_ne_mk_empty (Manifold.Orientation.euclidean 3) (ZMod 17) _ h8 h
  refine ⟨T, by rw [hT, Set.image_id], ?_, hne⟩
  rw [mk_unknot _ (ZMod 17) _ h]
  have hinv : (((ZMod.unitOfCoprime 3 (by norm_num) : (ZMod 17)ˣ)⁻¹ : (ZMod 17)ˣ) : ZMod 17) =
      6 := by
    rw [← Units.mul_eq_one_iff_inv_eq, ZMod.coe_unitOfCoprime]
    decide
  rw [hinv, ZMod.coe_unitOfCoprime]
  have h0 : (-((3 : ℕ) : ZMod 17) ^ 4 - (6 : ZMod 17) ^ 4) = 0 := by decide
  rw [h0, zero_smul]

end HalfSkeinModule

end Skein

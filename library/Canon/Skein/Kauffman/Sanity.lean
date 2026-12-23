/-
Tests for the Kauffman skein module.
-/
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.HopfQuadruple
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.TorusTurn
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.FlatAnnulusImage
import Canon.Lemmas.Skein.Kink.Twist
import Canon.Lemmas.Skein.Kauffman.Polynomial
import Canon.Lemmas.Skein.Kauffman.Spanning
import Canon.Lemmas.Skein.Kauffman.Sphere
import Canon.Lemmas.Skein.Kauffman.CurlRelation
import Canon.Lemmas.Skein.Kauffman.TrivialUnionRelation
import Canon.Lemmas.Skein.Kauffman.SphereRelation
import Canon.Lemmas.Skein.Kauffman.SplitUnion
import Canon.Lemmas.Skein.Kauffman.EmptyLinkRelations
import Canon.Lemmas.Skein.Kauffman.Trefoil
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the Kauffman skein module

The pictures of the Kauffman relations (the crossing with the other strand on top, the flat and
the twisted strip) are compared with the standard crossing and its quarter turn, and the
predicates and the module built on them are tested: a Kauffman quadruple is a skein triple with
a fourth link, and stays one when `L₊`, `L₋` and `L₀`, `L∞` are exchanged, while its four links
are pairwise different, so that a skein triple with one of its links repeated is none, and in
the Kauffman bracket skein module each of its two crossings is `A` times one smoothing plus
`A⁻¹` times the other; the two Hopf links on
a torus in `ℝ³` and the two knots obtained by smoothing their crossing form one; a twist of the
framing is confined to the middle of the ball and is right-handed; the flat band around a
meridian of a torus in `ℝ³` and the same band with one full turn are related by one, and their
classes in the Kauffman bracket skein module of `ℝ³` differ by the factor `-A³`, as do the
classes of the two links of every twist of the framing in every oriented 3-manifold, and in `ℝ³`
a twist of the framing adds `1` to the total framing; the standard
flat annulus of `ℝ³` is a trivial framed knot, a trivial framed knot is connected, and neither
the empty link nor the union of a non-empty link with a trivial framed knot is one; the flat
ring sweeps out the planar ring between the circles of radius `1` and `2`, a trivial framed knot
being an image of that ring, and in the Kauffman
bracket skein module a trivial framed knot is `-(A² + A⁻²)` times the empty link; the skein
and framing relations hold in the module of these two relations, `Skein.KauffmanLinkModule`,
which has the expected universal property, an augmentation at `a = x = 1` and the coefficient
of the empty link; the Kauffman skein module, its quotient by the empty-link relations, is
spanned by the classes of framed links, has the three relations and the universal property of
the three relations, and in it the trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times the empty
link; at `a = -A³`, `x = A + A⁻¹` it maps to the Kauffman bracket skein module
`Skein.SkeinModule` at `A`, class to class; the quotient of the Kauffman skein module by the
relations removing a trivial component is the module of the three relations `L₊ + L₋ = x (L₀ +
L∞)`, `L⁽¹⁾ = a L` and `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L`; the function `1` on non-empty links is
the Kauffman polynomial at `a = x = 1`.  Kauffman quadruples and twists of the framing are
carried along orientation-preserving embeddings, so that the relations are present in every
oriented 3-manifold, in particular in the 3-sphere.  For a framed link with a flat strip the
relation removing a trivial component follows from the skein and framing relations, by a curl.
The pictures of the relations exist only in dimension three: in every other dimension the
Kauffman skein module is the free module on the isotopy classes of framed links.

The last section recovers the value of the source.  For every commutative ring and all units
`a`, `x`, the Kauffman skein module of `ℝ³` and of the 3-sphere is free of rank one on the
class of the empty link, the relations removing a trivial component vanish in it, and
`L = F_L T₁ = (a + a⁻¹ - x) x⁻¹ F_L ∅` for every nonempty framed link `L`, where `F` is a
Kauffman polynomial.  In `ℝ³` and in the 3-sphere the skein and framing relations alone remove
a trivial component from a nonempty link, the module they define is free of rank two on the
empty link and a trivial framed knot, and the empty-link relations are spanned by the one of a
single trivial framed knot, which is not zero; in the module of the two relations of the
3-sphere itself `L = F_L T₁` for every nonempty framed link `L`, and the nonempty links span a
free module of rank one, on `T₁`; the Kauffman polynomial of the nonempty framed links of `ℝ³`
and of the 3-sphere exists and is unique over every commutative ring, and a positive twist of
the framing of a trivial framed knot of `ℝ³` is not a trivial framed knot: a trivial framed
knot of `ℝ³` has total framing `0`, and the unknotted band with one full twist on the torus of
revolution, of framing `1`, is not one; the two variables of
the ring `ℤ[a^{±1}][x^{±1}]` of the source are units, at which the module of the 3-sphere is
free of rank one.  Every Kauffman
invariant of regular isotopy of link diagrams gives a Kauffman polynomial of the framed links of
`ℝ³`, with value `a ^ (f - s) * Λ P` on a link with code `P`.  On a band along the left
trefoil with total framing `f`, a Kauffman polynomial over the Laurent polynomials takes the
value `a ^ f` times the polynomial of the knot in the table of the source, and there is such a
band with framing `-3`.  On the 3-sphere the Kauffman
skein module is the module of the skein and framing relations with the single relation
`T₁ = ((a + a⁻¹) x⁻¹ - 1) ∅` divided out, and if `a + a⁻¹ - x` is not a zero divisor two
nonempty framed links have the same class in the one exactly when they have it in the other.
-/

namespace Skein

open scoped Manifold ContDiff

open Set

open kauffmanSkeinModule (toReduced)

section Pictures

/-- The crossing with the other strand on top is the standard crossing turned by a quarter turn
about the vertical axis. -/
theorem oppositeCrossingTangle_eq_image_quarterTurn :
    oppositeCrossingTangle = quarterTurn '' crossingTangle := by
  rw [image_quarterTurn]
  ext p
  simp only [oppositeCrossingTangle, crossingTangle, mem_union, mem_ofPred_eq]
  simp [hill_neg, abs_neg, or_comm]

/-- A second quarter turn gives back the standard crossing: the standard crossing is symmetric
under the half turn about the vertical axis. -/
theorem crossingTangle_eq_image_quarterTurn :
    crossingTangle = quarterTurn '' oppositeCrossingTangle := by
  rw [image_quarterTurn]
  ext p
  simp only [oppositeCrossingTangle, crossingTangle, mem_union, mem_ofPred_eq]
  simp [hill_neg, abs_neg, or_comm]

/-- The crossing with the other strand on top is the mirror image of the standard crossing in
the plane of the picture. -/
theorem oppositeCrossingTangle_eq_image_reflection :
    oppositeCrossingTangle = (fun p : EuclideanSpace ℝ (Fin 3) => !₂[p 0, p 1, -p 2]) ''
      crossingTangle := by
  ext p
  simp only [oppositeCrossingTangle, crossingTangle, mem_union, mem_ofPred_eq, mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨!₂[p 0, p 1, -p 2], Or.inl ⟨by simpa using h1, by simp [h2]⟩, ?_⟩
      ext k
      fin_cases k <;> simp
    · refine ⟨!₂[p 0, p 1, -p 2], Or.inr ⟨by simpa using h1, by simp [h2]⟩, ?_⟩
      ext k
      fin_cases k <;> simp
  · rintro ⟨q, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
    · exact Or.inl ⟨by simpa using h1, by simp [h2]⟩
    · exact Or.inr ⟨by simpa using h1, by simp [h2]⟩

/-- The two crossings are different pictures: the point `(1/2, 0, hill (1/2))` of the upper band
of the standard crossing does not lie on the crossing with the other strand on top. -/
theorem overStrip_notMem_oppositeCrossingTangle :
    overStrip (1 / 2, 0) ∈ crossingTangle ∩ standardBall ∧
      overStrip (1 / 2, 0) ∉ oppositeCrossingTangle := by
  have hpos : 0 < hill (1 / 2) := hill_pos_iff.2 (by rw [abs_of_pos] <;> norm_num)
  refine ⟨⟨Or.inl ⟨by simp [overStrip], by simp [overStrip]⟩, ?_⟩, ?_⟩
  · exact overStrip_mem_standardBall ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · simp only [overStrip, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h
      linarith
    · simp only [overStrip, PiLp.toLp_apply, Matrix.cons_val_zero] at h
      rw [abs_of_pos (by norm_num)] at h
      norm_num at h

/-- The two smoothings are different pictures: the point `(-1/2, 1/2, 0)` lies on the
`0`-smoothing, inside the standard ball, and does not lie on the `∞`-smoothing. -/
theorem zeroSmoothing_notMem_inftySmoothing :
    (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ zeroSmoothing ∩ standardBall ∧
      (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ inftySmoothing := by
  have h2 : Real.smoothTransition (2 - (-(1 / 2) + 1 / 2) * (-(1 / 2) + 1 / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h2' : Real.smoothTransition (2 - (1 / 2 - -(1 / 2)) * (1 / 2 - -(1 / 2))) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩
  · simp only [smoothAbs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h2]
    norm_num
  · intro k
    fin_cases k <;> simp <;> norm_num [abs_le]
  · rintro ⟨-, hq⟩
    simp only [smoothAbs, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    rw [h2'] at hq
    norm_num at hq
    rw [abs_le] at hq
    have h3 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith [hq.2]

/-- The upper strip of the standard crossing turned by a quarter turn is the upper strip of the
crossing with the other strand on top, with the opposite transverse direction. -/
theorem quarterTurn_overStrip (t s : ℝ) :
    quarterTurn (overStrip (t, s)) = oppositeOverStrip (t, -s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeOverStrip, overStrip]
  ring

/-- The lower strip of the standard crossing turned by a quarter turn is the lower strip of the
crossing with the other strand on top, run through backwards. -/
theorem quarterTurn_underStrip (t s : ℝ) :
    quarterTurn (underStrip (t, s)) = oppositeUnderStrip (-t, s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeUnderStrip, underStrip, hill_neg]

/-- The upper strip of the crossing with the other strand on top turned by a quarter turn is the
upper strip of the standard crossing, run through backwards. -/
theorem quarterTurn_oppositeOverStrip (t s : ℝ) :
    quarterTurn (oppositeOverStrip (t, s)) = overStrip (-t, s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeOverStrip, overStrip, hill_neg]

/-- The lower strip of the crossing with the other strand on top turned by a quarter turn is the
lower strip of the standard crossing, with the opposite transverse direction. -/
theorem quarterTurn_oppositeUnderStrip (t s : ℝ) :
    quarterTurn (oppositeUnderStrip (t, s)) = underStrip (t, -s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeUnderStrip, underStrip]
  ring

/-- The angle of the twisted strip is `0` before the twist. -/
theorem twistAngle_of_le {t : ℝ} (h : t ≤ -1) : twistAngle t = 0 := by
  unfold twistAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle of the twisted strip is a full turn after the twist. -/
theorem twistAngle_of_ge {t : ℝ} (h : 1 ≤ t) : twistAngle t = 2 * Real.pi := by
  unfold twistAngle
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The angle of the twisted strip is a smooth function. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))

/-- Outside the middle of the ball the twisted strip has turned by a multiple of a full turn. -/
theorem cos_sin_twistAngle_of_one_le {t : ℝ} (h : 1 ≤ |t|) :
    Real.cos (twistAngle t) = 1 ∧ Real.sin (twistAngle t) = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [twistAngle_of_le h, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩
  · rw [twistAngle_of_ge h, Real.cos_two_pi, Real.sin_two_pi]
    exact ⟨rfl, rfl⟩

/-- In the middle of the twist the strip has made half a turn. -/
theorem twistAngle_zero : twistAngle 0 = Real.pi := by
  unfold twistAngle
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.smoothTransition_half]
  ring

/-- The angle of the twisted strip never decreases along the strip. -/
theorem monotone_twistAngle : Monotone twistAngle := by
  intro s t hst
  unfold twistAngle
  have := Real.smoothTransition.monotone (show (s + 1) / 2 ≤ (t + 1) / 2 by linarith)
  have hpi := Real.pi_pos
  nlinarith

/-- In the first half of the twist the angle lies strictly between `0` and a half turn. -/
theorem twistAngle_mem_Ioo {t : ℝ} (h1 : -1 < t) (h0 : t < 0) :
    0 < twistAngle t ∧ twistAngle t < Real.pi := by
  unfold twistAngle
  have hpi := Real.pi_pos
  have ha := Real.smoothTransition.pos_of_pos (show 0 < (t + 1) / 2 by linarith)
  have hb := Real.smoothTransition_lt_half (show (t + 1) / 2 < 1 / 2 by linarith)
  constructor
  · positivity
  · nlinarith

/-- Outside the interval `(-1, 1)` the twisted strip is the flat strip. -/
theorem twistedStrip_eq_flatStrip {t : ℝ} (h : 1 ≤ |t|) (s : ℝ) :
    twistedStrip (t, s) = flatStrip (t, s) := by
  rcases le_abs'.1 h with h | h
  · simp [twistedStrip, flatStrip, twistAngle_of_le h]
  · simp [twistedStrip, flatStrip, twistAngle_of_ge h]

/-- In the middle of the twist the strip lies in the plane again, upside down. -/
theorem twistedStrip_zero (s : ℝ) : twistedStrip (0, s) = flatStrip (0, -s) := by
  ext k
  fin_cases k <;> simp [twistedStrip, flatStrip, twistAngle_zero]
  ring

/-- Every cross-section of the twisted strip is the cross-section of the flat strip turned about
the axis: the points keep their position along the axis and their distance from it. -/
theorem twistedStrip_dist_axis (t s : ℝ) :
    twistedStrip (t, s) 0 = t ∧
      twistedStrip (t, s) 1 ^ 2 + twistedStrip (t, s) 2 ^ 2 = (s / 4) ^ 2 := by
  refine ⟨by simp [twistedStrip], ?_⟩
  simp only [twistedStrip, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
  have := Real.cos_sq_add_sin_sq (twistAngle t)
  nlinarith

/-- The twist is right-handed: in its first half the edge of the strip which starts on the side
of positive second coordinate rises to positive third coordinate, so the strip turns about the
first coordinate axis from the second axis towards the third, as the first coordinate grows. -/
theorem twistedStrip_rises {t s : ℝ} (h1 : -1 < t) (h0 : t < 0) (hs : 0 < s) :
    0 < twistedStrip (t, s) 2 := by
  obtain ⟨ha, hb⟩ := twistAngle_mem_Ioo h1 h0
  have := Real.sin_pos_of_pos_of_lt_pi ha hb
  simp only [twistedStrip, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  positivity

/-- The twisted strip is not the flat strip: it leaves the plane. -/
theorem twistedStrip_notMem_image_flatStrip :
    twistedStrip (-1 / 2, 1) ∈ twistedStrip '' stripDomain ∩ standardBall ∧
      twistedStrip (-1 / 2, 1) ∉ flatStrip '' stripDomain := by
  have hz : 0 < twistedStrip (-1 / 2, 1) 2 :=
    twistedStrip_rises (by norm_num) (by norm_num) one_pos
  refine ⟨⟨⟨(-1 / 2, 1), by simp [stripDomain], rfl⟩, ?_⟩, ?_⟩
  · have hd := (twistedStrip_dist_axis (-1 / 2) 1).2
    have h0 := (twistedStrip_dist_axis (-1 / 2) 1).1
    intro k
    fin_cases k
    · show |twistedStrip (-1 / 2, 1) 0| ≤ 3
      rw [h0, abs_le]
      constructor <;> norm_num
    · show |twistedStrip (-1 / 2, 1) 1| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (twistedStrip (-1 / 2, 1) 2)]
    · show |twistedStrip (-1 / 2, 1) 2| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (twistedStrip (-1 / 2, 1) 1)]
  · rintro ⟨q, -, hq⟩
    have : flatStrip q 2 = 0 := by simp [flatStrip]
    rw [hq] at this
    linarith

/-- The flat strip sweeps out the band of half-width `1/4` along the first axis in the plane. -/
theorem image_flatStrip_stripDomain :
    flatStrip '' stripDomain = {p | |p 1| ≤ 1 / 4 ∧ p 2 = 0} := by
  ext p
  simp only [mem_image, stripDomain, mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨t, s, hs, rfl⟩
    refine ⟨?_, by simp [flatStrip]⟩
    simp only [flatStrip, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨p 0, 4 * p 1, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · ext k
      fin_cases k <;> simp [flatStrip, h2]

end Pictures

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Kauffman quadruples -/

/-- Exchanging `L₊` with `L₋` and `L₀` with `L∞` in a Kauffman quadruple gives a Kauffman
quadruple: turn the coordinate ball by a quarter turn. -/
theorem IsKauffmanQuadruple.symm {o : Manifold.Orientation I M} {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li) : IsKauffmanQuadruple o Lm Lp Li L0 := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, hov, hun⟩, ⟨n', b', hb', hLm, hov', hun'⟩, hp, hm, h0, hi, hpm,
    hp0, hpi⟩ := h
  have hball := image_comp_quarterTurn_standardBall φ
  refine ⟨φ ∘ quarterTurn, hφ.comp_quarterTurn,
    ⟨n', b', hb', hLm, hov'.of_eq_flip fun t s => ?_, hun'.of_eq_reverse fun t s => ?_⟩,
    ⟨n, b, hb, hLp, hov.of_eq_reverse fun t s => ?_, hun.of_eq_flip fun t s => ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, quarterTurn_overStrip]
  · rw [Function.comp_apply, quarterTurn_underStrip]
  · rw [Function.comp_apply, quarterTurn_oppositeOverStrip]
  · rw [Function.comp_apply, quarterTurn_oppositeUnderStrip]
  · rw [hball, hm, image_comp_quarterTurn, ← oppositeCrossingTangle_eq_image_quarterTurn]
  · rw [hball, hp, image_comp_quarterTurn, ← crossingTangle_eq_image_quarterTurn]
  · rw [hball, hi, image_comp_quarterTurn, ← inftySmoothing_eq_image_quarterTurn]
  · rw [hball, h0, image_comp_quarterTurn, ← zeroSmoothing_eq_image_quarterTurn]
  · rw [hball]
    exact hpm.symm
  · rw [hball]
    exact hpm.symm.trans hpi
  · rw [hball]
    exact hpm.symm.trans hp0

/-- **The Kauffman relation does not see which strand is on top.**  The crossing with the other
strand on top and its two strips are the standard crossing and its strips turned by a quarter
turn, and so four links form a Kauffman quadruple `(L₊, L₋, L₀, L∞)` exactly when they form the
Kauffman quadruple `(L₋, L₊, L∞, L₀)`. -/
theorem isKauffmanQuadruple_comm (o : Manifold.Orientation I M) :
    oppositeCrossingTangle = quarterTurn '' crossingTangle ∧
      (∀ t s : ℝ, quarterTurn (overStrip (t, s)) = oppositeOverStrip (t, -s)) ∧
      (∀ t s : ℝ, quarterTurn (underStrip (t, s)) = oppositeUnderStrip (-t, s)) ∧
      ∀ Lp Lm L0 Li : FramedLink I M,
        IsKauffmanQuadruple o Lp Lm L0 Li ↔ IsKauffmanQuadruple o Lm Lp Li L0 :=
  ⟨oppositeCrossingTangle_eq_image_quarterTurn, quarterTurn_overStrip, quarterTurn_underStrip,
    fun _ _ _ _ => ⟨IsKauffmanQuadruple.symm, IsKauffmanQuadruple.symm⟩⟩

/-- The first, third and fourth link of a Kauffman quadruple form a skein triple
`(L₊, L₀, L∞)`. -/
theorem IsKauffmanQuadruple.isSkeinTriple {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    IsSkeinTriple o Lp L0 Li := by
  obtain ⟨φ, hφ, hb, -, hp, -, h0, hi, -, hp0, hpi⟩ := h
  exact ⟨φ, hφ, hb, hp, h0, hi, hp0, hpi⟩

/-- The second, fourth and third link of a Kauffman quadruple form a skein triple: seen after a
quarter turn, `L₋` is the crossing whose smoothings are `L∞` and `L₀`, in this order. -/
theorem IsKauffmanQuadruple.isSkeinTriple_opposite {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    IsSkeinTriple o Lm Li L0 :=
  h.symm.isSkeinTriple

/-- The four links of a Kauffman quadruple are non-empty. -/
theorem IsKauffmanQuadruple.nonempty {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    (Lp : Set M).Nonempty ∧ (Lm : Set M).Nonempty ∧ (L0 : Set M).Nonempty ∧
      (Li : Set M).Nonempty :=
  ⟨h.isSkeinTriple.nonempty.1, h.isSkeinTriple_opposite.nonempty.1, h.isSkeinTriple.nonempty.2.1,
    h.isSkeinTriple.nonempty.2.2⟩

/-- The links `L₊` and `L₋` of a Kauffman quadruple are different: they differ at the image of
the point `(1/2, 0, hill (1/2))` of the upper band of the standard crossing. -/
theorem IsKauffmanQuadruple.ne {o : Manifold.Orientation I M} {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li) : Lp ≠ Lm := by
  obtain ⟨φ, hφ, -, -, hp, hm, -⟩ := h
  intro heq
  obtain ⟨hmem, hnot⟩ := overStrip_notMem_oppositeCrossingTangle
  have h1 : φ (overStrip (1 / 2, 0)) ∈ (Lp : Set M) ∩ φ '' standardBall := by
    rw [hp]
    exact mem_image_of_mem φ hmem
  rw [heq, hm] at h1
  obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h1
  exact hnot (hφ.2.2 hqB hmem.2 hqe ▸ hq)

/-- The links `L₀` and `L∞` of a Kauffman quadruple are different: they differ at the image of
the point `(-1/2, 1/2, 0)`, which lies on the `0`-smoothing and not on the `∞`-smoothing. -/
theorem IsKauffmanQuadruple.zero_ne_infty {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) : L0 ≠ Li := by
  obtain ⟨φ, hφ, -, -, -, -, h0, hi, -⟩ := h
  intro heq
  obtain ⟨hmem, hnot⟩ := zeroSmoothing_notMem_inftySmoothing
  have h1 : φ (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      (L0 : Set M) ∩ φ '' standardBall := by
    rw [h0]
    exact mem_image_of_mem φ hmem
  rw [heq, hi] at h1
  obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h1
  exact hnot (hφ.2.2 hqB hmem.2 hqe ▸ hq)

/-- A skein triple `(L₊, L₀, L∞)` with its first link repeated is no Kauffman quadruple, and
neither are four links whose two smoothings coincide: the relation needs the crossing with the
other strand on top and both smoothings. -/
theorem not_isKauffmanQuadruple_self (o : Manifold.Orientation I M) (L L' L'' : FramedLink I M) :
    ¬IsKauffmanQuadruple o L L L' L'' ∧ ¬IsKauffmanQuadruple o L L' L'' L'' :=
  ⟨fun h => h.ne rfl, fun h => h.zero_ne_infty rfl⟩

/-- **Neither crossing of a Kauffman quadruple is one of its smoothings.**  Each of the links
`L₊`, `L₋` differs from each of `L₀`, `L∞`: a crossing has a point of its upper band above the
plane of the picture, in which both smoothings lie.  With `L₊ ≠ L₋` and `L₀ ≠ L∞` the four
links are pairwise different, so a skein triple `(L₊, L₀, L∞)` completed by any one of its
three links is not a Kauffman quadruple. -/
theorem IsKauffmanQuadruple.crossing_ne_smoothing {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    Lp ≠ L0 ∧ Lp ≠ Li ∧ Lm ≠ L0 ∧ Lm ≠ Li := by
  have key : ∀ {Lp Lm L0 Li : FramedLink I M}, IsKauffmanQuadruple o Lp Lm L0 Li →
      Lp ≠ L0 ∧ Lp ≠ Li := by
    rintro Lp Lm L0 Li ⟨φ, hφ, -, -, hp, -, h0, hi, -⟩
    obtain ⟨hmem, -⟩ := overStrip_notMem_oppositeCrossingTangle
    have h2 : overStrip (1 / 2, 0) 2 ≠ 0 := by
      rw [overStrip_apply_two]
      exact (hill_pos_iff.2 (by rw [abs_of_pos] <;> norm_num)).ne'
    have h1 : φ (overStrip (1 / 2, 0)) ∈ (Lp : Set M) ∩ φ '' standardBall := by
      rw [hp]
      exact mem_image_of_mem φ hmem
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · rw [heq, h0] at h1
      obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h1
      exact h2 (hφ.2.2 hqB hmem.2 hqe ▸ hq.1)
    · rw [heq, hi] at h1
      obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h1
      exact h2 (hφ.2.2 hqB hmem.2 hqe ▸ hq.1)
  exact ⟨(key h).1, (key h).2, (key h.symm).2, (key h.symm).1⟩

/-- **A skein triple is not a Kauffman quadruple.**  The three links of a skein triple
`(L₊, L₀, L∞)` do not form a Kauffman quadruple when one of them is taken a second time, in the
place of `L₋`: the second link of a Kauffman quadruple differs from the other three. -/
theorem not_isKauffmanQuadruple_of_eq {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : Lm = Lp ∨ Lm = L0 ∨ Lm = Li) :
    ¬IsKauffmanQuadruple o Lp Lm L0 Li := by
  intro hq
  rcases h with h | h | h
  · exact hq.ne h.symm
  · exact hq.crossing_ne_smoothing.2.2.1 h
  · exact hq.crossing_ne_smoothing.2.2.2 h

/-- **A Kauffman quadruple in the Kauffman bracket skein module.**  The four links of a Kauffman
quadruple are one link outside the ball, and so each of its two crossings is resolved by the
other two links: `[L₊] = A [L₀] + A⁻¹ [L∞]` and, the crossing `L₋` being `L₊` seen after a
quarter turn, `[L₋] = A [L∞] + A⁻¹ [L₀]`. -/
theorem IsKauffmanQuadruple.skeinModule_mk {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) (R : Type*)
    [CommRing R] (A : Rˣ) :
    SkeinModule.mk o R A Lp =
        (A : R) • SkeinModule.mk o R A L0 + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A Li ∧
      SkeinModule.mk o R A Lm =
        (A : R) • SkeinModule.mk o R A Li + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A L0 :=
  ⟨SkeinModule.mk_skeinTriple o R A h.isSkeinTriple,
    SkeinModule.mk_skeinTriple o R A h.isSkeinTriple_opposite⟩

open HopfTriple TorusChart in
/-- **A Kauffman quadruple in `ℝ³`.**  In the periodic chart of a thickened torus, the Hopf link
made of a band around a meridian and a band around the outer equator with the meridian passing
outside the equator, the Hopf link with the equator passing outside the meridian, and the two
knots winding once around the torus in each direction obtained by smoothing the crossing, form a
Kauffman quadruple. -/
theorem isKauffmanQuadruple_hopf :
    IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) plusLink minusLink zeroLink
      inftyLink := by
  have hI : ∀ t ∈ Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨torusChart, ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩,
    ⟨2, plusBands, isBandFamily_plusBands, rfl, ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩,
      ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩⟩,
    ⟨2, minusBands, isBandFamily_minusBands, rfl, ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩,
      ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩⟩,
    bandSet_plusBands_inter, bandSet_minusBands_inter, bandSet_zeroBands_inter,
    bandSet_inftyBands_inter, bandSet_plusBands_diff_eq_minusBands,
    bandSet_plusBands_diff_eq_zeroBands, bandSet_plusBands_diff_eq_inftyBands⟩
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_zero_apply (hI t ht)]
    rfl
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_one_apply (hI t ht)]
    rfl
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_zero_apply (hI t ht)]
    rfl
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_one_apply (hI t ht)]
    rfl

/-! ### Twists of the framing -/

/-- **A twist of the framing is confined to the middle of the ball.**  The twisted strip agrees
with the flat strip where the first coordinate is at least `1` in absolute value, and so the two
links of a twist of the framing agree outside the image of the part of the standard ball where
the first coordinate is less than `1` in absolute value. -/
theorem isFramingTwist_agree (o : Manifold.Orientation I M) :
    (∀ t s : ℝ, 1 ≤ |t| → twistedStrip (t, s) = flatStrip (t, s)) ∧
      ∀ L L' : FramedLink I M, IsFramingTwist o L L' →
        ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
          (L : Set M) \ φ '' {p | p ∈ standardBall ∧ |p 0| < 1} =
            (L' : Set M) \ φ '' {p | p ∈ standardBall ∧ |p 0| < 1} := by
  refine ⟨fun t s h => twistedStrip_eq_flatStrip h s, ?_⟩
  rintro L L' ⟨φ, hφ, -, hL, hL', hout⟩
  refine ⟨φ, hφ, ?_⟩
  have key : ∀ q : ℝ × ℝ, φ (flatStrip q) ∉ φ '' {p | p ∈ standardBall ∧ |p 0| < 1} →
      flatStrip q ∈ standardBall → twistedStrip q = flatStrip q := by
    rintro ⟨t, s⟩ hq hB
    refine twistedStrip_eq_flatStrip (not_lt.1 fun ht => hq ⟨_, ⟨hB, ?_⟩, rfl⟩) s
    simpa [flatStrip] using ht
  have key' : ∀ q : ℝ × ℝ, φ (twistedStrip q) ∉ φ '' {p | p ∈ standardBall ∧ |p 0| < 1} →
      twistedStrip q ∈ standardBall → twistedStrip q = flatStrip q := by
    rintro ⟨t, s⟩ hq hB
    refine twistedStrip_eq_flatStrip (not_lt.1 fun ht => hq ⟨_, ⟨hB, ?_⟩, rfl⟩) s
    simpa [twistedStrip] using ht
  have hsub : φ '' {p | p ∈ standardBall ∧ |p 0| < 1} ⊆ φ '' standardBall :=
    image_mono fun p hp => hp.1
  ext y
  constructor
  · rintro ⟨hy, hy1⟩
    refine ⟨?_, hy1⟩
    by_cases hyB : y ∈ φ '' standardBall
    · have : y ∈ (L : Set M) ∩ φ '' standardBall := ⟨hy, hyB⟩
      rw [hL] at this
      obtain ⟨p, ⟨⟨q, hq, rfl⟩, hpB⟩, rfl⟩ := this
      have : φ (flatStrip q) ∈ (L' : Set M) ∩ φ '' standardBall := by
        rw [hL']
        exact ⟨_, ⟨⟨q, hq, key q hy1 hpB⟩, hpB⟩, rfl⟩
      exact this.1
    · have : y ∈ (L : Set M) \ φ '' standardBall := ⟨hy, hyB⟩
      rw [hout] at this
      exact this.1
  · rintro ⟨hy, hy1⟩
    refine ⟨?_, hy1⟩
    by_cases hyB : y ∈ φ '' standardBall
    · have : y ∈ (L' : Set M) ∩ φ '' standardBall := ⟨hy, hyB⟩
      rw [hL'] at this
      obtain ⟨p, ⟨⟨q, hq, rfl⟩, hpB⟩, rfl⟩ := this
      have : φ (twistedStrip q) ∈ (L : Set M) ∩ φ '' standardBall := by
        rw [hL]
        exact ⟨_, ⟨⟨q, hq, (key' q hy1 hpB).symm⟩, hpB⟩, rfl⟩
      exact this.1
    · have : y ∈ (L' : Set M) \ φ '' standardBall := ⟨hy, hyB⟩
      rw [← hout] at this
      exact this.1

/-- **A twist of the framing is right-handed and changes the link.**  In the first half of the
twist the edge of the twisted strip on the side of positive second coordinate lies at positive
third coordinate; in the middle the strip has made half a turn; and the two links of a twist of
the framing are different. -/
theorem isFramingTwist_rightHanded (o : Manifold.Orientation I M) :
    (∀ t s : ℝ, -1 < t → t < 0 → 0 < s → 0 < twistedStrip (t, s) 2) ∧
      (∀ s : ℝ, twistedStrip (0, s) = flatStrip (0, -s)) ∧
      ∀ L L' : FramedLink I M, IsFramingTwist o L L' → L ≠ L' := by
  refine ⟨fun t s h1 h0 hs => twistedStrip_rises h1 h0 hs, twistedStrip_zero, ?_⟩
  rintro L L' ⟨φ, hφ, -, hL, hL', -⟩ heq
  obtain ⟨hmem, hnot⟩ := twistedStrip_notMem_image_flatStrip
  have h1 : φ (twistedStrip (-1 / 2, 1)) ∈ (L' : Set M) ∩ φ '' standardBall := by
    rw [hL']
    exact mem_image_of_mem φ hmem
  rw [← heq, hL] at h1
  obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h1
  exact hnot (hφ.2.2 hqB hmem.2 hqe ▸ hq)

/-- **The untwisted link of a twist of the framing is a flat band in the ball.**  The flat strip
sweeps out the band of half-width `1/4` along the first axis in the plane, and so the first link
of a twist of the framing meets the image of the standard ball in the image of the rectangle
`[-3, 3] × [-1/4, 1/4] × {0}`. -/
theorem isFramingTwist_flat (o : Manifold.Orientation I M) :
    flatStrip '' stripDomain = {p | |p 1| ≤ 1 / 4 ∧ p 2 = 0} ∧
      ∀ L L' : FramedLink I M, IsFramingTwist o L L' →
        ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
          (L : Set M) ∩ φ '' standardBall = φ '' {p | |p 0| ≤ 3 ∧ |p 1| ≤ 1 / 4 ∧ p 2 = 0} := by
  refine ⟨image_flatStrip_stripDomain, ?_⟩
  rintro L L' ⟨φ, hφ, -, hL, -, -⟩
  refine ⟨φ, hφ, ?_⟩
  rw [hL, image_flatStrip_stripDomain]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, standardBall]
  constructor
  · rintro ⟨⟨h1, h2⟩, hB⟩
    exact ⟨hB 0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h1, h2⟩, fun k => ?_⟩
    fin_cases k
    · exact h0
    · exact h1.trans (by norm_num)
    · show |p 2| ≤ 3
      rw [h2, abs_zero]
      norm_num

/-- The two links of a twist of the framing are non-empty. -/
theorem IsFramingTwist.nonempty {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsFramingTwist o L L') : (L : Set M).Nonempty ∧ (L' : Set M).Nonempty := by
  obtain ⟨φ, -, -, hL, hL', -⟩ := h
  have hB : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> simp
  have h1 : φ !₂[0, 0, 0] ∈ (L : Set M) ∩ φ '' standardBall := by
    rw [hL]
    exact ⟨_, ⟨⟨(0, 0), by simp [stripDomain], by simp [flatStrip]⟩, hB⟩, rfl⟩
  have h2 : φ !₂[0, 0, 0] ∈ (L' : Set M) ∩ φ '' standardBall := by
    rw [hL']
    exact ⟨_, ⟨⟨(0, 0), by simp [stripDomain], by simp [twistedStrip]⟩, hB⟩, rfl⟩
  exact ⟨⟨_, h1.1⟩, ⟨_, h2.1⟩⟩

open HopfTriple TorusChart in
/-- **A positive twist of the framing in `ℝ³`.**  In the periodic chart of a thickened torus, the
flat band around a meridian, and the band around the same meridian which makes one full
right-handed turn about its core, are framed knots of `ℝ³` related by a positive twist of the
framing. -/
theorem exists_isFramingTwist_torusChart :
    ∃ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) =
        bandSet (fun _ : Fin 1 => torusChart ∘ turnCore (fun _ => 1) fun _ => 0) ∧
      (L' : Set (EuclideanSpace ℝ (Fin 3))) =
        bandSet (fun _ : Fin 1 => torusChart ∘
          turnCore (fun t => Real.cos (twistAngle t)) fun t => Real.sin (twistAngle t)) ∧
      IsFramingTwist (Manifold.Orientation.euclidean 3) L L' := by
  have hI : ∀ t ∈ Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have f1 : ∀ t : ℝ, ((fun _ : ℝ => (1 : ℝ)) t) ^ 2 + ((fun _ : ℝ => (0 : ℝ)) t) ^ 2 = 1 :=
    fun t => by norm_num
  have f2 : ∀ t : ℝ, 1 ≤ |t| → (fun _ : ℝ => (1 : ℝ)) t = 1 := fun _ _ => rfl
  have f3 : ∀ t : ℝ, 1 ≤ |t| → (fun _ : ℝ => (0 : ℝ)) t = 0 := fun _ _ => rfl
  have g1 : ∀ t : ℝ, ((fun t => Real.cos (twistAngle t)) t) ^ 2 +
      ((fun t => Real.sin (twistAngle t)) t) ^ 2 = 1 := fun t => Real.cos_sq_add_sin_sq _
  have g2 : ∀ t : ℝ, 1 ≤ |t| → (fun t => Real.cos (twistAngle t)) t = 1 :=
    fun t h => (cos_sin_twistAngle_of_one_le h).1
  have g3 : ∀ t : ℝ, 1 ≤ |t| → (fun t => Real.sin (twistAngle t)) t = 0 :=
    fun t h => (cos_sin_twistAngle_of_one_le h).2
  have hb := isBandFamily_turnBand contDiff_const contDiff_const f1 f2 f3
  have hb' := isBandFamily_turnBand (Real.contDiff_cos.comp contDiff_twistAngle)
    (Real.contDiff_sin.comp contDiff_twistAngle) g1 g2 g3
  have e1 : {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, |s| ≤ 1 ∧
      p 1 = s / 4 * (fun _ : ℝ => (1 : ℝ)) (p 0) ∧ p 2 = s / 4 * (fun _ : ℝ => (0 : ℝ)) (p 0)} =
      flatStrip '' stripDomain := by
    ext p
    constructor
    · rintro ⟨s, hs, a1, a2⟩
      refine ⟨(p 0, s), hs, ?_⟩
      ext k
      fin_cases k <;> simp [flatStrip, a1, a2]
    · rintro ⟨⟨t, s⟩, hs, rfl⟩
      exact ⟨s, hs, by simp [flatStrip], by simp [flatStrip]⟩
  have e2 : {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, |s| ≤ 1 ∧
      p 1 = s / 4 * (fun t => Real.cos (twistAngle t)) (p 0) ∧
      p 2 = s / 4 * (fun t => Real.sin (twistAngle t)) (p 0)} = twistedStrip '' stripDomain := by
    ext p
    constructor
    · rintro ⟨s, hs, a1, a2⟩
      refine ⟨(p 0, s), hs, ?_⟩
      ext k
      fin_cases k <;> simp [twistedStrip, a1, a2]
    · rintro ⟨⟨t, s⟩, hs, rfl⟩
      exact ⟨s, hs, by simp [twistedStrip], by simp [twistedStrip]⟩
  refine ⟨⟨_, 1, _, hb, rfl⟩, ⟨_, 1, _, hb', rfl⟩, rfl, rfl, torusChart,
    ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩,
    ⟨1, _, hb, rfl, 0, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring]
    refine (turnBand_apply f2 f3 (hI t ht) s).trans ?_
    simp [flatStrip]
  · exact (bandSet_turnBand_inter f1 f2 f3).trans (by rw [e1]; rfl)
  · exact (bandSet_turnBand_inter g1 g2 g3).trans (by rw [e2]; rfl)
  · exact bandSet_turnBand_diff_eq f1 f2 f3 g1 g2 g3

/-- **The sense of the twist, measured by the Kauffman bracket.**  For the two framed knots of
`ℝ³` of `Skein.exists_isFramingTwist_torusChart`, which are related by a positive twist of the
framing, the class of the twisted one in the Kauffman bracket skein module of `ℝ³` is `-A³`
times the class of the flat one: the factor of a positive kink. -/
theorem exists_isFramingTwist_mk_eq_neg_pow_three_smul (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsFramingTwist (Manifold.Orientation.euclidean 3) L L' ∧
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L' =
        -((A : R) ^ 3 • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) := by
  obtain ⟨L, L', hL, hL', h⟩ := exists_isFramingTwist_torusChart
  exact ⟨L, L', h, SkeinModule.mk_twistBand_eq_neg_smul R A contDiff_twistAngle
    (fun _ => twistAngle_of_le) (fun _ => twistAngle_of_ge) hL hL'⟩

/-- **The framing relation of the Kauffman bracket skein module.**  In the Kauffman bracket skein
module of an oriented 3-manifold a positive twist of the framing multiplies the class of every
framed link by `-A³`: `[L⁽¹⁾] = -A³ [L]`, the factor of a positive kink. -/
theorem IsFramingTwist.skeinModule_mk [T2Space M] {o : Manifold.Orientation I M}
    {L L' : FramedLink I M} (h : IsFramingTwist o L L') (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk o R A L' = -((A : R) ^ 3 • SkeinModule.mk o R A L) :=
  SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o R A h

/-- **A positive twist adds one to the framing.**  If the framed link `L'` of `ℝ³` is obtained
from the framed link `L` by a positive twist of the framing, the total framing of `L'`, the sum
over its bands of the linking number of the core with an edge, is that of `L` plus `1`. -/
theorem IsFramingTwist.framing_eq {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    L'.framing = L.framing + 1 :=
  KauffmanSphere.IsFramingTwist.framing_eq h

/-! ### Trivial framed knots -/

/-- **The flat ring is the planar ring between the circles of radius `1` and `2`.**  The points
`flatRing (θ, s)` with `|s| ≤ 1` are the points of the plane `z = 0` of `ℝ³` whose distance from
the origin lies between `1` and `2`, the standard flat annulus of the Kauffman bracket skein
module; and each cross-section of the band is a radial segment of that plane, the point
`flatRing (θ, s)` being `1 + s / 3` times the point `flatRing (θ, 0)` of the core, so that the
band does not turn about its core. -/
theorem flatRing_image_stripDomain :
    flatRing '' stripDomain =
        {p | p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} ∧
      flatRing '' stripDomain = standardAnnulus ∧
      ∀ θ s : ℝ, flatRing (θ, s) = (1 + s / 3) • flatRing (θ, 0) := by
  refine ⟨image_flatRing_stripDomain, image_flatRing_stripDomain, fun θ s => ?_⟩
  ext k
  fin_cases k
  · simp [flatRing]
    ring
  · simp [flatRing]
    ring
  · simp [flatRing]

/-- **A trivial framed knot is the image of the planar ring.**  The flat ring sweeps out the
points of the plane `z = 0` of `ℝ³` whose distance from the origin lies between `1` and `2`, and
a framed link is a trivial framed knot exactly when it is the image of this set under an oriented
coordinate ball. -/
theorem isTrivialKnot_flat (o : Manifold.Orientation I M) :
    flatRing '' stripDomain =
        {p | p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} ∧
      ∀ T : FramedLink I M, IsTrivialKnot o T ↔
        ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧ (T : Set M) =
          φ '' {p | p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} :=
  ⟨image_flatRing_stripDomain, fun _ => isTrivialKnot_iff⟩

/-- A trivial framed knot is the union of the empty link with a trivial framed knot, in the
sense of the Kauffman bracket skein module. -/
theorem isTrivialKnot_iff_isTrivialUnion_empty [T2Space M] {o : Manifold.Orientation I M}
    {T : FramedLink I M} : IsTrivialKnot o T ↔ IsTrivialUnion o ∅ T :=
  isTrivialUnion_empty_iff.symm

/-- Every oriented coordinate ball contains a trivial framed knot: the image of the standard flat
annulus is a framed link. -/
theorem exists_isTrivialKnot [T2Space M] {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) :
    ∃ T : FramedLink I M, (T : Set M) = φ '' standardAnnulus ∧ IsTrivialKnot o T := by
  obtain ⟨T, hT, -⟩ := exists_isTrivialUnion_empty hφ
  exact ⟨T, hT, isTrivialKnot_iff.2 ⟨φ, hφ, hT⟩⟩

/-- The standard flat annulus is a trivial framed knot of `ℝ³`. -/
theorem exists_isTrivialKnot_standardAnnulus :
    ∃ T : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (T : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus ∧
        IsTrivialKnot (Manifold.Orientation.euclidean 3) T := by
  obtain ⟨T, hT, h⟩ := exists_isTrivialKnot isOrientedBall_id
  exact ⟨T, by rw [hT, image_id], h⟩

/-- A trivial framed knot is not empty; in particular the empty link is not a trivial framed
knot. -/
theorem IsTrivialKnot.nonempty [T2Space M] {o : Manifold.Orientation I M} {T : FramedLink I M}
    (h : IsTrivialKnot o T) : (T : Set M).Nonempty :=
  (isTrivialKnot_iff_isTrivialUnion_empty.1 h).nonempty

/-- The empty link is not a trivial framed knot. -/
theorem not_isTrivialKnot_empty [T2Space M] (o : Manifold.Orientation I M) :
    ¬IsTrivialKnot o (∅ : FramedLink I M) := fun h => by
  simpa using h.nonempty

/-- A trivial framed knot is connected: the flat annulus is the whole link. -/
theorem isConnected_of_isTrivialKnot {o : Manifold.Orientation I M} {T : FramedLink I M}
    (h : IsTrivialKnot o T) : IsConnected (T : Set M) := by
  obtain ⟨φ, hφ, hT⟩ := isTrivialKnot_iff.1 h
  rw [hT]
  exact isConnected_standardAnnulus.image _ hφ.1.continuous.continuousOn

/-- The union of a non-empty framed link with a trivial framed knot is not a trivial framed
knot: it is not connected. -/
theorem not_isTrivialKnot_of_isTrivialUnion [T2Space M] {o : Manifold.Orientation I M}
    {L L' : FramedLink I M} (h : IsTrivialUnion o L L') (hL : (L : Set M).Nonempty) :
    ¬IsTrivialKnot o L' := fun hT => by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  have hconn := (isConnected_of_isTrivialKnot hT).isPreconnected
  rw [isPreconnected_closed_iff] at hconn
  have hcl : IsClosed (φ '' standardAnnulus) :=
    (isCompact_standardAnnulus.image hφ.1.continuous).isClosed
  obtain ⟨y, -, hy0, hy1⟩ := hconn _ _ L.isClosed_coe hcl hL'.subset
    (by rw [hL']; exact hL.mono fun p hp => ⟨Or.inl hp, hp⟩)
    (by
      rw [hL']
      exact (isConnected_standardAnnulus.nonempty.image φ).mono fun p hp => ⟨Or.inr hp, hp⟩)
  exact Set.disjoint_left.1 hdisj (image_mono standardAnnulus_subset_standardBall hy1) hy0

/-- **The Kauffman bracket of the trivial framed knot.**  In the Kauffman bracket skein module
of an oriented manifold the class of a trivial framed knot is `-(A² + A⁻²)` times the class of
the empty link, over every commutative ring and at every unit `A`. -/
theorem IsTrivialKnot.skeinModule_mk_trivial [T2Space M] {o : Manifold.Orientation I M}
    {T : FramedLink I M}
    (h : IsTrivialKnot o T) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk o R A T =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A ∅) :=
  SkeinModule.mk_trivialUnion o R A (isTrivialKnot_iff_isTrivialUnion_empty.1 h)

end Predicates

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- Let `j : M → M'` be a smooth injective orientation-preserving map and `c` a family of bands
of `M'` disjoint from the range of `j`.  If four framed links of `M` form a Kauffman quadruple,
then four framed links of `M'` whose underlying sets are the images of the four links together
with `bandSet c` form a Kauffman quadruple. -/
theorem IsKauffmanQuadruple.of_image_union {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {Lp' Lm' L0' Li' : FramedLink I' M'}
    (hp : (Lp' : Set M') = j '' (Lp : Set M) ∪ bandSet c)
    (hm : (Lm' : Set M') = j '' (Lm : Set M) ∪ bandSet c)
    (h0 : (L0' : Set M') = j '' (L0 : Set M) ∪ bandSet c)
    (hi : (Li' : Set M') = j '' (Li : Set M) ∪ bandSet c) :
    IsKauffmanQuadruple o' Lp' Lm' L0' Li' := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hover, hunder⟩, ⟨n', b', hb', hLb', hover', hunder'⟩,
    e1, e2, e3, e4, e5, e6, e7⟩ := h
  refine ⟨j ∘ φ, hφ.comp hj hinj ho,
    ⟨n + m, Fin.append (fun i p => j (b i p)) c, (hb.comp_append hj hinj ho hc hdisj).1, ?_,
      hover.comp_append j c, hunder.comp_append j c⟩,
    ⟨n' + m, Fin.append (fun i p => j (b' i p)) c, (hb'.comp_append hj hinj ho hc hdisj).1, ?_,
      hover'.comp_append j c, hunder'.comp_append j c⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hLb, (hb.comp_append hj hinj ho hc hdisj).2]
  · rw [hm, hLb', (hb'.comp_append hj hinj ho hc hdisj).2]
  · rw [hp, image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [hm, image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [h0, image_comp, image_comp, image_union_inter_image hinj hdisj, e3]
  · rw [hi, image_comp, image_comp, image_union_inter_image hinj hdisj, e4]
  · rw [hp, hm, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e5]
  · rw [hp, h0, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e6]
  · rw [hp, hi, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e7]

/-- Let `j : M → M'` be a smooth injective orientation-preserving map and `c` a family of bands
of `M'` disjoint from the range of `j`.  If the framed link `L₁` of `M` is obtained from `L` by a
positive twist of the framing, then the same holds for framed links of `M'` whose underlying sets
are the images of `L` and `L₁` together with `bandSet c`. -/
theorem IsFramingTwist.of_image_union {L L₁ : FramedLink I M} (h : IsFramingTwist o L L₁)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {L' L₁' : FramedLink I' M'}
    (hL : (L' : Set M') = j '' (L : Set M) ∪ bandSet c)
    (hL₁ : (L₁' : Set M') = j '' (L₁ : Set M) ∪ bandSet c) : IsFramingTwist o' L' L₁' := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hflat⟩, e1, e2, e3⟩ := h
  refine ⟨j ∘ φ, hφ.comp hj hinj ho,
    ⟨n + m, Fin.append (fun i p => j (b i p)) c, (hb.comp_append hj hinj ho hc hdisj).1, ?_,
      hflat.comp_append j c⟩, ?_, ?_, ?_⟩
  · rw [hL, hLb, (hb.comp_append hj hinj ho hc hdisj).2]
  · rw [hL, image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [hL₁, image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [hL, hL₁, image_comp, image_union_diff_image hinj hdisj,
      image_union_diff_image hinj hdisj, e3]

end Embeddings

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Kauffman quadruples of `ℝ³` occur in every oriented 3-manifold.**  In a Hausdorff oriented
manifold of dimension three with an interior point, a Kauffman quadruple of `ℝ³` can be placed
beside any framed link `L`: there are a smooth injective orientation-preserving map `φ` of `ℝ³`
whose range misses `L`, and a Kauffman quadruple of the manifold whose four links are the images
of the four given links together with `L`. -/
theorem exists_isKauffmanQuadruple_image_union [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x)
    {Kp Km K0 Ki : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) Kp Km K0 Ki) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (Lp Lm L0 Li : FramedLink I M),
      Function.Injective φ ∧ Disjoint (Set.range φ) (L : Set M) ∧
      IsKauffmanQuadruple o Lp Lm L0 Li ∧
      (Lp : Set M) = φ '' (Kp : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) ∧
      (Lm : Set M) = φ '' (Km : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) ∧
      (L0 : Set M) = φ '' (K0 : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) ∧
      (Li : Set M) = φ '' (Ki : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) := by
  obtain ⟨φ, h1, h2, h3, -, h5⟩ :=
    exists_contMDiff_injective_preserves_disjoint o hE L hx Filter.univ_mem
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hdisj : Disjoint (Set.range φ) (bandSet b) := hLb ▸ h5
  obtain ⟨mp, cp, hcp, hp⟩ := Kp.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  obtain ⟨mm, cm, hcm, hm⟩ := Km.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  obtain ⟨m0, c0, hc0, h0⟩ := K0.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  obtain ⟨mi, ci, hci, hi⟩ := Ki.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  refine ⟨φ, ⟨_, mp, cp, hcp, hp⟩, ⟨_, mm, cm, hcm, hm⟩, ⟨_, m0, c0, hc0, h0⟩,
    ⟨_, mi, ci, hci, hi⟩, h2, h5, h.of_image_union h1 h2 h3 hb hdisj rfl rfl rfl rfl,
    ?_, ?_, ?_, ?_⟩
  · show φ '' (Kp : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]
  · show φ '' (Km : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]
  · show φ '' (K0 : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]
  · show φ '' (Ki : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]

/-- **Twists of the framing of `ℝ³` occur in every oriented 3-manifold.**  In a Hausdorff
oriented manifold of dimension three with an interior point, a positive twist of the framing of
`ℝ³` can be placed beside any framed link `L`: there are a smooth injective orientation-preserving
map `φ` of `ℝ³` whose range misses `L`, and two framed links of the manifold related by a positive
twist of the framing which are the images of the two given links together with `L`. -/
theorem exists_isFramingTwist_image_union [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x)
    {K K₁ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) K K₁) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (L' L₁' : FramedLink I M),
      Function.Injective φ ∧ Disjoint (Set.range φ) (L : Set M) ∧ IsFramingTwist o L' L₁' ∧
      (L' : Set M) = φ '' (K : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) ∧
      (L₁' : Set M) = φ '' (K₁ : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) := by
  obtain ⟨φ, h1, h2, h3, -, h5⟩ :=
    exists_contMDiff_injective_preserves_disjoint o hE L hx Filter.univ_mem
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hdisj : Disjoint (Set.range φ) (bandSet b) := hLb ▸ h5
  obtain ⟨m, c, hc, hK⟩ := K.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  obtain ⟨m₁, c₁, hc₁, hK₁⟩ := K₁.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  refine ⟨φ, ⟨_, m, c, hc, hK⟩, ⟨_, m₁, c₁, hc₁, hK₁⟩, h2, h5,
    h.of_image_union h1 h2 h3 hb hdisj rfl rfl, ?_, ?_⟩
  · show φ '' (K : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]
  · show φ '' (K₁ : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]

/-- **The relations of the Kauffman skein module are present in every oriented 3-manifold.**  A
Hausdorff oriented manifold of dimension three with an interior point has a Kauffman quadruple,
two framed links related by a positive twist of the framing, and a trivial framed knot. -/
theorem exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot [T2Space M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {x : M}
    (hx : I.IsInteriorPoint x) :
    (∃ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li) ∧
    (∃ L L' : FramedLink I M, IsFramingTwist o L L') ∧
    ∃ T : FramedLink I M, IsTrivialKnot o T := by
  obtain ⟨-, Lp, Lm, L0, Li, -, -, hq, -⟩ :=
    exists_isKauffmanQuadruple_image_union o hE ∅ hx isKauffmanQuadruple_hopf
  obtain ⟨K, K₁, -, -, hK⟩ := exists_isFramingTwist_torusChart
  obtain ⟨-, L, L', -, -, ht, -⟩ := exists_isFramingTwist_image_union o hE ∅ hx hK
  obtain ⟨φ, hφ, -⟩ := exists_isOrientedBall o hE hx Filter.univ_mem
  obtain ⟨T, -, hT⟩ := exists_isTrivialKnot hφ
  exact ⟨⟨Lp, Lm, L0, Li, hq⟩, ⟨L, L', ht⟩, T, hT⟩

/-- **The relations of the Kauffman skein module are present in the 3-sphere.**  For every
orientation of the unit sphere of `ℝ⁴`, the sphere has a Kauffman quadruple, two framed links
related by a positive twist of the framing, and a trivial framed knot. -/
theorem exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (∃ Lp Lm L0 Li : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsKauffmanQuadruple o Lp Lm L0 Li) ∧
    (∃ L L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsFramingTwist o L L') ∧
    ∃ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T :=
  exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot o finrank_euclideanSpace_fin
    (x := ⟨EuclideanSpace.single 0 1, by simp⟩) BoundarylessManifold.isInteriorPoint

end Existence

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A framed link with a point is not the empty link. -/
theorem FramedLink.ne_empty_of_nonempty [IsManifold I ∞ M] [T2Space M] {L : FramedLink I M}
    (h : (L : Set M).Nonempty) :
    L ≠ ∅ := by
  rintro rfl
  simp at h

namespace KauffmanLinkModule

open SkeinModule (classOf liftFree liftFree_single exists_classOf classOf_eq_of_isotopic)

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The Kauffman relators, with the isotopy classes written as classes of framed links. -/
theorem mem_kauffmanRelators {r : LinkClass I M →₀ R} :
    r ∈ kauffmanRelators o R a x ↔
      (∃ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li ∧
        r = Finsupp.single (classOf Lp) 1 + Finsupp.single (classOf Lm) 1 -
          (x : R) • (Finsupp.single (classOf L0) 1 + Finsupp.single (classOf Li) 1)) ∨
      ∃ L L' : FramedLink I M, IsFramingTwist o L L' ∧
        r = Finsupp.single (classOf L') 1 - (a : R) • Finsupp.single (classOf L) 1 :=
  Iff.rfl

/-- The quotient map onto the module of the skein and framing relations kills the Kauffman
relators. -/
theorem mkQ_eq_zero {r : LinkClass I M →₀ R} (hr : r ∈ kauffmanRelators o R a x) :
    (Submodule.span R (kauffmanRelators o R a x)).mkQ r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hr)

/-- Isotopic framed links have the same class in the module of the skein and framing
relations. -/
theorem mk_eq_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    mk o R a x L = mk o R a x L' :=
  congrArg (fun c => (Submodule.span R (kauffmanRelators o R a x)).mkQ (Finsupp.single c (1 : R)))
    (classOf_eq_of_isotopic h)

/-- The Kauffman skein relation in the module: `[L₊] + [L₋] = x ([L₀] + [L∞])` for a Kauffman
quadruple. -/
theorem mk_quadruple {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    mk o R a x Lp + mk o R a x Lm = (x : R) • (mk o R a x L0 + mk o R a x Li) := by
  have h0 := mkQ_eq_zero o R a x
    ((mem_kauffmanRelators o R a x).mpr (Or.inl ⟨Lp, Lm, L0, Li, h, rfl⟩))
  rw [map_sub, map_add, map_smul, map_add, sub_eq_zero] at h0
  exact h0

/-- The framing relation in the module: `[L⁽¹⁾] = a [L]` for a positive twist of the framing. -/
theorem mk_framingTwist {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    mk o R a x L' = (a : R) • mk o R a x L := by
  have h0 := mkQ_eq_zero o R a x
    ((mem_kauffmanRelators o R a x).mpr (Or.inr ⟨L, L', h, rfl⟩))
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The classes of framed links span the module of the skein and framing relations. -/
theorem span_range_mk : Submodule.span R (Set.range (mk o R a x)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (Submodule.span R (kauffmanRelators o R a x)) y
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | single c r =>
    obtain ⟨L, rfl⟩ := exists_classOf c
    have : (Submodule.span R (kauffmanRelators o R a x)).mkQ (Finsupp.single (classOf L) r) =
        r • mk o R a x L := by
      show _ = r • (Submodule.span R (kauffmanRelators o R a x)).mkQ (Finsupp.single (classOf L) 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- **Universal property of the module of the skein and framing relations.**  A function `f`
on framed links with values in an `R`-module which is constant on isotopy classes and satisfies
`f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple and `f L⁽¹⁾ = a • f L` for every
positive twist of the framing, is induced by exactly one linear map on that module. -/
theorem existsUnique_lift {N : Type*} [AddCommGroup N] [Module R N] (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L) :
    ∃! Φ : KauffmanLinkModule o R a x →ₗ[R] N, ∀ L, Φ (mk o R a x L) = f L := by
  have hs : ∀ L : FramedLink I M, liftFree R f hiso (Finsupp.single (classOf L) 1) = f L :=
    fun L => by rw [liftFree_single, one_smul]
  have hker : Submodule.span R (kauffmanRelators o R a x) ≤ LinearMap.ker (liftFree R f hiso) := by
    rw [Submodule.span_le]
    intro r hr
    rcases (mem_kauffmanRelators o R a x).mp hr with
      ⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul, map_add, hs, hs, hs,
        hs, hquad Lp Lm L0 Li h, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hs, hs, htwist L L' h, sub_self]
  refine ⟨(Submodule.span R (kauffmanRelators o R a x)).liftQ (liftFree R f hiso) hker, hs, ?_⟩
  intro Φ hΦ
  apply LinearMap.ext_on_range (span_range_mk o R a x)
  intro L
  rw [hΦ L]
  exact (hs L).symm

/-! ### The empty-link relations -/

/-- The empty-link relation holds modulo the submodule of these relations:
`x [T₁] = (a + a⁻¹ - x) [∅]` for a trivial framed knot `T₁`. -/
theorem mkQ_emptyLink [T2Space M] {T : FramedLink I M} (h : IsTrivialKnot o T) :
    (x : R) • (emptyLinkRelations o R a x).mkQ (mk o R a x T) =
      ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) •
        (emptyLinkRelations o R a x).mkQ (mk o R a x ∅) := by
  have h0 : (emptyLinkRelations o R a x).mkQ
      (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ - (x : R) • mk o R a x T) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨T, h, rfl⟩)
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at h0
  exact h0.symm

/-- **The value of the trivial framed knot.**  Modulo the empty-link relations, the class of a
trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times the class of the empty link. -/
theorem mkQ_trivialKnot [T2Space M] {T : FramedLink I M} (h : IsTrivialKnot o T) :
    (emptyLinkRelations o R a x).mkQ (mk o R a x T) =
      (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) •
        (emptyLinkRelations o R a x).mkQ (mk o R a x ∅) := by
  have h1 := congrArg (fun v => ((x⁻¹ : Rˣ) : R) • v) (mkQ_emptyLink o R a x h)
  simp only [smul_smul, Units.inv_mul, one_smul] at h1
  rw [h1, mul_comm]

/-- **Universal property of the quotient by the empty-link relations.**  A function `f` on
framed links with values in an `R`-module which is constant on isotopy classes and satisfies
`f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple, `f L⁽¹⁾ = a • f L` for every
positive twist of the framing and `x • f T₁ = (a + a⁻¹ - x) • f ∅` for every trivial framed
knot `T₁`, is induced by exactly one linear map on the quotient of the module of the skein and
framing relations by the empty-link relations: this quotient, the Kauffman skein module, is the
module given by the three families of relations. -/
theorem existsUnique_lift_emptyLinkRelations [T2Space M] {N : Type*}
    [AddCommGroup N] [Module R N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (hempty : ∀ T : FramedLink I M, IsTrivialKnot o T →
      (x : R) • f T = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • f ∅) :
    ∃! Φ : (KauffmanLinkModule o R a x ⧸ emptyLinkRelations o R a x) →ₗ[R] N,
      ∀ L, Φ ((emptyLinkRelations o R a x).mkQ (mk o R a x L)) = f L := by
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_lift o R a x f hiso hquad htwist
  have hker : emptyLinkRelations o R a x ≤ LinearMap.ker Ψ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨T, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hΨ, hΨ, hempty T h,
      sub_self]
  refine ⟨(emptyLinkRelations o R a x).liftQ Ψ hker, hΨ, ?_⟩
  intro Φ hΦ
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (emptyLinkRelations o R a x) y
  have hv : v ∈ Submodule.span R (Set.range (mk o R a x)) := by
    rw [span_range_mk]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨L, rfl⟩ := hv
    rw [hΦ L]
    exact (hΨ L).symm
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, map_add, hv, hw]
  | smul c v _ hv => rw [map_smul, map_smul, map_smul, hv]

/-- The empty-link relations lie among the relations `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing
a trivial component from every framed link `L`, as multiples of those for the empty link. -/
theorem emptyLinkRelations_le [T2Space M] :
    emptyLinkRelations o R a x ≤ trivialComponentRelations o R a x :=
  emptyLinkRelations_le_trivialComponentRelations o R a x

/-- **Universal property of the quotient by the relations removing a trivial component.**  A
function `f` on framed links with values in an `R`-module which is constant on isotopy classes
and satisfies `f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple,
`f L⁽¹⁾ = a • f L` for every positive twist of the framing and
`f (L ⊔ T₁) = ((a + a⁻¹) x⁻¹ - 1) • f L` for every union with a trivial framed knot, is induced
by exactly one linear map on the quotient of the module of the skein and framing relations by
the relations removing a trivial component from every framed link: this quotient is the module
given by these three relations. -/
theorem existsUnique_lift_trivialComponentRelations {N : Type*} [AddCommGroup N] [Module R N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • f L) :
    ∃! Φ : (KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x) →ₗ[R] N,
      ∀ L, Φ ((trivialComponentRelations o R a x).mkQ (mk o R a x L)) = f L :=
  existsUnique_linearMap_mkQ o R a x f hiso hquad htwist htriv

/-- **The augmentation at `a = x = 1`.**  For `a = x = 1` there is a linear functional on the
module of the skein and framing relations which takes the value `1` on the class of every framed
link; it vanishes on the empty-link relations, which read `T₁ = ∅` there. -/
theorem exists_augmentation [T2Space M] :
    ∃ ε : KauffmanLinkModule o R 1 1 →ₗ[R] R, (∀ L, ε (mk o R 1 1 L) = 1) ∧
      emptyLinkRelations o R 1 1 ≤ LinearMap.ker ε := by
  obtain ⟨ε, hε, -⟩ := existsUnique_lift o R 1 1 (fun _ : FramedLink I M => (1 : R))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
  refine ⟨ε, hε, Submodule.span_le.2 ?_⟩
  rintro r ⟨T, -, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hε, hε]
  simp

/-- For `a = x = 1` and a non-trivial ring, no framed link has class zero. -/
theorem mk_ne_zero [T2Space M] [Nontrivial R] (L : FramedLink I M) : mk o R 1 1 L ≠ 0 := by
  obtain ⟨ε, hε, -⟩ := exists_augmentation o R
  intro h
  have := hε L
  rw [h, map_zero] at this
  exact zero_ne_one this

open Classical in
/-- **The coefficient of the empty link.**  There is a linear functional on the module of the
skein and framing relations which takes the value `1` on the class of the empty link and `0` on
the class of every other framed link: neither relation involves the empty link.  When
`a + a⁻¹ = x`, so that the empty-link relations read `x T₁ = 0`, it vanishes on the empty-link
relations. -/
theorem exists_emptyCoefficient [T2Space M] :
    ∃ f : KauffmanLinkModule o R a x →ₗ[R] R,
      f (mk o R a x ∅) = 1 ∧ (∀ L : FramedLink I M, L ≠ ∅ → f (mk o R a x L) = 0) ∧
        ((a : R) + ((a⁻¹ : Rˣ) : R) = x → emptyLinkRelations o R a x ≤ LinearMap.ker f) := by
  obtain ⟨f, hf, -⟩ := existsUnique_lift o R a x
    (fun L : FramedLink I M => if L = ∅ then (1 : R) else 0)
    (fun L L' h => by simp only [h.eq_empty_iff])
    (fun Lp Lm L0 Li h => by
      obtain ⟨hp, hm, h0, hi⟩ := h.nonempty
      simp [FramedLink.ne_empty_of_nonempty hp, FramedLink.ne_empty_of_nonempty hm,
        FramedLink.ne_empty_of_nonempty h0, FramedLink.ne_empty_of_nonempty hi])
    (fun L L' h => by
      simp [FramedLink.ne_empty_of_nonempty h.nonempty.1,
        FramedLink.ne_empty_of_nonempty h.nonempty.2])
  refine ⟨f, by rw [hf, if_pos rfl], fun L hL => by rw [hf, if_neg hL], fun hax => ?_⟩
  refine Submodule.span_le.2 ?_
  rintro r ⟨T, h, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hf, hf, hax, sub_self,
    zero_smul, if_neg (FramedLink.ne_empty_of_nonempty h.nonempty), smul_zero, sub_zero]

/-- **The empty link is apart in the module of the skein and framing relations.**  Over a
non-trivial ring the class of the empty link is not zero, and the class of a trivial framed knot
is not a non-zero multiple of it: the value `(a + a⁻¹ - x) x⁻¹ ∅` of the trivial framed knot
holds only modulo the empty-link relations. -/
theorem mk_empty_ne_zero [T2Space M] [Nontrivial R] :
    mk o R a x (∅ : FramedLink I M) ≠ 0 ∧
      ∀ (T : FramedLink I M) (c : R), IsTrivialKnot o T → c ≠ 0 →
        mk o R a x T ≠ c • mk o R a x ∅ := by
  obtain ⟨f, hf, hf0, -⟩ := exists_emptyCoefficient o R a x
  refine ⟨fun h => ?_, fun T c hT hc h => ?_⟩
  · rw [h, map_zero] at hf
    exact zero_ne_one hf
  · have := congrArg f h
    rw [hf0 T (FramedLink.ne_empty_of_nonempty hT.nonempty), map_smul, hf, smul_eq_mul,
      mul_one] at this
    exact hc this.symm

/-- When `a + a⁻¹ = x` and the ring is non-trivial, the class of the empty link is not zero
modulo the empty-link relations, while the class of every trivial framed knot is zero there. -/
theorem mkQ_empty_ne_zero [T2Space M] [Nontrivial R]
    (hax : (a : R) + ((a⁻¹ : Rˣ) : R) = x) :
    (emptyLinkRelations o R a x).mkQ (mk o R a x (∅ : FramedLink I M)) ≠ 0 ∧
      ∀ T : FramedLink I M, IsTrivialKnot o T →
        (emptyLinkRelations o R a x).mkQ (mk o R a x T) = 0 := by
  obtain ⟨f, hf, -, hker⟩ := exists_emptyCoefficient o R a x
  refine ⟨fun h => ?_, fun T hT => ?_⟩
  · have h1 : mk o R a x (∅ : FramedLink I M) ∈ emptyLinkRelations o R a x :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    have h2 := hker hax h1
    rw [LinearMap.mem_ker, hf] at h2
    exact one_ne_zero h2
  · rw [mkQ_trivialKnot o R a x hT, hax, sub_self, zero_mul, zero_smul]

/-- For `a = x = 1` and a non-trivial ring, the class of a framed link does not lie in the
submodule of the empty-link relations: this submodule is not the whole module. -/
theorem mk_notMem_emptyLinkRelations [T2Space M] [Nontrivial R] (L : FramedLink I M) :
    mk o R 1 1 L ∉ emptyLinkRelations o R 1 1 := by
  obtain ⟨ε, hε, hker⟩ := exists_augmentation o R
  intro h
  have := hker h
  rw [LinearMap.mem_ker, hε] at this
  exact one_ne_zero this

/-- **An empty-link relation in `ℝ³`.**  For the standard flat annulus `T` of `ℝ³`, the element
`(a + a⁻¹ - x) [∅] - x [T]` lies in the submodule of the empty-link relations, and so does the
element `[T] - ((a + a⁻¹) x⁻¹ - 1) [∅]`, which is `-x⁻¹` times it. -/
theorem exists_mem_emptyLinkRelations_standardAnnulus :
    ∃ T : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (T : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus ∧
        ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk (Manifold.Orientation.euclidean 3) R a x ∅ -
            (x : R) • mk (Manifold.Orientation.euclidean 3) R a x T ∈
          emptyLinkRelations (Manifold.Orientation.euclidean 3) R a x ∧
        mk (Manifold.Orientation.euclidean 3) R a x T -
            (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
              mk (Manifold.Orientation.euclidean 3) R a x ∅ ∈
          emptyLinkRelations (Manifold.Orientation.euclidean 3) R a x := by
  obtain ⟨T, hT, h⟩ := exists_isTrivialKnot_standardAnnulus
  exact ⟨T, hT, Submodule.subset_span ⟨T, h, rfl⟩,
    mk_sub_smul_mk_empty_mem_emptyLinkRelations _ R a x h⟩

/-- **The relation removing a trivial component follows from the skein and framing relations**,
for a framed link with a flat strip.  In a Hausdorff oriented 3-manifold, a framed link `L` on
which a twist of the framing is possible is isotopic to a framed link `L₁` which has a union
`L₁'` with a trivial framed knot such that `[L₁'] = ((a + a⁻¹) x⁻¹ - 1) [L₁]` holds in the module
of the skein and framing relations itself, over every commutative ring and at all units `a`,
`x`: a curl with either strand on top is a twist of the framing, and the two smoothings of its
crossing are the link and the link with a trivial knot beside it.  Where the link does not
meet the component of the trivial knot, as for the empty link, the relation is not a
consequence. -/
theorem exists_isTrivialUnion_mk_eq_of_isFramingTwist [T2Space M] {L L₂ : FramedLink I M}
    (h : IsFramingTwist o L L₂) :
    ∃ L₁ L₁' : FramedLink I M, L₁.IsotopicB L ∧ IsTrivialUnion o L₁ L₁' ∧
      ∀ (S : Type*) [CommRing S] (b y : Sˣ), mk o S b y L₁' =
        (((b : S) + ((b⁻¹ : Sˣ) : S)) * ((y⁻¹ : Sˣ) : S) - 1) • mk o S b y L₁ :=
  exists_isTrivialUnion_mk_eq o h

/-! ### The relations in every oriented 3-manifold and in the 3-sphere -/

/-- **The skein and framing relations in the 3-sphere.**  For every orientation of the unit
sphere of `ℝ⁴`, every commutative ring and all units `a`, `x`, there are framed links in the
sphere with `[L₊] + [L₋] = x ([L₀] + [L∞])` for a Kauffman quadruple, and framed links with
`[L⁽¹⁾] = a [L]` for a positive twist of the framing, in the module of these two relations. -/
theorem exists_relations_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (∃ Lp Lm L0 Li : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsKauffmanQuadruple o Lp Lm L0 Li ∧
        mk o R a x Lp + mk o R a x Lm = (x : R) • (mk o R a x L0 + mk o R a x Li)) ∧
    ∃ L L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsFramingTwist o L L' ∧ mk o R a x L' = (a : R) • mk o R a x L := by
  obtain ⟨⟨Lp, Lm, L0, Li, hq⟩, ⟨L, L', ht⟩, -⟩ :=
    exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot_sphere o
  exact ⟨⟨Lp, Lm, L0, Li, hq, mk_quadruple o R a x hq⟩, L, L', ht, mk_framingTwist o R a x ht⟩

/-- **The trivial framed knot in the 3-sphere.**  For every orientation of the unit sphere of
`ℝ⁴`, every commutative ring and all units `a`, `x`, the sphere has a trivial framed knot, and
modulo the empty-link relations its class is `(a + a⁻¹ - x) x⁻¹` times the class of the empty
link. -/
theorem exists_isTrivialKnot_mkQ_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T ∧
        (emptyLinkRelations o R a x).mkQ (mk o R a x T) =
          (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) •
            (emptyLinkRelations o R a x).mkQ (mk o R a x ∅) := by
  obtain ⟨-, -, T, hT⟩ := exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot_sphere o
  exact ⟨T, hT, mkQ_trivialKnot o R a x hT⟩

end KauffmanLinkModule

/-! ### The Kauffman skein module -/

namespace KauffmanSkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The class of a framed link in the Kauffman skein module is the image of its class in the
module of the skein and framing relations. -/
theorem toReduced_eq_mkQ_mk [T2Space M] (L : FramedLink I M) :
    toReduced o R a x L = (KauffmanLinkModule.emptyLinkRelations o R a x).mkQ
      (KauffmanLinkModule.mk o R a x L) :=
  rfl

/-- Isotopic framed links have the same class in the Kauffman skein module. -/
theorem toReduced_isotopic [T2Space M] {L L' : FramedLink I M} (h : L.IsotopicB L') :
    toReduced o R a x L = toReduced o R a x L' :=
  congrArg (KauffmanLinkModule.emptyLinkRelations o R a x).mkQ
    (KauffmanLinkModule.mk_eq_of_isotopic o R a x h)

/-- **The Kauffman skein relation** in the Kauffman skein module: `[L₊] + [L₋] = x ([L₀] + [L∞])`
for a Kauffman quadruple. -/
theorem toReduced_skein [T2Space M] {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    toReduced o R a x Lp + toReduced o R a x Lm =
      (x : R) • (toReduced o R a x L0 + toReduced o R a x Li) := by
  have h0 := congrArg (KauffmanLinkModule.emptyLinkRelations o R a x).mkQ
    (KauffmanLinkModule.mk_quadruple o R a x h)
  rw [map_add, map_smul, map_add] at h0
  exact h0

/-- **The framing relation** in the Kauffman skein module: `[L⁽¹⁾] = a [L]` for a positive twist
of the framing. -/
theorem toReduced_twist [T2Space M] {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    toReduced o R a x L' = (a : R) • toReduced o R a x L := by
  have h0 := congrArg (KauffmanLinkModule.emptyLinkRelations o R a x).mkQ
    (KauffmanLinkModule.mk_framingTwist o R a x h)
  rw [map_smul] at h0
  exact h0

/-- **The empty-link relation** in the Kauffman skein module: `x [T₁] = (a + a⁻¹ - x) [∅]` for
a trivial framed knot `T₁`. -/
theorem toReduced_emptyLink [T2Space M] {T : FramedLink I M}
    (h : IsTrivialKnot o T) :
    (x : R) • toReduced o R a x T = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • toReduced o R a x ∅ :=
  KauffmanLinkModule.mkQ_emptyLink o R a x h

/-- **The value of the trivial framed knot**, as in the theorem of the source on the 3-sphere: in
the Kauffman skein module the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times the
class of the empty link. -/
theorem toReduced_trivial [T2Space M] {T : FramedLink I M}
    (h : IsTrivialKnot o T) :
    toReduced o R a x T =
      (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) • toReduced o R a x ∅ :=
  KauffmanLinkModule.mkQ_trivialKnot o R a x h

/-- **The relation removing a trivial component from the empty link** holds in the Kauffman
skein module: `[∅ ⊔ T₁] = ((a + a⁻¹) x⁻¹ - 1) [∅]`.  It is the empty-link relation divided by
`x`. -/
theorem toReduced_union_empty [T2Space M] {T : FramedLink I M}
    (h : IsTrivialUnion o ∅ T) :
    toReduced o R a x T =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • toReduced o R a x ∅ := by
  rw [toReduced_trivial o R a x (isTrivialKnot_iff_isTrivialUnion_empty.2 h), sub_mul,
    Units.mul_inv]

/-- The classes of framed links span the Kauffman skein module. -/
theorem span_toReduced [T2Space M] : Submodule.span R (Set.range (toReduced o R a x)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨v, rfl⟩ :=
    Submodule.mkQ_surjective (KauffmanLinkModule.emptyLinkRelations o R a x) y
  have hv : v ∈ Submodule.span R (Set.range (KauffmanLinkModule.mk o R a x)) := by
    rw [KauffmanLinkModule.span_range_mk]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨L, rfl⟩ := hv
    exact Submodule.subset_span ⟨L, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | smul c v _ hv =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hv

/-- **Universal property of the Kauffman skein module.**  A function `f` on framed links with
values in an `R`-module which is constant on isotopy classes and satisfies
`f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple, `f L⁽¹⁾ = a • f L` for every
positive twist of the framing and `x • f T₁ = (a + a⁻¹ - x) • f ∅` for every trivial framed
knot `T₁`, is induced by exactly one linear map on the Kauffman skein module: the module is
given by the three families of relations and by nothing else. -/
theorem existsUnique_linearMap [T2Space M] {N : Type*} [AddCommGroup N]
    [Module R N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (hempty : ∀ T : FramedLink I M, IsTrivialKnot o T →
      (x : R) • f T = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • f ∅) :
    ∃! Φ : KauffmanSkeinModule o R a x →ₗ[R] N, ∀ L, Φ (toReduced o R a x L) = f L :=
  KauffmanLinkModule.existsUnique_lift_emptyLinkRelations o R a x f hiso hquad htwist hempty

/-- **The three relations of the source give a linear map.**  A function `f` on framed links
with values in an `R`-module which is constant on isotopy classes and satisfies
`f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple, `f L⁽¹⁾ = a • f L` for every
positive twist of the framing and `f (L ⊔ T₁) = ((a + a⁻¹) x⁻¹ - 1) • f L` for every union with
a trivial framed knot, is induced by exactly one linear map on the Kauffman skein module: the
third condition for the empty link is the empty-link relation. -/
theorem existsUnique_linearMap_of_isTrivialUnion [T2Space M] {N : Type*}
    [AddCommGroup N] [Module R N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • f L) :
    ∃! Φ : KauffmanSkeinModule o R a x →ₗ[R] N, ∀ L, Φ (toReduced o R a x L) = f L :=
  existsUnique_linearMap o R a x f hiso hquad htwist fun T hT => by
    rw [htriv ∅ T (isTrivialKnot_iff_isTrivialUnion_empty.1 hT), smul_smul, mul_sub, mul_one,
      mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- For `a = x = 1` there is a linear functional on the Kauffman skein module which takes the
value `1` on the class of every framed link. -/
theorem exists_linearMap_toReduced_eq_one [T2Space M] :
    ∃ ε : KauffmanSkeinModule o R 1 1 →ₗ[R] R, ∀ L, ε (toReduced o R 1 1 L) = 1 := by
  obtain ⟨ε, hε, hker⟩ := KauffmanLinkModule.exists_augmentation o R
  exact ⟨(KauffmanLinkModule.emptyLinkRelations o R 1 1).liftQ ε hker, hε⟩

/-- For `a = x = 1` and a non-trivial ring, no framed link has class zero in the Kauffman skein
module. -/
theorem toReduced_ne_zero_of_one [T2Space M] [Nontrivial R] (L : FramedLink I M) : toReduced o R 1 1
    L ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_linearMap_toReduced_eq_one o R
  intro h
  have := hε L
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- When `a + a⁻¹ = x` and the ring is non-trivial, the class of the empty link is not zero in
the Kauffman skein module, while the class of every trivial framed knot is zero: the factor
`(a + a⁻¹ - x) x⁻¹` vanishes there. -/
theorem toReduced_empty_ne_zero_of_add_inv_eq [T2Space M] [Nontrivial R]
    (hax : (a : R) + ((a⁻¹ : Rˣ) : R) = x) :
    toReduced o R a x (∅ : FramedLink I M) ≠ 0 ∧
      ∀ T : FramedLink I M, IsTrivialKnot o T → toReduced o R a x T = 0 :=
  KauffmanLinkModule.mkQ_empty_ne_zero o R a x hax

/-- **The Kauffman bracket skein module is a specialisation of the Kauffman skein module.**  In
a Hausdorff oriented manifold, for a unit `A` with `x = A + A⁻¹`, there is a linear map from the
Kauffman skein module at `a = -A³` and `x` to the Kauffman bracket skein module
`Skein.SkeinModule` at `A` which sends the class of every framed link to its class there: in the
Kauffman bracket skein module `L₊ + L₋ = (A + A⁻¹) (L₀ + L∞)`, a positive twist of the framing
multiplies a class by `-A³`, and the trivial framed knot is `-A² - A⁻² = (a + a⁻¹ - x) x⁻¹`
times the empty link. -/
theorem exists_linearMap_skeinModule [T2Space M] (A : Rˣ)
    (hx : (x : R) = (A : R) + ((A⁻¹ : Rˣ) : R)) :
    ∃ f : KauffmanSkeinModule o R (-A ^ 3) x →ₗ[R] SkeinModule o R A,
      ∀ L, f (toReduced o R (-A ^ 3) x L) = SkeinModule.mk o R A L := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have ha : ((-A ^ 3 : Rˣ) : R) = -(A : R) ^ 3 := by simp
  have hai : (((-A ^ 3 : Rˣ)⁻¹ : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by simp
  obtain ⟨f, hf, -⟩ := existsUnique_linearMap o R (-A ^ 3) x
    (fun L => SkeinModule.mk o R A L)
    (fun L L' h => SkeinModule.mk_eq_of_isotopic o R A h)
    (fun Lp Lm L0 Li h => by
      obtain ⟨h1, h2⟩ := h.skeinModule_mk R A
      rw [h1, h2, hx]
      module)
    (fun L L' h => by
      rw [SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o R A h, ha]
      module)
    (fun T h => by
      have key : -(A : R) ^ 3 + -((A⁻¹ : Rˣ) : R) ^ 3 - ((A : R) + ((A⁻¹ : Rˣ) : R)) =
          -(((A : R) + ((A⁻¹ : Rˣ) : R)) *
            ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) := by
        linear_combination ((A : R) + ((A⁻¹ : Rˣ) : R)) * hA
      rw [h.skeinModule_mk_trivial R A, ha, hai, hx, key, smul_neg, smul_smul, neg_smul])
  exact ⟨f, hf⟩

/-! ### The relations removing a trivial component -/

/-- The element `[L ⊔ T₁] - ((a + a⁻¹) x⁻¹ - 1) [L]` of a union with a trivial framed knot lies
in the submodule of the relations removing a trivial component, so that modulo this submodule
`[L ⊔ T₁] = ((a + a⁻¹) x⁻¹ - 1) [L]`. -/
theorem mkQ_union [T2Space M] {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    (trivialComponentRelations o R a x).mkQ (toReduced o R a x L') =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        (trivialComponentRelations o R a x).mkQ (toReduced o R a x L) := by
  have h0 : (trivialComponentRelations o R a x).mkQ (toReduced o R a x L' -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • toReduced o R a x L) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨L, L', h, rfl⟩)
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The relations removing a trivial component in the Kauffman skein module are the image of the
relations removing a trivial component in the module of the skein and framing relations. -/
theorem trivialComponentRelations_eq_map_mkQ [T2Space M] :
    trivialComponentRelations o R a x =
      (KauffmanLinkModule.trivialComponentRelations o R a x).map
        (KauffmanLinkModule.emptyLinkRelations o R a x).mkQ :=
  trivialComponentRelations_eq_map o R a x

/-- **Every framed link has a trivial component to remove.**  In a Hausdorff oriented manifold of
dimension three with an interior point, every framed link `L` has a union `L'` with a trivial
framed knot, and `[L'] = ((a + a⁻¹) x⁻¹ - 1) [L]` modulo the relations removing a trivial
component. -/
theorem exists_isTrivialUnion_mkQ [T2Space M] (hE : Module.finrank ℝ E = 3) (L : FramedLink I M)
    {p : M} (hp : I.IsInteriorPoint p) :
    ∃ L' : FramedLink I M, IsTrivialUnion o L L' ∧
      (trivialComponentRelations o R a x).mkQ (toReduced o R a x L') =
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
          (trivialComponentRelations o R a x).mkQ (toReduced o R a x L) := by
  obtain ⟨L', h⟩ := exists_isTrivialUnion o hE L hp
  exact ⟨L', h, mkQ_union o R a x h⟩

/-- **The relations removing a trivial component vanish exactly when a trivial component can be
removed.**  The submodule of the relations removing a trivial component is zero if and only if
`[L ⊔ T₁] = ((a + a⁻¹) x⁻¹ - 1) [L]` holds in the Kauffman skein module for every union of a
framed link `L` with a trivial framed knot. -/
theorem trivialComponentRelations_eq_bot_iff_forall [T2Space M] :
    trivialComponentRelations o R a x = ⊥ ↔
      ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
        toReduced o R a x L' =
          (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • toReduced o R a x L := by
  constructor
  · intro h0 L L' h
    exact toReduced_of_isTrivialUnion o R a x h0 h
  · intro h
    rw [eq_bot_iff]
    refine Submodule.span_le.2 ?_
    rintro r ⟨L, L', hL, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot, h L L' hL, sub_self]

/-- **The quotient by the relations removing a trivial component is the module of the three
relations** `L₊ + L₋ = x (L₀ + L∞)`, `L⁽¹⁾ = a L` and `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L`, the
last for every framed link `L`, the empty link included.  A function `f` on framed links with
values in an `R`-module which is constant on isotopy classes and satisfies
`f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple, `f L⁽¹⁾ = a • f L` for every
positive twist of the framing and `f (L ⊔ T₁) = ((a + a⁻¹) x⁻¹ - 1) • f L` for every union with
a trivial framed knot, is induced by exactly one linear map on the quotient of the Kauffman
skein module by the relations removing a trivial component; the empty-link relation is the case
of the empty link. -/
theorem existsUnique_linearMap_trivialComponentRelations [T2Space M] {N : Type*} [AddCommGroup N]
    [Module R N] (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • f L) :
    ∃! Φ : (KauffmanSkeinModule o R a x ⧸ trivialComponentRelations o R a x) →ₗ[R] N,
      ∀ L, Φ ((trivialComponentRelations o R a x).mkQ (toReduced o R a x L)) = f L := by
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_linearMap_of_isTrivialUnion o R a x f hiso hquad htwist htriv
  have hker : trivialComponentRelations o R a x ≤ LinearMap.ker Ψ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨L, L', h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hΨ, hΨ, htriv L L' h, sub_self]
  refine ⟨(trivialComponentRelations o R a x).liftQ Ψ hker, hΨ, ?_⟩
  intro Φ hΦ
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (trivialComponentRelations o R a x) y
  have hv : v ∈ Submodule.span R (Set.range (toReduced o R a x)) := by
    rw [span_toReduced]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨L, rfl⟩ := hv
    rw [hΦ L]
    exact (hΨ L).symm
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, map_add, hv, hw]
  | smul c v _ hv => rw [map_smul, map_smul, map_smul, hv]

/-- For `a = x = 1` and a non-trivial ring, the class of a framed link does not lie in the
submodule of the relations removing a trivial component, whose factor is `1` there: this
submodule is not the whole module. -/
theorem toReduced_notMem_trivialComponentRelations [T2Space M] [Nontrivial R] (L : FramedLink I M) :
    toReduced o R 1 1 L ∉ trivialComponentRelations o R 1 1 := by
  obtain ⟨ε, hε⟩ := exists_linearMap_toReduced_eq_one o R
  have hker : trivialComponentRelations o R 1 1 ≤ LinearMap.ker ε := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨L₁, L₂, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hε, hε]
    simp
  intro h
  have := hker h
  rw [LinearMap.mem_ker, hε] at this
  exact one_ne_zero this

/-- **The free loop relation is a new relation in a manifold in two pieces.**  In the disjoint
union of two copies of `ℝ³`, at `a = x = 1`, where its constant is `1`, the difference of the
classes of a knot in one copy and of its union with a trivial knot in the other copy is a nonzero
element of the submodule of the free loop relations: unlike in `ℝ³` and in the 3-sphere, this
submodule is not zero, and the skein, framing and empty-link relations do not imply the free
loop relation. -/
theorem trivialComponentRelations_ne_bot_sum [Nontrivial R] :
    trivialComponentRelations
      ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)) R 1 1 ≠ ⊥ := by
  obtain ⟨L, L', -, -, h, hne⟩ := SplitUnion.exists_isTrivialUnion_toReduced_ne R
  intro hbot
  have h0 := (trivialComponentRelations_eq_bot_iff_forall _ R 1 1).1 hbot L L' h
  exact hne (by simpa using h0)

end KauffmanSkeinModule

end Module

section Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open Classical in
/-- **The Kauffman polynomial at `a = x = 1`.**  The function which is `1` on every non-empty
framed link, and `0` on the empty link, is the Kauffman polynomial at `a = x = 1`. -/
theorem isKauffmanPolynomial_one [T2Space M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] :
    IsKauffmanPolynomial o (1 : Rˣ) 1 fun L : FramedLink I M => if L = ∅ then (0 : R) else 1 := by
  refine ⟨fun L L' h => by simp only [h.eq_empty_iff], fun T hT => ?_, fun L L' h => ?_,
    fun Lp Lm L0 Li h => ?_⟩
  · beta_reduce
    rw [if_neg (FramedLink.ne_empty_of_nonempty hT.nonempty)]
  · simp [FramedLink.ne_empty_of_nonempty h.nonempty.1,
      FramedLink.ne_empty_of_nonempty h.nonempty.2]
  · obtain ⟨hp, hm, h0, hi⟩ := h.nonempty
    simp [FramedLink.ne_empty_of_nonempty hp, FramedLink.ne_empty_of_nonempty hm,
      FramedLink.ne_empty_of_nonempty h0, FramedLink.ne_empty_of_nonempty hi]

/-- The zero function is not a Kauffman polynomial of `ℝ³`: a Kauffman polynomial takes the
value `1` on the standard flat annulus. -/
theorem not_isKauffmanPolynomial_zero (R : Type*) [CommRing R] [Nontrivial R] (a x : Rˣ) :
    ¬IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x
      fun _ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) => (0 : R) := by
  rintro ⟨-, h, -⟩
  obtain ⟨T, -, hT⟩ := exists_isTrivialKnot_standardAnnulus
  exact zero_ne_one (h T hT)

open Classical in
/-- **From the skein and framing relations to the Kauffman polynomial.**  A linear functional
on the module of the skein and framing relations which takes the value `1` on the classes of the
trivial framed knots gives the Kauffman polynomial: its value on the class of a non-empty framed
link. -/
theorem isKauffmanPolynomial_of_linearMap [T2Space M]
    (o : Manifold.Orientation I M) {R : Type*} [CommRing R]
    (a x : Rˣ) (Φ : KauffmanLinkModule o R a x →ₗ[R] R)
    (hΦ : ∀ T : FramedLink I M, IsTrivialKnot o T → Φ (KauffmanLinkModule.mk o R a x T) = 1) :
    IsKauffmanPolynomial o a x fun L : FramedLink I M =>
      if L = ∅ then 0 else Φ (KauffmanLinkModule.mk o R a x L) := by
  refine ⟨fun L L' h => ?_, fun T hT => ?_, fun L L' h => ?_, fun Lp Lm L0 Li h => ?_⟩
  · simp only [h.eq_empty_iff, KauffmanLinkModule.mk_eq_of_isotopic o R a x h]
  · beta_reduce
    rw [if_neg (FramedLink.ne_empty_of_nonempty hT.nonempty), hΦ T hT]
  · beta_reduce
    rw [if_neg (FramedLink.ne_empty_of_nonempty h.nonempty.1),
      if_neg (FramedLink.ne_empty_of_nonempty h.nonempty.2),
      KauffmanLinkModule.mk_framingTwist o R a x h, map_smul, smul_eq_mul]
  · obtain ⟨hp, hm, h0, hi⟩ := h.nonempty
    beta_reduce
    rw [if_neg (FramedLink.ne_empty_of_nonempty hp), if_neg (FramedLink.ne_empty_of_nonempty hm),
      if_neg (FramedLink.ne_empty_of_nonempty h0), if_neg (FramedLink.ne_empty_of_nonempty hi),
      ← map_add, KauffmanLinkModule.mk_quadruple o R a x h, map_smul, smul_eq_mul, map_add]

/-- A ring homomorphism carries a Kauffman polynomial to a Kauffman polynomial, at the images
of the two units. -/
theorem IsKauffmanPolynomial.map {o : Manifold.Orientation I M} {R S : Type*} [CommRing R]
    [CommRing S] {a x : Rˣ} {F : FramedLink I M → R} (h : IsKauffmanPolynomial o a x F)
    (f : R →+* S) :
    IsKauffmanPolynomial o (Units.map (f : R →* S) a) (Units.map (f : R →* S) x)
      fun L => f (F L) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun L L' hL => congrArg f (h1 L L' hL), fun T hT => ?_, fun L L' hL => ?_,
    fun Lp Lm L0 Li hL => ?_⟩
  · beta_reduce
    rw [h2 T hT, map_one]
  · beta_reduce
    rw [h3 L L' hL, map_mul]
    rfl
  · beta_reduce
    rw [← map_add, h4 Lp Lm L0 Li hL, map_mul, map_add]
    rfl

open Classical in
/-- **The empty link is not constrained.**  Changing the value of a Kauffman polynomial on the
empty link gives a Kauffman polynomial again: no rule involves the empty link. -/
theorem IsKauffmanPolynomial.update_empty [T2Space M]
    {o : Manifold.Orientation I M} {R : Type*} [CommRing R]
    {a x : Rˣ} {F : FramedLink I M → R} (h : IsKauffmanPolynomial o a x F) (c : R) :
    IsKauffmanPolynomial o a x (Function.update F ∅ c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hne : ∀ L : FramedLink I M, L ≠ ∅ → Function.update F ∅ c L = F L := fun L hL =>
    Function.update_of_ne hL c F
  refine ⟨fun L L' hL => ?_, fun T hT => ?_, fun L L' hL => ?_, fun Lp Lm L0 Li hL => ?_⟩
  · by_cases hE : L = ∅
    · rw [hE, (hL.eq_empty_iff.1 hE)]
    · rw [hne L hE, hne L' fun hE' => hE (hL.eq_empty_iff.2 hE'), h1 L L' hL]
  · rw [hne T (FramedLink.ne_empty_of_nonempty hT.nonempty), h2 T hT]
  · rw [hne L (FramedLink.ne_empty_of_nonempty hL.nonempty.1),
      hne L' (FramedLink.ne_empty_of_nonempty hL.nonempty.2), h3 L L' hL]
  · obtain ⟨hp, hm, h0, hi⟩ := hL.nonempty
    rw [hne Lp (FramedLink.ne_empty_of_nonempty hp), hne Lm (FramedLink.ne_empty_of_nonempty hm),
      hne L0 (FramedLink.ne_empty_of_nonempty h0), hne Li (FramedLink.ne_empty_of_nonempty hi),
      h4 Lp Lm L0 Li hL]

end Polynomial

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Kauffman quadruples exist only in manifolds of dimension three. -/
theorem IsKauffmanQuadruple.finrank_eq_three {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  obtain ⟨B, -, -⟩ := hφ.2.1 0
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
  rw [← h1, finrank_euclideanSpace_fin]

/-- Twists of the framing exist only in manifolds of dimension three. -/
theorem IsFramingTwist.finrank_eq_three {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsFramingTwist o L L') : Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  obtain ⟨B, -, -⟩ := hφ.2.1 0
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
  rw [← h1, finrank_euclideanSpace_fin]

/-- Trivial framed knots exist only in manifolds of dimension three. -/
theorem IsTrivialKnot.finrank_eq_three {o : Manifold.Orientation I M} {T : FramedLink I M}
    (h : IsTrivialKnot o T) : Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  obtain ⟨B, -, -⟩ := hφ.2.1 0
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
  rw [← h1, finrank_euclideanSpace_fin]

/-- **Outside dimension three the Kauffman skein module has no relations.**  If the dimension of
the manifold `M` is not three, the Kauffman skein module is the free module on the isotopy
classes of framed links: there is a linear isomorphism from it onto that free module which sends
the class of each framed link to the basis element of its isotopy class.  The source defines the
module for 3-manifolds only. -/
theorem KauffmanSkeinModule.exists_linearEquiv_finsupp_of_finrank_ne [T2Space M]
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)
    (hE : Module.finrank ℝ E ≠ 3) :
    ∃ e : KauffmanSkeinModule o R a x ≃ₗ[R] (LinkClass I M →₀ R),
      ∀ L : FramedLink I M,
        e (kauffmanSkeinModule.toReduced o R a x L) =
          Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1 := by
  have h1 : Submodule.span R (kauffmanRelators o R a x) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro r (⟨Lp, Lm, L0, Li, h, -⟩ | ⟨L, L', h, -⟩)
    · exact absurd h.finrank_eq_three hE
    · exact absurd h.finrank_eq_three hE
  have h2 : KauffmanLinkModule.emptyLinkRelations o R a x = ⊥ := by
    rw [KauffmanLinkModule.emptyLinkRelations, Submodule.span_eq_bot]
    rintro r ⟨T, hT, -⟩
    exact absurd hT.finrank_eq_three hE
  exact ⟨(Submodule.quotEquivOfEqBot _ h2).trans (Submodule.quotEquivOfEqBot _ h1),
    fun L => rfl⟩

end Dimension

section SourceValue

namespace KauffmanSkeinModule

/-- **The Kauffman skein module of `ℝ³` is free of rank one.**  For every commutative ring `R`
and units `a`, `x`, the Kauffman skein module of `ℝ³` is free of rank one on the class of the
empty link, and the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times the class of the
empty link. -/
theorem free_euclidean (R : Type*) [CommRing R] (a x : Rˣ) :
    (∃ b : Module.Basis (Fin 1) R (KauffmanSkeinModule (Manifold.Orientation.euclidean 3) R a x),
      b 0 = toReduced (Manifold.Orientation.euclidean 3) R a x ∅) ∧
    ∀ T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
        toReduced (Manifold.Orientation.euclidean 3) R a x T =
          (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) •
            toReduced (Manifold.Orientation.euclidean 3) R a x ∅ := by
  obtain ⟨-, h1, h2, -⟩ := kauffman_euclidean (R := R) a x
  exact ⟨h1, h2⟩

/-- **A framed link of `ℝ³` is its Kauffman polynomial times the trivial framed knot.**  For
every commutative ring `R` and units `a`, `x` there is a Kauffman polynomial `F`, multiplied by
`(a + a⁻¹) x⁻¹ - 1` when a trivial framed knot is added to a nonempty link, such that in the
Kauffman skein module of `ℝ³` the class of every nonempty framed link `L` is `F L` times the
class of a trivial framed knot. -/
theorem exists_isKauffmanPolynomial_toReduced_euclidean (R : Type*) [CommRing R] (a x : Rˣ) :
    ∃ F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → R,
      IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F ∧
      (∀ L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L ≠ ∅ →
        IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
          F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L) ∧
      ∀ L T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L ≠ ∅ →
        IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
          toReduced (Manifold.Orientation.euclidean 3) R a x L =
            F L • toReduced (Manifold.Orientation.euclidean 3) R a x T :=
  (kauffman_euclidean (R := R) a x).2.2.2

/-- **In `ℝ³` a trivial component comes off every framed link.**  In the Kauffman skein module
of `ℝ³` the relations removing a trivial component vanish, for every commutative ring and all
units `a`, `x`: the class of the union of a framed link `L`, empty or not, with a trivial framed
knot is `(a + a⁻¹) x⁻¹ - 1` times the class of `L`.  So there the Kauffman skein module is the
module of the three relations `L₊ + L₋ = x (L₀ + L∞)`, `L⁽¹⁾ = a L` and
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L`. -/
theorem trivialComponentRelations_euclidean (R : Type*) [CommRing R] (a x : Rˣ) :
    trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x = ⊥ ∧
      ∀ L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
          toReduced (Manifold.Orientation.euclidean 3) R a x L' =
            (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
              toReduced (Manifold.Orientation.euclidean 3) R a x L :=
  ⟨trivialComponentRelations_eq_bot_euclidean a x, fun _ _ h =>
    toReduced_of_isTrivialUnion _ R a x (trivialComponentRelations_eq_bot_euclidean a x) h⟩

/-- **The value of the source: the Kauffman skein module of the 3-sphere is `R`.**  For every
commutative ring `R`, units `a`, `x` and every orientation of the 3-sphere, the Kauffman skein
module is free of rank one on the class of the empty link, and the class of a trivial framed
knot is `(a + a⁻¹ - x) x⁻¹` times the class of the empty link. -/
theorem free_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ) :
    (∃ b : Module.Basis (Fin 1) R (KauffmanSkeinModule o R a x), b 0 = toReduced o R a x ∅) ∧
    ∀ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T →
        toReduced o R a x T =
          (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) • toReduced o R a x ∅ := by
  obtain ⟨-, h1, h2, -⟩ := kauffman_sphere (R := R) a x o
  exact ⟨h1, h2⟩

/-- **A framed link of the 3-sphere is its Kauffman polynomial times the trivial framed knot**,
the formula `L = F_L T₁` of the source.  For every commutative ring `R`, units `a`, `x` and
every orientation of the 3-sphere there is a Kauffman polynomial `F`, multiplied by
`(a + a⁻¹) x⁻¹ - 1` when a trivial framed knot is added to a nonempty link, such that in the
Kauffman skein module the class of every nonempty framed link `L` is `F L` times the class of a
trivial framed knot. -/
theorem exists_isKauffmanPolynomial_toReduced_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ) :
    ∃ F : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R,
      IsKauffmanPolynomial o a x F ∧
      (∀ L L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L ≠ ∅ →
        IsTrivialUnion o L L' →
          F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L) ∧
      ∀ L T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L ≠ ∅ →
        IsTrivialKnot o T → toReduced o R a x L = F L • toReduced o R a x T :=
  (kauffman_sphere (R := R) a x o).2.2.2

/-- **In the 3-sphere a trivial component comes off every framed link.**  In the Kauffman skein
module of the 3-sphere the relations removing a trivial component vanish, for every
orientation, every commutative ring and all units `a`, `x`: the class of the union of a framed
link `L`, empty or not, with a trivial framed knot is `(a + a⁻¹) x⁻¹ - 1` times the class of
`L`.  So the Kauffman skein module of the 3-sphere is the module of the three relations
`L₊ + L₋ = x (L₀ + L∞)`, `L⁽¹⁾ = a L` and `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L`. -/
theorem trivialComponentRelations_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ) :
    trivialComponentRelations o R a x = ⊥ ∧
      ∀ L L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsTrivialUnion o L L' →
          toReduced o R a x L' =
            (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • toReduced o R a x L :=
  ⟨trivialComponentRelations_eq_bot_sphere a x o, fun _ _ h =>
    toReduced_of_isTrivialUnion o R a x (trivialComponentRelations_eq_bot_sphere a x o) h⟩

/-- **The formula of the source**, `L = ((a + a⁻¹ - x) / x) F_L ∅`: in the Kauffman skein module
of the 3-sphere the class of every nonempty framed link `L` is `(a + a⁻¹ - x) x⁻¹ F L` times the
class of the empty link, for a Kauffman polynomial `F`. -/
theorem exists_toReduced_eq_smul_empty_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ) :
    ∃ F : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R,
      IsKauffmanPolynomial o a x F ∧
      ∀ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L ≠ ∅ →
        toReduced o R a x L =
          ((((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) * F L) •
            toReduced o R a x ∅ := by
  obtain ⟨-, h2⟩ := free_sphere o R a x
  obtain ⟨F, hF, -, h3⟩ := exists_isKauffmanPolynomial_toReduced_sphere o R a x
  obtain ⟨T, hT⟩ : ∃ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T :=
    (exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot_sphere o).2.2
  refine ⟨F, hF, fun L hL => ?_⟩
  rw [h3 L T hL hT, h2 T hT, smul_smul, mul_comm]

/-- **The ring of the source.**  In the ring `ℤ[a^{±1}][x^{±1}]` of Laurent polynomials in `x`
over the Laurent polynomials in `a` the two variables are units, and at these units the Kauffman
skein module of the 3-sphere is the module `S_{3,∞}(S³)` of the source: it is free of rank one
on the class of the empty link, and the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹`
times that class. -/
theorem exists_units_free_sphere_laurent
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ,
      (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
        LaurentPolynomial.C (LaurentPolynomial.T 1) ∧
      (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1 ∧
      (∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
          (KauffmanSkeinModule o (LaurentPolynomial (LaurentPolynomial ℤ)) a x),
        b 0 = toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x ∅) ∧
      ∀ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsTrivialKnot o T →
          toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x T =
            (((a : LaurentPolynomial (LaurentPolynomial ℤ)) + ((a⁻¹ : _ˣ) : _) - (x : _)) *
                ((x⁻¹ : _ˣ) : LaurentPolynomial (LaurentPolynomial ℤ))) •
              toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x ∅ :=
  ⟨Units.map (LaurentPolynomial.C : LaurentPolynomial ℤ →+*
      LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit,
    (LaurentPolynomial.isUnit_T 1).unit, rfl, rfl, free_sphere o _ _ _⟩

end KauffmanSkeinModule

namespace KauffmanLinkModule

/-- **The two relations alone remove a trivial component from a nonempty link.**  In the
module of the skein and framing relations of `ℝ³`, which has no relation beyond these two, the
class of the union of a nonempty framed link `L` with a trivial framed knot is
`(a + a⁻¹) x⁻¹ - 1` times the class of `L`, for every commutative ring and all units `a`,
`x`. -/
theorem mk_trivialUnion_euclidean (R : Type*) [CommRing R] (a x : Rˣ)
    {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))).Nonempty)
    (h : IsTrivialUnion (Manifold.Orientation.euclidean 3) L L') :
    mk (Manifold.Orientation.euclidean 3) R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        mk (Manifold.Orientation.euclidean 3) R a x L :=
  KauffmanSphere.mk_trivialUnion_of_nonempty a x hL h

/-- **The empty-link relations amount to the one relation of the source.**  In the module of
the skein and framing relations of `ℝ³` the submodule of the empty-link relations is spanned by
the single element `(a + a⁻¹ - x) ∅ - x T₁`, for every trivial framed knot `T₁`: dividing by it
imposes `T₁ = ((a + a⁻¹ - x) / x) ∅` and nothing else. -/
theorem emptyLinkRelations_span_euclidean (R : Type*) [CommRing R] (a x : Rˣ)
    {T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    emptyLinkRelations (Manifold.Orientation.euclidean 3) R a x =
      Submodule.span R
        {((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk (Manifold.Orientation.euclidean 3) R a x ∅ -
          (x : R) • mk (Manifold.Orientation.euclidean 3) R a x T} :=
  emptyLinkRelations_eq_span_euclidean a x hT

/-- **The module of the two relations of `ℝ³` is free of rank two**, on the classes of the empty
link and of a trivial framed knot, for every commutative ring and all units `a`, `x`.  So the
relation `T₁ = ((a + a⁻¹ - x) / x) ∅` of the theorem of the source does not follow from the
Kauffman relation and the framing relation. -/
theorem exists_basis_euclidean (R : Type*) [CommRing R] (a x : Rˣ)
    {T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    ∃ b : Module.Basis (Fin 2) R (KauffmanLinkModule (Manifold.Orientation.euclidean 3) R a x),
      b 0 = mk (Manifold.Orientation.euclidean 3) R a x ∅ ∧
        b 1 = mk (Manifold.Orientation.euclidean 3) R a x T := by
  rw [KauffmanSphere.mk_eq_mk_annulusLink_one_of_isTrivialKnot a x hT]
  exact KauffmanSphere.exists_basis_mk_empty_mk_annulusLink_one a x

/-- **The empty-link relations are not zero.**  Over a nontrivial ring the submodule of the
empty-link relations of the module of the skein and framing relations of `ℝ³` is not zero: the
empty-link relation is a new relation. -/
theorem emptyLinkRelations_ne_bot_euclidean (R : Type*) [CommRing R] [Nontrivial R]
    (a x : Rˣ) : emptyLinkRelations (Manifold.Orientation.euclidean 3) R a x ≠ ⊥ := by
  obtain ⟨T, -, hT⟩ := exists_isTrivialKnot_standardAnnulus
  obtain ⟨b, hb0, hb1⟩ := exists_basis_euclidean R a x hT
  rw [emptyLinkRelations_span_euclidean R a x hT, Ne, Submodule.span_singleton_eq_bot,
    ← hb0, ← hb1]
  intro h
  have h1 := congrArg (fun v => b.repr v 1) h
  simp at h1

/-- **In the 3-sphere the two relations alone remove a trivial component from a nonempty
link.**  In the module of the skein and framing relations of the 3-sphere, which has no relation
beyond these two, the class of the union of a nonempty framed link `L` with a trivial framed
knot is `(a + a⁻¹) x⁻¹ - 1` times the class of `L`, for every orientation, every commutative
ring and all units `a`, `x`. -/
theorem mk_trivialUnion_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ)
    {L L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty)
    (h : IsTrivialUnion o L L') :
    mk o R a x L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x L :=
  mk_trivialUnion_of_nonempty_sphere a x hL h

/-- **The module of the two relations of the 3-sphere is free of rank two**, on the classes of
the empty link and of a trivial framed knot `T₁`, and its submodule of the empty-link relations
is spanned by the single element `(a + a⁻¹ - x) ∅ - x T₁`, for every orientation, every
commutative ring and all units `a`, `x`.  So the relation `T₁ = ((a + a⁻¹ - x) / x) ∅` of the
theorem of the source does not follow from the Kauffman relation and the framing relation, and
dividing by the empty-link relations imposes this relation and nothing else. -/
theorem exists_basis_threeSphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ)
    {T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : IsTrivialKnot o T) :
    (∃ b : Module.Basis (Fin 2) R (KauffmanLinkModule o R a x),
      b 0 = mk o R a x ∅ ∧ b 1 = mk o R a x T) ∧
    emptyLinkRelations o R a x =
      Submodule.span R {((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ -
        (x : R) • mk o R a x T} :=
  ⟨exists_basis_sphere a x hT, emptyLinkRelations_eq_span_sphere a x hT⟩

/-- **In the 3-sphere the empty-link relations are not zero.**  Over a nontrivial ring the
submodule of the empty-link relations of the module of the skein and framing relations of the
3-sphere is not zero: the empty-link relation is a new relation. -/
theorem emptyLinkRelations_ne_bot_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] [Nontrivial R] (a x : Rˣ) :
    emptyLinkRelations o R a x ≠ ⊥ := by
  obtain ⟨T, hT⟩ : ∃ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T :=
    (exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot_sphere o).2.2
  obtain ⟨⟨b, hb0, hb1⟩, hspan⟩ := exists_basis_threeSphere o R a x hT
  rw [hspan, Ne, Submodule.span_singleton_eq_bot, ← hb0, ← hb1]
  intro h
  have h1 := congrArg (fun v => b.repr v 1) h
  simp at h1

/-- **In the module of the two relations a framed link of the 3-sphere is its Kauffman polynomial
times the trivial framed knot**, the formula `L = F_L T₁` of the source.  In the module of the
skein and framing relations of the 3-sphere, with no further relation divided out, the class of
every nonempty framed link `L` is `F L` times the class of every trivial framed knot, for every
Kauffman polynomial `F`, every orientation, every commutative ring and all units `a`, `x`. -/
theorem mk_eq_smul_trivialKnot_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ)
    {F : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R}
    (hF : IsKauffmanPolynomial o a x F)
    {L T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : L ≠ ∅) (hT : IsTrivialKnot o T) :
    mk o R a x L = F L • mk o R a x T :=
  mk_eq_smul_mk_of_mem_span_pair hT hF hL (mk_mem_span_pair_sphere a x hT L)

/-- **The nonempty framed links of the 3-sphere span a free module of rank one.**  In the
module of the skein and framing relations of the 3-sphere the classes of the nonempty framed
links span the same submodule as the class of a trivial framed knot `T₁`, and this class is
free: `c T₁ = 0` only
for `c = 0`.  So the part of the module spanned by the nonempty links is the ground ring, with
generator `T₁`, for every orientation, every commutative ring and all units `a`, `x`; the class
of the empty link is a second free generator. -/
theorem span_mk_nonempty_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ)
    {T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : IsTrivialKnot o T) :
    Submodule.span R {v | ∃ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        L ≠ ∅ ∧ v = mk o R a x L} = Submodule.span R {mk o R a x T} ∧
      ∀ c : R, c • mk o R a x T = 0 → c = 0 := by
  obtain ⟨F, hF, -⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  have hT0 : T ≠ ∅ := FramedLink.ne_empty_of_nonempty hT.nonempty
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun c hc => ?_⟩
  · rintro v ⟨L, hL, rfl⟩
    rw [mk_eq_smul_trivialKnot_sphere o R a x hF hL hT]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rintro v rfl
    exact Submodule.subset_span ⟨T, hT0, rfl⟩
  · obtain ⟨⟨b, -, hb1⟩, -⟩ := exists_basis_threeSphere o R a x hT
    have h1 := congrArg (fun v => b.repr v 1) hc
    rw [← hb1] at h1
    simpa using h1

end KauffmanLinkModule

/-- **The Kauffman polynomial exists and is unique** on the nonempty framed links of the
3-sphere, for every orientation, every commutative ring and all units `a`, `x`. -/
theorem IsKauffmanPolynomial.existsUnique_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ) :
    ∃ F : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R,
      IsKauffmanPolynomial o a x F ∧
      ∀ F' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R,
        IsKauffmanPolynomial o a x F' →
          ∀ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L ≠ ∅ →
            F' L = F L := by
  obtain ⟨F, hF, -⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  exact ⟨F, hF, fun F' hF' L hL => hF'.eq_of_ne_empty_threeSphere hF hL⟩

/-- **The Kauffman polynomial of framed links of `ℝ³` exists and is unique** on the nonempty
framed links, for every commutative ring and all units `a`, `x`. -/
theorem IsKauffmanPolynomial.existsUnique_euclidean (R : Type*) [CommRing R] (a x : Rˣ) :
    ∃ F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → R,
      IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F ∧
      ∀ F' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → R,
        IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F' →
          ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L ≠ ∅ → F' L = F L := by
  obtain ⟨F, hF, -⟩ := KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x
  exact ⟨F, hF, fun F' hF' L hL => hF'.eq_of_ne_empty_euclidean hF hL⟩

/-- **A twist of the framing of a trivial framed knot is not a trivial framed knot.**  In `ℝ³`,
a framed link obtained from a trivial framed knot by a positive twist of the framing is not a
trivial framed knot: the Kauffman polynomial over the rational numbers at `a = 2`, `x = 1` has
the value `1` on the one and `2` on the other.  So the framing of a trivial framed knot is
determined: it is the zero framing. -/
theorem not_isTrivialKnot_of_isFramingTwist {T T' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : IsTrivialKnot (Manifold.Orientation.euclidean 3) T)
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) T T') :
    ¬IsTrivialKnot (Manifold.Orientation.euclidean 3) T' := by
  intro hT'
  obtain ⟨F, hF, -⟩ := IsKauffmanPolynomial.existsUnique_euclidean ℚ (Units.mk0 2 two_ne_zero) 1
  have h1 := hF.2.2.1 T T' h
  rw [hF.2.1 T hT, hF.2.1 T' hT'] at h1
  norm_num at h1

/-- **A trivial framed knot has framing `0`.**  The total framing of a trivial framed knot of
`ℝ³`, the linking number of its core with an edge of the band, is `0`, for every orientation of
`ℝ³`: the two edges of the flat ring are not linked. -/
theorem IsTrivialKnot.framing_eq_zero
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : IsTrivialKnot o T) :
    T.framing = 0 := by
  obtain ⟨φ, hφ, hT⟩ := h
  rw [flatRing_image_stripDomain.2.1] at hT
  exact FramedLink.framing_eq_zero_of_coe_eq_image hφ hT

/-- **An unknotted band with one full twist is not a trivial framed knot.**  The band over the
diagonal of the torus of revolution (`Skein.torusBand 1 1`), whose cross-section makes one full
right-handed turn about its core, is a framed link of `ℝ³` with total framing `1`; it is not a
trivial framed knot, for any orientation of `ℝ³`. -/
theorem exists_bandSet_torusBand_not_isTrivialKnot
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ∃ T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (T : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (fun _ : Fin 1 => torusBand 1 1) ∧
        T.framing = 1 ∧ ¬IsTrivialKnot o T := by
  refine ⟨⟨bandSet fun _ : Fin 1 => torusBand 1 1, 1, _,
    isBandFamily_torusBand isCoprime_one_right, rfl⟩, rfl, ?_, fun hT => ?_⟩
  · exact FramedLink.framing_eq_one_of_coe_eq_bandSet_torusBand rfl
  · have h1 := FramedLink.framing_eq_one_of_coe_eq_bandSet_torusBand
      (T := ⟨bandSet fun _ : Fin 1 => torusBand 1 1, 1, _,
        isBandFamily_torusBand isCoprime_one_right, rfl⟩) rfl
    have h0 := hT.framing_eq_zero
    omega

/-- **The Kauffman polynomial of framed links is Kauffman's invariant of link diagrams.**  For
every function `Λ` on link diagrams which is Kauffman's invariant of regular isotopy at `a`, `x`
there is a Kauffman polynomial `F` of the framed links of `ℝ³` whose value on a nonempty framed
link `L` is `a ^ (f - s) * Λ P`, for every code `P` of a diagram of the cores of `L`, where `f`
is the total framing of `L` and `s` is the sum of the signs of the crossings of a component of
`P` with itself. -/
theorem exists_isKauffmanPolynomial_of_isKauffmanLambda {R : Type*} [CommRing R] {a x : Rˣ}
    {Λ : Diagram.PD → R} (hΛ : LinkPoly.IsKauffmanLambda a (x : R) Λ) :
    ∃ F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → R,
      IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F ∧
      ∀ (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (P : Diagram.PD), L ≠ ∅ →
        KauffmanSphere.IsCode L P →
          F L = ((a ^ (L.framing - LinkPoly.KauffmanDescent.selfWrithe P) : Rˣ) : R) * Λ P :=
  ⟨FramedLink.kauffman a Λ, KauffmanSphere.isKauffmanPolynomial_kauffman hΛ,
    fun _ _ hL hP => KauffmanSphere.kauffman_eq_of_isCode hΛ hP hL⟩

namespace KauffmanSkeinModule

/-- **The Kauffman skein module of the 3-sphere is the module of the skein and framing relations
with the one relation `T₁ = ((a + a⁻¹) x⁻¹ - 1) ∅` divided out.**  For every orientation of the
3-sphere, every commutative ring, all units `a`, `x` and every trivial framed knot `T₁` there is
a linear isomorphism from the Kauffman skein module onto the quotient of the module of framed
links modulo the Kauffman skein relation and the framing relation by the span of the single
element `[T₁] - ((a + a⁻¹) x⁻¹ - 1) [∅]`, which sends the class of each framed link to the class
of the same link: the relations removing a trivial component from a nonempty link hold already
in the module of the skein and framing relations. -/
theorem exists_linearEquiv_quotient_span_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ)
    {T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : IsTrivialKnot o T) :
    ∃ e : KauffmanSkeinModule o R a x ≃ₗ[R]
        (KauffmanLinkModule o R a x ⧸ Submodule.span R
          {KauffmanLinkModule.mk o R a x T -
            (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
              KauffmanLinkModule.mk o R a x ∅}),
      ∀ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        e (toReduced o R a x L) = Submodule.Quotient.mk (KauffmanLinkModule.mk o R a x L) :=
  ⟨Submodule.quotEquivOfEq _ _
    ((KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_sphere a x o).trans
      (KauffmanLinkModule.trivialComponentRelations_eq_span_sphere a x hT)), fun _ => rfl⟩

/-- **On the nonempty links of the 3-sphere the third relation changes nothing.**  If
`a + a⁻¹ - x` is not a zero divisor of the commutative ring `R`, as in the ring of Laurent
polynomials in `a` and `x`, then two nonempty framed links of the 3-sphere have the same class
in the Kauffman skein module if and only if they have the same class in the module of framed
links modulo the Kauffman skein relation and the framing relation alone. -/
theorem toReduced_eq_toReduced_iff_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Type*) [CommRing R] (a x : Rˣ)
    (hδ : ∀ c : R, c * ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) = 0 → c = 0)
    {L L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : L ≠ ∅) (hL' : L' ≠ ∅) :
    toReduced o R a x L = toReduced o R a x L' ↔
      KauffmanLinkModule.mk o R a x L = KauffmanLinkModule.mk o R a x L' := by
  refine ⟨fun h => ?_, fun h => congrArg Submodule.Quotient.mk h⟩
  obtain ⟨⟨b, hb⟩, h2⟩ := free_sphere o R a x
  obtain ⟨F, hF, -, h3⟩ := exists_isKauffmanPolynomial_toReduced_sphere o R a x
  obtain ⟨T, hT⟩ : ∃ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T :=
    (exists_isKauffmanQuadruple_isFramingTwist_isTrivialKnot_sphere o).2.2
  rw [h3 L T hL hT, h3 L' T hL' hT, h2 T hT, smul_smul, smul_smul, ← hb] at h
  have h0 := congrArg (fun v => b.repr v 0) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h0
  have h1 : (F L - F L') * ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) = 0 := by
    have h4 := congrArg (fun r => r * (x : R)) h0
    simp only [mul_assoc, Units.inv_mul, mul_one] at h4
    rw [sub_mul, h4, sub_self]
  have hFL : F L = F L' := sub_eq_zero.1 (hδ _ h1)
  rw [KauffmanLinkModule.mk_eq_smul_trivialKnot_sphere o R a x hF hL hT,
    KauffmanLinkModule.mk_eq_smul_trivialKnot_sphere o R a x hF hL' hT, hFL]

end KauffmanSkeinModule

end SourceValue

end Skein

/-
Tests for the 5/2-skein module.
-/
import Canon.Skein.FiveHalvesSkeinModule
import Canon.Skein.Kauffman.Sanity
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingMirror
import Canon.Lemmas.Skein.FiveHalves.Sextuple
import Canon.Lemmas.Skein.FiveHalves.Values

/-!
# Tests for `Skein.FiveHalvesSkeinModule`

Throughout, `[L]` is the class `Skein.FiveHalvesSkeinModule.mk` of a framed link `L` in the
5/2-skein module, and the six links of a 5/2-skein relation
(`Skein.FiveHalvesSkeinModule.IsSextuple`) are written `(L₂, L₁, L₀, L∞, L₋₁, L₋½)`.

* The pictures.  Outside the twist the tangle `2` is the `0`-smoothing and the tangle `-1/2` is
  the `∞`-smoothing; each of the two is the quarter turn of the other.  The two arcs of the
  tangle `2` follow the two edges of a band with one positive twist of the framing, so they make
  one full right-handed turn about each other; the tangle leaves the plane of the picture, and
  in the middle of the twist its two arcs have exchanged their sides.
* Six links of a 5/2-skein relation contain the Kauffman quadruple `(L₁, L₋₁, L₀, L∞)`.
  Rotating the figure by a quarter turn gives six links of a 5/2-skein relation again, in the
  order `(L₋½, L₋₁, L∞, L₀, L₁, L₂)`.  The six links are non-empty and pairwise different, and
  they exist only in dimension three.  For the opposite orientation, the six links are, in an
  oriented ball, the mirror images `-2`, `-1`, `0`, `∞`, `1`, `1/2` of the six tangles.
* The relations (i) and (ī) and the framing relation hold in the module; (i) also holds in the
  rotated form (i') and can be solved for `[L₂]`; the coefficients of Question IX.11.5 give a
  relation which is its own rotation.
* For the opposite orientation of the manifold the module is the same, with `a` inverted and
  the primed and the unprimed coefficients exchanged; so the choice between the two mirror
  images for the picture of the tangle `2` is a choice of names for the coefficients.
* The classes of the framed links span the module, which has the universal property of the
  quotient.
* Two functionals: the augmentation, when `a = 1` and the coefficients of each relation add up
  to zero, and the coefficient of the empty link.  So the class of the empty link is not a
  combination of the classes of the other links.
* In a manifold of dimension other than three there are no relations, and the module is free.
* In `ℝ³`: six explicit links on a torus satisfy (i), namely the Hopf link of a meridian and the
  outer equator, the link of the same two circles crossing the other way, the two knots winding
  once around the torus in each direction and the two knots obtained from these by a full turn
  of their two arcs; the six links with the two links of two components exchanged and the arcs
  turned the other way satisfy (ī); and two framed knots related by a positive twist of the
  framing satisfy the framing relation.
-/

namespace Skein

open scoped Manifold ContDiff

open Set

namespace FiveHalvesSkeinModule

section Pictures

/-! ### The pictures of the tangles `2` and `-1/2` -/

/-- **Outside the twist the tangle `2` is the `0`-smoothing.**  Where `(x + y)² ≥ 1` the picture
of the tangle `2` is the picture of the `0`-smoothing: the twist is made between the planes
`x + y = -1` and `x + y = 1`, and the arcs leave it as they entered. -/
theorem twoTangle_iff_zeroSmoothing {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ |p 0 + p 1|) :
    p ∈ twoTangle ↔ p ∈ zeroSmoothing := by
  obtain ⟨hc, hs⟩ := HopfTriple.cos_sin_twistAngle_of_one_le h
  simp only [twoTangle, zeroSmoothing, mem_union, mem_ofPred_eq, hc, hs, mul_one, mul_zero,
    neg_zero]
  rw [HopfTriple.abs_abs_sub_le_iff (HopfTriple.one_le_smoothAbs _)]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, Or.inl h1⟩
    · exact ⟨h2, Or.inr h1⟩
  · rintro ⟨h2, h1 | h1⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- **Outside the twist the tangle `-1/2` is the `∞`-smoothing.**  Where `(y - x)² ≥ 1` the
picture of the tangle `-1/2` is the picture of the `∞`-smoothing. -/
theorem halfTangle_iff_inftySmoothing {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ |p 1 - p 0|) :
    p ∈ halfTangle ↔ p ∈ inftySmoothing := by
  obtain ⟨hc, hs⟩ := HopfTriple.cos_sin_twistAngle_of_one_le h
  simp only [halfTangle, inftySmoothing, mem_union, mem_ofPred_eq, hc, hs, mul_one, mul_zero,
    neg_zero]
  rw [HopfTriple.abs_abs_sub_le_iff (HopfTriple.one_le_smoothAbs _)]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, Or.inr h1⟩
    · exact ⟨h2, Or.inl h1⟩
  · rintro ⟨h2, h1 | h1⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

/-- **The tangle `-1/2` is the quarter turn of the tangle `2`.**  The quarter turn
`(x, y, z) ↦ (-y, x, z)` of the picture plane, which exchanges the two crossings and the two
smoothings, maps the picture of the tangle `2` onto the picture of the tangle `-1/2`. -/
theorem image_quarterTurn_twoTangle : quarterTurn '' twoTangle = halfTangle := by
  rw [image_quarterTurn]
  ext p
  show (|-p 0 - p 1 - smoothAbs (p 1 + -p 0) * Real.cos (twistAngle (p 1 + -p 0))| ≤ 1 / 2 ∧
      p 2 = smoothAbs (p 1 + -p 0) * Real.sin (twistAngle (p 1 + -p 0))) ∨
    (|-p 0 - p 1 + smoothAbs (p 1 + -p 0) * Real.cos (twistAngle (p 1 + -p 0))| ≤ 1 / 2 ∧
      p 2 = -(smoothAbs (p 1 + -p 0) * Real.sin (twistAngle (p 1 + -p 0)))) ↔
    (|p 0 + p 1 + smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
      p 2 = smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0))) ∨
    (|p 0 + p 1 - smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
      p 2 = -(smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0))))
  rw [← sub_eq_add_neg,
    show -p 0 - p 1 - smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0)) =
      -(p 0 + p 1 + smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))) by ring,
    show -p 0 - p 1 + smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0)) =
      -(p 0 + p 1 - smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))) by ring,
    abs_neg, abs_neg]

/-- **The tangle `2` is the quarter turn of the tangle `-1/2`.**  A second quarter turn gives
back the picture of the tangle `2`, which is symmetric under the half turn about the vertical
axis. -/
theorem image_quarterTurn_halfTangle : quarterTurn '' halfTangle = twoTangle := by
  rw [image_quarterTurn]
  ext p
  show (|p 1 + -p 0 + smoothAbs (-p 0 - p 1) * Real.cos (twistAngle (-p 0 - p 1))| ≤ 1 / 2 ∧
      p 2 = smoothAbs (-p 0 - p 1) * Real.sin (twistAngle (-p 0 - p 1))) ∨
    (|p 1 + -p 0 - smoothAbs (-p 0 - p 1) * Real.cos (twistAngle (-p 0 - p 1))| ≤ 1 / 2 ∧
      p 2 = -(smoothAbs (-p 0 - p 1) * Real.sin (twistAngle (-p 0 - p 1)))) ↔
    (|p 1 - p 0 - smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
      p 2 = smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1))) ∨
    (|p 1 - p 0 + smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
      p 2 = -(smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1))))
  rw [show -p 0 - p 1 = -(p 0 + p 1) by ring, HopfTriple.smoothAbs_neg,
    HopfTriple.cos_twistAngle_neg, HopfTriple.sin_twistAngle_neg, ← sub_eq_add_neg, mul_neg,
    neg_neg]
  exact or_comm

/-- **The tangle `2` turns like a positive twist of the framing.**  A point whose position
relative to the line `y - x = 0`, `z = 0` is, in the coordinates `(y - x, z)`, a positive
multiple of the position relative to the first axis of a point on an edge `s = ±1` of the
twisted strip of a positive twist of the framing (`Skein.twistedStrip`), at the same distance
`x + y` along the axis, lies on the tangle `2`.  So the two arcs of the tangle `2` follow the two
edges of a band with one positive twist: they make one full right-handed turn about each
other. -/
theorem mem_twoTangle_of_twistedStrip {p : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : |s| = 1)
    (hv : p 1 - p 0 = 4 * smoothAbs (p 0 + p 1) * twistedStrip (p 0 + p 1, s) 1)
    (hz : p 2 = 4 * smoothAbs (p 0 + p 1) * twistedStrip (p 0 + p 1, s) 2) : p ∈ twoTangle := by
  have h1 : twistedStrip (p 0 + p 1, s) 1 = s / 4 * Real.cos (twistAngle (p 0 + p 1)) := rfl
  have h2 : twistedStrip (p 0 + p 1, s) 2 = s / 4 * Real.sin (twistAngle (p 0 + p 1)) := rfl
  rw [h1] at hv
  rw [h2] at hz
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hs with rfl | rfl
  · refine Or.inl ⟨?_, ?_⟩
    · rw [hv, show 4 * smoothAbs (p 0 + p 1) * (1 / 4 * Real.cos (twistAngle (p 0 + p 1))) -
        smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1)) = 0 by ring, abs_zero]
      norm_num
    · rw [hz]
      ring
  · refine Or.inr ⟨?_, ?_⟩
    · rw [hv, show 4 * smoothAbs (p 0 + p 1) * (-1 / 4 * Real.cos (twistAngle (p 0 + p 1))) +
        smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1)) = 0 by ring, abs_zero]
      norm_num
    · rw [hz]
      ring

/-- **The tangle `2` leaves the plane of the picture.**  In the first half of the twist, the arc
of the tangle `2` which enters on the side `y - x > 0` lies above the plane: the point of this
arc with `x + y = -1/2` lies on the tangle `2`, inside the standard ball, and has positive third
coordinate.  So it lies on neither smoothing. -/
theorem exists_mem_twoTangle_pos :
    ∃ p ∈ twoTangle ∩ standardBall, 0 < p 2 ∧ p ∉ zeroSmoothing ∧ p ∉ inftySmoothing := by
  have hr1 := HopfTriple.one_le_smoothAbs (-1 / 2)
  have hr2 := HopfTriple.smoothAbs_lt_two (u := -1 / 2) (by rw [abs_lt]; constructor <;> norm_num)
  have hs := HopfTriple.sin_twistAngle_pos (t := -1 / 2) (by norm_num) (by norm_num)
  have hs1 := Real.sin_le_one (twistAngle (-1 / 2))
  have hc1 := Real.neg_one_le_cos (twistAngle (-1 / 2))
  have hc2 := Real.cos_le_one (twistAngle (-1 / 2))
  have hb1 : smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2)) ≤ 2 := by nlinarith
  have hb2 : -2 ≤ smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2)) := by nlinarith
  have hb3 : smoothAbs (-1 / 2) * Real.sin (twistAngle (-1 / 2)) ≤ 2 := by nlinarith
  have hpos : 0 < smoothAbs (-1 / 2) * Real.sin (twistAngle (-1 / 2)) := by positivity
  have hu : (-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 +
      (-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 = -1 / 2 := by ring
  refine ⟨!₂[(-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2,
    (-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2,
    smoothAbs (-1 / 2) * Real.sin (twistAngle (-1 / 2))], ⟨Or.inl ⟨?_, ?_⟩, ?_⟩, hpos, ?_, ?_⟩
  · show |(-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 -
        (-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 -
        smoothAbs ((-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 +
          (-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2) *
        Real.cos (twistAngle ((-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 +
          (-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2))| ≤ 1 / 2
    rw [hu, show (-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 -
        (-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 -
        smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2)) = 0 by ring, abs_zero]
    norm_num
  · show smoothAbs (-1 / 2) * Real.sin (twistAngle (-1 / 2)) =
      smoothAbs ((-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 +
          (-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2) *
        Real.sin (twistAngle ((-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2 +
          (-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2))
    rw [hu]
  · refine HopfTriple.forall_abs_le_iff.2 ⟨?_, ?_, ?_⟩
    · show |(-1 / 2 - smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2| ≤ 3
      rw [abs_le]
      constructor <;> linarith
    · show |(-1 / 2 + smoothAbs (-1 / 2) * Real.cos (twistAngle (-1 / 2))) / 2| ≤ 3
      rw [abs_le]
      constructor <;> linarith
    · show |smoothAbs (-1 / 2) * Real.sin (twistAngle (-1 / 2))| ≤ 3
      rw [abs_le]
      constructor <;> linarith
  · rintro ⟨h0, -⟩
    exact hpos.ne' h0
  · rintro ⟨h0, -⟩
    exact hpos.ne' h0

/-- **In the middle of the twist the two arcs have exchanged their sides.**  The point
`(-1/2, 1/2, 0)` lies on the tangle `2`, inside the standard ball; it lies on neither crossing
and not on the tangle `-1/2`. -/
theorem mem_twoTangle_middle :
    (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ twoTangle ∩ standardBall ∧
      (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ crossingTangle ∧
      (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ oppositeCrossingTangle ∧
      (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ halfTangle := by
  obtain ⟨hmem, hnot⟩ := zeroSmoothing_notMem_inftySmoothing
  have hu : (-(1 / 2) : ℝ) + 1 / 2 = 0 := by norm_num
  refine ⟨⟨Or.inr ⟨?_, ?_⟩, hmem.2⟩, ?_, ?_, ?_⟩
  · show |(1 / 2 : ℝ) - -(1 / 2) + smoothAbs (-(1 / 2) + 1 / 2) *
      Real.cos (twistAngle (-(1 / 2) + 1 / 2))| ≤ 1 / 2
    rw [hu, twistAngle_zero, Real.cos_pi, HopfTriple.smoothAbs_zero]
    norm_num
  · show (0 : ℝ) = -(smoothAbs (-(1 / 2) + 1 / 2) * Real.sin (twistAngle (-(1 / 2) + 1 / 2)))
    rw [hu, twistAngle_zero, Real.sin_pi, mul_zero, neg_zero]
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · have h' : |(1 / 2 : ℝ)| ≤ 1 / 4 := h
      rw [abs_of_pos (by norm_num)] at h'
      norm_num at h'
    · have h' : |(-(1 / 2) : ℝ)| ≤ 1 / 4 := h
      rw [abs_neg, abs_of_pos (by norm_num)] at h'
      norm_num at h'
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · have h' : |(1 / 2 : ℝ)| ≤ 1 / 4 := h
      rw [abs_of_pos (by norm_num)] at h'
      norm_num at h'
    · have h' : |(-(1 / 2) : ℝ)| ≤ 1 / 4 := h
      rw [abs_neg, abs_of_pos (by norm_num)] at h'
      norm_num at h'
  · intro h
    refine hnot ((halfTangle_iff_inftySmoothing ?_).1 h)
    show 1 ≤ |(1 / 2 : ℝ) - -(1 / 2)|
    rw [abs_of_pos (by norm_num)]
    norm_num

end Pictures

section Sextuples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The six links of a 5/2-skein relation -/

/-- **A 5/2-skein relation contains a Kauffman quadruple.**  The links `L₁`, `L₋₁`, `L₀`, `L∞`
of six links of a 5/2-skein relation form a Kauffman quadruple `(L₊, L₋, L₀, L∞)`: the tangles
`1`, `-1`, `0`, `∞` are the two crossings and the two smoothings of the Kauffman skein
relations. -/
theorem IsSextuple.isKauffmanQuadruple {o : Manifold.Orientation I M}
    {L₂ L₁ L₀ Li Lm Lh : FramedLink I M} (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    IsKauffmanQuadruple o L₁ Lm L₀ Li := by
  obtain ⟨φ, hφ, hb, hb', -, h1, h0, hi, hm, -, -, hd0, hdi, hdm, -⟩ := h
  exact ⟨φ, hφ, hb, hb', h1, hm, h0, hi, hdm, hd0, hdi⟩

/-- **Rotating the figure.**  A quarter turn of the coordinate ball exchanges the tangles `2`
and `-1/2`, the tangles `1` and `-1`, and the tangles `0` and `∞`: if `(L₂, L₁, L₀, L∞, L₋₁,
L₋½)` are six links of a 5/2-skein relation, then so are `(L₋½, L₋₁, L∞, L₀, L₁, L₂)`. -/
theorem IsSextuple.symm {o : Manifold.Orientation I M} {L₂ L₁ L₀ Li Lm Lh : FramedLink I M}
    (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) : IsSextuple o Lh Lm Li L₀ L₁ L₂ := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hL₁, hov, hun⟩, ⟨n', b', hb', hLm, hov', hun'⟩, h2, h1, h0, hi, hm,
    hh, hd2, hd0, hdi, hdm, hdh⟩ := h
  have hball := image_comp_quarterTurn_standardBall φ
  refine ⟨φ ∘ quarterTurn, hφ.comp_quarterTurn,
    ⟨n', b', hb', hLm, hov'.of_eq_flip fun t s => ?_, hun'.of_eq_reverse fun t s => ?_⟩,
    ⟨n, b, hb, hL₁, hov.of_eq_reverse fun t s => ?_, hun.of_eq_flip fun t s => ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, quarterTurn_overStrip]
  · rw [Function.comp_apply, quarterTurn_underStrip]
  · rw [Function.comp_apply, quarterTurn_oppositeOverStrip]
  · rw [Function.comp_apply, quarterTurn_oppositeUnderStrip]
  · rw [hball, hh, image_comp_quarterTurn, image_quarterTurn_twoTangle]
  · rw [hball, hm, image_comp_quarterTurn, ← oppositeCrossingTangle_eq_image_quarterTurn]
  · rw [hball, hi, image_comp_quarterTurn, ← inftySmoothing_eq_image_quarterTurn]
  · rw [hball, h0, image_comp_quarterTurn, ← zeroSmoothing_eq_image_quarterTurn]
  · rw [hball, h1, image_comp_quarterTurn, ← crossingTangle_eq_image_quarterTurn]
  · rw [hball, h2, image_comp_quarterTurn, image_quarterTurn_halfTangle]
  · rw [hball]
    exact hdm.symm.trans hdh
  · rw [hball]
    exact hdm.symm.trans hdi
  · rw [hball]
    exact hdm.symm.trans hd0
  · rw [hball]
    exact hdm.symm
  · rw [hball]
    exact hdm.symm.trans hd2

/-- The six links of a 5/2-skein relation are non-empty. -/
theorem IsSextuple.nonempty {o : Manifold.Orientation I M} {L₂ L₁ L₀ Li Lm Lh : FramedLink I M}
    (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    (L₂ : Set M).Nonempty ∧ (L₁ : Set M).Nonempty ∧ (L₀ : Set M).Nonempty ∧
      (Li : Set M).Nonempty ∧ (Lm : Set M).Nonempty ∧ (Lh : Set M).Nonempty := by
  have key : ∀ {L₂ L₁ L₀ Li Lm Lh : FramedLink I M}, IsSextuple o L₂ L₁ L₀ Li Lm Lh →
      (L₂ : Set M).Nonempty := by
    rintro L₂ L₁ L₀ Li Lm Lh ⟨φ, -, -, -, h2, -⟩
    have h1 : φ (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        (L₂ : Set M) ∩ φ '' standardBall := by
      rw [h2]
      exact mem_image_of_mem φ mem_twoTangle_middle.1
    exact ⟨_, h1.1⟩
  obtain ⟨h1, hm, h0, hi⟩ := h.isKauffmanQuadruple.nonempty
  exact ⟨key h, h1, h0, hi, hm, key h.symm⟩

/-- **The link `L₂` differs from the other five.**  The links `L₂` and `L₀` of six links of a
5/2-skein relation differ at the image of a point of the tangle `2` above the plane of the
picture, and `L₂` differs from `L₁`, `L∞`, `L₋₁` and `L₋½` at the image of the point
`(-1/2, 1/2, 0)`. -/
theorem IsSextuple.two_ne {o : Manifold.Orientation I M} {L₂ L₁ L₀ Li Lm Lh : FramedLink I M}
    (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    L₂ ≠ L₁ ∧ L₂ ≠ L₀ ∧ L₂ ≠ Li ∧ L₂ ≠ Lm ∧ L₂ ≠ Lh := by
  obtain ⟨φ, hφ, -, -, h2, h1, h0, hi, hm, hh, -⟩ := h
  obtain ⟨hmid, hmid1, hmidm, hmidh⟩ := mem_twoTangle_middle
  obtain ⟨-, hmidi⟩ := zeroSmoothing_notMem_inftySmoothing
  obtain ⟨q, hq, -, hq0, -⟩ := exists_mem_twoTangle_pos
  have key : ∀ {p : EuclideanSpace ℝ (Fin 3)} {T : Set (EuclideanSpace ℝ (Fin 3))}
      {L : FramedLink I M}, p ∈ twoTangle ∩ standardBall → p ∉ T →
      (L : Set M) ∩ φ '' standardBall = φ '' (T ∩ standardBall) → L₂ ≠ L := by
    intro p T L hp hT hL heq
    have h3 : φ p ∈ (L₂ : Set M) ∩ φ '' standardBall := by
      rw [h2]
      exact mem_image_of_mem φ hp
    rw [heq, hL] at h3
    obtain ⟨r, ⟨hr, hrB⟩, hre⟩ := h3
    exact hT (hφ.2.2 hrB hp.2 hre ▸ hr)
  exact ⟨key hmid hmid1 h1, key hq hq0 h0, key hmid hmidi hi, key hmid hmidm hm,
    key hmid hmidh hh⟩

/-- **No link can be taken twice.**  The six links of a 5/2-skein relation are pairwise
different: a Kauffman quadruple completed by two of its links, or by one link taken twice, does
not give six links of a 5/2-skein relation. -/
theorem IsSextuple.pairwise_ne {o : Manifold.Orientation I M}
    {L₂ L₁ L₀ Li Lm Lh : FramedLink I M} (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    (L₂ ≠ L₁ ∧ L₂ ≠ L₀ ∧ L₂ ≠ Li ∧ L₂ ≠ Lm ∧ L₂ ≠ Lh) ∧
      (Lh ≠ L₁ ∧ Lh ≠ L₀ ∧ Lh ≠ Li ∧ Lh ≠ Lm) ∧
      (L₁ ≠ Lm ∧ L₁ ≠ L₀ ∧ L₁ ≠ Li ∧ Lm ≠ L₀ ∧ Lm ≠ Li ∧ L₀ ≠ Li) := by
  obtain ⟨a1, a2, a3, a4, -⟩ := h.symm.two_ne
  have hq := h.isKauffmanQuadruple
  obtain ⟨b1, b2, b3, b4⟩ := hq.crossing_ne_smoothing
  exact ⟨h.two_ne, ⟨a4, a3, a2, a1⟩, hq.ne, b1, b2, b3, b4, hq.zero_ne_infty⟩

/-- Six links of a 5/2-skein relation exist only in dimension three. -/
theorem IsSextuple.finrank_eq_three {o : Manifold.Orientation I M}
    {L₂ L₁ L₀ Li Lm Lh : FramedLink I M} (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  exact hφ.finrank_eq

open HopfTriple in
/-- **Six links of a 5/2-skein relation in `ℝ³`.**  In the periodic chart of a thickened torus:
the Hopf link `L₊` made of a band around a meridian and a band around the outer equator, the
meridian passing outside; the link `L₋` of the same two bands with the equator passing
outside; the two knots `L₀` and `L∞` which wind once around the torus in each direction,
obtained by smoothing the crossing; and the knots obtained from `L₀` and from `L∞` by turning
their two arcs near the crossing about each other by a full turn.  These are six links
`(L₂, L₁, L₀, L∞, L₋₁, L₋½)` of a 5/2-skein relation. -/
theorem isSextuple_hopf :
    IsSextuple (Manifold.Orientation.euclidean 3) twoLink plusLink zeroLink inftyLink minusLink
      minusHalfLink :=
  exists_sextuple

open HopfTriple in
/-- **Six links of a mirror 5/2-skein relation in `ℝ³`.**  For the opposite orientation of
`ℝ³` the links `L₊` and `L₋` exchange their roles and the two arcs of `L₀` and of `L∞` are
turned about each other in the other direction: the links `minusTwoLink`, `L₋`, `L₀`, `L∞`,
`L₊`, `halfLink` are six links of a 5/2-skein relation of `ℝ³` with the opposite
orientation. -/
theorem isSextuple_hopf_neg :
    IsSextuple (-Manifold.Orientation.euclidean 3) minusTwoLink minusLink zeroLink inftyLink
      plusLink halfLink :=
  exists_sextuple_neg

end Sextuples

section Mirror

/-! ### The mirror images of the six tangles -/

/-- The image of a set under the reflection `(x, y, z) ↦ (x, y, -z)` in the plane of the
picture, as a set of points. -/
theorem mem_image_reflection_iff (T : Set (EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ (fun p : EuclideanSpace ℝ (Fin 3) => !₂[p 0, p 1, -p 2]) '' T ↔
      (!₂[p 0, p 1, -p 2] : EuclideanSpace ℝ (Fin 3)) ∈ T := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    convert hq using 1
    ext k
    fin_cases k <;> simp
  · intro h
    refine ⟨_, h, ?_⟩
    ext k
    fin_cases k <;> simp

/-- **The tangle `2` has an axis of symmetry in the plane of the picture.**  The half turn
`(x, y, z) ↦ (y, x, -z)` about the line `x = y` of the picture plane maps the picture of the
tangle `2` onto itself: it exchanges its two bands. -/
theorem diagonalTurn_mem_twoTangle (a b c : ℝ) :
    (!₂[b, a, -c] : EuclideanSpace ℝ (Fin 3)) ∈ twoTangle ↔
      (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ twoTangle := by
  show (|a - b - smoothAbs (b + a) * Real.cos (twistAngle (b + a))| ≤ 1 / 2 ∧
      -c = smoothAbs (b + a) * Real.sin (twistAngle (b + a))) ∨
    (|a - b + smoothAbs (b + a) * Real.cos (twistAngle (b + a))| ≤ 1 / 2 ∧
      -c = -(smoothAbs (b + a) * Real.sin (twistAngle (b + a)))) ↔
    (|b - a - smoothAbs (a + b) * Real.cos (twistAngle (a + b))| ≤ 1 / 2 ∧
      c = smoothAbs (a + b) * Real.sin (twistAngle (a + b))) ∨
    (|b - a + smoothAbs (a + b) * Real.cos (twistAngle (a + b))| ≤ 1 / 2 ∧
      c = -(smoothAbs (a + b) * Real.sin (twistAngle (a + b))))
  rw [add_comm b a,
    show a - b - smoothAbs (a + b) * Real.cos (twistAngle (a + b)) =
      -(b - a + smoothAbs (a + b) * Real.cos (twistAngle (a + b))) by ring,
    show a - b + smoothAbs (a + b) * Real.cos (twistAngle (a + b)) =
      -(b - a - smoothAbs (a + b) * Real.cos (twistAngle (a + b))) by ring,
    abs_neg, abs_neg, neg_eq_iff_eq_neg, neg_inj]
  exact or_comm

/-- **The tangle `-1/2` has the same axis of symmetry.**  The half turn `(x, y, z) ↦ (y, x, -z)`
maps the picture of the tangle `-1/2` onto itself. -/
theorem diagonalTurn_mem_halfTangle (a b c : ℝ) :
    (!₂[b, a, -c] : EuclideanSpace ℝ (Fin 3)) ∈ halfTangle ↔
      (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ halfTangle := by
  show (|b + a + smoothAbs (a - b) * Real.cos (twistAngle (a - b))| ≤ 1 / 2 ∧
      -c = smoothAbs (a - b) * Real.sin (twistAngle (a - b))) ∨
    (|b + a - smoothAbs (a - b) * Real.cos (twistAngle (a - b))| ≤ 1 / 2 ∧
      -c = -(smoothAbs (a - b) * Real.sin (twistAngle (a - b)))) ↔
    (|a + b + smoothAbs (b - a) * Real.cos (twistAngle (b - a))| ≤ 1 / 2 ∧
      c = smoothAbs (b - a) * Real.sin (twistAngle (b - a))) ∨
    (|a + b - smoothAbs (b - a) * Real.cos (twistAngle (b - a))| ≤ 1 / 2 ∧
      c = -(smoothAbs (b - a) * Real.sin (twistAngle (b - a))))
  rw [add_comm b a, ← neg_sub b a, HopfTriple.smoothAbs_neg, HopfTriple.cos_twistAngle_neg,
    HopfTriple.sin_twistAngle_neg, mul_neg, neg_neg, neg_inj, neg_eq_iff_eq_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The relation for the opposite orientation is the mirror image of the relation.**  Six
links `(L₂, L₁, L₀, L∞, L₋₁, L₋½)` of a 5/2-skein relation of `M` with the opposite orientation
are, in an oriented coordinate ball of `M`, the mirror images in the plane of the picture of the
six tangles: the reflection `(x, y, z) ↦ (x, y, -z)` of the tangle `2`, which is the tangle
`-2`; the crossing with the other strand on top, which is the tangle `-1`; the `0`-smoothing;
the `∞`-smoothing; the standard crossing, which is the tangle `1`; and the reflection of the
tangle `-1/2`, which is the tangle `1/2`. -/
theorem IsSextuple.exists_mirror {o : Manifold.Orientation I M}
    {L₂ L₁ L₀ Li Lm Lh : FramedLink I M} (h : IsSextuple (-o) L₂ L₁ L₀ Li Lm Lh) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o ψ ∧
      (L₂ : Set M) ∩ ψ '' standardBall =
        ψ '' ((fun p : EuclideanSpace ℝ (Fin 3) => !₂[p 0, p 1, -p 2]) '' twoTangle ∩
          standardBall) ∧
      (L₁ : Set M) ∩ ψ '' standardBall = ψ '' (oppositeCrossingTangle ∩ standardBall) ∧
      (L₀ : Set M) ∩ ψ '' standardBall = ψ '' (zeroSmoothing ∩ standardBall) ∧
      (Li : Set M) ∩ ψ '' standardBall = ψ '' (inftySmoothing ∩ standardBall) ∧
      (Lm : Set M) ∩ ψ '' standardBall = ψ '' (crossingTangle ∩ standardBall) ∧
      (Lh : Set M) ∩ ψ '' standardBall =
        ψ '' ((fun p : EuclideanSpace ℝ (Fin 3) => !₂[p 0, p 1, -p 2]) '' halfTangle ∩
          standardBall) := by
  obtain ⟨φ, hφ, -, -, h2, h1, h0, hi, hm, hh, -⟩ := h
  have hball : ((φ ∘ crossingMirror) ∘ quarterTurn) '' standardBall = φ '' standardBall := by
    rw [image_comp_quarterTurn_standardBall, image_comp_crossingMirror_standardBall]
  have key : ∀ T T' : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ p : EuclideanSpace ℝ (Fin 3),
        p ∈ T' ↔ (!₂[p 1, p 0, p 2] : EuclideanSpace ℝ (Fin 3)) ∈ T) →
      φ '' (T ∩ standardBall) = ((φ ∘ crossingMirror) ∘ quarterTurn) '' (T' ∩ standardBall) := by
    intro T T' hT
    rw [image_comp_quarterTurn, image_comp_crossingMirror, image_crossingMirror,
      image_quarterTurn]
    congr 2
    ext p
    show p ∈ T ↔ (!₂[p 1, -(-p 0), p 2] : EuclideanSpace ℝ (Fin 3)) ∈ T'
    rw [hT]
    have e : (!₂[-(-p 0), p 1, p 2] : EuclideanSpace ℝ (Fin 3)) = p := by
      ext k
      fin_cases k <;> simp
    exact (congrArg (· ∈ T) e).to_iff.symm
  refine ⟨(φ ∘ crossingMirror) ∘ quarterTurn,
    (IsOrientedBall.comp_crossingMirror hφ).comp_quarterTurn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hball, h2]
    exact key _ _ fun p => (mem_image_reflection_iff _ _).trans
      (diagonalTurn_mem_twoTangle (p 1) (p 0) (p 2))
  · rw [hball, h1]
    exact key _ _ fun p => or_comm
  · rw [hball, h0]
    refine key _ _ fun p => ?_
    show p 2 = 0 ∧ |(|p 1 - p 0|) - smoothAbs (p 0 + p 1)| ≤ 1 / 2 ↔
      p 2 = 0 ∧ |(|p 0 - p 1|) - smoothAbs (p 1 + p 0)| ≤ 1 / 2
    rw [abs_sub_comm (p 0) (p 1), add_comm (p 1) (p 0)]
  · rw [hball, hi]
    refine key _ _ fun p => ?_
    show p 2 = 0 ∧ |(|p 0 + p 1|) - smoothAbs (p 1 - p 0)| ≤ 1 / 2 ↔
      p 2 = 0 ∧ |(|p 1 + p 0|) - smoothAbs (p 0 - p 1)| ≤ 1 / 2
    rw [add_comm (p 1) (p 0), ← neg_sub (p 1) (p 0), HopfTriple.smoothAbs_neg]
  · rw [hball, hm]
    exact key _ _ fun p => or_comm
  · rw [hball, hh]
    exact key _ _ fun p => (mem_image_reflection_iff _ _).trans
      (diagonalTurn_mem_halfTangle (p 1) (p 0) (p 2))

end Mirror

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open SkeinModule (classOf liftFree liftFree_single exists_classOf classOf_eq_of_isotopic)

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a b₂ : Rˣ) (b₁ b₀ bi bm : R)
  (bh b₂' : Rˣ) (b₁' b₀' bi' bm' : R) (bh' : Rˣ)

/-! ### The relations in the module -/

/-- Isotopic framed links have the same class in the 5/2-skein module. -/
theorem mk_eq_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    (mk L : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') = mk L' :=
  congrArg
    (fun c => (Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh')).mkQ
      (Finsupp.single c (1 : R)))
    (classOf_eq_of_isotopic h)

/-- **The relation (i).**  For six links of a 5/2-skein relation,
`b₂ [L₂] + b₁ [L₁] + b₀ [L₀] + b∞ [L∞] + b₋₁ [L₋₁] + b₋½ [L₋½] = 0` in the 5/2-skein module. -/
theorem mk_sextuple {L₂ L₁ L₀ Li Lm Lh : FramedLink I M} (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    (b₂ : R) • (mk L₂ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') +
      b₁ • mk L₁ + b₀ • mk L₀ + bi • mk Li + bm • mk Lm + (bh : R) • mk Lh = 0 := by
  have hmem : (b₂ : R) • Finsupp.single (classOf L₂) (1 : R) +
      b₁ • Finsupp.single (classOf L₁) 1 + b₀ • Finsupp.single (classOf L₀) 1 +
      bi • Finsupp.single (classOf Li) 1 + bm • Finsupp.single (classOf Lm) 1 +
      (bh : R) • Finsupp.single (classOf Lh) 1 ∈
        Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') :=
    Submodule.subset_span (Or.inl (Or.inl ⟨L₂, L₁, L₀, Li, Lm, Lh, h, rfl⟩))
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at h0
  exact h0

/-- **The relation (i) after rotating the figure.**  For six links of a 5/2-skein relation,
`b₋½ [L₂] + b₋₁ [L₁] + b∞ [L₀] + b₀ [L∞] + b₁ [L₋₁] + b₂ [L₋½] = 0` in the 5/2-skein module:
a quarter turn of the ball exchanges `L₂` with `L₋½`, `L₁` with `L₋₁` and `L₀` with `L∞`. -/
theorem mk_sextuple_rotated {L₂ L₁ L₀ Li Lm Lh : FramedLink I M}
    (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    (bh : R) • (mk L₂ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') +
      bm • mk L₁ + bi • mk L₀ + b₀ • mk Li + b₁ • mk Lm + (b₂ : R) • mk Lh = 0 := by
  refine Eq.trans ?_ (mk_sextuple o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' h.symm)
  abel

/-- **The relation (ī).**  For six links of a 5/2-skein relation of `M` with the opposite
orientation, which in an oriented ball of `M` are the mirror images `-2`, `-1`, `0`, `∞`, `1`,
`1/2` of the six tangles (`Skein.FiveHalvesSkeinModule.IsSextuple.exists_mirror`), the relation
holds with the primed coefficients:
`b₂' [L₋₂] + b₁' [L₋₁] + b₀' [L₀] + b∞' [L∞] + b₋₁' [L₁] + b₋½' [L½] = 0`. -/
theorem mk_sextuple_neg {L₂ L₁ L₀ Li Lm Lh : FramedLink I M}
    (h : IsSextuple (-o) L₂ L₁ L₀ Li Lm Lh) :
    (b₂' : R) • (mk L₂ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') +
      b₁' • mk L₁ + b₀' • mk L₀ + bi' • mk Li + bm' • mk Lm + (bh' : R) • mk Lh = 0 := by
  have hmem : (b₂' : R) • Finsupp.single (classOf L₂) (1 : R) +
      b₁' • Finsupp.single (classOf L₁) 1 + b₀' • Finsupp.single (classOf L₀) 1 +
      bi' • Finsupp.single (classOf Li) 1 + bm' • Finsupp.single (classOf Lm) 1 +
      (bh' : R) • Finsupp.single (classOf Lh) 1 ∈
        Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') :=
    Submodule.subset_span (Or.inl (Or.inr ⟨L₂, L₁, L₀, Li, Lm, Lh, h, rfl⟩))
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at h0
  exact h0

/-- **The framing relation.**  `[L⁽¹⁾] = a [L]` for a positive twist of the framing. -/
theorem mk_framingTwist {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    (mk L' : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') =
      (a : R) • mk L := by
  have hmem : Finsupp.single (classOf L') (1 : R) - (a : R) • Finsupp.single (classOf L) 1 ∈
      Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') :=
    Submodule.subset_span (Or.inr ⟨L, L', h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

/-- **The relation (i) solved for `L₂`.**  The coefficient `b₂` is invertible, so the class of
the link with the tangle `2` is a combination of the classes of the other five links. -/
theorem mk_two_eq {L₂ L₁ L₀ Li Lm Lh : FramedLink I M} (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    (mk L₂ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') =
      -(((b₂⁻¹ : Rˣ) : R) •
        (b₁ • mk L₁ + b₀ • mk L₀ + bi • mk Li + bm • mk Lm + (bh : R) • mk Lh)) := by
  have h0 := mk_sextuple o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' h
  have h1 : (b₂ : R) •
      (mk L₂ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') =
      -(b₁ • mk L₁ + b₀ • mk L₀ + bi • mk Li + bm • mk Lm + (bh : R) • mk Lh) := by
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ h0
    abel
  calc (mk L₂ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') =
        ((b₂⁻¹ : Rˣ) : R) • ((b₂ : R) • mk L₂) := by
        rw [smul_smul, Units.inv_mul, one_smul]
    _ = _ := by rw [h1, smul_neg]

/-- **The relation of Question IX.11.5.**  For `a = 1`, `b₂ = b₋½ = 1`, `b∞ = b₀` and
`b₋₁ = b₁`, with the same primed coefficients, the relation (i) reads
`[L₂] + b₁ [L₁] + b₀ [L₀] + b₀ [L∞] + b₁ [L₋₁] + [L₋½] = 0`, and it is its own rotation. -/
theorem mk_sextuple_symmetric (b₀ b₁ : R) {L₂ L₁ L₀ Li Lm Lh : FramedLink I M}
    (h : IsSextuple o L₂ L₁ L₀ Li Lm Lh) :
    (mk L₂ : FiveHalvesSkeinModule o R 1 1 b₁ b₀ b₀ b₁ 1 1 b₁ b₀ b₀ b₁ 1) +
      b₁ • mk L₁ + b₀ • mk L₀ + b₀ • mk Li + b₁ • mk Lm + mk Lh = 0 := by
  have h0 := mk_sextuple o R 1 1 b₁ b₀ b₀ b₁ 1 1 b₁ b₀ b₀ b₁ 1 h
  rw [Units.val_one, one_smul, one_smul] at h0
  exact h0

/-! ### The opposite orientation -/

/-- **Reversing the orientation exchanges the two families of coefficients.**  For the manifold
with the opposite orientation, the inverse of `a`, and the primed and the unprimed coefficients
exchanged, the relations span the same submodule: the six tangles of the relation (i) for the
opposite orientation are the mirror images of the six tangles, those of the relation (ī), and a
positive twist of the framing for the opposite orientation is a negative twist.  So the module
does not depend on which of the two mirror images is drawn as the tangle `2`, up to this change
of the coefficients. -/
theorem span_relators_neg [T2Space M] :
    Submodule.span R (relators (-o) R a⁻¹ b₂' b₁' b₀' bi' bm' bh' b₂ b₁ b₀ bi bm bh) =
      Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') := by
  have key : ∀ (o : Manifold.Orientation I M) (a b₂ : Rˣ) (b₁ b₀ bi bm : R) (bh b₂' : Rˣ)
      (b₁' b₀' bi' bm' : R) (bh' : Rˣ),
      Submodule.span R (relators (-o) R a⁻¹ b₂' b₁' b₀' bi' bm' bh' b₂ b₁ b₀ bi bm bh) ≤
        Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') := by
    intro o a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh'
    rw [Submodule.span_le]
    rintro r ((h | h) | ⟨L, L', hL, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inr h))
    · rw [Manifold.Orientation.neg_neg] at h
      exact Submodule.subset_span (Or.inl (Or.inl h))
    · obtain ⟨X, Y, hX, hY, hXY⟩ := KCF.exists_isFramingTwist_of_neg hL
      have hmem : Finsupp.single (classOf Y) (1 : R) - (a : R) • Finsupp.single (classOf X) 1 ∈
          Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') :=
        Submodule.subset_span (Or.inr ⟨X, Y, hXY, rfl⟩)
      rw [classOf_eq_of_isotopic hX, classOf_eq_of_isotopic hY] at hmem
      have h2 := Submodule.smul_mem _ (-((a⁻¹ : Rˣ) : R)) hmem
      have e : (-((a⁻¹ : Rˣ) : R)) • (Finsupp.single (classOf L) (1 : R) -
          (a : R) • Finsupp.single (classOf L') 1) =
          Finsupp.single (classOf L') (1 : R) -
            ((a⁻¹ : Rˣ) : R) • Finsupp.single (classOf L) 1 := by
        rw [smul_sub, smul_smul, neg_mul, Units.inv_mul, neg_smul, neg_smul, one_smul]
        abel
      rw [e] at h2
      exact h2
  refine le_antisymm (key o a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') ?_
  have h := key (-o) a⁻¹ b₂' b₁' b₀' bi' bm' bh' b₂ b₁ b₀ bi bm bh
  rwa [Manifold.Orientation.neg_neg, inv_inv] at h

/-- **The 5/2-skein module of the manifold with the opposite orientation.**  It is the
5/2-skein module of the manifold for the inverse of `a` and the primed and the unprimed
coefficients exchanged: there is a linear equivalence which sends the class of every framed
link to its class. -/
theorem exists_linearEquiv_neg [T2Space M] :
    ∃ e : FiveHalvesSkeinModule (-o) R a⁻¹ b₂' b₁' b₀' bi' bm' bh' b₂ b₁ b₀ bi bm bh ≃ₗ[R]
        FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh',
      ∀ L : FramedLink I M, e (mk L) = mk L :=
  ⟨Submodule.quotEquivOfEq _ _
    (span_relators_neg o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh'), fun _ => rfl⟩

/-! ### The universal property -/

/-- The classes of framed links span the 5/2-skein module. -/
theorem span_range_mk :
    Submodule.span R (Set.range fun L : FramedLink I M =>
      (mk L : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh')) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective
    (Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh')) y
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | single c r =>
    obtain ⟨L, rfl⟩ := exists_classOf c
    have : (Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh')).mkQ
        (Finsupp.single (classOf L) r) =
        r • (mk L : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') := by
      show _ = r •
        (Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh')).mkQ
          (Finsupp.single (classOf L) 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- **Universal property of the 5/2-skein module.**  A function `f` on framed links with values
in an `R`-module which is constant on isotopy classes, satisfies the relation (i) for every six
links of a 5/2-skein relation, the relation (ī) with the primed coefficients for every six links
of a 5/2-skein relation of the manifold with the opposite orientation, and `f L⁽¹⁾ = a • f L`
for every positive twist of the framing, is induced by exactly one linear map on the 5/2-skein
module. -/
theorem existsUnique_lift {N : Type*} [AddCommGroup N] [Module R N] (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hrel : ∀ L₂ L₁ L₀ Li Lm Lh : FramedLink I M, IsSextuple o L₂ L₁ L₀ Li Lm Lh →
      (b₂ : R) • f L₂ + b₁ • f L₁ + b₀ • f L₀ + bi • f Li + bm • f Lm + (bh : R) • f Lh = 0)
    (hmir : ∀ L₂ L₁ L₀ Li Lm Lh : FramedLink I M, IsSextuple (-o) L₂ L₁ L₀ Li Lm Lh →
      (b₂' : R) • f L₂ + b₁' • f L₁ + b₀' • f L₀ + bi' • f Li + bm' • f Lm +
        (bh' : R) • f Lh = 0)
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L) :
    ∃! Φ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' →ₗ[R] N,
      ∀ L, Φ (mk L) = f L := by
  have hs : ∀ L : FramedLink I M, liftFree R f hiso (Finsupp.single (classOf L) 1) = f L :=
    fun L => by rw [liftFree_single, one_smul]
  have hker : Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') ≤
      LinearMap.ker (liftFree R f hiso) := by
    rw [Submodule.span_le]
    rintro r ((⟨L₂, L₁, L₀, Li, Lm, Lh, h, rfl⟩ | ⟨L₂, L₁, L₀, Li, Lm, Lh, h, rfl⟩) |
      ⟨L, L', h, rfl⟩)
    · show liftFree R f hiso ((b₂ : R) • (Finsupp.single (classOf L₂) 1 : LinkClass I M →₀ R) +
        b₁ • (Finsupp.single (classOf L₁) 1 : LinkClass I M →₀ R) +
        b₀ • (Finsupp.single (classOf L₀) 1 : LinkClass I M →₀ R) +
        bi • (Finsupp.single (classOf Li) 1 : LinkClass I M →₀ R) +
        bm • (Finsupp.single (classOf Lm) 1 : LinkClass I M →₀ R) +
        (bh : R) • (Finsupp.single (classOf Lh) 1 : LinkClass I M →₀ R)) = 0
      simp only [map_add, map_smul, hs]
      exact hrel L₂ L₁ L₀ Li Lm Lh h
    · show liftFree R f hiso ((b₂' : R) • (Finsupp.single (classOf L₂) 1 : LinkClass I M →₀ R) +
        b₁' • (Finsupp.single (classOf L₁) 1 : LinkClass I M →₀ R) +
        b₀' • (Finsupp.single (classOf L₀) 1 : LinkClass I M →₀ R) +
        bi' • (Finsupp.single (classOf Li) 1 : LinkClass I M →₀ R) +
        bm' • (Finsupp.single (classOf Lm) 1 : LinkClass I M →₀ R) +
        (bh' : R) • (Finsupp.single (classOf Lh) 1 : LinkClass I M →₀ R)) = 0
      simp only [map_add, map_smul, hs]
      exact hmir L₂ L₁ L₀ Li Lm Lh h
    · show liftFree R f hiso ((Finsupp.single (classOf L') 1 : LinkClass I M →₀ R) -
        (a : R) • (Finsupp.single (classOf L) 1 : LinkClass I M →₀ R)) = 0
      rw [map_sub, map_smul, hs, hs, htwist L L' h, sub_self]
  refine ⟨(Submodule.span R (relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh')).liftQ
    (liftFree R f hiso) hker, hs, ?_⟩
  intro Φ hΦ
  apply LinearMap.ext_on_range (span_range_mk o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh')
  intro L
  rw [hΦ L]
  exact (hs L).symm

/-! ### Two functionals -/

/-- **The augmentation.**  When `a = 1` and the coefficients of each of the relations (i) and
(ī) add up to zero, there is a linear functional on the 5/2-skein module which takes the value
`1` on the class of every framed link. -/
theorem exists_augmentation (ha : (a : R) = 1)
    (hb : (b₂ : R) + b₁ + b₀ + bi + bm + bh = 0)
    (hb' : (b₂' : R) + b₁' + b₀' + bi' + bm' + bh' = 0) :
    ∃ ε : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' →ₗ[R] R,
      ∀ L, ε (mk L) = 1 := by
  obtain ⟨ε, hε, -⟩ := existsUnique_lift o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh'
    (fun _ : FramedLink I M => (1 : R)) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => by simpa using hb) (fun _ _ _ _ _ _ _ => by simpa using hb')
    (fun _ _ _ => by simp [ha])
  exact ⟨ε, hε⟩

/-- When `a = 1` and the coefficients of each relation add up to zero, over a non-trivial ring,
no framed link has class zero in the 5/2-skein module. -/
theorem mk_ne_zero [Nontrivial R] (ha : (a : R) = 1)
    (hb : (b₂ : R) + b₁ + b₀ + bi + bm + bh = 0)
    (hb' : (b₂' : R) + b₁' + b₀' + bi' + bm' + bh' = 0) (L : FramedLink I M) :
    (mk L : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' ha hb hb'
  intro h
  have := hε L
  rw [h, map_zero] at this
  exact zero_ne_one this

open Classical in
/-- **The coefficient of the empty link.**  There is a linear functional on the 5/2-skein module
which takes the value `1` on the class of the empty link and `0` on the class of every other
framed link: no relation involves the empty link. -/
theorem exists_emptyCoefficient [T2Space M] :
    ∃ f : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' →ₗ[R] R,
      f (mk ∅) = 1 ∧ ∀ L : FramedLink I M, L ≠ ∅ → f (mk L) = 0 := by
  obtain ⟨f, hf, -⟩ := existsUnique_lift o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh'
    (fun L : FramedLink I M => if L = ∅ then (1 : R) else 0)
    (fun L L' h => by simp only [h.eq_empty_iff])
    (fun L₂ L₁ L₀ Li Lm Lh h => by
      obtain ⟨h2, h1, h0, hi, hm, hh⟩ := h.nonempty
      simp [FramedLink.ne_empty_of_nonempty h2, FramedLink.ne_empty_of_nonempty h1,
        FramedLink.ne_empty_of_nonempty h0, FramedLink.ne_empty_of_nonempty hi,
        FramedLink.ne_empty_of_nonempty hm, FramedLink.ne_empty_of_nonempty hh])
    (fun L₂ L₁ L₀ Li Lm Lh h => by
      obtain ⟨h2, h1, h0, hi, hm, hh⟩ := h.nonempty
      simp [FramedLink.ne_empty_of_nonempty h2, FramedLink.ne_empty_of_nonempty h1,
        FramedLink.ne_empty_of_nonempty h0, FramedLink.ne_empty_of_nonempty hi,
        FramedLink.ne_empty_of_nonempty hm, FramedLink.ne_empty_of_nonempty hh])
    (fun L L' h => by
      simp [FramedLink.ne_empty_of_nonempty h.nonempty.1,
        FramedLink.ne_empty_of_nonempty h.nonempty.2])
  exact ⟨f, by rw [hf, if_pos rfl], fun L hL => by rw [hf, if_neg hL]⟩

/-- **The empty link is a member of the basis which no relation touches.**  Over a non-trivial
ring the class of the empty link does not lie in the submodule spanned by the classes of the
other framed links; in particular it is not zero. -/
theorem mk_empty_notMem_span [T2Space M] [Nontrivial R] :
    (mk ∅ : FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') ∉
      Submodule.span R (mk '' {L : FramedLink I M | L ≠ ∅}) := by
  obtain ⟨f, hf, hf0⟩ := exists_emptyCoefficient o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh'
  intro h
  have hle : Submodule.span R (mk '' {L : FramedLink I M | L ≠ ∅}) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro x ⟨L, hL, rfl⟩
    exact hf0 L hL
  have := hle h
  rw [LinearMap.mem_ker, hf] at this
  exact one_ne_zero this

/-! ### Manifolds of dimension other than three -/

/-- **Outside dimension three there are no relations.**  In an oriented manifold whose dimension
is not three there are no coordinate balls of `ℝ³`, so the submodule of relations has no
generators. -/
theorem relators_eq_empty (h3 : Module.finrank ℝ E ≠ 3) :
    relators o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ((⟨L₂, L₁, L₀, Li, Lm, Lh, h, -⟩ | ⟨L₂, L₁, L₀, Li, Lm, Lh, h, -⟩) |
    ⟨L, L', ⟨φ, hφ, -⟩, -⟩)
  · exact h3 h.finrank_eq_three
  · exact h3 h.finrank_eq_three
  · exact h3 hφ.finrank_eq

/-- **Outside dimension three the module is free.**  In an oriented manifold whose dimension is
not three an element of the free module on the isotopy classes of framed links which vanishes in
the 5/2-skein module is zero. -/
theorem eq_zero_of_finrank_ne (h3 : Module.finrank ℝ E ≠ 3) (x : LinkClass I M →₀ R)
    (hx : (Submodule.Quotient.mk x :
      FiveHalvesSkeinModule o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') = 0) : x = 0 := by
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 hx
  rw [relators_eq_empty o R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' h3,
    Submodule.span_empty] at h1
  exact (Submodule.mem_bot _).1 h1

end Module

section Euclidean

/-! ### The relations in `ℝ³` -/

open HopfTriple

open Manifold.Orientation (euclidean)

variable (R : Type*) [CommRing R] (a b₂ : Rˣ) (b₁ b₀ bi bm : R) (bh b₂' : Rˣ)
  (b₁' b₀' bi' bm' : R) (bh' : Rˣ)

/-- **The relation (i) among six explicit links of `ℝ³`.**  For the six links of
`Skein.FiveHalvesSkeinModule.isSextuple_hopf` on a torus in `ℝ³`: the Hopf link of a meridian
and the outer equator, the link of the same two circles crossing the other way, the two knots
winding once around the torus in each direction, and the two knots obtained from these by a
full turn of their two arcs near the crossing. -/
theorem mk_hopf :
    (b₂ : R) • mk twoLink + b₁ • mk plusLink + b₀ • mk zeroLink + bi • mk inftyLink +
        bm • mk minusLink + (bh : R) • mk minusHalfLink =
      (0 : FiveHalvesSkeinModule (euclidean 3) R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') :=
  mk_sextuple (euclidean 3) R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' isSextuple_hopf

/-- **The relation (ī) among six explicit links of `ℝ³`.**  For the six links of
`Skein.FiveHalvesSkeinModule.isSextuple_hopf_neg`, with the primed coefficients: the two links
of two components have exchanged their places, and the two arcs of the two knots are turned
about each other in the other direction. -/
theorem mk_hopf_mirror :
    (b₂' : R) • mk minusTwoLink + b₁' • mk minusLink + b₀' • mk zeroLink + bi' • mk inftyLink +
        bm' • mk plusLink + (bh' : R) • mk halfLink =
      (0 : FiveHalvesSkeinModule (euclidean 3) R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') :=
  mk_sextuple_neg (euclidean 3) R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' isSextuple_hopf_neg

/-- **The framing relation in `ℝ³`.**  There are two framed knots of `ℝ³` related by a positive
twist of the framing, and the class of the twisted one is `a` times the class of the other. -/
theorem exists_isFramingTwist_mk :
    ∃ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsFramingTwist (euclidean 3) L L' ∧
      (mk L' : FiveHalvesSkeinModule (euclidean 3) R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh') =
        (a : R) • mk L := by
  obtain ⟨L, L', -, -, h⟩ := exists_isFramingTwist_torusChart
  exact ⟨L, L', h, mk_framingTwist (euclidean 3) R a b₂ b₁ b₀ bi bm bh b₂' b₁' b₀' bi' bm' bh' h⟩

end Euclidean

end FiveHalvesSkeinModule

end Skein

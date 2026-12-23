/-
Tests for vertical arcs and vertical knots in a thickened surface.
-/
import Canon.Skein.VerticalArc
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Lemmas.Skein.HelixBandPoints
import Canon.Lemmas.QuantumTrace.TriangleCurve

/-!
# Tests for `Skein.StatedSurfaceTangle.IsVerticalArc` and `IsVerticalKnot`

The tests are stated for the vertical arcs and the vertical knots of a thickened surface,
`Skein.StatedSurfaceTangle.IsVerticalArc` and `Skein.StatedSurfaceTangle.IsVerticalKnot`: the
tangles are stated tangles of a surface, their ends lie over the boundary of the surface and
carry the two signs.  A first section holds the facts about the end points in the form
`Skein.StatedTangle.IsVerticalArc`, with any end locus and any labels, for the tests of other
modules.

Vertical arcs.

* Properties: the end points are points of the tangle on its two ends, over distinct points of
  the boundary of the surface; the ends are determined by the end points and the states; a
  vertical arc can be run through in either direction, and its end points and states are
  determined up to this reversal; the higher end is well defined; the tangle is made of vertical
  segments and projects to an embedded arc.
* Real examples, given by equations: over every embedded arc of a surface that joins two points
  of the boundary there are vertical arcs; the arc across the thickened strip, which joins the
  two boundary lines; the U-turn of the thickened half-plane, over the embedded arc
  `t ↦ (t (1 - t), t)` with both ends on the boundary line, either end being the higher one.
* The ideal triangle: the corner arc from the middle of the side `k + 1` to the middle of the
  side `k`, and the arc that leaves the side `k` and returns to it, with either end the higher
  one; every vertical arc of the thickened ideal triangle has its end points over two different
  points of the sides.
* Things that fail: a tangle without points; the arc across the strip with its states exchanged,
  or from a point that is not an end point; the teardrop, a vertically framed arc whose
  projection is a closed curve and not an embedded arc; the band with one full turn across the
  strip, whose framing is vertical at its two ends only.

Vertical knots.

* Properties: a description by equations, from which the curve is a smooth immersed closed curve
  of period `1` in the interior of the surface; the tangle has no ends, projects onto the curve
  and is made of vertical segments; the knot runs once around its curve.
* Real examples, given by equations: the cylinder over the unit circle of the plane; the lift
  of the figure-eight curve `t ↦ (sin 2πt, sin 4πt)`, whose double point is removed by the
  heights `cos 2πt`.
* Things that fail: a tangle without points; a vertical arc; a constant curve; the circle run
  through twice; the cylinder over the unit circle, for the circle of radius `2`; a link of two
  cylinders over the unit circle.
-/

namespace Skein.VerticalArcSanity

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The end points, for any end locus and any labels

The first facts about the end points of a vertical arc, in the form
`Skein.StatedTangle.IsVerticalArc` of the notion, with any end locus and any labels.  The tests
of the two notions are stated below for the stated tangles of a surface; these forms serve the
tests of other modules, whose tangles are given with an end locus and a type of labels. -/

section General

variable {X : Set S} {L : Type*} {T : StatedTangle I X L} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L}

/-- The starting point of a vertical arc is a point of the tangle. -/
theorem left_mem (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁ ∈ T.1.1 := by
  obtain ⟨a, -, hT, -, -, -, rfl, -⟩ := h
  rw [hT, bandSystemSet_fin_zero_one]
  exact ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩

/-- The final point of a vertical arc is a point of the tangle. -/
theorem right_mem (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₂ ∈ T.1.1 := by
  obtain ⟨a, -, hT, -, -, -, -, rfl⟩ := h
  rw [hT, bandSystemSet_fin_zero_one]
  exact ⟨(1, 0), ⟨by simp, by simp⟩, rfl⟩

/-- The starting point of a vertical arc lies on the end with the first label. -/
theorem left_mem_ends (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁ ∈ T.1.2 ε₁ := by
  obtain ⟨a, -, hT, -, -, -, rfl, -⟩ := h
  rw [hT, mem_bandEnds_fin_one]
  exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩

/-- The final point of a vertical arc lies on the end with the second label. -/
theorem right_mem_ends (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₂ ∈ T.1.2 ε₂ := by
  obtain ⟨a, -, hT, -, -, -, -, rfl⟩ := h
  rw [hT, mem_bandEnds_fin_one]
  exact ⟨0, by simp, Or.inr ⟨rfl, rfl⟩⟩

/-- The two end points of a vertical arc lie over distinct points of the surface: the projection
of the arc is an embedded arc, not a closed curve. -/
theorem fst_ne (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁.1 ≠ p₂.1 := by
  obtain ⟨a, -, -, -, -, hinj, rfl, rfl⟩ := h
  intro e
  have := hinj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e
  exact zero_ne_one this

/-- The points of the tangle over the first end point of a vertical arc are the points of the
end with the first label, those over the second end point are the points of the end with the
second label, and there are no other points on the ends: a point `q` lies on the ends with
label `l` exactly when it is a point of the tangle over an end point whose label is `l`. -/
theorem mem_ends_iff (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (l : L) (q : S × ℝ) :
    q ∈ T.1.2 l ↔ q ∈ T.1.1 ∧ ((q.1 = p₁.1 ∧ ε₁ = l) ∨ (q.1 = p₂.1 ∧ ε₂ = l)) := by
  obtain ⟨a, -, hT, hv, -, hinj, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [hT, mem_bandEnds_fin_one, bandSystemSet_fin_zero_one]
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · exact ⟨⟨(0, s), ⟨h0, hs⟩, rfl⟩, Or.inl ⟨hv 0 h0 s hs, hl⟩⟩
    · exact ⟨⟨(1, s), ⟨h1, hs⟩, rfl⟩, Or.inr ⟨hv 1 h1 s hs, hl⟩⟩
  · rintro ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, ⟨e, hl⟩ | ⟨e, hl⟩⟩
    · have ht0 : t = 0 := hinj ht h0 ((hv t ht s hs).symm.trans e)
      subst ht0
      exact ⟨s, hs, Or.inl ⟨hl, rfl⟩⟩
    · have ht1 : t = 1 := hinj ht h1 ((hv t ht s hs).symm.trans e)
      subst ht1
      exact ⟨s, hs, Or.inr ⟨hl, rfl⟩⟩

/-- A vertical arc determines its two end points in the surface and their labels, up to
exchanging the two ends: two descriptions of one tangle as a vertical arc agree, or they are
reverse to each other. -/
theorem eq_or_eq_swap {q₁ q₂ : S × ℝ} {δ₁ δ₂ : L} (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h' : T.IsVerticalArc q₁ q₂ δ₁ δ₂) :
    (q₁.1 = p₁.1 ∧ q₂.1 = p₂.1 ∧ δ₁ = ε₁ ∧ δ₂ = ε₂) ∨
      (q₁.1 = p₂.1 ∧ q₂.1 = p₁.1 ∧ δ₁ = ε₂ ∧ δ₂ = ε₁) := by
  have hne := fst_ne h'
  have hne' := fst_ne h
  have e1 := ((mem_ends_iff h δ₁ q₁).1 (left_mem_ends h')).2
  have e2 := ((mem_ends_iff h δ₂ q₂).1 (right_mem_ends h')).2
  rcases e1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases e2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact absurd (a1.trans a2.symm) hne
  · exact Or.inl ⟨a1, a2, b1.symm, b2.symm⟩
  · exact Or.inr ⟨a1, a2, b1.symm, b2.symm⟩
  · exact absurd (a1.trans a2.symm) hne

/-- The labels of a vertical arc with given end points are determined by the tangle. -/
theorem label_eq {δ₁ δ₂ : L} (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h' : T.IsVerticalArc p₁ p₂ δ₁ δ₂) : δ₁ = ε₁ ∧ δ₂ = ε₂ := by
  rcases eq_or_eq_swap h h' with ⟨-, -, e1, e2⟩ | ⟨e, -, -, -⟩
  · exact ⟨e1, e2⟩
  · exact absurd e (fst_ne h)

/-- For a vertical arc with both end points over the same connected component of the end locus,
it is well defined which of the two ends is the higher one: a point of the tangle over the first
end point is lower than a point of the tangle over the second end point exactly when the first
end point is lower than the second. -/
theorem lt_iff_lt (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (hc : connectedComponentIn X p₁.1 = connectedComponentIn X p₂.1) {q₁ q₂ : S × ℝ}
    (hq₁ : q₁ ∈ T.1.1) (hq₂ : q₂ ∈ T.1.1) (e₁ : q₁.1 = p₁.1) (e₂ : q₂.1 = p₂.1) :
    q₁.2 < q₂.2 ↔ p₁.2 < p₂.2 := by
  have hne := fst_ne h
  obtain ⟨a, ha, hT, hv, -, hinj, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [hT, bandSystemSet_fin_zero_one] at hq₁ hq₂
  obtain ⟨⟨t₁, s₁⟩, ⟨ht₁, hs₁⟩, rfl⟩ := hq₁
  obtain ⟨⟨t₂, s₂⟩, ⟨ht₂, hs₂⟩, rfl⟩ := hq₂
  have e1 : t₁ = 0 := hinj ht₁ h0 ((hv t₁ ht₁ s₁ hs₁).symm.trans e₁)
  have e2 : t₂ = 1 := hinj ht₂ h1 ((hv t₂ ht₂ s₂ hs₂).symm.trans e₂)
  subst e1 e2
  -- the difference of heights along the segment from `(0, 0)` to `(s₁, s₂)` never vanishes
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, u * s ∈ Icc (-1 : ℝ) 1 := by
    intro u hu s hs
    constructor <;> nlinarith [hu.1, hu.2, hs.1, hs.2]
  let g : ℝ → ℝ := fun u => (a (0, u * s₁)).2 - (a (1, u * s₂)).2
  have hg : ContinuousOn g (Icc 0 1) := by
    have hcont : ContinuousOn a bandRect := (ha.1.2.1 0).continuousOn
    have c1 : ContinuousOn (fun u : ℝ => a (0, u * s₁)) (Icc 0 1) :=
      hcont.comp (by fun_prop) fun u hu => ⟨h0, hmem u hu s₁ hs₁⟩
    have c2 : ContinuousOn (fun u : ℝ => a (1, u * s₂)) (Icc 0 1) :=
      hcont.comp (by fun_prop) fun u hu => ⟨h1, hmem u hu s₂ hs₂⟩
    exact (continuous_snd.comp_continuousOn c1).sub (continuous_snd.comp_continuousOn c2)
  have hg0 : ∀ u ∈ Icc (0 : ℝ) 1, g u ≠ 0 := by
    intro u hu hgu
    have m1 := hmem u hu s₁ hs₁
    have m2 := hmem u hu s₂ hs₂
    have hB : ∀ p ∈ bandRect,
        a p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a := by
      intro p hp
      rw [bandSystemSet_fin_zero_one]
      exact ⟨p, hp, rfl⟩
    have key := ha.2.2.2 (a (0, u * s₁)) (hB _ ⟨h0, m1⟩) (a (1, u * s₂)) (hB _ ⟨h1, m2⟩)
      ((ha.1.2.2.2.2.1 0 _ ⟨h0, m1⟩).2 (Or.inl rfl))
      ((ha.1.2.2.2.2.1 0 _ ⟨h1, m2⟩).2 (Or.inr rfl))
      (by rw [hv 0 h0 _ m1, hv 1 h1 _ m2]; exact hc) (sub_eq_zero.1 hgu)
    apply hne
    rw [← hv 0 h0 _ m1, ← hv 1 h1 _ m2, key]
  have hg0' : g 0 = (a (0, 0)).2 - (a (1, 0)).2 := by simp [g]
  have hg1' : g 1 = (a (0, s₁)).2 - (a (1, s₂)).2 := by simp [g]
  rw [← sub_neg, ← sub_neg (a := (a (0, 0)).2), ← hg0', ← hg1']
  constructor
  · intro hlt
    by_contra hcon
    have hpos : 0 < g 0 := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm (hg0 0 h0))
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc' zero_le_one hg ⟨hlt.le, hpos.le⟩
    exact hg0 u hu hgu
  · intro hlt
    by_contra hcon
    have hpos : 0 < g 1 := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm (hg0 1 h1))
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc zero_le_one hg ⟨hlt.le, hpos.le⟩
    exact hg0 u hu hgu

end General

/-- A tangle without points is not a vertical arc. -/
theorem not_isVerticalArc_of_eq_empty {X : Set S} {L : Type*} {T : StatedTangle I X L}
    (hT : T.1.1 = ∅) (p₁ p₂ : S × ℝ) (ε₁ ε₂ : L) : ¬ T.IsVerticalArc p₁ p₂ ε₁ ε₂ := by
  intro h
  have := left_mem h
  rw [hT] at this
  exact this

variable [IsManifold I ∞ S]

/-! ### Properties -/

section Properties

variable {T : StatedSurfaceTangle I S} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : ℤˣ}

/-- The starting point of a vertical arc is a point of the tangle. -/
theorem left_mem_of_isVerticalArc (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁ ∈ T.1.1 :=
  left_mem h

/-- The final point of a vertical arc is a point of the tangle. -/
theorem right_mem_of_isVerticalArc (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₂ ∈ T.1.1 :=
  right_mem h

/-- The starting point of a vertical arc lies on the end with the first state. -/
theorem left_mem_ends_of_isVerticalArc (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁ ∈ T.1.2 ε₁ :=
  left_mem_ends h

/-- The final point of a vertical arc lies on the end with the second state. -/
theorem right_mem_ends_of_isVerticalArc (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₂ ∈ T.1.2 ε₂ :=
  right_mem_ends h

/-- The starting point of a vertical arc lies over the boundary of the surface. -/
theorem left_fst_mem (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁.1 ∈ I.boundary S := by
  obtain ⟨a, ha, -, -, -, -, rfl, -⟩ := h
  exact (ha.2.1 0 0 (by simp) 0 (by simp)).1

/-- The final point of a vertical arc lies over the boundary of the surface. -/
theorem right_fst_mem (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₂.1 ∈ I.boundary S := by
  obtain ⟨a, ha, -, -, -, -, -, rfl⟩ := h
  exact (ha.2.1 0 1 (by simp) 0 (by simp)).1

/-- The two end points of a vertical arc lie over distinct points of the surface: the projection
of the arc is an embedded arc, not a closed curve. -/
theorem fst_ne_of_isVerticalArc (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : p₁.1 ≠ p₂.1 :=
  fst_ne h

/-- The two end points of a vertical arc are boundary points of the thickened surface. -/
theorem left_mem_boundary (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) :
    p₁ ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  obtain ⟨a, ha, -, -, -, -, rfl, -⟩ := h
  exact (ha.1.2.2.2.2.1 0 (0, 0) ⟨by simp, by simp⟩).2 (Or.inl rfl)

/-- The two end points of a vertical arc are boundary points of the thickened surface. -/
theorem right_mem_boundary (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) :
    p₂ ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  obtain ⟨a, ha, -, -, -, -, -, rfl⟩ := h
  exact (ha.1.2.2.2.2.1 0 (1, 0) ⟨by simp, by simp⟩).2 (Or.inr rfl)

/-- If the two end points of a vertical arc lie over the same connected component of the
boundary of the surface, then their heights are different. -/
theorem snd_ne (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (hc : connectedComponentIn (I.boundary S) p₁.1 = connectedComponentIn (I.boundary S) p₂.1) :
    p₁.2 ≠ p₂.2 := by
  intro e
  have h1 := left_mem h
  have h2 := right_mem h
  have hne := fst_ne h
  have hb1 := left_mem_boundary h
  have hb2 := right_mem_boundary h
  obtain ⟨a, ha, hT, -, -, -, -, -⟩ := h
  rw [hT] at h1 h2
  exact hne (congrArg Prod.fst (ha.2.2.2 p₁ h1 p₂ h2 hb1 hb2 hc e))


/-- The points of the tangle over the first end point of a vertical arc are the points of the
end with the first state, those over the second end point are the points of the end with the
second state, and there are no other points on the ends: a point `q` lies on the ends with
state `l` exactly when it is a point of the tangle over an end point whose state is `l`. -/
theorem mem_ends_iff_of_isVerticalArc (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (l : ℤˣ) (q : S × ℝ) :
    q ∈ T.1.2 l ↔ q ∈ T.1.1 ∧ ((q.1 = p₁.1 ∧ ε₁ = l) ∨ (q.1 = p₂.1 ∧ ε₂ = l)) :=
  mem_ends_iff h l q

/-- A vertical arc determines its two end points in the surface and their states, up to
exchanging the two ends: two descriptions of one tangle as a vertical arc agree, or they are
reverse to each other. -/
theorem eq_or_eq_swap_of_isVerticalArc {q₁ q₂ : S × ℝ} {δ₁ δ₂ : ℤˣ}
    (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (h' : T.IsVerticalArc q₁ q₂ δ₁ δ₂) :
    (q₁.1 = p₁.1 ∧ q₂.1 = p₂.1 ∧ δ₁ = ε₁ ∧ δ₂ = ε₂) ∨
      (q₁.1 = p₂.1 ∧ q₂.1 = p₁.1 ∧ δ₁ = ε₂ ∧ δ₂ = ε₁) :=
  eq_or_eq_swap h h'

/-- The states of a vertical arc with given end points are determined by the tangle: they can be
neither exchanged nor replaced. -/
theorem state_eq_of_isVerticalArc {δ₁ δ₂ : ℤˣ} (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h' : T.IsVerticalArc p₁ p₂ δ₁ δ₂) : δ₁ = ε₁ ∧ δ₂ = ε₂ :=
  label_eq h h'

/-- A boundary point of a vertical arc lies over one of its two end points. -/
theorem fst_eq_of_mem_boundary (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) {q : S × ℝ} (hq : q ∈ T.1.1)
    (hb : q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : q.1 = p₁.1 ∨ q.1 = p₂.1 := by
  obtain ⟨a, ha, hT, hv, -, -, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [hT, bandSystemSet_fin_zero_one] at hq
  obtain ⟨⟨t, s⟩, hts, rfl⟩ := hq
  rcases (ha.1.2.2.2.2.1 0 (t, s) hts).1 hb with e | e
  · left
    simp only at e
    subst e
    exact hv 0 h0 s hts.2
  · right
    simp only at e
    subst e
    exact hv 1 h1 s hts.2

/-- The framing of a vertical arc is vertical: through every point of the tangle there is a
vertical segment of positive length contained in the tangle. -/
theorem exists_vertical_segment (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) {q : S × ℝ} (hq : q ∈ T.1.1) :
    ∃ u v : ℝ, u < v ∧ q.2 ∈ Icc u v ∧ ∀ x ∈ Icc u v, (q.1, x) ∈ T.1.1 := by
  obtain ⟨a, ha, hT, hv, hm, -, -, -⟩ := h
  rw [hT, bandSystemSet_fin_zero_one] at hq ⊢
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := hq
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hcont : ContinuousOn (fun s' : ℝ => (a (t, s')).2) (Icc (-1) 1) := by
    have h1 : ContinuousOn a bandRect := (ha.1.2.1 0).continuousOn
    have h2 : ContinuousOn (fun s' : ℝ => a (t, s')) (Icc (-1) 1) :=
      h1.comp (by fun_prop) fun s' hs' => ⟨ht, hs'⟩
    exact continuous_snd.comp_continuousOn h2
  refine ⟨(a (t, -1)).2, (a (t, 1)).2, hm t ht hm1 hp1 (by norm_num),
    ⟨(hm t ht).monotoneOn hm1 hs hs.1, (hm t ht).monotoneOn hs hp1 hs.2⟩, fun x hx => ?_⟩
  obtain ⟨s', hs', rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont hx
  refine ⟨(t, s'), ⟨ht, hs'⟩, Prod.ext ?_ rfl⟩
  exact (hv t ht s' hs').trans (hv t ht s hs).symm

/-- A vertical arc projects to one embedded arc of the surface, which joins the projections of
the two end points: the projection of the tangle is the image of an injective path. -/
theorem exists_path (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) :
    ∃ γ : ℝ → S, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      Prod.fst '' T.1.1 = γ '' Icc 0 1 ∧ γ 0 = p₁.1 ∧ γ 1 = p₂.1 := by
  obtain ⟨a, ha, hT, hv, -, hinj, rfl, rfl⟩ := h
  refine ⟨fun t => (a (t, 0)).1, ?_, hinj, ?_, rfl, rfl⟩
  · have h1 : ContinuousOn a bandRect := (ha.1.2.1 0).continuousOn
    have h2 : ContinuousOn (fun t : ℝ => a (t, 0)) (Icc 0 1) :=
      h1.comp (by fun_prop) fun t ht => ⟨ht, by simp⟩
    exact continuous_fst.comp_continuousOn h2
  · rw [hT, bandSystemSet_fin_zero_one]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, (hv t ht s hs).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨(t, 0), ⟨ht, by simp⟩, rfl⟩, rfl⟩

/-- For a vertical arc with both end points over the same connected component of the boundary
of the surface, it is well defined which of the two ends is the higher one: a point of the tangle
over the first end point is lower than a point of the tangle over the second end point exactly
when the first end point is lower than the second. -/
theorem lt_iff_lt_of_isVerticalArc (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (hc : connectedComponentIn (I.boundary S) p₁.1 = connectedComponentIn (I.boundary S) p₂.1)
    {q₁ q₂ : S × ℝ} (hq₁ : q₁ ∈ T.1.1) (hq₂ : q₂ ∈ T.1.1) (e₁ : q₁.1 = p₁.1)
    (e₂ : q₂.1 = p₂.1) : q₁.2 < q₂.2 ↔ p₁.2 < p₂.2 :=
  lt_iff_lt h hc hq₁ hq₂ e₁ e₂

/-- **A vertical arc may be run through in either direction**: a vertical arc from `p₁` to `p₂`
with states `ε₁`, `ε₂` is a vertical arc from `p₂` to `p₁` with states `ε₂`, `ε₁`. -/
theorem symm (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : T.IsVerticalArc p₂ p₁ ε₂ ε₁ := by
  obtain ⟨a, ha, hT, hv, hm, hinj, rfl, rfl⟩ := h
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℝ) - t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun p => a (1 - p.1, p.2), isTangleParam_reverse ha, ?_, ?_, ?_, ?_, by simp, by simp⟩
  · rw [hT]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet]
      rw [arcBandSet_reverse]
    · simp only
      rw [bandEnds_reverse]
      congr 1
      funext j b
      cases b <;> rfl
  · intro t ht s hs
    exact hv (1 - t) (hmem t ht) s hs
  · intro t ht
    exact hm (1 - t) (hmem t ht)
  · intro t ht t' ht' e
    have := hinj (hmem t ht) (hmem t' ht') e
    linarith

/-- Reversal symmetry of vertical arcs, as an equivalence. -/
theorem isVerticalArc_comm : T.IsVerticalArc p₁ p₂ ε₁ ε₂ ↔ T.IsVerticalArc p₂ p₁ ε₂ ε₁ :=
  ⟨symm, symm⟩

end Properties

/-! ### Examples -/

/-- The tangle of the vertical band over an embedded arc is a vertical arc: if the vertical band
over a curve `γ`, with height function `η` and half-width `r > 0`, is a boundary tangle, and `γ`
is injective on `[0, 1]`, then the tangle of this band with states `ε₁`, `ε₂` is a vertical arc
from `(γ 0, η 0)` to `(γ 1, η 1)`. -/
theorem isVerticalArc_arcTangle {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (h : IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η r))
    (hr : 0 < r) (hinj : InjOn γ (Icc 0 1)) (ε₁ ε₂ : ℤˣ) :
    StatedSurfaceTangle.IsVerticalArc (arcTangle h ε₁ ε₂) (γ 0, η 0) (γ 1, η 1) ε₁ ε₂ := by
  refine ⟨verticalBand γ η r, h, rfl, fun t _ s _ => rfl, fun t _ s _ s' _ hss' => ?_, hinj,
    by simp, by simp⟩
  have := mul_lt_mul_of_pos_left hss' hr
  simpa using this

/-- **Over every embedded arc there are vertical arcs.**  Let `γ` be a curve of `S`, smooth with
nonzero velocity and injective on `[0, 1]`, which meets the boundary of `S` exactly at its two
end points.  Let `η` be a smooth height function and `r > 0`, the two ends having heights further
apart than `2 * r` if they lie over the same connected component of the boundary of `S`.  Then
there is a stated tangle whose points are the points over `γ t` within `r` of the height `η t`,
with the state `ε₁` on the end over `γ 0` and the state `ε₂` on the end over `γ 1`, and it is a
vertical arc from `(γ 0, η 0)` to `(γ 1, η 1)` with states `ε₁`, `ε₂`. -/
theorem exists_isVerticalArc_of_curve {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (ε₁ ε₂ : ℤˣ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1))
    (hγ' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0)
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hr : 0 < r) (hinj : InjOn γ (Icc 0 1))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hht : connectedComponentIn (I.boundary S) (γ 0) = connectedComponentIn (I.boundary S) (γ 1) →
      2 * r < |η 0 - η 1|) :
    ∃ T : StatedSurfaceTangle I S,
      T.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η t| ≤ r} ∧
      (∀ l, T.1.2 l = {p | (ε₁ = l ∧ p.1 = γ 0 ∧ |p.2 - η 0| ≤ r) ∨
        (ε₂ = l ∧ p.1 = γ 1 ∧ |p.2 - η 1| ≤ r)}) ∧
      T.IsVerticalArc (γ 0, η 0) (γ 1, η 1) ε₁ ε₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h := isTangleParam_verticalArc (X := I.boundary S) (fun i : Fin 0 => i.elim0) hγ hγ' hη hr
    hinj hbd ((hbd 0 h0).2 (Or.inl rfl)) ((hbd 1 h1).2 (Or.inr rfl)) hht
  refine ⟨arcTangle h ε₁ ε₂, ?_, fun l => ?_, isVerticalArc_arcTangle h hr hinj ε₁ ε₂⟩
  · rw [arcTangle_bands, image_verticalBand_bandRect _ _ hr]
  · ext p
    exact mem_bandEnds_verticalBand γ η hr ε₁ ε₂ l p

/-- A real example, the arc across the thickened strip `[0, 1] × ℝ`: a stated tangle whose points
lie over the segment `[0, 1] × {0}`, within `r` of the height `h₀ + (h₁ - h₀) x` over `(x, 0)`,
with the state `ε₀` on its end over `(0, 0)` and the state `ε₁` on its end over `(1, 0)`, is a
vertical arc from `((0, 0), h₀)` to `((1, 0), h₁)` with states `ε₀`, `ε₁`.  It joins the two
boundary lines of the strip. -/
theorem isVerticalArc_strip
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {h₀ h₁ r : ℝ} {ε₀ ε₁ : ℤˣ} (hr : 0 < r)
    (hT : T.1.1 = {q | q.1.2 = 0 ∧ |q.2 - (h₀ + (h₁ - h₀) * (q.1.1 : ℝ))| ≤ r})
    (hε : ∀ l, T.1.2 l = {q | q.1.2 = 0 ∧ ((ε₀ = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - h₀| ≤ r) ∨
      (ε₁ = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - h₁| ≤ r))}) :
    T.IsVerticalArc ((0, 0), h₀) ((1, 0), h₁) ε₀ ε₁ := by
  rw [eq_stripTangle hr hT hε]
  have h := isVerticalArc_arcTangle (isTangleParam_stripPath (h₀ := h₀) (h₁ := h₁) hr _) hr
    injOn_stripPath ε₀ ε₁
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, stripPath_zero, stripPath_one] at h
  exact h

/-- The arc across the thickened strip exists: there is a stated tangle with the points and the
ends described in `isVerticalArc_strip`, and it is a vertical arc between its two end points, in
either direction. -/
theorem exists_isVerticalArc_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    ∃ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.1.1 = {q | q.1.2 = 0 ∧ |q.2 - (h₀ + (h₁ - h₀) * (q.1.1 : ℝ))| ≤ r} ∧
      (∀ l, T.1.2 l = {q | q.1.2 = 0 ∧ ((ε₀ = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - h₀| ≤ r) ∨
        (ε₁ = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - h₁| ≤ r))}) ∧
      T.IsVerticalArc ((0, 0), h₀) ((1, 0), h₁) ε₀ ε₁ ∧
      T.IsVerticalArc ((1, 0), h₁) ((0, 0), h₀) ε₁ ε₀ := by
  have hT := Set.ext (mem_stripTangle_bands (h₀ := h₀) (h₁ := h₁) hr ε₀ ε₁)
  have hε := fun l => Set.ext (mem_stripTangle_ends (h₀ := h₀) (h₁ := h₁) hr ε₀ ε₁ l)
  have h := isVerticalArc_strip hr hT hε
  exact ⟨stripTangle h₀ h₁ r hr ε₀ ε₁, hT, hε, h, symm h⟩

/-- A real example with both ends on one boundary line, the U-turn of the thickened half-plane:
a stated tangle whose points lie over the arc `t ↦ (t (1 - t), t)`, within `1 / 2` of the height
`h₀ + (h₁ - h₀) t`, with the state `ε₀` on its end over the boundary point `(0, 0)` and the state
`ε₁` on its end over the boundary point `(0, 1)`, is a vertical arc from the point at height `h₀`
over `(0, 0)` to the point at height `h₁` over `(0, 1)`, with states `ε₀`, `ε₁`.  The first end
is the lower one when `h₀ < h₁` and the higher one when `h₁ < h₀`. -/
theorem isVerticalArc_uTurn
    {T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)} {h₀ h₁ : ℝ}
    {ε₀ ε₁ : ℤˣ} (hh : 1 < |h₀ - h₁|)
    (hT : T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
      |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2})
    (hε : ∀ l, T.1.2 l = {q | q.1.val 0 = 0 ∧ ((ε₀ = l ∧ q.1.val 1 = 0 ∧ |q.2 - h₀| ≤ 1 / 2) ∨
      (ε₁ = l ∧ q.1.val 1 = 1 ∧ |q.2 - h₁| ≤ 1 / 2))})
    {p₀ p₁ : EuclideanHalfSpace 2 × ℝ} (hp₀ : p₀.1.val 0 = 0 ∧ p₀.1.val 1 = 0 ∧ p₀.2 = h₀)
    (hp₁ : p₁.1.val 0 = 0 ∧ p₁.1.val 1 = 1 ∧ p₁.2 = h₁) :
    T.IsVerticalArc p₀ p₁ ε₀ ε₁ := by
  have e₀ : p₀ = (arch id 0, h₀) :=
    Prod.ext ((eq_arch_iff id (left_mem_Icc.2 zero_le_one) _).2
      ⟨by simpa using hp₀.1, by simpa using hp₀.2.1⟩) hp₀.2.2
  have e₁ : p₁ = (arch id 1, h₁) :=
    Prod.ext ((eq_arch_iff id (right_mem_Icc.2 zero_le_one) _).2
      ⟨by simpa using hp₁.1, by simpa using hp₁.2.1⟩) hp₁.2.2
  rw [eq_uTurnTangle hh hT hε, e₀, e₁]
  have h := isVerticalArc_arcTangle (isTangleParam_uTurn hh) (by norm_num)
    injective_arch_id.injOn ε₀ ε₁
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  exact h

/-- The U-turn exists, with either end the higher one: there is a stated tangle with the points
and the ends described in `isVerticalArc_uTurn`, and it is a vertical arc between the two points
at heights `h₀` and `h₁` over the boundary points `(0, 0)` and `(0, 1)`. -/
theorem exists_isVerticalArc_uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    ∃ (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
      (p₀ p₁ : EuclideanHalfSpace 2 × ℝ),
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
        |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2} ∧
      (p₀.1.val 0 = 0 ∧ p₀.1.val 1 = 0 ∧ p₀.2 = h₀) ∧
      (p₁.1.val 0 = 0 ∧ p₁.1.val 1 = 1 ∧ p₁.2 = h₁) ∧
      T.IsVerticalArc p₀ p₁ ε₀ ε₁ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp₀ : (arch id 0).val 0 = 0 ∧ (arch id 0).val 1 = 0 ∧ h₀ = h₀ := by
    obtain ⟨a, b⟩ := (eq_arch_iff id h0 (arch id 0)).1 rfl
    exact ⟨by simpa using a, by simpa using b, rfl⟩
  have hp₁ : (arch id 1).val 0 = 0 ∧ (arch id 1).val 1 = 1 ∧ h₁ = h₁ := by
    obtain ⟨a, b⟩ := (eq_arch_iff id h1 (arch id 1)).1 rfl
    exact ⟨by simpa using a, by simpa using b, rfl⟩
  exact ⟨uTurnTangle h₀ h₁ hh ε₀ ε₁, (arch id 0, h₀), (arch id 1, h₁), uTurnTangle_bands hh ε₀ ε₁,
    hp₀, hp₁, isVerticalArc_uTurn hh (uTurnTangle_bands hh ε₀ ε₁) (uTurnTangle_ends hh ε₀ ε₁)
      hp₀ hp₁⟩

/-! ### Examples in the ideal triangle -/

section Triangle

variable {F E₀ : Type*} {side : F → Fin 3 → E₀}

/-- A real example in the ideal triangle, the corner arc: in the glued space of a single ideal
triangle `f` whose three sides carry three different labels, for every `k`, any two different
heights `h₀`, `h₁` and any states there is a stated tangle which is a vertical arc from the middle
of the side `k + 1` (barycentric coordinates `0, 1/2, 1/2` at the vertices `k, k + 1, k + 2`), at
the height `h₀` with state `ε₁`, to the middle of the side `k` (coordinates `1/2, 1/2, 0`), at
the height `h₁` with state `ε₂`.  Its points are the points over the segment between these two
points, within `|h₀ - h₁| / 3` of the heights `h₀ + (h₁ - h₀) τ`. -/
theorem exists_isVerticalArc_triangle_corner [Fact (Surface.SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F) (k : Fin 3) {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁)
    (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (Surface.IdealRealization side))
      (y₀ y₁ : Surface.idealTriangle),
      K.1.1 = {p | ∃ τ ∈ Icc (0 : ℝ) 1, ∃ y : Surface.idealTriangle,
        (y : Fin 3 → ℝ) k = τ / 2 ∧ (y : Fin 3 → ℝ) (k + 1) = 1 / 2 ∧
        (y : Fin 3 → ℝ) (k + 2) = (1 - τ) / 2 ∧ p.1 = Surface.IdealRealization.mk side f y ∧
        |p.2 - (h₀ + (h₁ - h₀) * τ)| ≤ |h₀ - h₁| / 3} ∧
      ((y₀ : Fin 3 → ℝ) k = 0 ∧ (y₀ : Fin 3 → ℝ) (k + 1) = 1 / 2 ∧
        (y₀ : Fin 3 → ℝ) (k + 2) = 1 / 2) ∧
      ((y₁ : Fin 3 → ℝ) k = 1 / 2 ∧ (y₁ : Fin 3 → ℝ) (k + 1) = 1 / 2 ∧
        (y₁ : Fin 3 → ℝ) (k + 2) = 0) ∧
      K.IsVerticalArc (Surface.IdealRealization.mk side f y₀, h₀)
        (Surface.IdealRealization.mk side f y₁, h₁) ε₁ ε₂ := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨γ, hγ, hinjγ, h⟩ := exists_isTangleParam_triangle hside f (contDiff_cornerPath k)
    (cornerPath_sum k) (fun _ hτ => cornerPath_mem k hτ)
    (fun τ _ => deriv_cornerPath_ne_zero k τ) (injective_cornerPath k).injOn
    (fun τ _ => cornerPath_eq_zero_iff k τ) hne
  have hr : 0 < |h₀ - h₁| / 3 := div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
  have hK := isVerticalArc_arcTangle h hr hinjγ ε₁ ε₂
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, hγ 0 h0mem, hγ 1 h1mem] at hK
  refine ⟨arcTangle h ε₁ ε₂, ⟨cornerPath k 0, cornerPath_mem k h0mem⟩,
    ⟨cornerPath k 1, cornerPath_mem k h1mem⟩, ?_, by simp, by simp, hK⟩
  rw [arcTangle_bands, image_verticalBand_bandRect _ _ hr]
  ext p
  constructor
  · rintro ⟨τ, hτ, e, hle⟩
    exact ⟨τ, hτ, ⟨cornerPath k τ, cornerPath_mem k hτ⟩, by simp, by simp, by simp,
      e.trans (hγ τ hτ), hle⟩
  · rintro ⟨τ, hτ, y, e0, e1, e2, e, hle⟩
    refine ⟨τ, hτ, ?_, hle⟩
    rw [e, hγ τ hτ]
    congr 1
    refine Subtype.ext (funext fun i => ?_)
    rcases fin_three_cyclic k i with rfl | rfl | rfl <;> simp [e0, e1, e2]

/-- A real example in the ideal triangle, the returning arc: in the glued space of a single
ideal triangle `f` whose three sides carry three different labels, for every `k`, any two
different heights `h₀`, `h₁` and any states there is a stated tangle which is a vertical arc with
both end points on the side `k`, from the point at the parameter `1 / 3` (barycentric coordinates
`2/3, 1/3, 0` at the vertices `k, k + 1, k + 2`), at the height `h₀` with state `ε₁`, to the
point at the parameter `2 / 3` (coordinates `1/3, 2/3, 0`), at the height `h₁` with state `ε₂`.
Either end can be the higher one.  Its points are the points over an arc of parabola, within
`|h₀ - h₁| / 3` of the heights `h₀ + (h₁ - h₀) τ`. -/
theorem exists_isVerticalArc_triangle_return [Fact (Surface.SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F) (k : Fin 3) {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁)
    (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (Surface.IdealRealization side))
      (y₀ y₁ : Surface.idealTriangle),
      K.1.1 = {p | ∃ τ ∈ Icc (0 : ℝ) 1, ∃ y : Surface.idealTriangle,
        (y : Fin 3 → ℝ) k = (1 + (1 - τ) ^ 2) / 3 ∧ (y : Fin 3 → ℝ) (k + 1) = (1 + τ) / 3 ∧
        (y : Fin 3 → ℝ) (k + 2) = τ * (1 - τ) / 3 ∧
        p.1 = Surface.IdealRealization.mk side f y ∧
        |p.2 - (h₀ + (h₁ - h₀) * τ)| ≤ |h₀ - h₁| / 3} ∧
      ((y₀ : Fin 3 → ℝ) k = 2 / 3 ∧ (y₀ : Fin 3 → ℝ) (k + 1) = 1 / 3 ∧
        (y₀ : Fin 3 → ℝ) (k + 2) = 0) ∧
      ((y₁ : Fin 3 → ℝ) k = 1 / 3 ∧ (y₁ : Fin 3 → ℝ) (k + 1) = 2 / 3 ∧
        (y₁ : Fin 3 → ℝ) (k + 2) = 0) ∧
      K.IsVerticalArc (Surface.IdealRealization.mk side f y₀, h₀)
        (Surface.IdealRealization.mk side f y₁, h₁) ε₁ ε₂ := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨γ, hγ, hinjγ, h⟩ := exists_isTangleParam_triangle hside f (contDiff_returnPath k)
    (returnPath_sum k) (fun _ hτ => returnPath_mem k hτ)
    (fun τ _ => deriv_returnPath_ne_zero k τ) (injective_returnPath k).injOn
    (fun _ hτ => returnPath_eq_zero_iff k hτ) hne
  have hr : 0 < |h₀ - h₁| / 3 := div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
  have hK := isVerticalArc_arcTangle h hr hinjγ ε₁ ε₂
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, hγ 0 h0mem, hγ 1 h1mem] at hK
  refine ⟨arcTangle h ε₁ ε₂, ⟨returnPath k 0, returnPath_mem k h0mem⟩,
    ⟨returnPath k 1, returnPath_mem k h1mem⟩, ?_, by norm_num, by norm_num, hK⟩
  rw [arcTangle_bands, image_verticalBand_bandRect _ _ hr]
  ext p
  constructor
  · rintro ⟨τ, hτ, e, hle⟩
    exact ⟨τ, hτ, ⟨returnPath k τ, returnPath_mem k hτ⟩, by simp, by simp, by simp,
      e.trans (hγ τ hτ), hle⟩
  · rintro ⟨τ, hτ, y, e0, e1, e2, e, hle⟩
    refine ⟨τ, hτ, ?_, hle⟩
    rw [e, hγ τ hτ]
    congr 1
    refine Subtype.ext (funext fun i => ?_)
    rcases fin_three_cyclic k i with rfl | rfl | rfl <;> simp [e0, e1, e2]

/-- In the ideal triangle the notion is that of the source: the two end points of a vertical arc
of the thickened ideal triangle lie over two different points of the sides of the triangle
(points with a vanishing barycentric coordinate), so the arc joins two sides or returns to the
side from which it started. -/
theorem exists_side_of_isVerticalArc_triangle [Fact (Surface.SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F)
    {K : StatedSurfaceTangle (𝓡∂ 2) (Surface.IdealRealization side)}
    {p₁ p₂ : Surface.IdealRealization side × ℝ} {ε₁ ε₂ : ℤˣ} (h : K.IsVerticalArc p₁ p₂ ε₁ ε₂) :
    ∃ (y₁ y₂ : Surface.idealTriangle) (j₁ j₂ : Fin 3),
      p₁.1 = Surface.IdealRealization.mk side f y₁ ∧ (y₁ : Fin 3 → ℝ) j₁ = 0 ∧
      p₂.1 = Surface.IdealRealization.mk side f y₂ ∧ (y₂ : Fin 3 → ℝ) j₂ = 0 ∧ y₁ ≠ y₂ := by
  obtain ⟨g₁, y₁, e₁⟩ := Surface.IdealRealization.exists_rep p₁.1
  obtain ⟨g₂, y₂, e₂⟩ := Surface.IdealRealization.exists_rep p₂.1
  obtain rfl := Subsingleton.elim f g₁
  obtain rfl := Subsingleton.elim f g₂
  have hb₁ := left_fst_mem h
  have hb₂ := right_fst_mem h
  rw [← e₁, Surface.IdealRealization.mk_mem_boundary_iff_of_injective hside] at hb₁
  rw [← e₂, Surface.IdealRealization.mk_mem_boundary_iff_of_injective hside] at hb₂
  obtain ⟨j₁, hj₁⟩ := hb₁
  obtain ⟨j₂, hj₂⟩ := hb₂
  refine ⟨y₁, y₂, j₁, j₂, e₁.symm, hj₁, e₂.symm, hj₂, fun e => fst_ne h ?_⟩
  rw [← e₁, ← e₂, e]

end Triangle

/-! ### Things that fail -/

/-- A stated tangle of a surface without points is not a vertical arc. -/
theorem not_isVerticalArc_of_bands_eq_empty {T : StatedSurfaceTangle I S} (hT : T.1.1 = ∅)
    (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ) : ¬ T.IsVerticalArc p₁ p₂ ε₁ ε₂ :=
  not_isVerticalArc_of_eq_empty hT p₁ p₂ ε₁ ε₂

/-- The states of a vertical arc cannot be exchanged: the arc across the thickened strip, with
two different states `ε₀` over `(0, 0)` and `ε₁` over `(1, 0)`, is not a vertical arc between the
same end points with the states in the other order. -/
theorem not_isVerticalArc_strip_swap
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {h₀ h₁ r : ℝ} {ε₀ ε₁ : ℤˣ} (hr : 0 < r)
    (hT : T.1.1 = {q | q.1.2 = 0 ∧ |q.2 - (h₀ + (h₁ - h₀) * (q.1.1 : ℝ))| ≤ r})
    (hε : ∀ l, T.1.2 l = {q | q.1.2 = 0 ∧ ((ε₀ = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - h₀| ≤ r) ∨
      (ε₁ = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - h₁| ≤ r))})
    (hne : ε₀ ≠ ε₁) : ¬ T.IsVerticalArc ((0, 0), h₀) ((1, 0), h₁) ε₁ ε₀ :=
  fun h => hne (label_eq (isVerticalArc_strip hr hT hε) h).2

/-- The end points of a vertical arc are its two end points and no others: the arc across the
thickened strip is not a vertical arc starting from a point over the middle of the strip. -/
theorem not_isVerticalArc_strip_interior
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {p₁ p₂ : (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ε₁ ε₂ : ℤˣ} (hp : (p₁.1.1 : ℝ) = 1 / 2) :
    ¬ T.IsVerticalArc p₁ p₂ ε₁ ε₂ := by
  intro h
  have hb := left_mem_boundary h
  rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
  have := (mem_boundary_strip_iff p₁.1).1 hb.1
  rw [hp] at this
  norm_num at this

/-- The teardrop, a vertically framed arc that leaves the boundary line of the half-plane and
comes back to it at the same point, is not a vertical arc: a stated tangle whose points lie over
the closed curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, within `1 / 4` of the height `t`, is not
a vertical arc, whatever the end points and the states.  Its projection is a closed curve, not an
embedded arc: all its boundary points lie over the point `(0, 0)`. -/
theorem not_isVerticalArc_teardrop {T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (hT : T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
      q.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ |q.2 - t| ≤ 1 / 4})
    (p₁ p₂ : EuclideanHalfSpace 2 × ℝ) (δ₁ δ₂ : ℤˣ) : ¬ T.IsVerticalArc p₁ p₂ δ₁ δ₂ := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key : ∀ q ∈ T.1.1, q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) →
      q.1 = arch teardropCoord 0 := by
    intro q hq hb
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
    have hb0 : q.1.val 0 = 0 := (Manifold.mem_boundary_euclideanHalfSpace_iff q.1).1 hb.1
    rw [hT] at hq
    obtain ⟨t, -, e0, e1, -⟩ := hq
    rw [hb0] at e0
    refine (eq_arch_iff teardropCoord h0 q.1).2 ⟨by rw [hb0]; ring, ?_⟩
    rw [e1, ← e0]
    simp [teardropCoord]
  apply fst_ne h
  rw [key _ (left_mem h) (left_mem_boundary h), key _ (right_mem h) (right_mem_boundary h)]

/-- The teardrop exists: there is a stated tangle of the thickened half-plane with the points
described in `not_isVerticalArc_teardrop`, and it is not a vertical arc. -/
theorem exists_not_isVerticalArc_teardrop (ε : ℤˣ) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
        q.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ |q.2 - t| ≤ 1 / 4} ∧
      ∀ (p₁ p₂ : EuclideanHalfSpace 2 × ℝ) (δ₁ δ₂ : ℤˣ), ¬ T.IsVerticalArc p₁ p₂ δ₁ δ₂ :=
  ⟨teardropTangle ε ε, teardropTangle_bands ε ε,
    not_isVerticalArc_teardrop (teardropTangle_bands ε ε)⟩

/-- An arc whose framing is not vertical is not a vertical arc: a stated tangle of the thickened
strip `[0, 1] × ℝ` whose points form the band with one full turn over the segment `[0, 1] × {0}`,
the points over `(x, s sin 2πx)` at the height `s cos 2πx` for `s` in `[-1, 1]`, is not a
vertical arc, whatever the end points and the states.  Its two ends are vertical segments run
through upwards, as for every stated tangle, its middle line projects to an embedded arc, but
over the middle of the strip the band is upside down. -/
theorem not_isVerticalArc_helix
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : T.1.1 = {q | ∃ s ∈ Icc (-1 : ℝ) 1,
      q.1.2 = s * Real.sin (2 * Real.pi * (q.1.1 : ℝ)) ∧
      q.2 = s * Real.cos (2 * Real.pi * (q.1.1 : ℝ))})
    (p₁ p₂ : (Icc (0 : ℝ) 1 × ℝ) × ℝ) (δ₁ δ₂ : ℤˣ) : ¬ T.IsVerticalArc p₁ p₂ δ₁ δ₂ := by
  rintro ⟨a, ha, hTa, hv, hm, -, -, -⟩
  have hB : bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) =
      helix '' bandRect := by
    rw [image_helix_bandRect, ← hT, hTa]
  exact not_upwards_over_middle_of_helix ha hB fun _ p hp _ =>
    ⟨fun s hs => (hv p.1 hp.1 s hs).trans (hv p.1 hp.1 p.2 hp.2).symm, hm p.1 hp.1⟩

/-- The band with one full turn exists: there is a stated tangle of the thickened strip with the
points described in `not_isVerticalArc_helix`, with any states at its two ends, and it is not a
vertical arc. -/
theorem exists_not_isVerticalArc_helix (ε₀ ε₁ : ℤˣ) :
    ∃ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.1.1 = {q | ∃ s ∈ Icc (-1 : ℝ) 1,
        q.1.2 = s * Real.sin (2 * Real.pi * (q.1.1 : ℝ)) ∧
        q.2 = s * Real.cos (2 * Real.pi * (q.1.1 : ℝ))} ∧
      ∀ (p₁ p₂ : (Icc (0 : ℝ) 1 × ℝ) × ℝ) (δ₁ δ₂ : ℤˣ), ¬ T.IsVerticalArc p₁ p₂ δ₁ δ₂ := by
  have hT : (helixTangle ε₀ ε₁).1.1 = {q | ∃ s ∈ Icc (-1 : ℝ) 1,
      q.1.2 = s * Real.sin (2 * Real.pi * (q.1.1 : ℝ)) ∧
      q.2 = s * Real.cos (2 * Real.pi * (q.1.1 : ℝ))} := by
    rw [helixTangle_bands, image_helix_bandRect]
  exact ⟨helixTangle ε₀ ε₁, hT, not_isVerticalArc_helix hT⟩

/-! ### Vertical knots: properties -/

section KnotProperties

variable {T : StatedSurfaceTangle I S} {γ : ℝ → S}

/-- **Vertical knots by equations.**  A stated tangle `T` is a vertical knot over `γ` exactly
when `γ` is a smooth immersed closed curve of period `1` in the interior of the surface and, for
some smooth height function `η` of period `1` and some `ρ > 0`, the points of `T` are the points
over `γ t` within `ρ` of the height `η t`, where the heights separate the double points of `γ`:
two parameters with the same point of `γ` differ by an integer, or their heights are further
apart than `2 * ρ`. -/
theorem isVerticalKnot_iff :
    T.IsVerticalKnot γ ↔ ∃ (η : ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      ContDiff ℝ ∞ η ∧ Function.Periodic γ 1 ∧ Function.Periodic η 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧ (∀ t, I.IsInteriorPoint (γ t)) ∧
      (∀ t t', γ t = γ t' → (∃ k : ℤ, t' = t + k) ∨ 2 * ρ < |η t - η t'|) ∧
      T.1.1 = {p | ∃ t, p.1 = γ t ∧ |p.2 - η t| ≤ ρ} := by
  constructor
  · rintro ⟨η, r, hp, hT, -⟩
    have hb := hp.1.1
    refine ⟨η, |r|, abs_pos.2 (VerticalBandFamily.ne_zero hb),
      VerticalBandFamily.contMDiff_curve hb, VerticalBandFamily.contDiff_height hb,
      VerticalBandFamily.periodic_curve hb, VerticalBandFamily.periodic_height hb,
      VerticalBandFamily.mfderiv_curve_ne_zero hb, VerticalBandFamily.isInteriorPoint_curve hb,
      fun t t' e => ?_, ?_⟩
    · by_cases hd : |η t - η t'| ≤ 2 * |r|
      · exact Or.inl (VerticalBandFamily.exists_int_of_curve_eq hb e hd)
      · exact Or.inr (not_le.1 hd)
    · rw [hT, bandSet_verticalBand_fin_one]
  · rintro ⟨η, ρ, hρ, hγ, hη, hγp, hηp, himm, hint, hsep, hT⟩
    have hb := isBandFamily_verticalBand_fin_one hρ hγ hη hγp hηp himm hsep hint
    have hT' : T.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ η ρ) := by
      rw [hT, bandSet_verticalBand_fin_one, abs_of_pos hρ]
    refine ⟨η, ρ, isTangleParam_of_isBandFamily hb _, hT', ?_⟩
    refine StatedTangle.ends_eq_empty_of_isInteriorPoint T fun p hp => ?_
    rw [hT'] at hp
    obtain ⟨i, s, t, ht, rfl⟩ := hp
    exact hb.2.2.2.2 i s t ht

/-- The curve under a vertical knot is a closed curve: it has period `1`. -/
theorem periodic_of_isVerticalKnot (h : T.IsVerticalKnot γ) : Function.Periodic γ 1 := by
  obtain ⟨η, ρ, -, -, -, hγp, -⟩ := isVerticalKnot_iff.1 h
  exact hγp

/-- The curve under a vertical knot is smooth. -/
theorem contMDiff_of_isVerticalKnot (h : T.IsVerticalKnot γ) : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  obtain ⟨η, ρ, -, hγ, -⟩ := isVerticalKnot_iff.1 h
  exact hγ

/-- The curve under a vertical knot is immersed: its velocity does not vanish. -/
theorem mfderiv_ne_zero_of_isVerticalKnot (h : T.IsVerticalKnot γ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0 := by
  obtain ⟨η, ρ, -, -, -, -, -, himm, -⟩ := isVerticalKnot_iff.1 h
  exact himm t

/-- The curve under a vertical knot stays in the interior of the surface. -/
theorem isInteriorPoint_of_isVerticalKnot (h : T.IsVerticalKnot γ) (t : ℝ) :
    I.IsInteriorPoint (γ t) := by
  obtain ⟨η, ρ, -, -, -, -, -, -, hint, -⟩ := isVerticalKnot_iff.1 h
  exact hint t

/-- A vertical knot has no ends. -/
theorem ends_eq_empty_of_isVerticalKnot (h : T.IsVerticalKnot γ) (l : ℤˣ) : T.1.2 l = ∅ := by
  obtain ⟨η, r, -, -, he⟩ := h
  exact he l

/-- The projection of a vertical knot to the surface is its curve. -/
theorem image_fst_of_isVerticalKnot (h : T.IsVerticalKnot γ) : Prod.fst '' T.1.1 = range γ := by
  obtain ⟨η, ρ, hρ, -, -, -, -, -, -, -, hT⟩ := isVerticalKnot_iff.1 h
  rw [hT]
  ext z
  constructor
  · rintro ⟨p, ⟨t, e, -⟩, rfl⟩
    exact ⟨t, e.symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(γ t, η t), ⟨t, rfl, by simp [hρ.le]⟩, rfl⟩

/-- The framing of a vertical knot is vertical: through every point of the tangle there is a
vertical segment of positive length contained in the tangle. -/
theorem exists_vertical_segment_of_isVerticalKnot (h : T.IsVerticalKnot γ) {q : S × ℝ}
    (hq : q ∈ T.1.1) : ∃ u v : ℝ, u < v ∧ q.2 ∈ Icc u v ∧ ∀ x ∈ Icc u v, (q.1, x) ∈ T.1.1 := by
  obtain ⟨η, ρ, hρ, -, -, -, -, -, -, -, hT⟩ := isVerticalKnot_iff.1 h
  rw [hT] at hq ⊢
  obtain ⟨t, e, ht⟩ := hq
  rw [abs_le] at ht
  refine ⟨η t - ρ, η t + ρ, by linarith, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun x hx => ⟨t, e, ?_⟩⟩
  rw [abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **A vertical knot runs once around its curve**: the curve has no period other than the
integers.  So a curve run through twice is not the curve of a vertical knot. -/
theorem exists_int_of_isVerticalKnot_of_period (h : T.IsVerticalKnot γ) {c : ℝ}
    (hc : ∀ t, γ (t + c) = γ t) : ∃ k : ℤ, c = k := by
  obtain ⟨η, r, hp, -, -⟩ := h
  exact VerticalBandFamily.exists_int_of_period hp.1.1 hc

end KnotProperties

/-! ### Vertical knots: examples -/

/-- A real example: a stated tangle of the thickened plane whose points form the cylinder of
half-height `1` over the unit circle is a vertical knot over the circle `t ↦ exp (2πit)`. -/
theorem isVerticalKnot_circle {T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ}
    (hT : T.1.1 = {p | ‖p.1‖ = 1 ∧ |p.2| ≤ 1}) :
    T.IsVerticalKnot fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I) := by
  refine ⟨fun _ => 0, 1, isTangleParam_of_isBandFamily CircleBand.isBandFamily_band _, ?_, ?_⟩
  · rw [hT]
    exact CircleBand.bandSet_band.symm
  · exact StatedTangle.ends_eq_empty_of_isInteriorPoint T
      fun p _ => BoundarylessManifold.isInteriorPoint

/-- The cylinder over the unit circle is a stated tangle of the thickened plane, and it is a
vertical knot over the circle. -/
theorem exists_isVerticalKnot_circle :
    ∃ T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ, T.1.1 = {p | ‖p.1‖ = 1 ∧ |p.2| ≤ 1} ∧
      T.IsVerticalKnot fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I) :=
  ⟨linkTangle (𝓘(ℝ, ℂ).boundary ℂ) ℤˣ CircleBand.isBandFamily_band, CircleBand.bandSet_band,
    isVerticalKnot_circle CircleBand.bandSet_band⟩

/-- A real example over a curve with a double point: a stated tangle of the thickened plane whose
points lie over the figure-eight curve `t ↦ (sin 2πt, sin 4πt)`, within `1 / 2` of the height
`cos 2πt`, is a vertical knot over the figure-eight curve.  The two strands through the double
point, the origin, are lifted to the heights `1` and `-1`. -/
theorem isVerticalKnot_figureEight {T : StatedSurfaceTangle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    (hT : T.1.1 = {p | ∃ t : ℝ, p.1 = (Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)) ∧
      |p.2 - Real.cos (2 * Real.pi * t)| ≤ 1 / 2}) :
    T.IsVerticalKnot fun t : ℝ => (Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)) := by
  have hb := FigureEight.isBandFamily_band
  have hT' : T.1.1 = bandSet (fun _ : Fin 1 =>
      verticalBand FigureEight.curve FigureEight.height (1 / 2)) := by
    rw [hT, bandSet_verticalBand_fin_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rfl
  exact ⟨FigureEight.height, 1 / 2, isTangleParam_of_isBandFamily hb _, hT',
    StatedTangle.ends_eq_empty_of_isInteriorPoint T
      fun p _ => BoundarylessManifold.isInteriorPoint⟩

/-- The vertical knot over the figure-eight curve exists: there is a stated tangle with the
points described in `isVerticalKnot_figureEight`; it is a vertical knot over the figure-eight
curve, and over the double point it has points at the heights `1` and `-1` and no point at the
height `0`, so the double point has been removed. -/
theorem exists_isVerticalKnot_figureEight :
    ∃ T : StatedSurfaceTangle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      T.1.1 = {p | ∃ t : ℝ, p.1 = (Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)) ∧
        |p.2 - Real.cos (2 * Real.pi * t)| ≤ 1 / 2} ∧
      (T.IsVerticalKnot fun t : ℝ => (Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t))) ∧
      ((0, 0), 1) ∈ T.1.1 ∧ ((0, 0), -1) ∈ T.1.1 ∧ ((0, 0), 0) ∉ T.1.1 := by
  have hT : (linkTangle (𝓘(ℝ, ℝ × ℝ).boundary (ℝ × ℝ)) ℤˣ FigureEight.isBandFamily_band).1.1 =
      {p | ∃ t : ℝ, p.1 = (Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)) ∧
        |p.2 - Real.cos (2 * Real.pi * t)| ≤ 1 / 2} := by
    have h : (linkTangle (𝓘(ℝ, ℝ × ℝ).boundary (ℝ × ℝ)) ℤˣ
        FigureEight.isBandFamily_band).1.1 = bandSet (fun _ : Fin 1 =>
      verticalBand FigureEight.curve FigureEight.height (1 / 2)) := rfl
    rw [h, bandSet_verticalBand_fin_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rfl
  refine ⟨linkTangle (𝓘(ℝ, ℝ × ℝ).boundary (ℝ × ℝ)) ℤˣ FigureEight.isBandFamily_band, hT,
    isVerticalKnot_figureEight hT, ?_, ?_, ?_⟩
  · rw [hT]
    exact ⟨0, by simp, by simp⟩
  · rw [hT]
    refine ⟨1 / 2, ?_, ?_⟩
    · have e1 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      have e2 : 4 * Real.pi * (1 / 2) = 2 * Real.pi := by ring
      rw [e1, e2]
      simp
    · have e1 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      rw [e1]
      simp
  · rw [hT]
    rintro ⟨t, e, ht⟩
    have hs : Real.sin (2 * Real.pi * t) = 0 := (congrArg Prod.fst e).symm
    have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [hs] at hc
    have hc1 : |Real.cos (2 * Real.pi * t)| = 1 := by
      rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]
      linarith
    simp only [zero_sub, abs_neg] at ht
    rw [hc1] at ht
    norm_num at ht

/-! ### Vertical knots: things that fail -/

section KnotFails

variable {T : StatedSurfaceTangle I S} {γ : ℝ → S}

/-- A tangle without points is not a vertical knot. -/
theorem not_isVerticalKnot_of_eq_empty (hT : T.1.1 = ∅) : ¬ T.IsVerticalKnot γ := by
  intro h
  have := image_fst_of_isVerticalKnot h
  rw [hT, image_empty] at this
  exact (range_nonempty γ).ne_empty this.symm

/-- A vertical arc is not a vertical knot: it has ends. -/
theorem not_isVerticalKnot_of_isVerticalArc {p₁ p₂ : S × ℝ} {ε₁ ε₂ : ℤˣ}
    (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : ¬ T.IsVerticalKnot γ := by
  intro hk
  have := left_mem_ends h
  rw [ends_eq_empty_of_isVerticalKnot hk] at this
  exact this

/-- A constant curve is not the curve of a vertical knot. -/
theorem not_isVerticalKnot_const (z : S) : ¬ T.IsVerticalKnot fun _ => z := by
  intro h
  obtain ⟨k, hk⟩ := exists_int_of_isVerticalKnot_of_period h (c := 1 / 2) fun _ => rfl
  have h2 : (2 * k : ℤ) = 1 := by
    have : (2 * (k : ℝ)) = 1 := by linarith
    exact_mod_cast this
  omega

end KnotFails

/-- The circle run through twice, `t ↦ exp (4πit)`, is not the curve of a vertical knot: a
vertical knot runs once around its curve. -/
theorem not_isVerticalKnot_circle_twice (T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ) :
    ¬ T.IsVerticalKnot fun t : ℝ => Complex.exp (4 * Real.pi * t * Complex.I) := by
  intro h
  obtain ⟨k, hk⟩ := exists_int_of_isVerticalKnot_of_period h (c := 1 / 2) fun t => by
    have e : (4 * Real.pi * ((t + 1 / 2 : ℝ) : ℂ) * Complex.I) =
        4 * Real.pi * t * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : (2 * k : ℤ) = 1 := by
    have : (2 * (k : ℝ)) = 1 := by linarith
    exact_mod_cast this
  omega

/-- A link with two components is not a vertical knot: a stated tangle of the thickened plane
whose points form the two cylinders of half-height `1` over the unit circle at the heights `0`
and `3` is not a vertical knot, over any curve. -/
theorem not_isVerticalKnot_circle_pair {T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ}
    (hT : T.1.1 = {p | ‖p.1‖ = 1 ∧ (|p.2| ≤ 1 ∨ |p.2 - 3| ≤ 1)}) (γ : ℝ → ℂ) :
    ¬ T.IsVerticalKnot γ := by
  intro h
  obtain ⟨η, ρ, -, hγ, hη, -, -, -, -, -, hT'⟩ := isVerticalKnot_iff.1 h
  have hconn : IsPreconnected (Prod.snd '' T.1.1) := by
    have himg : T.1.1 = (fun q : ℝ × ℝ => (γ q.1, η q.1 + q.2)) '' (univ ×ˢ Icc (-ρ) ρ) := by
      rw [hT']
      ext p
      constructor
      · rintro ⟨t, e, ht⟩
        exact ⟨(t, p.2 - η t), ⟨mem_univ _, abs_le.1 ht⟩, Prod.ext e.symm (by simp)⟩
      · rintro ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
        exact ⟨t, rfl, by simpa [abs_le] using hu⟩
    rw [himg]
    refine ((isPreconnected_univ.prod isPreconnected_Icc).image _ ?_).image _
      continuous_snd.continuousOn
    exact ((hγ.continuous.comp continuous_fst).prodMk
      ((hη.continuous.comp continuous_fst).add continuous_snd)).continuousOn
  have h0 : (0 : ℝ) ∈ Prod.snd '' T.1.1 := ⟨((1 : ℂ), 0), by rw [hT]; simp, rfl⟩
  have h3 : (3 : ℝ) ∈ Prod.snd '' T.1.1 := ⟨((1 : ℂ), 3), by rw [hT]; simp, rfl⟩
  obtain ⟨p, hp, e⟩ := hconn.Icc_subset h0 h3 (show (3 / 2 : ℝ) ∈ Icc (0 : ℝ) 3 by
    constructor <;> norm_num)
  rw [hT] at hp
  rcases hp.2 with h1 | h1
  · rw [e, abs_le] at h1
    norm_num at h1
  · rw [e, abs_le] at h1
    norm_num at h1

/-- The link of two cylinders exists: there is a stated tangle of the thickened plane with the
points described in `not_isVerticalKnot_circle_pair`, and it is not a vertical knot. -/
theorem exists_not_isVerticalKnot_circle_pair :
    ∃ T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ,
      T.1.1 = {p | ‖p.1‖ = 1 ∧ (|p.2| ≤ 1 ∨ |p.2 - 3| ≤ 1)} ∧
      ∀ γ : ℝ → ℂ, ¬ T.IsVerticalKnot γ :=
  ⟨linkTangle (𝓘(ℝ, ℂ).boundary ℂ) ℤˣ CircleBand.isBandFamily_pair, CircleBand.bandSet_pair,
    not_isVerticalKnot_circle_pair CircleBand.bandSet_pair⟩

/-- The cylinder over the unit circle is not a vertical knot over the circle of radius `2`: the
curve of a vertical knot is its projection to the surface. -/
theorem not_isVerticalKnot_circle_radius_two {T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ}
    (hT : T.1.1 = {p | ‖p.1‖ = 1 ∧ |p.2| ≤ 1}) :
    ¬ T.IsVerticalKnot fun t : ℝ => 2 * Complex.exp (2 * Real.pi * t * Complex.I) := by
  intro h
  have himg := image_fst_of_isVerticalKnot h
  have hmem : (2 : ℂ) ∈ Prod.fst '' T.1.1 := by
    rw [himg]
    exact ⟨0, by simp⟩
  rw [hT] at hmem
  obtain ⟨p, ⟨hp, -⟩, e⟩ := hmem
  rw [e] at hp
  norm_num at hp

end Skein.VerticalArcSanity

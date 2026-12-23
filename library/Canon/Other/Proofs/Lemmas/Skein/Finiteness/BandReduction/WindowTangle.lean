import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.NarrowTangle
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.StripTangle
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Window

/-!
# A split tangle in the straight part of a narrowing tangle

A tangle that narrows at a level is squeezed into the middle half of the box, straight strands
continuing it to the faces. A split tangle of the narrower row put in its straight part gives,
after the empty level is moved to the middle, a split tangle of the whole row.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Skein

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)}
  {D : PlanarMatching m n} {c : ℕ}

/-- A tangle lies in its strip. -/
lemma IsPlanarTangle.level_mem (h : IsPlanarTangle x y a b T D c) {p : ℝ × ℝ} (hp : p ∈ T) :
    p.2 ∈ Icc a b := by
  obtain ⟨K, O, rfl, hK, hO, -⟩ := h.exists_pieces
  rcases hp with hp | hp
  · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    exact ((hK z).2.2.2.2 p hz).1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact Ioo_subset_Icc_self ((hO i).2.2 p hi)

/-- On the lower side a tangle has only the lower ends. -/
lemma IsPlanarTangle.eq_low (h : IsPlanarTangle x y a b T D c) (hab : a < b) {p : ℝ × ℝ}
    (hp : p ∈ T) (hpa : p.2 = a) : ∃ i, p = (x i, a) := by
  obtain ⟨K, O, rfl, hK, hO, -⟩ := h.exists_pieces
  rcases hp with hp | hp
  · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    rcases ((hK z).2.2.2.2 p hz).2 (.inl hpa) with e | e
    · rcases z with i | j
      · exact ⟨i, e⟩
      · exact absurd ((congrArg Prod.snd e).symm.trans hpa) hab.ne'
    · rcases hz' : D.partner z with i | j <;> rw [hz'] at e
      · exact ⟨i, e⟩
      · exact absurd ((congrArg Prod.snd e).symm.trans hpa) hab.ne'
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact absurd hpa ((hO i).2.2 p hi).1.ne'

/-- On the upper side a tangle has only the upper ends. -/
lemma IsPlanarTangle.eq_high (h : IsPlanarTangle x y a b T D c) (hab : a < b) {p : ℝ × ℝ}
    (hp : p ∈ T) (hpb : p.2 = b) : ∃ j, p = (y j, b) := by
  obtain ⟨i, e⟩ := h.flip.eq_low hab (p := (p.1, a + b - p.2)) ⟨p, hp, rfl⟩ (by simp [hpb])
  exact ⟨i, Prod.ext (Prod.ext_iff.1 e).1 hpb⟩

/-- A tangle contains its ends. -/
lemma IsPlanarTangle.end_mem (h : IsPlanarTangle x y a b T D c) (z : Fin m ⊕ Fin n) :
    stripEnd x y a b z ∈ T := by
  obtain ⟨K, O, rfl, hK, -⟩ := h.exists_pieces
  exact .inl (mem_iUnion.2 ⟨z, (hK z).2.2.1⟩)

/-- A change of levels by an increasing function carries a tangle to one of the same matching. -/
lemma IsPlanarTangle.image_levels (h : IsPlanarTangle x y a b T D c) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hmono : StrictMono ψ) :
    IsPlanarTangle x y (ψ a) (ψ b) ((fun p : ℝ × ℝ => (p.1, ψ p.2)) '' T) D c :=
  h.image (by fun_prop) (injective_id.prodMap hmono.injective) (fun _ => rfl) (fun _ => rfl)
    fun _ hp => ⟨⟨hmono.monotone hp.1, hmono.monotone hp.2⟩, fun e => hmono.injective e,
      fun e => hmono.injective e⟩

namespace Encircling

open LineKink (Space)

/-- The lines at the positions `x` from level `a` to level `b`. -/
def rowSegments {k : ℕ} (x : Fin k → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  ⋃ i, graphPiece (fun _ => x i) a b

/-- A point lies on the segments when it is at one of the positions between the levels. -/
lemma mem_rowSegments {k : ℕ} {x : Fin k → ℝ} {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ rowSegments x a b ↔ p.2 ∈ Icc a b ∧ p ∈ rowLines x := by
  simp [rowSegments, mem_graphPiece, rowLines]

variable {k : ℕ} {x : Fin (k + 2) → ℝ}

namespace NarrowTangle

variable (N : NarrowTangle x)

/-- The level at which the squeezed tangle narrows. -/
def midLevel : ℝ := N.level / 2

/-- The half height of the straight part of the squeezed tangle. -/
def midWidth : ℝ := N.width / 2

/-- The squeezed tangle below its straight part, continued to the lower face. -/
def below : Set (ℝ × ℝ) := rowSegments x (-1) (-(1 / 2)) ∪ windowPlane 0 (1 / 2) '' N.lower

/-- The squeezed tangle above its straight part, continued to the upper face. -/
def above : Set (ℝ × ℝ) := windowPlane 0 (1 / 2) '' N.upper ∪ rowSegments x (1 / 2) 1

/-- The squeezed straight part is inside the middle half. -/
lemma midWidth_pos : 0 < N.midWidth ∧ |N.midLevel| + N.midWidth < 1 / 4 := by
  have := N.abs_level_lt
  refine ⟨half_pos N.width_pos, ?_⟩
  rw [midLevel, midWidth, abs_div, abs_two]
  linarith

/-- The squeezed straight part is the image of the straight part. -/
lemma image_straight :
    windowPlane 0 (1 / 2) '' N.straight = windowLines N.middle N.midLevel N.midWidth := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq, i, hi⟩, rfl⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [windowPlane, midLevel, midWidth]
    rw [show 0 + 1 / 2 * q.2 - N.level / 2 = (q.2 - N.level) / 2 by ring, abs_div, abs_two]
    linarith
  · rintro ⟨⟨i, hi⟩, hp⟩
    refine ⟨(p.1, 2 * p.2), ⟨?_, i, hi⟩, by simp [windowPlane]⟩
    simp only [midLevel, midWidth] at hp
    rw [show 2 * p.2 - N.level = 2 * (p.2 - N.level / 2) by ring, abs_mul, abs_two]
    linarith

/-- The squeezed tangle lies below and above its straight part. -/
lemma level_below_above : (∀ p ∈ N.below, p.2 ≤ N.midLevel - N.midWidth) ∧
    ∀ p ∈ N.above, N.midLevel + N.midWidth ≤ p.2 := by
  obtain ⟨h1, h2⟩ := N.midWidth_pos
  obtain ⟨h3, h4⟩ := abs_le.1 (le_refl |N.midLevel|)
  constructor
  · rintro p (hp | ⟨q, hq, rfl⟩)
    · linarith [(mem_rowSegments.1 hp).1.2]
    · have := (N.isPlanarTangle_lower.level_mem hq).2
      simp only [windowPlane, midLevel, midWidth]
      linarith
  · rintro p (⟨q, hq, rfl⟩ | hp)
    · have := (N.isPlanarTangle_upper.level_mem hq).1
      simp only [windowPlane, midLevel, midWidth]
      linarith
    · linarith [(mem_rowSegments.1 hp).1.1]

/-- The ends of the squeezed straight part are on the squeezed tangle. -/
lemma ends_mem (i : Fin k) : (N.middle i, N.midLevel - N.midWidth) ∈ N.below ∧
    (N.middle i, N.midLevel + N.midWidth) ∈ N.above := by
  constructor
  · refine .inr ⟨_, N.isPlanarTangle_lower.end_mem (.inr i), ?_⟩
    simp [windowPlane, stripEnd, midLevel, midWidth]
    ring
  · refine .inl ⟨_, N.isPlanarTangle_upper.end_mem (.inl i), ?_⟩
    simp [windowPlane, stripEnd, midLevel, midWidth]
    ring

/-- The squeezed tangle keeps near the axis of the box. -/
lemma abs_fst_le' (hx : ∀ i, |x i| < 1 / 16) {p : ℝ × ℝ} (hp : p ∈ N.below ∪ N.above) :
    |p.1| ≤ 5 / 8 := by
  have hseg : ∀ a b, ∀ p ∈ rowSegments x a b, |p.1| ≤ 5 / 8 := fun a b p hp => by
    obtain ⟨i, hi⟩ := (mem_rowSegments.1 hp).2
    rw [hi]
    linarith [hx i]
  rcases hp with (hp | ⟨q, hq, rfl⟩) | (⟨q, hq, rfl⟩ | hp)
  exacts [hseg _ _ p hp, N.abs_fst_le q (.inl hq), N.abs_fst_le q (.inr hq), hseg _ _ p hp]

/-- A split tangle of the narrower row in the straight part of the squeezed tangle gives a split
tangle of the whole row once the empty level is moved to the middle. -/
theorem exists_splitTangle (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16)
    (T : SplitTangle N.middle) : ∃ (U : SplitTangle x) (ψ : ℝ → ℝ),
      ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, 3 / 4 ≤ |t| → ψ t = t) ∧
      (fun p : ℝ × ℝ => (p.1, ψ p.2)) '' (N.below ∪
        windowPlane N.midLevel N.midWidth '' (T.lower ∪ T.upper) ∪ N.above) =
          U.lower ∪ U.upper := by
  obtain ⟨hw, hlw⟩ := N.midWidth_pos
  obtain ⟨hl0, hl1⟩ := abs_lt.1 (show |N.midLevel| < 3 / 4 by linarith)
  obtain ⟨ψ, hψ, hψ', hout, hψl⟩ := exists_move_point (p := -(3 / 4)) (q := 3 / 4)
    (x := N.midLevel) (y := 0) ⟨hl0, hl1⟩ ⟨by norm_num, by norm_num⟩
  have hmono : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hout' : ∀ t, 3 / 4 ≤ |t| → ψ t = t := fun t ht =>
    hout t fun hm => ht.not_gt (abs_lt.2 hm)
  have hone : ψ 1 = 1 ∧ ψ (-1) = -1 := ⟨hout' 1 (by norm_num), hout' (-1) (by norm_num)⟩
  have hF : ∀ {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ} {a b : ℝ} {S : Set (ℝ × ℝ)}
      {D : PlanarMatching m n} {c : ℕ}, IsPlanarTangle u v a b S D c → ∀ (l w : ℝ), 0 < w →
      IsPlanarTangle u v (l + w * a) (l + w * b) (windowPlane l w '' S) D c :=
    fun h l w hw => h.image_levels (ψ := fun y => l + w * y) (by fun_prop) fun s t hst => by
      show l + w * s < l + w * t
      linarith [mul_lt_mul_of_pos_left hst hw]
  have hlines : ∀ a b, a < b →
      IsPlanarTangle x x a b (rowSegments x a b) (PlanarMatching.id (k + 2)) 0 := fun a b h =>
    isPlanarTangle_graphs h (fun i => continuousOn_const) fun _ _ => hx.injective
  -- below
  have hN := hF N.isPlanarTangle_lower 0 (1 / 2) (by norm_num)
  have hT := hF T.isPlanarTangle_lower N.midLevel N.midWidth hw
  rw [show 0 + 1 / 2 * (-1 : ℝ) = -(1 / 2) by norm_num,
    show 0 + 1 / 2 * (N.level - N.width) = N.midLevel - N.midWidth by
      simp only [midLevel, midWidth]; ring] at hN
  rw [show N.midLevel + N.midWidth * -1 = N.midLevel - N.midWidth by ring, mul_zero,
    add_zero] at hT
  have hlow : -(1 / 2 : ℝ) < N.midLevel - N.midWidth := by
    linarith [neg_abs_le N.midLevel]
  have h1 := (((hlines (-1) (-(1 / 2)) (by norm_num)).stack (by norm_num) hlow hx.injective
    hN).stack (by linarith) (by linarith) N.middle_strictMono.injective hT).image_levels
      hψ.continuous hmono
  rw [hone.2, hψl] at h1
  -- above
  have hN' := hF N.isPlanarTangle_upper 0 (1 / 2) (by norm_num)
  have hT' := hF T.isPlanarTangle_upper N.midLevel N.midWidth hw
  rw [show 0 + 1 / 2 * (1 : ℝ) = 1 / 2 by norm_num,
    show 0 + 1 / 2 * (N.level + N.width) = N.midLevel + N.midWidth by
      simp only [midLevel, midWidth]; ring] at hN'
  rw [mul_one, mul_zero, add_zero] at hT'
  have hhigh : N.midLevel + N.midWidth < 1 / 2 := by linarith [le_abs_self N.midLevel]
  have h2 := ((hT'.stack (by linarith) hhigh N.middle_strictMono.injective hN').stack
    (by linarith) (by norm_num) hx.injective (hlines (1 / 2) 1 (by norm_num))).image_levels
      hψ.continuous hmono
  rw [hone.1, hψl] at h2
  rw [← PlanarMatching.reflect_reflect (D₁ :=
    ((PlanarMatching.id (k + 2)).comp N.lowerMatching).comp T.lowerMatching.reflect)] at h1
  refine ⟨⟨_, _, _, _, _, _, h1, h2, ?_⟩, ψ, hψ, hψ', hout', ?_⟩
  · rw [← image_union]
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with ((hp | hp) | ⟨q, hq, rfl⟩) | ((⟨q, hq, rfl⟩ | hp) | hp)
    exacts [N.abs_fst_le' hxs (p := p) (.inl (.inl hp)),
      N.abs_fst_le' hxs (p := p) (.inl (.inr hp)), T.abs_fst_le q (.inl hq),
      T.abs_fst_le q (.inr hq), N.abs_fst_le' hxs (p := p) (.inr (.inl hp)),
      N.abs_fst_le' hxs (p := p) (.inr (.inr hp))]
  · rw [← image_union]
    simp only [below, above, image_union (windowPlane N.midLevel N.midWidth)]
    ac_rfl

end NarrowTangle

end Encircling

end Canon.Skein

end

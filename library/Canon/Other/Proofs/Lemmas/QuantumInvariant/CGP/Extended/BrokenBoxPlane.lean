import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BrokenStrand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Winding
import Canon.Other.Proofs.Lemmas.Topology.AxisComplement

/-!
# The plane piece spanned by two coupons and their legs

In the plane of the diagram the legs and squares of two coupons one over the other span, together
with the gap between the short legs, a closed piece that is an interval in every horizontal slice.
The gap lies in an open strip round the short left leg that meets the drawing in that leg alone.

## Main definitions

* `Canon.ModifiedStrand.brokenPlane`, `Canon.ModifiedStrand.shortStrip`

## Main results

* `Canon.ModifiedStrand.mem_brokenPlane_of_between`, `Canon.ModifiedStrand.brokenPlane_cases`
* `Canon.ModifiedStrand.exists_eq_zsmul_shortLoop`
* `Canon.ModifiedStrand.isPathConnected_shortStrip_diff`
-/

noncomputable section

open Set Topology Canon.SlicedTangle
open scoped Real

namespace Canon.ModifiedStrand

open ColouredTriple (boxNear)

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {P V W : κ}

/-- The first coordinate at height `z` of a curve through the coupons and the short left leg. -/
def centre (z : ℝ) : ℝ := 1 - push true z

/-- The piece of the plane spanned by the two coupons and their legs. -/
def brokenPlane : Set E3 :=
  {x | x 1 = 0 ∧
    (x 2 ∈ Icc (1 : ℝ) (4 / 3) ∪ Icc (8 / 3) 3 ∧ x 0 = centre (x 2) ∨
      x 2 ∈ Icc (4 / 3 : ℝ) (5 / 3) ∪ Icc (7 / 3) (8 / 3) ∧ x 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∨
      x 2 ∈ Icc (5 / 3 : ℝ) (7 / 3) ∧ x 0 ∈ Icc (shortLeft (x 2)) (shortRight (x 2)))}

/-- An open strip round the short left leg, left of the short right one. -/
def shortStrip : Set E3 :=
  {x | x 2 ∈ Ioo (5 / 3 : ℝ) (7 / 3) ∧ |x 1| < 1 / 4 ∧ shortLeft (x 2) - 1 / 4 < x 0 ∧
    x 0 < shortRight (x 2)}

lemma continuous_shortLeft : Continuous shortLeft :=
  continuous_const.add (continuous_const.mul (contDiff_bulge.continuous.comp (by fun_prop)))

lemma continuous_shortRight : Continuous shortRight :=
  continuous_const.add (continuous_const.mul (contDiff_bulge.continuous.comp (by fun_prop)))

lemma continuous_centre : Continuous centre := by
  have hd := contDiff_dent.continuous
  have hu := contDiff_bulge.continuous
  have hr : Continuous ramp :=
    (contDiff_swellStep.continuous.comp (by fun_prop)).mul
      (contDiff_swellStep.continuous.comp (by fun_prop))
  unfold centre push
  simp only [cond_true]
  fun_prop

lemma centre_of_outer {z : ℝ} (hz : z ∉ Ioo (4 / 3 : ℝ) (8 / 3)) : centre z = 1 - dent z := by
  rw [centre, push_of_notMem hz]

lemma centre_of_mem {z : ℝ} (hz : z ∈ Icc (5 / 3 : ℝ) (7 / 3)) : centre z = shortLeft z := by
  rw [centre, push_of_mem hz]
  simp [short]

lemma centre_mem_coupons {z : ℝ} (hz : z ∈ Icc (4 / 3 : ℝ) (5 / 3) ∪ Icc (7 / 3) (8 / 3)) :
    centre z ∈ Icc (5 / 12 : ℝ) (1 / 2) := by
  have hb : bulge (3 * z - 5) = 0 := bulge_of_notMem fun h => by
    rcases hz with hz | hz <;> linarith [h.1, h.2, hz.1, hz.2]
  have hd : dent z = 1 / 2 := dent_of_mem (by
    rcases hz with hz | hz <;> constructor <;> linarith [hz.1, hz.2])
  rw [centre, push, hd, hb]
  obtain ⟨h0, h1⟩ := ramp_mem z
  simp
  constructor <;> linarith

lemma centre_mem (z : ℝ) : centre z ∈ Icc (5 / 12 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := push_mem (sd := true) z
  rw [centre]
  exact ⟨by linarith, by linarith [(bulge_mem (z - 1)).2]⟩

lemma shortLeft_ge (z : ℝ) : 5 / 12 ≤ shortLeft z := by
  rw [shortLeft]; linarith [(bulge_mem (3 * z - 5)).1]

lemma shortGap (z : ℝ) : 1 / 6 ≤ shortRight z - shortLeft z := by
  rw [shortLeft, shortRight]; linarith [(bulge_mem (3 * z - 5)).1]

lemma shortRight_le_two (z : ℝ) : shortRight z ≤ 2 := by
  linarith [shortRight_le (z := z), (bulge_mem (z - 1)).2]

lemma brokenPlane_subset : brokenPlane ⊆ boxNear 0 := by
  rintro x ⟨hy, h⟩
  simp only [boxNear, neg_zero, add_zero, sub_zero]
  refine ⟨?_, by simp [hy], ?_⟩
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]
      exact ⟨by linarith [(centre_mem (x 2)).1], by linarith [(centre_mem (x 2)).2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1, shortLeft_ge (x 2)], by linarith [h.2, shortRight_le_two (x 2)]⟩
  · rcases h with ⟨h | h, -⟩ | ⟨h | h, -⟩ | ⟨h, -⟩ <;> constructor <;> linarith [h.1, h.2]

lemma isClosed_brokenPlane : IsClosed brokenPlane := by
  have hp : ∀ i, Continuous fun x : E3 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine (isClosed_eq (hp 1) continuous_const).inter
    ((((isClosed_Icc.union isClosed_Icc).preimage (hp 2)).inter
      (isClosed_eq (hp 0) (continuous_centre.comp (hp 2)))).union
      ((((isClosed_Icc.union isClosed_Icc).preimage (hp 2)).inter
        (isClosed_Icc.preimage (hp 0))).union ((isClosed_Icc.preimage (hp 2)).inter ?_)))
  exact (isClosed_le (continuous_shortLeft.comp (hp 2)) (hp 0)).inter
    (isClosed_le (hp 0) (continuous_shortRight.comp (hp 2)))

/-- Every slice of the piece is an interval that holds the centre. -/
lemma mem_brokenPlane_of_between {x : E3} (hx : x ∈ brokenPlane) {t : ℝ}
    (ht : t ∈ uIcc (centre (x 2)) (x 0)) : (!₂[t, 0, x 2] : E3) ∈ brokenPlane := by
  refine ⟨by simp, ?_⟩
  simp only [Matrix.cons_val]
  rcases hx.2 with ⟨hz, h⟩ | ⟨hz, h⟩ | ⟨hz, h⟩
  · refine .inl ⟨hz, ?_⟩
    rw [h, uIcc_self] at ht
    exact ht
  · refine .inr (.inl ⟨hz, uIcc_subset_Icc ?_ h ht⟩)
    obtain ⟨a, b⟩ := centre_mem_coupons hz
    exact ⟨by linarith, by linarith⟩
  · refine .inr (.inr ⟨hz, uIcc_subset_Icc ?_ h ht⟩)
    rw [centre_of_mem hz]
    exact ⟨le_rfl, (shortLeft_lt_shortRight _).le⟩

/-- The legs are the bent strand outside the coupons and the two short arcs. -/
lemma legs_eq_short (P V W : κ) : legs P V W 1 =
    drawn P (leg 1 1 (1 / 2)) (Icc 0 1) ∪ drawn P (leg (1 + 5 / 3) (1 / 2) 1) (Icc 0 1) ∪
      drawn V shortLeftCurve (Icc 0 1) ∪ drawn W shortRightCurve (Icc 0 1) := by
  rw [legs, shortLeftCurve_eq, shortRightCurve_eq, drawn_short, drawn_short]

/-- A point of the short arcs is drawn. -/
lemma exists_mem_legs_short (P V W : κ) {z : ℝ} (hz : z ∈ Icc (5 / 3 : ℝ) (7 / 3)) :
    (∃ q ∈ legs P V W 1, q.2.1 = !₂[shortLeft z, 0, z]) ∧
      ∃ q ∈ legs P V W 1, q.2.1 = !₂[shortRight z, 0, z] := by
  have ht : 3 * (z - 5 / 3) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have he : 5 / 3 + 2 * (3 * (z - 5 / 3) / 2) / 3 = z := by ring
  rw [legs_eq_short]
  refine ⟨⟨_, .inl (.inr ⟨_, ht, rfl⟩), ?_⟩, ⟨_, .inr ⟨_, ht, rfl⟩, ?_⟩⟩
  · simp only [shortLeftCurve, he]
  · simp only [shortRightCurve, he]

/-- The legs lie in the piece, and in the strip only the short left one. -/
lemma legs_mem {q : κ × E3 × E3} (hq : q ∈ legs P V W 1) :
    q.2.1 ∈ brokenPlane ∧
      (q.2.1 ∈ shortStrip → q.2.1 0 = shortLeft (q.2.1 2)) := by
  rcases (legs_cases hq).1 with ⟨z, hz, rfl⟩ | hm
  · refine ⟨⟨(bentPoint_bounds z).2.1, .inl ⟨by rwa [(bentPoint_bounds z).2.2], ?_⟩⟩,
      fun h => ?_⟩
    · rw [(bentPoint_bounds z).2.2, centre_of_outer fun h => by
        rcases hz with hz | hz <;> linarith [h.1, h.2, hz.1, hz.2]]
      simp [bentPoint]
    · have := h.1
      rw [(bentPoint_bounds z).2.2] at this
      rcases hz with hz | hz <;> linarith [this.1, this.2, hz.1, hz.2]
  rw [legs_eq_short] at hq
  rcases hq with ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · simp [leg] at hm
    linarith [hm.1, hu.2]
  · simp [leg] at hm
    linarith [hm.2, hu.1]
  · refine ⟨⟨by simp [shortLeftCurve], .inr (.inr ⟨?_, ?_⟩)⟩, fun _ => by simp [shortLeftCurve]⟩
    · simp [shortLeftCurve]; constructor <;> linarith [ht.1, ht.2]
    · simp [shortLeftCurve, (shortLeft_lt_shortRight _).le]
  · refine ⟨⟨by simp [shortRightCurve], .inr (.inr ⟨?_, ?_⟩)⟩, fun h => ?_⟩
    · simp [shortRightCurve]; constructor <;> linarith [ht.1, ht.2]
    · simp [shortRightCurve, (shortLeft_lt_shortRight _).le]
    · have := h.2.2.2
      simp [shortRightCurve] at this

/-- The squares of the coupons lie in the piece, off the strip. -/
lemma box_mem_brokenPlane (k : Fin 2) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    box k p ∈ brokenPlane ∧ box k p ∉ shortStrip := by
  obtain ⟨hx, hz⟩ := box_mem (c := k) hp
  refine ⟨⟨by simp [box, couponBox], .inr (.inl ⟨?_, hx⟩)⟩, fun h => ?_⟩
  · fin_cases k
    · exact .inl (by simpa using hz)
    · exact .inr (by simpa using hz)
  · have := h.1
    fin_cases k <;> simp at hz this <;> linarith [hz.1, hz.2, this.1, this.2]

/-- A point of the piece is drawn or lies in the strip. -/
lemma brokenPlane_cases (P V W : κ) {x : E3} (hx : x ∈ brokenPlane) :
    (∃ q ∈ legs P V W 1, q.2.1 = x) ∨ (∃ k, ∃ p ∈ Icc (0 : ℝ × ℝ) 1, box k p = x) ∨
      x ∈ shortStrip := by
  obtain ⟨hy, h⟩ := hx
  have hrect : x 2 ∈ Icc (4 / 3 : ℝ) (5 / 3) ∪ Icc (7 / 3) (8 / 3) →
      x 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) → ∃ k, ∃ p ∈ Icc (0 : ℝ × ℝ) 1, box k p = x := by
    rintro (hz | hz) ⟨h0, h1⟩
    · refine ⟨0, (2 * (x 0 - 1 / 4), 3 * (x 2 - 4 / 3)), ⟨⟨by show (0 : ℝ) ≤ _; linarith,
        by show (0 : ℝ) ≤ _; linarith [hz.1]⟩, by show _ ≤ (1 : ℝ); linarith,
        by show _ ≤ (1 : ℝ); linarith [hz.2]⟩, ?_⟩
      ext i; fin_cases i <;> simp [box, couponBox, hy]; ring
    · refine ⟨1, (2 * (x 0 - 1 / 4), 3 * (x 2 - 7 / 3)), ⟨⟨by show (0 : ℝ) ≤ _; linarith,
        by show (0 : ℝ) ≤ _; linarith [hz.1]⟩, by show _ ≤ (1 : ℝ); linarith,
        by show _ ≤ (1 : ℝ); linarith [hz.2]⟩, ?_⟩
      ext i; fin_cases i <;> simp [box, couponBox, hy]; ring
  rcases h with ⟨hz, he⟩ | ⟨hz, he⟩ | ⟨hz, he⟩
  · refine .inl ⟨_, bentPoint_mem_legs P V W hz, ?_⟩
    show bentPoint (x 2) = x
    rw [centre_of_outer fun h => by
      rcases hz with hz | hz <;> linarith [h.1, h.2, hz.1, hz.2]] at he
    ext i; fin_cases i <;> simp [bentPoint, hy, he]
  · exact .inr (.inl (hrect hz he))
  by_cases hl : x 0 = shortLeft (x 2)
  · obtain ⟨⟨q, hq, e⟩, -⟩ := exists_mem_legs_short P V W hz
    refine .inl ⟨q, hq, e.trans ?_⟩
    ext i; fin_cases i <;> simp [hy, hl]
  by_cases hr : x 0 = shortRight (x 2)
  · obtain ⟨-, q, hq, e⟩ := exists_mem_legs_short P V W hz
    refine .inl ⟨q, hq, e.trans ?_⟩
    ext i; fin_cases i <;> simp [hy, hr]
  by_cases hends : x 2 = 5 / 3 ∨ x 2 = 7 / 3
  · refine .inr (.inl (hrect ?_ ?_))
    · rcases hends with e | e <;> rw [e] <;> norm_num
    · have hb : bulge (3 * x 2 - 5) = 0 := bulge_of_notMem fun h => by
        rcases hends with e | e <;> rw [e] at h <;> norm_num at h
      rw [shortLeft, shortRight, hb] at he
      exact ⟨by linarith [he.1], by linarith [he.2]⟩
  · push Not at hends
    refine .inr (.inr ⟨⟨hz.1.lt_of_ne hends.1.symm, hz.2.lt_of_ne hends.2⟩, by simp [hy],
      by linarith [he.1], he.2.lt_of_ne hr⟩)

/-! ### The strip round the short left leg -/

/-- Coordinates in which the short left leg is vertical. -/
private def sheared (p : ℝ × ℝ × ℝ) : E3 := !₂[shortLeft p.2.2 + p.1, p.2.1, p.2.2]

private lemma continuous_sheared : Continuous sheared := by
  have := continuous_shortLeft
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The strip without the short left leg. -/
def shortPunctured : Set E3 :=
  {x | x ∈ shortStrip ∧ ¬(x 1 = 0 ∧ x 0 = shortLeft (x 2))}

/-- The circle of radius `1/16` round the short left leg at height two. -/
def shortLoop : C(Circle, shortPunctured) where
  toFun w := ⟨!₂[1 + (w : ℂ).re / 16, (w : ℂ).im / 16, 2], by
    have hb : bulge (3 * 2 - 5 : ℝ) = 1 := by
      rw [bulge_of_le_one (by norm_num), swellStep_of_one_le (by norm_num)]
    have hl : shortLeft 2 = 1 := by rw [shortLeft, hb]; norm_num
    have hr : shortRight 2 = 2 := by rw [shortRight, hb]; norm_num
    have hre := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w))
    have him := abs_le.1 ((Complex.abs_im_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w))
    refine ⟨⟨by simp; norm_num, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val]
      rw [abs_lt]; constructor <;> linarith
    · simp [hl]; linarith
    · simp [hr]; linarith
    · simp [hl]
      intro h1 h0
      exact Circle.coe_ne_zero w (Complex.ext h0 h1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

lemma shortLeft_two : shortLeft 2 = 1 := by
  rw [shortLeft, bulge_of_le_one (by norm_num), swellStep_of_one_le (by norm_num)]
  norm_num

lemma shortRight_two : shortRight 2 = 2 := by
  rw [shortRight, bulge_of_le_one (by norm_num), swellStep_of_one_le (by norm_num)]
  norm_num

/-- The first homology of the strip without the leg consists of the multiples of the small
circle. -/
theorem exists_eq_zsmul_shortLoop (z : singularHomology 1 shortPunctured) :
    ∃ n : ℤ, z = n • loopHomologyClass shortLoop := by
  let d : C(shortPunctured, ℂ) := ⟨fun x => ⟨x.1 0 - shortLeft (x.1 2), x.1 1⟩, by
    have := continuous_shortLeft
    rw [show (fun x : shortPunctured => (⟨x.1 0 - shortLeft (x.1 2), x.1 1⟩ : ℂ)) =
      fun x : shortPunctured => ((x.1 0 - shortLeft (x.1 2) : ℝ) : ℂ) +
        ((x.1 1 : ℝ) : ℂ) * Complex.I from funext fun x => by simp [Complex.ext_iff]]
    fun_prop⟩
  have hd : ∀ x, d x ≠ 0 := fun x h =>
    x.2.2 ⟨congrArg Complex.im h, sub_eq_zero.1 (congrArg Complex.re h)⟩
  let θ : C(shortPunctured, Circle) := ⟨fun x => ⟨d x / ‖d x‖, by
      simp [Submonoid.unitSphere, hd x]⟩,
    by
      refine Continuous.subtype_mk ?_ _
      exact d.continuous.div (Complex.continuous_ofReal.comp d.continuous.norm)
        fun x => by simp [hd x]⟩
  have hθ : ∀ x, ((θ x : Circle) : ℂ).re = (x.1 0 - shortLeft (x.1 2)) / ‖d x‖ ∧
      ((θ x : Circle) : ℂ).im = x.1 1 / ‖d x‖ := fun x =>
    ⟨Complex.div_ofReal_re _ _, Complex.div_ofReal_im _ _⟩
  -- on the small circle at the same height
  let m : shortPunctured → ℝ × ℝ × ℝ := fun x =>
    ((θ x : ℂ).re / 16, (θ x : ℂ).im / 16, x.1 2)
  have hm : Continuous m := by fun_prop
  have hsmall : ∀ (w : Circle) (h : ℝ), h ∈ Ioo (5 / 3 : ℝ) (7 / 3) →
      sheared ((w : ℂ).re / 16, (w : ℂ).im / 16, h) ∈ shortPunctured := by
    intro w h hh
    have hre := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w))
    have him := abs_le.1 ((Complex.abs_im_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w))
    refine ⟨⟨by simpa [sheared] using hh, ?_, ?_, ?_⟩, ?_⟩
    · simp [sheared]; rw [abs_lt]; constructor <;> linarith
    · simp [sheared]; linarith
    · simp [sheared]; linarith [shortGap h]
    · simp [sheared]
      intro h1 h0
      exact Circle.coe_ne_zero w (Complex.ext h0 h1)
  let mid : C(shortPunctured, shortPunctured) :=
    ⟨fun x => ⟨sheared (m x), hsmall (θ x) _ x.2.1.1⟩,
      (continuous_sheared.comp hm).subtype_mk _⟩
  have h1 : (ContinuousMap.id shortPunctured).Homotopic mid := by
    have key : ∀ (s : unitInterval) (x : shortPunctured),
        sheared ((1 - (s : ℝ)) * (x.1 0 - shortLeft (x.1 2)) + s * ((θ x : ℂ).re / 16),
          (1 - (s : ℝ)) * x.1 1 + s * ((θ x : ℂ).im / 16), x.1 2) ∈ shortPunctured := by
      intro s x
      obtain ⟨⟨hz, hy, hl, hr⟩, -⟩ := x.2
      have hw := hsmall (θ x) _ hz
      obtain ⟨⟨-, hy', hl', hr'⟩, -⟩ := hw
      simp [sheared] at hy' hl' hr'
      have hs0 := s.2.1
      have hs1 := s.2.2
      rw [abs_lt] at hy hy'
      refine ⟨⟨by simpa [sheared] using hz, ?_, ?_, ?_⟩, ?_⟩
      · simp [sheared]
        rw [abs_lt]
        constructor <;> rcases hs0.eq_or_lt with e | e <;> first
          | (rw [← e]; simp; linarith)
          | nlinarith
      · simp [sheared]
        rcases hs0.eq_or_lt with e | e
        · rw [← e]; simp; linarith
        · nlinarith
      · simp [sheared]
        rcases hs0.eq_or_lt with e | e
        · rw [← e]; simp; linarith
        · nlinarith
      · simp [sheared]
        intro h1 h0
        have hc : (0 : ℝ) < (1 - s) + (s : ℝ) / (16 * ‖d x‖) := by
          rcases hs1.lt_or_eq with h | h
          · exact add_pos_of_pos_of_nonneg (by linarith)
              (div_nonneg hs0 (by positivity))
          · rw [h]
            have := norm_pos_iff.2 (hd x)
            rw [sub_self, zero_add]
            positivity
        refine x.2.2 ⟨?_, ?_⟩
        · refine (mul_eq_zero.1 ((?_ : ((1 - s) + (s : ℝ) / (16 * ‖d x‖)) * x.1 1 = _).trans
            h1)).resolve_left hc.ne'
          rw [(hθ x).2]; ring
        · refine sub_eq_zero.1 ((mul_eq_zero.1 ((?_ : ((1 - s) + (s : ℝ) / (16 * ‖d x‖)) *
            (x.1 0 - shortLeft (x.1 2)) = _).trans h0)).resolve_left hc.ne')
          rw [(hθ x).1]; ring
    have := continuous_shortLeft
    have hc : Continuous fun p : unitInterval × shortPunctured => sheared
        ((1 - (p.1 : ℝ)) * (p.2.1 0 - shortLeft (p.2.1 2)) + p.1 * ((θ p.2 : ℂ).re / 16),
          (1 - (p.1 : ℝ)) * p.2.1 1 + p.1 * ((θ p.2 : ℂ).im / 16), p.2.1 2) :=
      continuous_sheared.comp (by fun_prop)
    exact ⟨{ toFun := fun p => ⟨_, key p.1 p.2⟩
             continuous_toFun := hc.subtype_mk _
             map_zero_left := fun x => Subtype.ext (by
              ext i; fin_cases i <;> simp [sheared])
             map_one_left := fun x => Subtype.ext (by
              show sheared _ = sheared (m x)
              simp [m]) }⟩
  have h2 : mid.Homotopic (shortLoop.comp θ) := by
    have key : ∀ (s : unitInterval) (x : shortPunctured),
        sheared ((θ x : ℂ).re / 16, (θ x : ℂ).im / 16, (1 - (s : ℝ)) * x.1 2 + s * 2) ∈
          shortPunctured := fun s x => by
      refine hsmall _ _ ?_
      obtain ⟨hz0, hz1⟩ := x.2.1.1
      have hs0 := s.2.1
      have hs1 := s.2.2
      constructor <;> nlinarith
    exact ⟨{ toFun := fun p => ⟨_, key p.1 p.2⟩
             continuous_toFun := (continuous_sheared.comp (by fun_prop)).subtype_mk _
             map_zero_left := fun x => Subtype.ext (by
              show sheared _ = sheared (m x)
              simp [m])
             map_one_left := fun x => Subtype.ext (by
              ext i
              fin_cases i <;> simp [sheared, shortLoop, shortLeft_two]) }⟩
  obtain ⟨n, hn⟩ := exists_eq_zsmul_loopHomologyClass_id (singularHomologyMap 1 θ z)
  refine ⟨n, ?_⟩
  have h := Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic (h1.trans h2) z
  rw [singularHomologyMap_id, singularHomologyMap_comp, hn, map_zsmul,
    ← loopHomologyClass_eq_map] at h
  exact h

/-- The strip without the piece is path connected. -/
theorem isPathConnected_shortStrip_diff : IsPathConnected (shortStrip \ brokenPlane) := by
  have hmem : ∀ u v h : ℝ, h ∈ Ioo (5 / 3 : ℝ) (7 / 3) → |v| < 1 / 4 → -(1 / 4) < u →
      u < shortRight h - shortLeft h → (v = 0 → u < 0) →
      sheared (u, v, h) ∈ shortStrip \ brokenPlane := by
    intro u v h hh hv hu hu' h0
    refine ⟨⟨by simpa [sheared] using hh, by simpa [sheared] using hv, by simp [sheared]; linarith,
      by simp [sheared]; linarith⟩, fun hP => ?_⟩
    obtain ⟨hy, hc⟩ := hP
    simp [sheared] at hy hc
    rcases hc with ⟨hz | hz, -⟩ | ⟨hz | hz, -⟩ | ⟨-, he, -⟩
    all_goals first
      | linarith [hz.1, hz.2, hh.1, hh.2]
      | linarith [h0 hy]
  let base := sheared (-(1 / 8), 0, 2)
  have hbase : base ∈ shortStrip \ brokenPlane := hmem _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by linarith [shortGap 2]) fun _ => by norm_num
  refine ⟨base, hbase, fun {x} hx => ?_⟩
  obtain ⟨⟨hz, hy, hl, hr⟩, hP⟩ := hx
  set u := x 0 - shortLeft (x 2)
  have hx' : x = sheared (u, x 1, x 2) := by
    ext i; fin_cases i <;> simp [sheared, u]
  have h0 : x 1 = 0 → u < 0 := fun e => by
    by_contra hu
    push Not at hu
    exact hP ⟨e, .inr (.inr ⟨Ioo_subset_Icc_self hz, by simp only [u] at hu; linarith, hr.le⟩)⟩
  have hmid : sheared (-(1 / 8), x 1, x 2) ∈ shortStrip \ brokenPlane :=
    hmem _ _ _ hz hy (by norm_num) (by linarith [shortGap (x 2)]) fun _ => by norm_num
  have p1 : JoinedIn (shortStrip \ brokenPlane) (sheared (-(1 / 8), x 1, x 2)) x := by
    refine JoinedIn.ofLine (f := fun s : ℝ =>
        sheared ((1 - s) * -(1 / 8) + s * u, x 1, x 2))
      (continuous_sheared.comp (by fun_prop)).continuousOn (by simp) (by simpa using hx'.symm) ?_
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hu : -(1 / 4) < u := by simp only [u]; linarith
    have hu' : u < shortRight (x 2) - shortLeft (x 2) := by simp only [u]; linarith
    refine hmem _ _ _ hz hy ?_ ?_ fun e => ?_
    · rcases hs0.eq_or_lt with e | e
      · rw [← e]; simp; norm_num
      · nlinarith
    · rcases hs0.eq_or_lt with e | e
      · rw [← e]; simp; linarith [shortGap (x 2)]
      · nlinarith [shortGap (x 2)]
    · rcases hs0.eq_or_lt with e' | e'
      · rw [← e']; simp
      · nlinarith [h0 e]
  have p2 : JoinedIn (shortStrip \ brokenPlane) base (sheared (-(1 / 8), x 1, x 2)) := by
    refine JoinedIn.ofLine (f := fun s : ℝ =>
        sheared (-(1 / 8), s * x 1, (1 - s) * 2 + s * x 2))
      (continuous_sheared.comp (by fun_prop)).continuousOn (by simp [base]) (by simp) ?_
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine hmem _ _ _ (Convex.lineMap_mem (convex_Ioo _ _)
      (⟨by norm_num, by norm_num⟩ : (2 : ℝ) ∈ Ioo (5 / 3 : ℝ) (7 / 3)) hz ⟨hs0, hs1⟩ |> fun h => by
        simpa [AffineMap.lineMap_apply_ring] using h) ?_ (by norm_num)
      (by linarith [shortGap ((1 - s) * 2 + s * x 2)]) fun _ => by norm_num
    rw [abs_mul, abs_of_nonneg hs0]
    nlinarith [abs_nonneg (x 1)]
  exact p2.trans p1

end Canon.ModifiedStrand

end

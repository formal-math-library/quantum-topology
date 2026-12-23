import Canon.Other.Proofs.Lemmas.Skein.Bigon.EdgeMoves
import Canon.Other.Proofs.Lemmas.Skein.Splitting.CutWindow
import Canon.Other.Proofs.Lemmas.Skein.Splitting.FingerIdentity
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SliceWindow

/-!
# Fingers across a cut in the coordinates of a window

In a window around a finger, on the side to which the arms go they are two straight arms, or the
finger turns back there when it stops short of the cut; on the other side a finger that crosses is
a cap with both ends on the edge.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet rightHeight graphCurve uCurve)

/-- The width of a turn is odd. -/
lemma turnWidth_comp_neg (v : ℝ) : turnWidth (-v) = -turnWidth v := by
  have h : Real.smoothTransition (1 - (v + 1) / 2) = 1 - Real.smoothTransition ((v + 1) / 2) := by
    have hd := (Real.smoothTransition.pos_denom ((v + 1) / 2)).ne'
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
      add_comm (expNegInvGlue (1 - (v + 1) / 2)), eq_sub_iff_add_eq, ← add_div, add_comm,
      div_self hd]
  simp only [turnWidth, show (-v + 1) / 2 = 1 - (v + 1) / 2 by ring, h]
  ring

/-- The width of a turn is odd, with a sign outside. -/
lemma turnWidth_sign_mul {e : ℝ} (he : e * e = 1) (s : ℝ) :
    turnWidth (2 * (e * s)) = e * turnWidth (2 * s) := by
  rcases mul_self_eq_one_iff.1 he with rfl | rfl
  · simp
  · simp [turnWidth_comp_neg]

/-- The band coordinates of a finger that turns back at the level `δ w l`. -/
def fingerPlaces (w ρ : ℝ) (p : ℂ) (δ : ℤˣ) (l : ℝ) : Set (ℝ × ℂ) :=
  {q | ∃ s : ℝ, (δ : ℤ) * w * (l + s ^ 2 / 2) ∈ Icc (-w) w ∧
    q = ((δ : ℤ) * w * (l + s ^ 2 / 2), p + (4 * turnWidth (2 * s) * ρ : ℝ) * (1 - Complex.I))}

/-- A finger consists of upright points over its band coordinates. -/
lemma fingerPart_eq (w ρ : ℝ) (p : ℂ) (δ : ℤˣ) (l : ℝ) :
    fingerPart w ρ p δ l =
      (fun q => (q, ((0 : ℝ), Complex.I))) '' fingerPlaces w ρ p δ l := by
  ext q
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩

namespace CutWindow

variable {S : MarkedSurface} {G : SurfaceGluing S} {b : LevelBand S.punctured} (W : CutWindow G b)
  {w ρ κ : ℝ} {p : ℂ} {δ : ℤˣ} {s : Bool}

/-- The window of the slice at `p` of width `w` and radius `ρ`, with the ratio `κ`. -/
structure IsFingerWindow (w ρ κ : ℝ) (p : ℂ) : Prop where
  width_eq : W.width = w
  unit_eq : W.unit = 4 * ρ
  place_eq : W.place = p.re
  center_eq : W.center = p.im
  size_eq : W.size = ρ / κ
  radius_pos : 0 < ρ
  ratio_pos : 0 < κ

/-- The lower end of the rule for the heights on a side. -/
def sideLow (κ : ℝ) (s : Bool) : ℝ := 1 / 2 + sideSign s * W.sides.sign * κ

/-- The upper end of the rule for the heights on a side. -/
def sideTop (κ : ℝ) (s : Bool) : ℝ := 1 / 2 - sideSign s * W.sides.sign * κ

/-- The sign of a side in the plane squares to one. -/
lemma sideSign_mul_sign_sq :
    sideSign s * W.sides.sign * (sideSign s * W.sides.sign) = 1 := by
  linear_combination (W.sides.sign * W.sides.sign) * sideSign_mul_self s + W.sides.sign_sq

/-- The heights on the two sides change roles. -/
lemma sideLow_not : W.sideLow κ (!s) = W.sideTop κ s ∧ W.sideTop κ (!s) = W.sideLow κ s := by
  cases s <;> simp [sideLow, sideTop, sideSign, sub_eq_add_neg]

variable {W} (hW : W.IsFingerWindow w ρ κ p)
include hW

/-- The points of a finger in the coordinates of a side, by their parameter. -/
lemma mem_sideSet_fingerPlaces {l : ℝ} {c : ℝ × ℝ × ℝ} :
    c ∈ W.sideSet (fingerPlaces w ρ p δ l) s ↔
      0 ≤ c.1 ∧ c.1 ≤ 1 ∧ ∃ v : ℝ, c.1 = sideSign s * (δ : ℤ) * (l + v ^ 2 / 2) ∧
        c.2.1 = turnWidth (2 * v) ∧
        c.2.2 = rightHeight (W.sideLow κ s) (W.sideTop κ s) (turnWidth (2 * v)) := by
  obtain ⟨x, y, z⟩ := c
  set e := sideSign s * W.sides.sign with he_def
  have he : e * e = 1 := W.sideSign_mul_sign_sq
  have hσ := sideSign_mul_self s
  have hw : 0 < w := hW.width_eq ▸ W.width_pos
  have hρ := hW.radius_pos
  have hκ := hW.ratio_pos
  have hd : ((δ : ℤ) : ℝ) * ((δ : ℤ) : ℝ) = 1 := by
    exact_mod_cast (show ((δ : ℤ) * (δ : ℤ) : ℤ) = 1 by rcases Int.units_eq_one_or δ with h | h <;>
      simp [h])
  have hz : ∀ t, rightHeight (W.sideLow κ s) (W.sideTop κ s) t = 1 / 2 - 4 * e * κ * t :=
    fun t => by
    simp only [rightHeight, sideLow, sideTop, e]
    ring
  simp only [sideSet, mem_ofPred_eq, bandPoint, fingerPlaces, hW.width_eq, hW.unit_eq, hW.place_eq,
    hW.center_eq, hW.size_eq, Prod.mk.injEq, Complex.ext_iff, hz, ← he_def]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  constructor
  · rintro ⟨hx, r, hr, hL, hR, hI⟩
    have hx' : x = sideSign s * (δ : ℤ) * (l + r ^ 2 / 2) :=
      mul_left_cancel₀ hw.ne' (by linear_combination sideSign s * hL - w * x * hσ)
    refine ⟨hx, ?_, e * r, ?_, ?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ hw
      rw [← hL] at hr
      obtain ⟨h1, h2⟩ := hr
      cases s <;> simp [sideSign] at h1 h2 ⊢ <;> linarith
    · rw [hx']
      linear_combination (-(sideSign s * (δ : ℤ) * r ^ 2 / 2)) * he
    · rw [turnWidth_sign_mul he]
      refine mul_left_cancel₀ (show 4 * ρ ≠ 0 by positivity) ?_
      linear_combination e * hR - 4 * ρ * y * he
    · rw [turnWidth_sign_mul he]
      refine mul_left_cancel₀ (show ρ / κ ≠ 0 by positivity) ?_
      have h4 : ρ / κ * κ = ρ := div_mul_cancel₀ ρ hκ.ne'
      linear_combination hI + 4 * turnWidth (2 * r) * e * e * h4 + 4 * turnWidth (2 * r) * ρ * he
  · rintro ⟨hx, hx1, v, hv, hy, hz'⟩
    refine ⟨hx, e * v, ?_, ?_, ?_, ?_⟩
    · have hb : (δ : ℤ) * w * (l + (e * v) ^ 2 / 2) = sideSign s * (w * x) := by
        rw [hv]
        linear_combination ((δ : ℤ) * w * v ^ 2 / 2) * he -
          (δ : ℤ) * w * (l + v ^ 2 / 2) * hσ
      rw [hb]
      have h0 := mul_nonneg hw.le hx
      have h1 := mul_le_of_le_one_right hw.le hx1
      cases s <;> simp [sideSign] <;> constructor <;> linarith
    · rw [hv]
      linear_combination (-((δ : ℤ) * w * v ^ 2 / 2)) * he +
        (δ : ℤ) * w * (l + v ^ 2 / 2) * hσ
    · rw [turnWidth_sign_mul he, hy]
      ring
    · rw [turnWidth_sign_mul he, hz']
      have h4 : ρ / κ * κ = ρ := div_mul_cancel₀ ρ hκ.ne'
      linear_combination (-4 * e * turnWidth (2 * v)) * h4

/-- On the side of its arms a finger that crosses is two straight arms. -/
theorem sideSet_fingerArms (hs : sideSign s = (δ : ℤ)) :
    W.sideSet (fingerPlaces w ρ p δ (-(1 / 2))) s =
      coordSet (fun i : Fin 0 => i.elim0) (fingerArms (W.sideLow κ s) (W.sideTop κ s)) := by
  have h1 : sideSign s * ((δ : ℤ) : ℝ) = 1 := by rw [← hs, sideSign_mul_self]
  set bl := W.sideLow κ s
  set bt := W.sideTop κ s
  have hend : rightHeight bl bt (-(1 / 4)) = bl ∧ rightHeight bl bt (1 / 4) = bt := by
    constructor <;> simp only [rightHeight] <;> ring
  rw [fingerArms, coordSet_pair]
  ext c
  simp only [mem_sideSet_fingerPlaces hW, h1, one_mul]
  constructor
  · rintro ⟨h0, hle, v, hx, hy, hz⟩
    have hv : 1 ≤ v ^ 2 := by linarith
    rcases le_total 0 v with hp | hp
    · have : turnWidth (2 * v) = 1 / 4 := turnWidth_of_ge (by nlinarith)
      exact .inr ⟨c.1, ⟨h0, hle⟩, Prod.ext rfl (Prod.ext (hy.trans this).symm
        (by rw [hz, this, hend.2]; rfl))⟩
    · have : turnWidth (2 * v) = -(1 / 4) := turnWidth_of_le (by nlinarith)
      exact .inl ⟨c.1, ⟨h0, hle⟩, Prod.ext rfl (Prod.ext (hy.trans this).symm
        (by rw [hz, this, hend.1]; rfl))⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have hw' : turnWidth (2 * -Real.sqrt (2 * t + 1)) = -(1 / 4) :=
        turnWidth_of_le (by nlinarith [Real.one_le_sqrt.2 (show 1 ≤ 2 * t + 1 by linarith [ht.1])])
      refine ⟨ht.1, ht.2, -Real.sqrt (2 * t + 1), ?_, hw'.symm, ?_⟩
      · show t = _
        rw [neg_sq, Real.sq_sqrt (by linarith [ht.1])]
        ring
      · rw [hw', hend.1]; rfl
    · have hw' : turnWidth (2 * Real.sqrt (2 * t + 1)) = 1 / 4 :=
        turnWidth_of_ge (by nlinarith [Real.one_le_sqrt.2 (show 1 ≤ 2 * t + 1 by linarith [ht.1])])
      refine ⟨ht.1, ht.2, Real.sqrt (2 * t + 1), ?_, hw'.symm, ?_⟩
      · show t = _
        rw [Real.sq_sqrt (by linarith [ht.1])]
        ring
      · rw [hw', hend.2]; rfl

/-- On the other side a finger that crosses is a cap. -/
theorem sideSet_fingerCap (hs : sideSign s = -((δ : ℤ) : ℝ)) :
    W.sideSet (fingerPlaces w ρ p δ (-(1 / 2))) s =
      coordSet (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => fingerCap (W.sideLow κ s) (W.sideTop κ s)) := by
  have h1 : sideSign s * ((δ : ℤ) : ℝ) = -1 := by
    rw [show ((δ : ℤ) : ℝ) = -sideSign s by linarith, mul_neg, sideSign_mul_self]
  rw [coordSet_single]
  ext c
  simp only [mem_sideSet_fingerPlaces hW, h1]
  constructor
  · rintro ⟨h0, -, v, hx, hy, hz⟩
    obtain ⟨t, ht, rfl⟩ := exists_uCurve_time (v := v) ⟨by nlinarith, by nlinarith⟩
    exact ⟨t, ht, Prod.ext (by rw [hx]; show 1 / 2 - (2 * t - 1) ^ 2 / 2 = _; ring)
      (Prod.ext hy.symm hz.symm)⟩
  · rintro ⟨t, ht, rfl⟩
    have := Bigon.two_mul_sub_one_mem ht
    refine ⟨?_, ?_, 2 * t - 1, ?_, rfl, rfl⟩
    · show 0 ≤ 1 / 2 - (2 * t - 1) ^ 2 / 2
      nlinarith [this.1, this.2]
    · show 1 / 2 - (2 * t - 1) ^ 2 / 2 ≤ 1
      nlinarith
    · show 1 / 2 - (2 * t - 1) ^ 2 / 2 = _
      ring

/-- On the side of its arms a finger that stops short of the cut turns back. -/
theorem sideSet_fingerBend (hs : sideSign s = (δ : ℤ)) :
    W.sideSet (fingerPlaces w ρ p δ (1 / 2)) s =
      coordSet (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => fingerBend (W.sideLow κ s) (W.sideTop κ s)) := by
  have h1 : sideSign s * ((δ : ℤ) : ℝ) = 1 := by rw [← hs, sideSign_mul_self]
  rw [coordSet_single]
  ext c
  simp only [mem_sideSet_fingerPlaces hW, h1, one_mul]
  constructor
  · rintro ⟨-, hle, v, hx, hy, hz⟩
    obtain ⟨t, ht, rfl⟩ := exists_uCurve_time (v := v) ⟨by nlinarith, by nlinarith⟩
    exact ⟨t, ht, Prod.ext hx.symm (Prod.ext hy.symm hz.symm)⟩
  · rintro ⟨t, ht, rfl⟩
    have := Bigon.two_mul_sub_one_mem ht
    refine ⟨?_, ?_, 2 * t - 1, rfl, rfl, rfl⟩
    · show 0 ≤ 1 / 2 + (2 * t - 1) ^ 2 / 2
      positivity
    · show 1 / 2 + (2 * t - 1) ^ 2 / 2 ≤ 1
      nlinarith [this.1, this.2]

/-- On the other side there is nothing of a finger that stops short of the cut. -/
theorem sideSet_fingerEmpty (hs : sideSign s = -((δ : ℤ) : ℝ)) :
    W.sideSet (fingerPlaces w ρ p δ (1 / 2)) s = ∅ := by
  have h1 : sideSign s * ((δ : ℤ) : ℝ) = -1 := by
    rw [show ((δ : ℤ) : ℝ) = -sideSign s by linarith, mul_neg, sideSign_mul_self]
  refine eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨h0, -, v, hx, -⟩ := (mem_sideSet_fingerPlaces hW).1 hc
  rw [h1] at hx
  nlinarith [sq_nonneg v]

omit hW in
/-- A point on the zero line in the coordinates of the two sides. -/
lemma bandPoint_not (y z : ℝ) : W.bandPoint (!s) (0, -y, z) = W.bandPoint s (0, y, z) := by
  cases s <;> simp [bandPoint, sideSign]

omit hW in
/-- Every point over the zero line has coordinates on each side. -/
lemma exists_bandPoint_eq {a : ℝ × ℂ} (h : a.1 = 0) (s : Bool) :
    ∃ y z, W.bandPoint s (0, y, z) = a := by
  obtain ⟨a1, a2⟩ := a
  obtain rfl : a1 = 0 := h
  refine ⟨sideSign s * W.sides.sign * (a2.re - W.place) / W.unit,
    1 / 2 + (a2.im - W.center) / W.size, Prod.ext (by simp [bandPoint]) (Complex.ext ?_ ?_)⟩
  · show W.place + _ = a2.re
    rw [mul_div_cancel₀ _ W.unit_pos.ne', ← mul_assoc, W.sideSign_mul_sign_sq, one_mul]
    ring
  · show W.center + _ = a2.im
    rw [add_sub_cancel_left, mul_div_cancel₀ _ W.size_pos.ne', add_sub_cancel]

omit hW in
/-- The rule for the heights on a side stays in the unit interval and is not constant. -/
lemma sideLow_mem (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) :
    W.sideLow κ s ∈ Ioo (0 : ℝ) 1 ∧ W.sideTop κ s ∈ Ioo (0 : ℝ) 1 ∧
      W.sideLow κ s ≠ W.sideTop κ s := by
  rcases mul_self_eq_one_iff.1 (W.sideSign_mul_sign_sq (s := s)) with he | he <;>
    simp only [sideLow, sideTop, he] <;>
    exact ⟨⟨by linarith [hκ.1, hκ.2], by linarith [hκ.1, hκ.2]⟩,
      ⟨by linarith [hκ.1, hκ.2], by linarith [hκ.1, hκ.2]⟩,
      fun h => by linarith [hκ.1, h]⟩

/-- The parts of a finger that crosses: the arms on one side and the cap on the other, with the
signs of the two points on the cut. -/
theorem sideSigned_crossingFinger (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hs : sideSign s = (δ : ℤ))
    {sgn : S.punctured × ℝ → ℤˣ} {a a' : ℤˣ}
    (ha : sgn (b.thick (W.bandPoint s (0, -(1 / 4), W.sideLow κ s))) = a)
    (ha' : sgn (b.thick (W.bandPoint s (0, 1 / 4, W.sideTop κ s))) = a') :
    W.sideSigned (fingerPlaces w ρ p δ (-(1 / 2))) sgn =
      Splitting.sides s
        (Part.of (fun i : Fin 0 => i.elim0) (fingerArms (W.sideLow κ s) (W.sideTop κ s))
          ![a, a'] ![1, 1])
        (Part.of (fun i : Fin 0 => i.elim0)
          (fun _ : Fin 1 => fingerCap (W.sideTop κ s) (W.sideLow κ s))
          (fun _ => a') fun _ => a) := by
  obtain ⟨hl, ht, hne⟩ := W.sideLow_mem (s := s) hκ
  have hs' : sideSign (!s) = -((δ : ℤ) : ℝ) := by rw [← hs]; cases s <;> simp [sideSign]
  have hcap := W.sideLow_not (κ := κ) (s := s)
  funext t
  rcases Bool.eq_or_eq_not t s with rfl | rfl
  · rw [Splitting.sides_self]
    refine W.sideSigned_eq (isStripTangle_fingerArms hl ht hne)
      (sideSet_fingerArms hW hs).symm fun i e he => ?_
    cases e
    · rw [fingerArms_coord]
      fin_cases i
      exacts [ha.symm, ha'.symm]
    · fin_cases i <;> exact absurd he one_ne_zero
  · rw [Splitting.sides_not]
    refine W.sideSigned_eq (isStripTangle_fingerCap ht hl hne.symm) ?_ fun i e _ => ?_
    · rw [sideSet_fingerCap hW hs', hcap.1, hcap.2]
    · cases e
      · show a' = sgn _
        rw [show (fingerCap (W.sideTop κ s) (W.sideLow κ s)).coord (endTime false) = _ from
          (fingerCap_coord_end _ _).1, W.bandPoint_not, ha']
      · show a = sgn _
        rw [show (fingerCap (W.sideTop κ s) (W.sideLow κ s)).coord (endTime true) = _ from
          (fingerCap_coord_end _ _).2]
        rw [show (1 / 4 : ℝ) = -(-(1 / 4)) by ring, W.bandPoint_not, ha]

/-- The parts of a finger that stops short of the cut: the turn on the side of its arms. -/
theorem sideSigned_shortFinger (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hs : sideSign s = (δ : ℤ))
    (sgn : S.punctured × ℝ → ℤˣ) :
    W.sideSigned (fingerPlaces w ρ p δ (1 / 2)) sgn =
      Splitting.sides s (bendPart (W.sideLow κ s) (W.sideTop κ s)) emptyPart := by
  obtain ⟨hl, ht, hne⟩ := W.sideLow_mem (s := s) hκ
  have hs' : sideSign (!s) = -((δ : ℤ) : ℝ) := by rw [← hs]; cases s <;> simp [sideSign]
  funext t
  rcases Bool.eq_or_eq_not t s with rfl | rfl
  · rw [Splitting.sides_self]
    exact W.sideSigned_eq (isStripTangle_fingerBend hl ht hne) (sideSet_fingerBend hW hs).symm
      fun i e he => absurd he (fingerBend_x_pos _ _ _).ne'
  · rw [Splitting.sides_not]
    have h0 := sideSet_fingerEmpty hW hs'
    refine Part.ext ?_ ?_
    · show W.sideSet _ _ = coordSet _ _
      rw [h0]
      simp [coordSet]
    · show {e | e.1 ∈ W.sideSet _ _ ∧ _} = edgeEnds _ _ _
      rw [h0, edgeEnds_eq_empty fun i : Fin 0 => i.elim0]
      simp

end CutWindow

end Canon.Skein.Splitting

end

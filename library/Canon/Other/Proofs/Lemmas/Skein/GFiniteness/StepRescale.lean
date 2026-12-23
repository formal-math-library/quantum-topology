import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture

/-!
# Drawings in rescaled coordinates

A scaling of the three coordinates by positive factors followed by a translation keeps levels,
walls, the order of strands and the side of the framing: it takes pictures of words of slices to
pictures of the same words between the moved levels. So the slices of a drawing may be checked in
the coordinates in which the strands are given.

## Main statements

* `Canon.Skein.IsWordPicture.map_axisAffine`: pictures of words in rescaled coordinates.
* `Canon.Skein.isDrawing_map_axisAffine`: drawings from pictures in other coordinates.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The coordinates of a moved point. -/
@[simp] lemma axisAffine_apply (a : Fin 3 → ℝ) (b z : Space) (i : Fin 3) :
    axisAffine a b z i = a i * z i + b i := by
  simp [axisAffine]

variable {P : SpacePicture κ Coupon} {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) (d : Space)

/-- The coordinates of a moved vector. -/
private lemma coord_tangentMap_axisAffine (i : Fin 3) (v : TangentBundle (𝓡 3) Space) :
    coord i (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) v) = c i * coord i v :=
  (congrArg (coord i) (tangentMap_axisAffine c d v.proj v.2)).trans (axisScale_apply c v.2 i)

include hc in
/-- A moved height is between moved levels exactly if the height is between the levels. -/
private lemma move_mem_iff {a b t : ℝ} :
    (c 1 * t + d 1 ∈ Icc (c 1 * a + d 1) (c 1 * b + d 1) ↔ t ∈ Icc a b) ∧
      (c 1 * t + d 1 ∈ Ioo (c 1 * a + d 1) (c 1 * b + d 1) ↔ t ∈ Ioo a b) ∧
      (c 1 * t + d 1 ∈ Ico (c 1 * a + d 1) (c 1 * b + d 1) ↔ t ∈ Ico a b) ∧
      (c 1 * t + d 1 ∈ Ioc (c 1 * a + d 1) (c 1 * b + d 1) ↔ t ∈ Ioc a b) := by
  simp [mul_le_mul_iff_right₀ (hc 1), mul_lt_mul_iff_right₀ (hc 1)]

include hc in
/-- Every height is a moved height. -/
private lemma exists_move (y : ℝ) : ∃ t, y = c 1 * t + d 1 :=
  ⟨(y - d 1) / c 1, by field_simp [(hc 1).ne']; ring⟩

include hc in
/-- A moved height moved back is the height. -/
private lemma move_back (t : ℝ) : (c 1 * t + d 1 - d 1) / c 1 = t := by
  field_simp [(hc 1).ne']
  ring

include hc in
/-- A function of the height in the moved coordinates is continuous between moved levels. -/
private lemma continuousOn_move {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun y => f ((y - d 1) / c 1)) (Icc (c 1 * a + d 1) (c 1 * b + d 1)) := by
  refine hf.comp ((continuous_id.sub continuous_const).div_const _).continuousOn fun y hy => ?_
  obtain ⟨t, rfl⟩ := exists_move hc d y
  simpa only [move_back hc d, id, (move_mem_iff hc d).1] using hy

include hc in
/-- Strands in the moved coordinates. -/
private lemma isStrands_map {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ) :
    IsStrands (P.map (axisAffine c d)) e (fun i => c 1 * lo i + d 1) (fun i => c 1 * hi i + d 1)
      fun i y => axisAffine c d (γ i ((y - d 1) / c 1)) := by
  obtain ⟨hcont, hheight, hset, hd⟩ := h
  refine ⟨fun i => continuousOn_move hc d (f := fun t => axisAffine c d (γ i t))
      (((axisScale c).continuous.add continuous_const).comp_continuousOn (hcont i)),
    fun i y hy => ?_, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := exists_move hc d y
    simp [mul_div_cancel_left₀ _ (hc 1).ne', hheight i t ((move_mem_iff hc d).1.1 hy)]
  · have hp : (P.map (axisAffine c d) : SpacePicture κ Coupon).ribbonSet =
        axisAffine c d '' P.ribbonSet := by
      simp only [RibbonPicture.ribbonSet, RibbonPicture.map, RibbonPicture.ribbons, image_image]
      rfl
    rw [hp, hset, image_iUnion]
    refine iUnion_congr fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨c 1 * t + d 1, (move_mem_iff hc d).1.2 ht, by simp only [move_back hc d]⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨t, rfl⟩ := exists_move hc d y
      exact ⟨_, ⟨t, (move_mem_iff hc d).1.1 hy, rfl⟩, by simp only [move_back hc d]⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨⟨h2, hfr⟩, hi'⟩ := hd r hr
    refine ⟨⟨?_, ?_⟩, fun i y hy he => ?_⟩
    · show coord 2 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) r.framed) = 0
      rw [coord_tangentMap_axisAffine, h2, mul_zero]
    · show 0 < coord 0 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) r.direction) *
          coord 1 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) r.framed) -
        coord 1 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) r.direction) *
          coord 0 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) r.framed)
      simp only [coord_tangentMap_axisAffine]
      nlinarith [mul_pos (mul_pos (hc 0) (hc 1)) hfr]
    · obtain ⟨t, rfl⟩ := exists_move hc d y
      simp only [move_back hc d] at he
      have he' : r.framed.proj = γ i t := by
        ext j
        have : axisAffine c d r.framed.proj j = axisAffine c d (γ i t) j :=
          congrArg (fun z : Space => z j) he
        simp only [axisAffine_apply] at this
        exact mul_left_cancel₀ (hc j).ne' (add_right_cancel this)
      obtain ⟨h1, h3⟩ := hi' i t ((move_mem_iff hc d).2.1.1 hy) he'
      refine ⟨h1, ?_⟩
      show bif (e i).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) r.direction)
        else coord 1 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c d) r.direction) < 0
      simp only [coord_tangentMap_axisAffine]
      cases h : (e i).2 <;> simp only [h, cond_true, cond_false] at h3 ⊢
      · exact mul_neg_of_pos_of_neg (hc 1) h3
      · exact mul_pos (hc 1) h3

include hc in
/-- Vertical strands in the moved coordinates. -/
private lemma isVertical_map {s : List (TangleEnd κ)} {a b : ℝ} (h : IsVertical P s a b) :
    IsVertical (P.map (axisAffine c d)) s (c 1 * a + d 1) (c 1 * b + d 1) := by
  obtain ⟨h0, γ, hγ, hlt⟩ := h
  refine ⟨image_eq_empty.2 h0, _, isStrands_map hc d hγ, fun i j hij y hy => ?_⟩
  obtain ⟨t, rfl⟩ := exists_move hc d y
  simp only [move_back hc d, axisAffine_apply]
  nlinarith [hlt i j hij t ((move_mem_iff hc d).1.1 hy), hc 0]

include hc in
/-- An elementary tangle in the moved coordinates. -/
private lemma isElementary_map {a b : ℝ} {g : SlicedTangle.Generator κ Coupon}
    (h : IsElementary P a b g) :
    IsElementary (P.map (axisAffine c d)) (c 1 * a + d 1) (c 1 * b + d 1) g := by
  have hx : ∀ {u v : Space}, u 0 < v 0 → axisAffine c d u 0 < axisAffine c d v 0 := fun huv => by
    simp only [axisAffine_apply]
    nlinarith [hc 0]
  cases g with
  | crossing x y o =>
    obtain ⟨h0, γ, m, hm, hγ, hlt, hgt, heq, hdepth⟩ := h
    refine ⟨image_eq_empty.2 h0, _, c 1 * m + d 1, (move_mem_iff hc d).2.1.2 hm,
      isStrands_map hc d hγ, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := exists_move hc d t
      simp only [move_back hc d]
      exact hx (hlt u ((move_mem_iff hc d).2.2.1.1 ht))
    · obtain ⟨u, rfl⟩ := exists_move hc d t
      simp only [move_back hc d]
      exact hx (hgt u ((move_mem_iff hc d).2.2.2.1 ht))
    · simp [mul_div_cancel_left₀ _ (hc 1).ne', heq]
    · simp only [move_back hc d, axisAffine_apply]
      cases o <;> simp only [cond_true, cond_false] at hdepth ⊢ <;> nlinarith [hc 2]
  | cup x =>
    obtain ⟨h0, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨image_eq_empty.2 h0, _, c 1 * m + d 1, (move_mem_iff hc d).2.1.2 hm,
      isStrands_map hc d hγ, by simp [mul_div_cancel_left₀ _ (hc 1).ne', heq], fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ := exists_move hc d t
    simp only [move_back hc d]
    exact hx (hlt u ((move_mem_iff hc d).2.2.2.1 ht))
  | cap x =>
    obtain ⟨h0, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨image_eq_empty.2 h0, _, c 1 * m + d 1, (move_mem_iff hc d).2.1.2 hm,
      isStrands_map hc d hγ, by simp [mul_div_cancel_left₀ _ (hc 1).ne', heq], fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ := exists_move hc d t
    simp only [move_back hc d]
    exact hx (hlt u ((move_mem_iff hc d).2.2.1.1 ht))
  | @coupon s t box =>
    obtain ⟨c₀, r, h, γ, hr, hh, ha, hb, hQ, hγ, hs, ht, hslt, htlt⟩ := h
    have hflat : ∀ p, axisAffine c d (flatCoupon c₀ r h p) =
        flatCoupon (axisAffine c d c₀) (c 0 * r) (c 1 * h) p := fun p => by
      ext i
      fin_cases i <;> simp [flatCoupon] <;> ring
    have h1 : axisAffine c d c₀ 1 = c 1 * c₀ 1 + d 1 := axisAffine_apply ..
    have htop : axisAffine c d c₀ 1 + c 1 * h = c 1 * (c₀ 1 + h) + d 1 := by rw [h1]; ring
    refine ⟨axisAffine c d c₀, c 0 * r, c 1 * h,
      fun i y => axisAffine c d (γ i ((y - d 1) / c 1)), mul_pos (hc 0) hr, mul_pos (hc 1) hh,
      ?_, ?_, ?_, ?_, fun i => ?_, fun j => ?_, fun i i' hii y hy => ?_, fun j j' hjj y hy => ?_⟩
    · rw [h1]; nlinarith [hc 1]
    · rw [htop]; nlinarith [hc 1]
    · show (fun q => (axisAffine c d ∘ q.1, q.2)) '' P.coupons = _
      rw [hQ, image_singleton]
      exact congrArg (fun q => ({(q, _)} : Set _)) (funext fun p => hflat p)
    · rw [htop, h1]
      convert isStrands_map hc d hγ using 1 <;>
        exact funext (Fin.addCases (fun i => by simp) fun i => by simp)
    · simp only [h1, move_back hc d, hs i, hflat]
    · simp only [htop, move_back hc d, ht j, hflat]
    · obtain ⟨u, rfl⟩ := exists_move hc d y
      simp only [move_back hc d]
      exact hx (hslt i i' hii u (by rwa [h1, (move_mem_iff hc d).1] at hy))
    · obtain ⟨u, rfl⟩ := exists_move hc d y
      simp only [move_back hc d]
      exact hx (htlt j j' hjj u (by rwa [htop, (move_mem_iff hc d).1] at hy))

include hc in
/-- A slice in the moved coordinates. -/
private lemma isSlice_map {x : SlicedTangle.Slice κ Coupon} {a b : ℝ} (h : IsSlice P x a b) :
    IsSlice (P.map (axisAffine c d)) x (c 1 * a + d 1) (c 1 * b + d 1) := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  have hlt : ∀ {u v : ℝ}, c 0 * u + d 0 < c 0 * v + d 0 ↔ u < v := fun {u v} => by
    simp [mul_lt_mul_iff_right₀ (hc 0)]
  refine ⟨fun y => c 0 * p ((y - d 1) / c 1) + d 0, fun y => c 0 * q ((y - d 1) / c 1) + d 0,
    continuousOn_move hc d (f := fun t => c 0 * p t + d 0)
      ((continuousOn_const.mul hp).add continuousOn_const),
    continuousOn_move hc d (f := fun t => c 0 * q t + d 0)
      ((continuousOn_const.mul hq).add continuousOn_const),
    fun y hy => ?_, fun z hz' hzy => ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := exists_move hc d y
    simp only [move_back hc d]
    exact hlt.2 (hpq t ((move_mem_iff hc d).1.1 hy))
  · rw [RibbonPicture.points_map] at hz'
    obtain ⟨u, hu, rfl⟩ := hz'
    simp only [axisAffine_apply, move_back hc d, (move_mem_iff hc d).1] at hzy ⊢
    have := hz u hu hzy
    exact ⟨fun e => this.1 (mul_left_cancel₀ (hc 0).ne' (add_right_cancel e)),
      fun e => this.2 (mul_left_cancel₀ (hc 0).ne' (add_right_cancel e))⟩
  all_goals rw [RibbonPicture.restrict_map]
  · convert isVertical_map hc d hl using 3
    ext z
    simp [mul_div_cancel_left₀ _ (hc 1).ne', mul_le_mul_iff_right₀ (hc 1), hlt]
  · convert isElementary_map hc d hm using 3
    ext z
    simp [mul_div_cancel_left₀ _ (hc 1).ne', mul_le_mul_iff_right₀ (hc 1), hlt]
  · convert isVertical_map hc d hr using 3
    ext z
    simp [mul_div_cancel_left₀ _ (hc 1).ne', mul_le_mul_iff_right₀ (hc 1), hlt]

include hc in
/-- A picture of a word of slices is one in moved coordinates, between the moved levels. -/
theorem IsWordPicture.map_axisAffine {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} {a b : ℝ} (h : IsWordPicture P w s a b) :
    IsWordPicture (P.map (axisAffine c d)) w s (c 1 * a + d 1) (c 1 * b + d 1) := by
  induction w generalizing s a with
  | nil =>
    show IsVertical _ _ _ _
    rw [RibbonPicture.restrict_map]
    convert isVertical_map hc d h using 3
    ext z
    simp [mul_le_mul_iff_right₀ (hc 1)]
  | cons x w ih =>
    obtain ⟨m, hm, hx, hw⟩ := h
    exact ⟨_, (move_mem_iff hc d).2.1.2 hm, isSlice_map hc d hx, ih hw⟩

include hc in
/-- A picture that shows the slices of a diagram between two heights gives a drawing in the cube
of the coordinates that move these heights to `-1` and `1`, when its points between them are moved
off the four sides and each coupon lies between them or beyond them. -/
theorem isDrawing_map_axisAffine {s t : List (TangleEnd κ)} {D : SlicedTangle κ Coupon s t}
    {a b : ℝ} (ha : c 1 * a + d 1 = -1) (hb : c 1 * b + d 1 = 1)
    (hbox : ∀ z ∈ P.points, z 1 ∈ Icc a b → |c 0 * z 0 + d 0| < 1 ∧ |c 2 * z 2 + d 2| < 1)
    (hcoupon : ∀ q ∈ P.coupons, ∀ p p', q.1 p 1 ∈ Icc a b → q.1 p' 1 ∈ Icc a b)
    (hword : IsWordPicture P D.slices s a b) (harcs : (P.restrict {z | z 1 ∈ Icc a b}).IsOfArcs) :
    IsDrawing ((P.map (axisAffine c d) : SpacePicture κ Coupon).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) D := by
  refine isDrawing_restrict (fun z hz => ?_) (ha ▸ hb ▸ hword.map_axisAffine hc d) ?_
  swap
  · have hpre : axisAffine c d ⁻¹' {z | z 1 ∈ Icc (-1 : ℝ) 1} = {z | z 1 ∈ Icc a b} :=
      Set.ext fun z => by
        rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, axisAffine_apply]
        nth_rewrite 1 [← ha]
        rw [← hb, (move_mem_iff hc d).1]
    rw [RibbonPicture.restrict_map, hpre]
    exact harcs.map ((axisScale c).contDiff.add contDiff_const).contMDiff fun x y e =>
      PiLp.ext fun i => by simpa [(hc i).ne'] using congrArg (fun z : Space => z i) e
  have hzy : z 1 ∈ Icc (-1 : ℝ) 1 ∧ ∃ u ∈ P.points, z = axisAffine c d u := by
    refine ⟨?_, ?_⟩
    · rcases hz with ⟨r, hr, rfl⟩ | hz
      · exact hr.2
      · obtain ⟨_, ⟨⟨q, hq, rfl⟩, p', hp'⟩, p, rfl⟩ := mem_iUnion₂.1 hz
        simp only [comp_apply, mem_ofPred_eq, axisAffine_apply] at hp' ⊢
        rw [← ha, ← hb, (move_mem_iff hc d).1] at hp' ⊢
        exact hcoupon q hq p' p hp'
    · have hz' := RibbonPicture.points_restrict_subset _ _ hz
      rw [RibbonPicture.points_map] at hz'
      obtain ⟨u, hu, rfl⟩ := hz'
      exact ⟨u, hu, rfl⟩
  obtain ⟨hy, u, hu, rfl⟩ := hzy
  rw [axisAffine_apply, ← ha, ← hb, (move_mem_iff hc d).1] at hy
  obtain ⟨h0, h2⟩ := hbox u hu hy
  simp only [axisAffine_apply]
  refine ⟨h0, abs_le.2 ?_, h2⟩
  rw [← ha, ← hb]
  exact (move_mem_iff hc d).1.2 hy

end Canon.Skein

end

import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnFamily

/-!
# The boxes over the coupons of a drawing

In a drawing every ribbon is framed to the left. Over a coupon, whatever the third coordinate,
there is nothing but the ends of ribbons at its places.

## Main statements

* `Canon.Skein.RibbonLevel.isFramedLeft_of_isWordPicture`
* `Canon.Skein.RibbonLevel.exists_port_of_mem_couponBox`: ribbons over a coupon are at places.
* `Canon.Skein.RibbonLevel.coupon_eq_of_mem_couponBox`: coupons are not over one another.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open Strands.Family (couponBox exists_flatCoupon_eq flatCoupon_injective)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- The ribbons of a drawing are framed to the left. -/
theorem isFramedLeft_of_isWordPicture :
    ∀ {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ},
      IsWordPicture P w s a b → ∀ d ∈ P.ribbons, d.framed.proj 1 ∈ Icc a b → IsFramedLeft d := by
  intro w
  induction w with
  | nil =>
    intro s a b hw d hd hy
    obtain ⟨γ, hγ, -⟩ := hw.2
    exact (hγ.2.2.2 d ⟨hd, hy⟩).1
  | cons x w ih =>
    rintro s a b ⟨m, -, ⟨p, q, -, -, -, hwall, hl, he, hr⟩, hw⟩ d hd hz
    rcases le_or_gt m (d.framed.proj 1) with h | h
    · exact ih hw d hd ⟨h, hz.2⟩
    have hzm : d.framed.proj 1 ∈ Icc a m := ⟨hz.1, h.le⟩
    obtain ⟨hp', hq'⟩ := hwall _ (.inl ⟨d, hd, rfl⟩) hzm
    rcases lt_or_gt_of_ne hp' with h1 | h1
    · obtain ⟨γ, hγ, -⟩ := hl.2
      exact (hγ.2.2.2 d ⟨hd, hzm, h1⟩).1
    rcases lt_or_gt_of_ne hq' with h2 | h2
    swap
    · obtain ⟨γ, hγ, -⟩ := hr.2
      exact (hγ.2.2.2 d ⟨hd, hzm, h2⟩).1
    have hmem : d ∈ (P.restrict
        {v | v 1 ∈ Icc a m ∧ p (v 1) < v 0 ∧ v 0 < q (v 1)}).ribbons := ⟨hd, hzm, h1, h2⟩
    obtain ⟨xl, g, xr⟩ := x
    cases g with
    | crossing u v o =>
      obtain ⟨-, γ, m', -, hγ, -⟩ := he
      exact (hγ.2.2.2 d hmem).1
    | cup u =>
      obtain ⟨-, γ, m', -, hγ, -⟩ := he
      exact (hγ.2.2.2 d hmem).1
    | cap u =>
      obtain ⟨-, γ, m', -, hγ, -⟩ := he
      exact (hγ.2.2.2 d hmem).1
    | @coupon s' t' box =>
      obtain ⟨c, r, h', γ, -, -, -, -, -, hγ, -⟩ := he
      exact (hγ.2.2.2 d hmem).1

/-- Over a point of a coupon lies the middle of the slab of that coupon. -/
theorem exists_coupon_region :
    ∀ {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ},
      IsWordPicture P w s a b → ∀ K ∈ P.coupons, ∀ x, K.1 x 1 ∈ Icc a b →
      ∃ (U : Set Point) (lo hi : ℝ) (src tgt : List (TangleEnd κ)) (box : Coupon src tgt),
        (∀ z : Point, z 0 = K.1 x 0 → z 1 = K.1 x 1 → z ∈ U) ∧ K ∈ (P.restrict U).coupons ∧
        IsElementary (P.restrict U) lo hi
          (@SlicedTangle.Generator.coupon _ _ src tgt box) := by
  intro w
  induction w with
  | nil =>
    intro s a b hw K hK x hx
    exact (hw.1.le (show K ∈ (P.restrict {z | z 1 ∈ Icc a b}).coupons from ⟨hK, x, hx⟩)).elim
  | cons y w ih =>
    rintro s a b ⟨m, -, ⟨p, q, -, -, -, hwall, hl, he, hr⟩, hw⟩ K hK z hz
    rcases le_or_gt m (K.1 z 1) with h | h
    · exact ih hw K hK z ⟨h, hz.2⟩
    have hzm : K.1 z 1 ∈ Icc a m := ⟨hz.1, h.le⟩
    obtain ⟨hp', hq'⟩ := hwall _ (.inr (mem_iUnion₂.2 ⟨K, hK, mem_range_self z⟩)) hzm
    rcases lt_or_gt_of_ne hp' with h1 | h1
    · exact (hl.1.le (show K ∈ (P.restrict {v | v 1 ∈ Icc a m ∧ v 0 < p (v 1)}).coupons from
        ⟨hK, z, hzm, h1⟩)).elim
    rcases lt_or_gt_of_ne hq' with h2 | h2
    swap
    · exact (hr.1.le (show K ∈ (P.restrict {v | v 1 ∈ Icc a m ∧ q (v 1) < v 0}).coupons from
        ⟨hK, z, hzm, h2⟩)).elim
    have hmem : K ∈ (P.restrict
        {v | v 1 ∈ Icc a m ∧ p (v 1) < v 0 ∧ v 0 < q (v 1)}).coupons := ⟨hK, z, hzm, h1, h2⟩
    obtain ⟨xl, g, xr⟩ := y
    cases g with
    | @coupon s' t' box =>
      refine ⟨_, a, m, s', t', box, fun v h0 h1' => ?_, hmem, he⟩
      show v 1 ∈ Icc a m ∧ p (v 1) < v 0 ∧ v 0 < q (v 1)
      rw [h0, h1']
      exact ⟨hzm, h1, h2⟩
    | _ => exact (he.1.le hmem).elim

variable {c c' : Point} {r h r' h' : ℝ} {l l' : CouponLabel κ Coupon}

/-- A coupon with the points over one of its points. -/
lemma exists_region_of_mem_couponBox {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} (hw : IsWordPicture P w s (-1) 1)
    (hbox : ∀ z ∈ P.points, |z 1| ≤ 1) (hr : 0 < r) (hh : 0 < h)
    (hK : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p), l) ∈ P.coupons) {z : Point}
    (hz : z ∈ couponBox c r h) :
    ∃ (U : Set Point) (lo hi : ℝ) (src tgt : List (TangleEnd κ)) (box : Coupon src tgt),
      z ∈ U ∧ (∀ v : Point, v 0 = z 0 → v 1 = z 1 → v ∈ U) ∧
      ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p), l) ∈ (P.restrict U).coupons ∧
      IsElementary (P.restrict U) lo hi (@SlicedTangle.Generator.coupon _ _ src tgt box) := by
  obtain ⟨x, hx₀, hx₁⟩ := exists_flatCoupon_eq hr hh hz
  have hy := hbox _ (.inr (mem_iUnion₂.2 ⟨_, hK, mem_range_self x⟩))
  obtain ⟨U, lo, hi, src, tgt, box, hU, hm, he⟩ := exists_coupon_region hw _ hK x (abs_le.1 hy)
  exact ⟨U, lo, hi, src, tgt, box, hU z hx₀.symm hx₁.symm,
    fun v h0 h1 => hU v (h0.trans hx₀.symm) (h1.trans hx₁.symm), hm, he⟩

/-- Over a coupon there are only the ends of ribbons at its places. -/
theorem exists_port_of_mem_couponBox {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} (hw : IsWordPicture P w s (-1) 1)
    (hbox : ∀ z ∈ P.points, |z 1| ≤ 1) (hr : 0 < r) (hh : 0 < h)
    (hK : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p), l) ∈ P.coupons) {z : Point}
    (hz : z ∈ couponBox c r h) (hzP : z ∈ P.ribbonSet) :
    ∃ p : l.Port, z = flatCoupon c r h (l.portPoint p) := by
  obtain ⟨U, lo, hi, src, tgt, box, hzU, -, hm, he⟩ :=
    exists_region_of_mem_couponBox hw hbox hr hh hK hz
  obtain ⟨c₀, r₀, h₀, γ, -, -, -, -, hone, hγ, hbot, htop, -⟩ := he
  obtain ⟨hfun, rfl⟩ := Prod.mk.inj (hone.le hm)
  obtain ⟨rfl, rfl, rfl⟩ := flatCoupon_injective hfun
  have hzr : z ∈ (P.restrict U).ribbonSet := by
    obtain ⟨d, hd, rfl⟩ := hzP
    exact ⟨d, ⟨hd, hzU⟩, rfl⟩
  rw [hγ.2.2.1, mem_iUnion] at hzr
  obtain ⟨i, y, hy, rfl⟩ := hzr
  have hh1 := hγ.2.1 i y hy
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left] at hy
    refine ⟨.inl i, ?_⟩
    obtain rfl : y = c 1 := le_antisymm hy.2 (hh1 ▸ hz.2.1)
    exact hbot i
  | right j =>
    simp only [Fin.append_right] at hy
    refine ⟨.inr j, ?_⟩
    obtain rfl : y = c 1 + h := le_antisymm (hh1 ▸ hz.2.2) hy.1
    exact htop j

/-- The boxes of different coupons do not meet. -/
theorem coupon_eq_of_mem_couponBox {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} (hw : IsWordPicture P w s (-1) 1)
    (hbox : ∀ z ∈ P.points, |z 1| ≤ 1) (hr : 0 < r) (hh : 0 < h) (hr' : 0 < r') (hh' : 0 < h')
    (hK : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p), l) ∈ P.coupons)
    (hK' : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c' r' h' p), l') ∈ P.coupons) {z : Point}
    (hz : z ∈ couponBox c r h) (hz' : z ∈ couponBox c' r' h') : c = c' ∧ r = r' ∧ h = h' := by
  obtain ⟨U, lo, hi, src, tgt, box, -, hU, hm, he⟩ :=
    exists_region_of_mem_couponBox hw hbox hr hh hK hz
  obtain ⟨x, hx₀, hx₁⟩ := exists_flatCoupon_eq hr' hh' hz'
  have hm' : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c' r' h' p), l') ∈
      (P.restrict U).coupons := ⟨hK', x, hU _ hx₀ hx₁⟩
  obtain ⟨c₀, r₀, h₀, γ, -, -, -, -, hone, -⟩ := he
  exact flatCoupon_injective (congrArg Prod.fst ((hone.le hm).trans (hone.le hm').symm))

end Canon.Skein.RibbonLevel

end

import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingBoxes

/-!
# The strips at the heights of the coupons of a drawing

In a drawing two coupons share no height. At the heights of a coupon everything else consists of
strands beside it, from left to right in one order, none of them horizontal.

## Main statements

* `Canon.Skein.RibbonLevel.coupon_eq_of_heights`: coupons at a common height are equal.
* `Canon.Skein.RibbonLevel.exists_strands_beside`: the strands beside a coupon.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open Strands.Family (flatCoupon_injective)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- A coupon of a word picture is the coupon of one of its slices, between the two walls, and its
label is that of the slice. -/
theorem exists_slice_of_coupon :
    ∀ {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ},
      IsWordPicture P w s a b → ∀ K ∈ P.coupons, ∀ x, K.1 x 1 ∈ Icc a b →
      ∃ (xl xr src tgt : List (TangleEnd κ)) (box : Coupon src tgt) (lo hi : ℝ),
        K.1 x 1 ∈ Icc lo hi ∧
        IsSlice P ⟨xl, @SlicedTangle.Generator.coupon _ _ src tgt box, xr⟩ lo hi ∧
        ⟨xl, @SlicedTangle.Generator.coupon _ _ src tgt box, xr⟩ ∈ w ∧
        K.2 = ⟨src, tgt, box⟩ := by
  intro w
  induction w with
  | nil =>
    intro s a b hw K hK x hx
    exact (hw.1.le (show K ∈ (P.restrict {z | z 1 ∈ Icc a b}).coupons from ⟨hK, x, hx⟩)).elim
  | cons y w ih =>
    rintro s a b ⟨m, -, hS, hw⟩ K hK z hz
    rcases le_or_gt m (K.1 z 1) with h | h
    · obtain ⟨xl, xr, s', t', box, lo, hi, h1, h2, h3, h4⟩ := ih hw K hK z ⟨h, hz.2⟩
      exact ⟨xl, xr, s', t', box, lo, hi, h1, h2, List.mem_cons_of_mem _ h3, h4⟩
    have hzm : K.1 z 1 ∈ Icc a m := ⟨hz.1, h.le⟩
    obtain ⟨p, q, -, -, -, hwall, hl, he, hr⟩ := id hS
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
      obtain ⟨c, r, k, γ, -, -, -, -, hone, -⟩ := he
      exact ⟨xl, xr, s', t', box, a, m, hzm, hS, List.mem_cons_self .., congrArg Prod.snd
        (hone.le hmem)⟩
    | _ => exact (he.1.le hmem).elim

variable {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)}
  (hw : IsWordPicture P w s (-1) 1) (hbox : ∀ z ∈ P.points, |z 1| ≤ 1)
include hw hbox

/-- At a height of a coupon a slice holds it alone, in the middle. -/
theorem exists_slice_alone {K : (Icc (0 : ℝ × ℝ) 1 → Point) × CouponLabel κ Coupon}
    (hK : K ∈ P.coupons) (x : Icc (0 : ℝ × ℝ) 1) :
    ∃ (xl xr src tgt : List (TangleEnd κ)) (box : Coupon src tgt) (lo hi : ℝ),
      K.1 x 1 ∈ Icc lo hi ∧
      IsSlice P ⟨xl, @SlicedTangle.Generator.coupon _ _ src tgt box, xr⟩ lo hi ∧
      ∀ K' ∈ P.coupons, (∃ x', K'.1 x' 1 ∈ Icc lo hi) → K' = K := by
  obtain ⟨xl, xr, src, tgt, box, lo, hi, hy, hS, -⟩ :=
    exists_slice_of_coupon hw K hK x (abs_le.1 (hbox _ (.inr (mem_iUnion₂.2
      ⟨K, hK, mem_range_self x⟩))))
  obtain ⟨p, q, -, -, -, hwall, hl, he, hr⟩ := id hS
  obtain ⟨c, r, h, γ, -, -, -, -, hone, -⟩ := he
  have key : ∀ K' ∈ P.coupons, (∃ x', K'.1 x' 1 ∈ Icc lo hi) →
      K' = ((fun v : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h v),
        (⟨src, tgt, box⟩ : CouponLabel κ Coupon)) := by
    rintro K' hK' ⟨x', hx'⟩
    obtain ⟨hp', hq'⟩ := hwall _ (.inr (mem_iUnion₂.2 ⟨K', hK', mem_range_self x'⟩)) hx'
    refine hone.le ⟨hK', x', hx', ?_, ?_⟩
    · refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) hp'.symm
      exact hl.1.le (show K' ∈ (P.restrict {v | v 1 ∈ Icc lo hi ∧ v 0 < p (v 1)}).coupons from
        ⟨hK', x', hx', hlt⟩)
    · refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) hq'
      exact hr.1.le (show K' ∈ (P.restrict {v | v 1 ∈ Icc lo hi ∧ q (v 1) < v 0}).coupons from
        ⟨hK', x', hx', hlt⟩)
  exact ⟨xl, xr, src, tgt, box, lo, hi, hy, hS,
    fun K' hK' h' => (key K' hK' h').trans (key K hK ⟨x, hy⟩).symm⟩

variable {c c' : Point} {r h r' h' : ℝ} {l l' : CouponLabel κ Coupon}

/-- Two coupons at a common height are equal. -/
theorem coupon_eq_of_heights (hh : 0 < h) (hh' : 0 < h')
    (hK : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p), l) ∈ P.coupons)
    (hK' : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c' r' h' p), l') ∈ P.coupons) {y : ℝ}
    (hy : y ∈ Icc (c 1) (c 1 + h)) (hy' : y ∈ Icc (c' 1) (c' 1 + h')) :
    c = c' ∧ r = r' ∧ h = h' := by
  have at_height : ∀ {c : Point} {r h : ℝ}, 0 < h → y ∈ Icc (c 1) (c 1 + h) →
      ∃ x : Icc (0 : ℝ × ℝ) 1, flatCoupon c r h x 1 = y := by
    intro c r h hh hy
    have hnn : 0 ≤ (y - c 1) / h := div_nonneg (by linarith [hy.1]) hh.le
    have hle : (y - c 1) / h ≤ 1 := (div_le_one hh).2 (by linarith [hy.2])
    exact ⟨⟨(0, (y - c 1) / h), ⟨le_rfl, hnn⟩, ⟨zero_le_one, hle⟩⟩,
      by simp [flatCoupon, mul_div_cancel₀ _ hh.ne']⟩
  obtain ⟨x, hx⟩ := at_height (r := r) hh hy
  obtain ⟨x', hx'⟩ := at_height (r := r') hh' hy'
  obtain ⟨xl, xr, src, tgt, box, lo, hi, hm, -, honly⟩ := exists_slice_alone hw hbox hK x
  have := honly _ hK' ⟨x', by
    change flatCoupon c' r' h' x' 1 ∈ _
    change flatCoupon c r h x 1 ∈ _ at hm
    rwa [hx', ← hx]⟩
  exact flatCoupon_injective (congrArg Prod.fst this).symm

/-- At the heights of a coupon the ribbons are strands beside it, one order from left to right,
none of them horizontal. -/
theorem exists_strands_beside (hr : 0 < r) (hh : 0 < h)
    (hK : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p), l) ∈ P.coupons) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → Point),
      (∀ i, ContinuousOn (γ i) (Icc (c 1) (c 1 + h))) ∧
      (∀ y ∈ Icc (c 1) (c 1 + h), StrictMono (fun i => γ i y 0) ∧
        ∀ i, γ i y 1 = y ∧ (γ i y 0 < c 0 ∨ c 0 + r < γ i y 0)) ∧
      ∀ d ∈ P.ribbons, d.framed.proj 1 ∈ Ioo (c 1) (c 1 + h) →
        coord 1 d.direction ≠ 0 ∧ ∃ i, d.framed.proj = γ i (d.framed.proj 1) := by
  obtain ⟨xl, xr, src, tgt, box, lo, hi, -, hS, honly⟩ :=
    exists_slice_alone hw hbox hK ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨p, q, -, -, hpq, hwall, hl, he, hr'⟩ := hS
  obtain ⟨c₀, r₀, h₀, γ, -, -, hlo, hhi, hone, hγ, -⟩ := he
  have hfun : (fun v : Icc (0 : ℝ × ℝ) 1 => flatCoupon c₀ r₀ h₀ v) =
      fun v : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h v := by
    obtain ⟨hK₀, x, hx⟩ := hone.ge rfl
    exact congrArg Prod.fst (honly _ hK₀ ⟨x, hx.1⟩)
  obtain ⟨rfl, rfl, rfl⟩ := flatCoupon_injective hfun
  obtain ⟨γl, hγl, hol⟩ := hl.2
  obtain ⟨γr, hγr, hor⟩ := hr'.2
  have hsub : Icc (c₀ 1) (c₀ 1 + h₀) ⊆ Icc lo hi := Icc_subset_Icc hlo.le hhi.le
  have corner : ∀ y ∈ Icc (c₀ 1) (c₀ 1 + h₀), p y < c₀ 0 ∧ c₀ 0 + r₀ < q y := by
    intro y hy
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, p y < c₀ 0 + r₀ * u ∧ c₀ 0 + r₀ * u < q y := by
      intro u hu
      have hv : (y - c₀ 1) / h₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hy.1]) hh.le, (div_le_one hh).2 (by linarith [hy.2])⟩
      let x : Icc (0 : ℝ × ℝ) 1 := ⟨(u, (y - c₀ 1) / h₀), ⟨hu.1, hv.1⟩, ⟨hu.2, hv.2⟩⟩
      have e0 : flatCoupon c₀ r₀ h₀ x 0 = c₀ 0 + r₀ * u := by simp [flatCoupon, x]
      have e1 : flatCoupon c₀ r₀ h₀ x 1 = y := by
        simp [flatCoupon, x, mul_div_cancel₀ _ hh.ne']
      have hxU : flatCoupon c₀ r₀ h₀ x 1 ∈ Icc lo hi := e1 ▸ hsub hy
      obtain ⟨hp', hq'⟩ := hwall _ (.inr (mem_iUnion₂.2 ⟨_, hK, mem_range_self x⟩)) hxU
      dsimp only at hp' hq'
      rw [← e0, ← e1]
      refine ⟨lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) hp'.symm,
        lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) hq'⟩
      · exact hl.1.le (show _ ∈ (P.restrict {v | v 1 ∈ Icc lo hi ∧ v 0 < p (v 1)}).coupons from
          ⟨hK, x, hxU, hlt⟩)
      · exact hr'.1.le (show _ ∈ (P.restrict {v | v 1 ∈ Icc lo hi ∧ q (v 1) < v 0}).coupons from
          ⟨hK, x, hxU, hlt⟩)
    exact ⟨by simpa using (hmem 0 (left_mem_Icc.2 zero_le_one)).1,
      by simpa using (hmem 1 (right_mem_Icc.2 zero_le_one)).2⟩
  -- the strands of the two sides are in their sides
  have inside : ∀ {U : Set Point} {m : ℕ} {e : Fin m → TangleEnd κ} {δ : Fin m → ℝ → Point},
      IsStrands (P.restrict U) e (fun _ => lo) (fun _ => hi) δ → ∀ i, ∀ y ∈ Icc lo hi,
      δ i y ∈ U := fun hδ i y hy => by
    obtain ⟨d, hd, hde⟩ := hδ.2.2.1.ge (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
    have hde' : d.framed.proj = _ := hde
    exact hde' ▸ hd.2
  refine ⟨xl.length + xr.length, Fin.append γl γr, fun i => ?_, fun y hy => ?_, fun d hd hy => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using (hγl.1 i).mono hsub
    | right j => simpa using (hγr.1 j).mono hsub
  · have hy' := hsub hy
    obtain ⟨cl, cr⟩ := corner y hy
    have sl : ∀ i, γl i y 0 < p y := fun i => by
      have := (inside hγl i y hy').2
      rwa [hγl.2.1 i y hy'] at this
    have sr : ∀ j, q y < γr j y 0 := fun j => by
      have := (inside hγr j y hy').2
      rwa [hγr.2.1 j y hy'] at this
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.lt_def, Fin.val_castAdd] at hij
          simpa only [Fin.append_left] using hol i j hij y hy'
        | right j => simpa using (sl i).trans ((hpq y hy').trans (sr j))
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
          omega
        | right j =>
          simp only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] at hij
          simpa only [Fin.append_right] using hor i j hij y hy'
    · induction i using Fin.addCases with
      | left i => simpa using ⟨hγl.2.1 i y hy', Or.inl ((sl i).trans cl)⟩
      | right j => simpa using ⟨hγr.2.1 j y hy', Or.inr (cr.trans (sr j))⟩
  · have hy₀ := hsub (Ioo_subset_Icc_self hy)
    have hyo : d.framed.proj 1 ∈ Ioo lo hi := ⟨hlo.trans hy.1, hy.2.trans hhi⟩
    obtain ⟨hp', hq'⟩ := hwall _ (.inl ⟨d, hd, rfl⟩) hy₀
    have side : ∀ {U : Set Point} {m : ℕ} {e : Fin m → TangleEnd κ} {δ : Fin m → ℝ → Point},
        IsStrands (P.restrict U) e (fun _ => lo) (fun _ => hi) δ → d.framed.proj ∈ U →
        coord 1 d.direction ≠ 0 ∧ ∃ i, d.framed.proj = δ i (d.framed.proj 1) := by
      intro U m e δ hδ hU
      obtain ⟨i, y, hy', he'⟩ := mem_iUnion.1 (hδ.2.2.1.le ⟨d, ⟨hd, hU⟩, rfl⟩)
      dsimp only at he'
      obtain rfl : y = d.framed.proj 1 := by rw [← he', hδ.2.1 i y hy']
      refine ⟨?_, i, he'.symm⟩
      obtain ⟨-, hdir⟩ := (hδ.2.2.2 d ⟨hd, hU⟩).2 i _ hyo he'.symm
      cases hb : (e i).2 <;> rw [hb] at hdir <;> simp only [cond_true, cond_false] at hdir
      exacts [hdir.ne, hdir.ne']
    rcases lt_or_gt_of_ne hp' with h1 | h1
    · obtain ⟨hne, i, hi'⟩ := side hγl ⟨hy₀, h1⟩
      exact ⟨hne, Fin.castAdd _ i, by simpa using hi'⟩
    rcases lt_or_gt_of_ne hq' with h2 | h2
    swap
    · obtain ⟨hne, j, hj'⟩ := side hγr ⟨hy₀, h2⟩
      exact ⟨hne, Fin.natAdd _ j, by simpa using hj'⟩
    obtain ⟨i, y, hy', he'⟩ := mem_iUnion.1 (hγ.2.2.1.le ⟨d, ⟨hd, hy₀, h1, h2⟩, rfl⟩)
    dsimp only at he'
    have ey : d.framed.proj 1 = y := by rw [← he', hγ.2.1 i y hy']
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left] at hy'; linarith [hy'.2, hy.1]
    | right j => simp only [Fin.append_right] at hy'; linarith [hy'.1, hy.2]

end Canon.Skein.RibbonLevel

end

import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeAlgebra
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepLevels

/-!
# Two coupons joined by vertical strands

A closed graph made of two upright coupons, one above the other, and of vertical strands from the
upper side of the lower one to the lower side of the upper one, framed to the left in the plane,
is a drawing of the composite of the diagrams of the two coupons.

## Main results

* `Canon.Skein.isDrawing_stacked_coupons`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v

variable {V : Type u} [CategoryTheory.Category.{v} V] [CategoryTheory.MonoidalCategory V]
  [CategoryTheory.RightRigidCategory V]

/-- **Two coupons and vertical strands between them.** The graph draws the coupon `g` followed by
the coupon `f`. -/
theorem isDrawing_stacked_coupons {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3))}
    {t : List (TangleEnd V)} {g : CouponColour V [] t} {f : CouponColour V t []}
    {c a a' r h h' : ℝ} (hr : 0 < r) (hh : 0 < h) (hh' : 0 < h') (ha : -1 < a)
    (haa : a + h < a') (ha' : a' + h' < 1) (hc : -1 < c) (hcr : c + r < 1)
    (hcp : (RibbonPicture.ofGraph S.1).coupons =
      {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[c, a, 0] r h p, ⟨[], t, g⟩),
        (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[c, a', 0] r h' p, ⟨t, [], f⟩)})
    (hset : (RibbonPicture.ofGraph S.1).ribbonSet = ⋃ j : Fin t.length,
      (fun y => !₂[c + r * (((j : ℕ) + 1 : ℝ) / (t.length + 1)), y, 0]) '' Icc (a + h) a')
    (hrib : ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, IsFramedLeft d ∧ ∀ j : Fin t.length,
      d.framed.proj 0 = c + r * (((j : ℕ) + 1 : ℝ) / (t.length + 1)) →
        RibbonTangle.IsEnd d (t.get j)) :
    IsDrawing (RibbonPicture.ofGraph S.1) ((couponDiagram g).comp (couponDiagram f)) := by
  set P := RibbonPicture.ofGraph S.1
  set x : Fin t.length → ℝ := fun j => c + r * (((j : ℕ) + 1 : ℝ) / (t.length + 1))
  have hx : ∀ j, c < x j ∧ x j < c + r := fun j => by
    have hj : ((j : ℕ) + 1 : ℝ) < t.length + 1 := by
      have : (j : ℕ) + 1 < t.length + 1 := Nat.succ_lt_succ j.2
      exact_mod_cast this
    have h0 : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) / (t.length + 1) := by positivity
    have h1 : ((j : ℕ) + 1 : ℝ) / (t.length + 1) < 1 := (div_lt_one (by positivity)).2 hj
    exact ⟨by nlinarith, by nlinarith⟩
  have hmono : StrictMono x := fun i j hij => by
    have : ((i : ℕ) + 1 : ℝ) < (j : ℕ) + 1 := by exact_mod_cast Nat.succ_lt_succ hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right this (by positivity))
      hr) c
  -- the points of the picture
  have hrs : ∀ d ∈ P.ribbons, ∃ j, ∃ y ∈ Icc (a + h) a', d.framed.proj = !₂[x j, y, 0] :=
    fun d hd => by
      obtain ⟨j, y, hy, e⟩ := mem_iUnion.1 (hset.subset ⟨d, hd, rfl⟩)
      exact ⟨j, y, hy, e.symm⟩
  have hflat : ∀ (b k : ℝ), 0 < k → ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      flatCoupon !₂[c, b, 0] r k p 0 ∈ Icc c (c + r) ∧
        flatCoupon !₂[c, b, 0] r k p 1 ∈ Icc b (b + k) ∧ flatCoupon !₂[c, b, 0] r k p 2 = 0 :=
    fun b k hk p hp => by
      obtain ⟨h0, h1⟩ := hp
      simp only [flatCoupon]
      refine ⟨?_, ?_, by simp⟩ <;> simp
      · exact ⟨mul_nonneg hr.le h0.1, mul_le_of_le_one_right hr.le h1.1⟩
      · exact ⟨mul_nonneg hk.le h0.2, mul_le_of_le_one_right hk.le h1.2⟩
  have hpts : ∀ z ∈ P.points, z 0 ∈ Icc c (c + r) ∧ z 1 ∈ Icc a (a' + h') ∧ z 2 = 0 := by
    rintro z (⟨d, hd, rfl⟩ | hz)
    · obtain ⟨j, y, hy, e⟩ := hrs d hd
      simp only [e]
      exact ⟨by simpa using ⟨(hx j).1.le, (hx j).2.le⟩,
        by simp; constructor <;> linarith [hy.1, hy.2],
        by simp⟩
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
      rcases hcp.subset hq with rfl | rfl
      · obtain ⟨h0, h1, h2⟩ := hflat a h hh p p.2
        exact ⟨h0, ⟨h1.1, by linarith [h1.2]⟩, h2⟩
      · obtain ⟨h0, h1, h2⟩ := hflat a' h' hh' p p.2
        exact ⟨h0, ⟨by linarith [h1.1], h1.2⟩, h2⟩
  refine ⟨fun z hz => ?_, ?_, RibbonPicture.isOfArcs_ofGraph S.1⟩
  · obtain ⟨h0, h1, h2⟩ := hpts z hz
    exact ⟨abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩,
      abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, by rw [h2, abs_zero]; exact one_pos⟩
  -- the sides are empty
  have hempty : ∀ (U : Set (EuclideanSpace ℝ (Fin 3))) (lo hi : ℝ), (∀ z ∈ P.points, z ∉ U) →
      IsVertical (P.restrict U) [] lo hi := fun U lo hi he => by
    refine ⟨eq_empty_of_forall_notMem ?_, fun i => i.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩, fun i => i.elim0⟩
    · rintro q ⟨hq, p, hp⟩
      exact he _ (Or.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)) hp
    · refine Eq.trans (eq_empty_of_forall_notMem ?_) (iUnion_eq_empty.2 fun i => i.elim0).symm
      rintro _ ⟨d, ⟨hd, hm⟩, rfl⟩
      exact he _ (Or.inl ⟨d, hd, rfl⟩) hm
    · rintro d ⟨hd, hm⟩
      exact (he _ (Or.inl ⟨d, hd, rfl⟩) hm).elim
  set m := (a + h + a') / 2 with hmdef
  set n := (a' + h' + 1) / 2 with hndef
  have hin : ∀ z ∈ P.points, -1 < z 0 ∧ z 0 < 1 := fun z hz =>
    ⟨by linarith [(hpts z hz).1.1], by linarith [(hpts z hz).1.2]⟩
  have hwall : ∀ z ∈ P.points, z 0 ≠ -1 ∧ z 0 ≠ 1 := fun z hz =>
    ⟨(hin z hz).1.ne', (hin z hz).2.ne⟩
  have hside : ∀ (lo hi u w : ℝ), IsVertical (P.restrict {z | z 1 ∈ Icc lo hi ∧ z 0 < -1}) [] u w ∧
      IsVertical (P.restrict {z | z 1 ∈ Icc lo hi ∧ 1 < z 0}) [] u w := fun lo hi u w =>
    ⟨hempty _ _ _ fun z hz hm => by linarith [(hin z hz).1, hm.2],
      hempty _ _ _ fun z hz hm => by linarith [(hin z hz).2, hm.2]⟩
  -- the strands between two heights
  have hmid : ∀ (lo hi : ℝ), (P.restrict {z | z 1 ∈ Icc lo hi ∧ -1 < z 0 ∧ z 0 < 1}).ribbonSet =
      ⋃ j, (fun y => !₂[x j, y, 0]) '' (Icc lo hi ∩ Icc (a + h) a') := fun lo hi => by
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨d, ⟨hd, hm, -⟩, rfl⟩
      obtain ⟨j, y, hy, e⟩ := hrs d hd
      exact mem_iUnion.2 ⟨j, y, ⟨by simpa [e] using hm, hy⟩, e.symm⟩
    · obtain ⟨j, y, ⟨hy, hy'⟩, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨d, hd, e⟩ := hset.symm.subset (mem_iUnion.2 ⟨j, y, hy', rfl⟩)
      refine ⟨d, ⟨hd, ?_⟩, e⟩
      obtain ⟨h1, h2⟩ := hx j
      rw [show d.framed.proj = !₂[x j, y, 0] from e]
      exact ⟨by simpa using hy, by simp; linarith, by simp; linarith⟩
  have hgood : ∀ d ∈ P.ribbons, IsFramedLeft d ∧ ∀ (j : Fin t.length) (y : ℝ),
      d.framed.proj = !₂[x j, y, 0] → d.colour = (t.get j).1 ∧
        bif (t.get j).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0 :=
    fun d hd => ⟨(hrib d hd).1, fun j y e => (hrib d hd).2 j (by rw [e]; simp [x])⟩
  have hcont : ∀ (j : Fin t.length) (s : Set ℝ),
      ContinuousOn (fun y => (!₂[x j, y, 0] : EuclideanSpace ℝ (Fin 3))) s := fun j s => by
    exact (by fun_prop :
      Continuous fun y => (!₂[x j, y, 0] : EuclideanSpace ℝ (Fin 3))).continuousOn
  have hplace : ∀ (j : Fin t.length) (y : ℝ) (b k : ℝ) (e : ℝ), y = b + k * e →
      (!₂[x j, y, 0] : EuclideanSpace ℝ (Fin 3)) =
        flatCoupon !₂[c, b, 0] r k (((j : ℕ) + 1 : ℝ) / (t.length + 1), e) := fun j y b k e he => by
    ext i
    fin_cases i <;> simp [x, flatCoupon, he]
  have hcm : ∀ (b k lo hi : ℝ), 0 < k → lo ≤ b → b + k ≤ hi → ∀ p : Icc (0 : ℝ × ℝ) 1,
      flatCoupon !₂[c, b, 0] r k p ∈
        {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc lo hi ∧ -1 < z 0 ∧ z 0 < 1} :=
    fun b k lo hi hk hl hh p => by
      obtain ⟨h0, h1, -⟩ := hflat b k hk p p.2
      exact ⟨⟨hl.trans h1.1, h1.2.trans hh⟩, by linarith [h0.1], by linarith [h0.2]⟩
  have hout : ∀ (b k lo hi : ℝ), 0 < k → b + k < lo ∨ hi < b → ∀ p : Icc (0 : ℝ × ℝ) 1,
      flatCoupon !₂[c, b, 0] r k p ∉
        {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc lo hi ∧ -1 < z 0 ∧ z 0 < 1} :=
    fun b k lo hi hk hl p hp => by
      obtain ⟨-, h1, -⟩ := hflat b k hk p p.2
      rcases hl with hl | hl <;> linarith [h1.1, h1.2, hp.1.1, hp.1.2]
  have hm1 : -1 < m := by rw [hmdef]; linarith
  have hmn : m < n := by rw [hmdef, hndef]; linarith
  have hn1 : n < 1 := by rw [hndef]; linarith
  have htop : IsWordPicture P [] [] n 1 :=
    hempty _ _ _ fun z hz hm => by linarith [(hpts z hz).2.1.2, hm.1]
  refine ⟨m, ⟨hm1, hmn.trans hn1⟩, ⟨fun _ => -1, fun _ => 1, continuousOn_const, continuousOn_const,
      fun _ _ => by norm_num, fun z hz _ => hwall z hz, (hside _ _ _ _).1, ?_, (hside _ _ _ _).2⟩,
    n, ⟨hmn, hn1⟩, ⟨fun _ => -1, fun _ => 1, continuousOn_const, continuousOn_const,
      fun _ _ => by norm_num, fun z hz _ => hwall z hz, (hside _ _ _ _).1, ?_, (hside _ _ _ _).2⟩,
    htop⟩
  · show IsElementary _ _ _ (.coupon g)
    refine ⟨!₂[c, a, 0], r, h, Fin.append Fin.elim0 fun j y => !₂[x j, y, 0], hr, hh,
      by simpa using ha, by simp [hmdef]; linarith, ?_, ⟨fun i => ?_, fun i y _ => ?_, ?_, ?_⟩,
      fun i => i.elim0, fun j => ?_, fun i => i.elim0, fun j j' hjj y _ => ?_⟩
    · refine Set.ext fun q => ⟨fun ⟨hq, p, hp⟩ => ?_, fun hq => ?_⟩
      · rcases hcp.subset hq with rfl | rfl
        · rfl
        · exact absurd hp (hout a' h' _ _ hh' (.inr (by rw [hmdef]; linarith)) p)
      · obtain rfl := mem_singleton_iff.1 hq
        exact ⟨hcp.symm.subset (.inl rfl), ⟨0, by simp⟩,
          hcm a h _ _ hh ha.le (by rw [hmdef]; linarith) _⟩
    · induction i using Fin.addCases with
      | left i => exact i.elim0
      | right j => simpa using hcont j _
    · induction i using Fin.addCases with
      | left i => exact i.elim0
      | right j => simp
    · refine (hmid (-1) m).trans (Set.ext fun z => ?_)
      simp only [mem_iUnion]
      refine ⟨fun ⟨j, y, hy, e⟩ => ⟨Fin.natAdd _ j, y, ?_, ?_⟩, fun ⟨i, hz⟩ => ?_⟩
      · simpa only [Fin.append_right] using ⟨by simpa using hy.2.1, hy.1.2⟩
      · simpa only [Fin.append_right] using e
      · induction i using Fin.addCases with
        | left i => exact i.elim0
        | right j =>
          simp only [Fin.append_right] at hz
          obtain ⟨y, hy, e⟩ := hz
          simp at hy
          exact ⟨j, y, ⟨⟨by linarith, hy.2⟩, hy.1, by rw [hmdef] at hy; linarith⟩, e⟩
    · rintro d ⟨hd, -⟩
      refine ⟨(hgood d hd).1, fun i y hy e => ?_⟩
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right j => simp only [Fin.append_right] at e ⊢; exact (hgood d hd).2 j y e
    · simpa [CouponLabel.portPoint] using hplace j (a + h) a h 1 (by ring)
    · simpa using hmono hjj
  · show IsElementary _ _ _ (.coupon f)
    refine ⟨!₂[c, a', 0], r, h', Fin.append (fun j y => !₂[x j, y, 0]) Fin.elim0, hr, hh',
      by simp [hmdef]; linarith, by simp [hndef]; linarith, ?_,
      ⟨fun i => ?_, fun i y _ => ?_, ?_, ?_⟩,
      fun j => ?_, fun i => i.elim0, fun j j' hjj y _ => ?_, fun i => i.elim0⟩
    · refine Set.ext fun q => ⟨fun ⟨hq, p, hp⟩ => ?_, fun hq => ?_⟩
      · rcases hcp.subset hq with rfl | rfl
        · exact absurd hp (hout a h _ _ hh (.inl (by rw [hmdef]; linarith)) p)
        · rfl
      · obtain rfl := mem_singleton_iff.1 hq
        exact ⟨hcp.symm.subset (.inr rfl), ⟨0, by simp⟩,
          hcm a' h' _ _ hh' (by rw [hmdef]; linarith) (by rw [hndef]; linarith) _⟩
    · induction i using Fin.addCases with
      | left j => simpa using hcont j _
      | right i => exact i.elim0
    · induction i using Fin.addCases with
      | left j => simp
      | right i => exact i.elim0
    · refine (hmid m n).trans (Set.ext fun z => ?_)
      simp only [mem_iUnion]
      refine ⟨fun ⟨j, y, hy, e⟩ => ⟨Fin.castAdd _ j, y, ?_, ?_⟩, fun ⟨i, hz⟩ => ?_⟩
      · simpa only [Fin.append_left] using ⟨hy.1.1, by simpa using hy.2.2⟩
      · simpa only [Fin.append_left] using e
      · induction i using Fin.addCases with
        | right i => exact i.elim0
        | left j =>
          simp only [Fin.append_left] at hz
          obtain ⟨y, hy, e⟩ := hz
          simp at hy
          exact ⟨j, y, ⟨⟨hy.1, by rw [hndef]; linarith⟩, by rw [hmdef] at hy; linarith, hy.2⟩, e⟩
    · rintro d ⟨hd, -⟩
      refine ⟨(hgood d hd).1, fun i y hy e => ?_⟩
      induction i using Fin.addCases with
      | left j => simp only [Fin.append_left] at e ⊢; exact (hgood d hd).2 j y e
      | right i => exact i.elim0
    · simpa [CouponLabel.portPoint] using hplace j a' a' h' 0 (by ring)
    · simpa using hmono hjj

end Canon.Skein

end

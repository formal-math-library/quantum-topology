import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingStrips
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ShowsDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StripPieces

/-!
# The strips at the coupons at a flat time

At a time at which a family from a path of diagrams has flat squares and shows a drawing, the
curves near the middle height of each coupon form a strip: the strands of the drawing beside the
coupon and the legs.

## Main statements

* `Canon.Skein.RibbonLevel.DiagramPath.FlatTime.disjoint_heights`
* `Canon.Skein.RibbonLevel.DiagramPath.FlatTime.exists_strip`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

universe u v w

open RibbonGraphCategory (cubePoint)
open CouponGraph (legArg)
open Strands.Family (couponBox flatCoupon_mem_couponBox)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T : SkeinDiagram X Y}

namespace DiagramPath.FlatTime

variable {P : DiagramPath T} {A : Type w} [TopologicalSpace A] {time : A → ℝ}
  {hτ : Continuous time} {F : P.FramePaths A time} {a : A} (D : P.FlatTime F a)

/-- The middle of a flat square. -/
lemma centre_eq (c : Fin T.graph.numCoupons) : P.square c (time a) squareMiddle =
    D.corner c + !₂[D.width c / 2, D.height c / 2, 0] := by
  have hm : squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
    simpa using add_squareMiddle_mem (CouponGraph.zero_mem_centredSquare)
  rw [(D.isFlatSquare c).2.2 _ hm]
  ext i; fin_cases i <;> simp [flatCoupon, squareMiddle] <;> ring

/-- A point of a leg is at its offsets from the middle of the square. -/
lemma legPoint_eq_add (S : (P.couponGraph hτ F).Shelling) (p : Σ c, (T.graph.label c).Port) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    S.legPoint p a σ = P.square p.1 (time a) squareMiddle +
      !₂[D.width p.1 * (centredPlace (T.graph.label p.1) p.2).1 * (σ * (2 - σ)),
        D.height p.1 * (σ * (centredPlace (T.graph.label p.1) p.2).2), 0] := by
  rw [D.legPoint_eq S p hσ, D.centre_eq]
  ext i; fin_cases i <;> simp [flatCoupon, squareMiddle, legArg] <;> ring

/-- The whole heights of the flat squares lie in the slab. -/
lemma heights_mem (hτ : Continuous time) (c : Fin T.graph.numCoupons) :
    Icc (D.corner c 1) (D.corner c 1 + D.height c) ⊆ Ioo (-1 : ℝ) 1 := by
  have key : ∀ q ∈ centredSquare,
      D.corner c 1 + D.height c / 2 + D.height c * q.2 ∈ Ioo (-1 : ℝ) 1 := fun q hq => by
    have h := (P.couponGraph hτ F).square_mem c a q hq
    have e : (P.couponGraph hτ F).squarePoint c a q 1 =
        D.corner c 1 + D.height c / 2 + D.height c * q.2 := by
      show (P.square c (time a) squareMiddle + (P.shellData hτ F c).square a q) 1 = _
      rw [D.square_eq c hq, D.centre_eq]
      simp
    rwa [← e]
  have lo := key (0, -1 / 2) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hi := key (0, 1 / 2) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine Icc_subset_Ioo ?_ ?_
  · linarith [lo.1]
  · linarith [hi.2]

variable {U : SkeinDiagram X Y}
  (hfit : Fits T U (P.loop · (time a)) (fun i => (P.edge i).curve (time a)) (P.square · (time a)))
  {l l' : List (TangleEnd V)} {d : SlicedTangle V (CouponColour V) l l'}
  (hd : IsDrawing (U.picture.map cubePoint) d)
include hfit hd

/-- Different flat squares share no height. -/
lemma disjoint_heights {c c' : Fin T.graph.numCoupons} (hne : c ≠ c') :
    D.corner c 1 + D.height c < D.corner c' 1 ∨ D.corner c' 1 + D.height c' < D.corner c 1 := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  have hh := (D.isFlatSquare c).2.1
  have hh' := (D.isFlatSquare c').2.1
  have hy : max (D.corner c 1) (D.corner c' 1) ∈ Icc (D.corner c 1) (D.corner c 1 + D.height c) :=
    ⟨le_max_left _ _, max_le (by linarith) hcon.1⟩
  have hy' : max (D.corner c 1) (D.corner c' 1) ∈
      Icc (D.corner c' 1) (D.corner c' 1 + D.height c') :=
    ⟨le_max_right _ _, max_le hcon.2 (by linarith)⟩
  obtain ⟨e1, e2, e3⟩ := coupon_eq_of_heights hd.2.1 (fun z hz => (hd.1 z hz).2.1) hh hh'
    (D.coupon_mem_picture hfit c) (D.coupon_mem_picture hfit c') hy hy'
  have hm : squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
    simpa using add_squareMiddle_mem (CouponGraph.zero_mem_centredSquare)
  refine hne (hfit.square_injective hm hm ?_).1
  rw [(D.isFlatSquare c).2.2 _ hm, (D.isFlatSquare c').2.2 _ hm, e1, e2, e3]

end DiagramPath.FlatTime

namespace DiagramPath.FlatTime

variable {P : DiagramPath T} {A : Type w} [TopologicalSpace A] {time : A → ℝ}
  {hτ : Continuous time} {F : P.FramePaths A time}
  (S : (P.couponGraph hτ F).Shelling) {g : ℝ → A} (hg : Continuous g) {s : ℝ}
  (D : P.FlatTime F (g s)) {U : SkeinDiagram X Y}
  (hfit : Fits T U (P.loop · (time (g s))) (fun i => (P.edge i).curve (time (g s)))
    (P.square · (time (g s))))
  {l l' : List (TangleEnd V)} {d : SlicedTangle V (CouponColour V) l l'}
  (hd : IsDrawing (U.picture.map cubePoint) d)
include hfit hd

/-- Over nine tenths of its height a coupon of a drawing has a strip, of its sizes. -/
theorem exists_strip (c : Fin T.graph.numCoupons) :
    ∃ Z : CouponStrip (T.graph.label c), (S.family g hg).IsStrip s c Z ∧
      Z.centre = P.square c (time (g s)) squareMiddle ∧ Z.boxWidth = D.width c ∧
      Z.boxHeight = D.height c ∧ Z.radius = 9 / 20 * D.height c := by
  obtain ⟨hw, hh, -⟩ := D.isFlatSquare c
  obtain ⟨n, γ, hγc, hγ, hrib⟩ := exists_strands_beside hd.2.1 (fun z hz => (hd.1 z hz).2.1) hw hh
    (D.coupon_mem_picture hfit c)
  set C := P.square c (time (g s)) squareMiddle
  have hC : C = D.corner c + !₂[D.width c / 2, D.height c / 2, 0] := D.centre_eq c
  have hC0 : C 0 = D.corner c 0 + D.width c / 2 := by simp [hC]
  have hC1 : C 1 = D.corner c 1 + D.height c / 2 := by simp [hC]
  have hband : ∀ y ∈ Icc (C 1 - 9 / 20 * D.height c) (C 1 + 9 / 20 * D.height c),
      y ∈ Ioo (D.corner c 1) (D.corner c 1 + D.height c) := fun y hy =>
    ⟨by linarith [hy.1, hC1], by linarith [hy.2, hC1]⟩
  let Z : CouponStrip (T.graph.label c) :=
    { centre := C
      boxWidth := D.width c
      boxHeight := D.height c
      radius := 9 / 20 * D.height c
      halfWidth := D.width c / 2
      num := n
      other := γ
      boxWidth_pos := hw
      boxHeight_pos := hh
      radius_pos := by linarith
      radius_lt := by linarith
      halfWidth_pos := half_pos hw
      continuousOn_other := fun i => (hγc i).mono fun y hy => Ioo_subset_Icc_self (hband y hy)
      other_one := fun i y hy => ((hγ y (Ioo_subset_Icc_self (hband y hy))).2 i).1
      strictMono_other := fun y hy => (hγ y (Ioo_subset_Icc_self (hband y hy))).1
      lt_abs_other := fun i y hy => by
        rcases ((hγ y (Ioo_subset_Icc_self (hband y hy))).2 i).2 with h | h
        · rw [abs_of_neg] <;> linarith
        · rw [abs_of_pos] <;> linarith
      abs_leg_lt := fun p σ hσ => by
        have h1 : σ * (2 - σ) ≤ 1 := by nlinarith [sq_nonneg (1 - σ)]
        have h2 := abs_centredPlace_lt (T.graph.label c) p
        have h3 : |(centredPlace (T.graph.label c) p).1| * (σ * (2 - σ)) < 1 / 2 := by
          rcases le_or_gt (σ * (2 - σ)) 0 with h0 | h0
          · nlinarith [abs_nonneg (centredPlace (T.graph.label c) p).1]
          · nlinarith [mul_le_mul_of_nonneg_left h1
              (abs_nonneg (centredPlace (T.graph.label c) p).1)]
        rw [mul_assoc]
        nlinarith }
  refine ⟨Z, ?_, rfl, rfl, rfl, rfl⟩
  have hcases := fun q t (ht : t ∈ Icc (0 : ℝ) 1) => FlatTime.curve_cases hτ S hg D hfit hd q ht
  -- legs of other coupons stay out of the band
  have hown : ∀ (p : Σ c, (T.graph.label c).Port), ∀ σ ∈ Icc (0 : ℝ) 1,
      S.legPoint p (g s) σ 1 ∈ Ioo (D.corner c 1) (D.corner c 1 + D.height c) → p.1 = c := by
    intro p σ hσ hy
    by_contra hne
    have hbox := (D.legPoint_mem_couponBox S p hσ).2
    rcases D.disjoint_heights hfit hd hne with h | h <;>
      linarith [hy.1, hy.2, hbox.1, hbox.2]
  refine ⟨rfl, fun y hy => D.heights_mem hτ c (Ioo_subset_Icc_self (hband y hy)),
    fun c' hne hy => ?_, fun q t ht hy => ?_, fun q t ht hy => ?_⟩
  · have h := hband _ hy
    have e : (S.family g hg).coupon c' s 1 = D.corner c' 1 + D.height c' / 2 := by
      show P.square c' (time (g s)) squareMiddle 1 = _
      rw [D.centre_eq]
      simp
    have := (D.isFlatSquare c').2.1
    rcases D.disjoint_heights hfit hd hne with h' | h' <;> linarith [h.1, h.2]
  · rcases hcases q t ht with ⟨p, σ, -, -, -, -, hv, -⟩ | ⟨b, hb, hproj, -, -, ⟨k, hk, hv⟩, -⟩
    · intro h0
      rw [h0, zero_mul] at hv
      exact lt_irrefl _ hv
    · rw [hv]
      exact mul_ne_zero hk.ne' (hrib b hb (hproj.symm ▸ hband _ hy)).1
  · rcases hcases q t ht with ⟨p, σ, hσ, hpos, hfr, hx, -⟩ |
      ⟨b, hb, hproj, -, -, -, -⟩
    · obtain ⟨c', p⟩ := p
      obtain rfl : c' = c := hown _ σ hσ (hpos ▸ hband _ hy)
      refine ⟨.inr p, ⟨σ, hσ, hpos.trans (D.legPoint_eq_add S ⟨c', p⟩ hσ)⟩, fun p' hp' => ?_⟩
      obtain rfl := Sum.inr_injective hp'
      exact ⟨hfr.1, hfr.2, hx⟩
    · obtain ⟨-, i, hi⟩ := hrib b hb (hproj.symm ▸ hband _ hy)
      refine ⟨.inl i, ?_, fun p hp => (Sum.inl_ne_inr hp).elim⟩
      show ((S.family g hg).curve q s t).1 = γ i _
      rw [← hproj]
      exact hi

end DiagramPath.FlatTime

end Canon.Skein.RibbonLevel

end

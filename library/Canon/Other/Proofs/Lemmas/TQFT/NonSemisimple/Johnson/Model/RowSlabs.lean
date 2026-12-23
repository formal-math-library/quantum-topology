import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.CircleSlabs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Graph

/-!
# Slabs of rows of the model graph

Away from the circles a slab of the model graph shows a row with one maximum, or a row with one
coupon. The places of a coupon take the branches that end there in their order, as there are as many
of them as places and every place is an end.

## Main results

* `Canon.JohnsonModel.isSlice_rowCap`: a maximum in a row.
* `Canon.JohnsonModel.isSlice_box`: a coupon in a row.
-/

noncomputable section

open Real Set

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)
open Skein (RibbonPicture IsSlab IsSlice flatCoupon)
open SlicedTangle (Slice)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A list in increasing order that passes through as many values as it has members passes through
them in their order. -/
lemma apply_getElem_eq {ι α : Type*} {T : List ι} {n : ℕ} (hn : T.length = n) (f : ι → α)
    (g : α → ℝ) (hT : T.Pairwise fun i j => g (f i) < g (f j)) (q : Fin n → α)
    (hq : StrictMono fun k => g (q k)) (hex : ∀ k, ∃ i ∈ T, f i = q k) (k : Fin n) :
    f (T[(k : ℕ)]'(by rw [hn]; exact k.2)) = q k := by
  subst hn
  choose i hi hfi using hex
  choose σ hσ using fun k => List.get_of_mem (hi k)
  have hmono : StrictMono σ := fun a b hab => by
    by_contra hc
    have hlt : g (q a) < g (q b) := hq hab
    rw [← hfi a, ← hfi b, ← hσ a, ← hσ b] at hlt
    rcases (not_lt.1 hc).lt_or_eq with h | h
    · exact lt_asymm hlt (List.pairwise_iff_get.1 hT _ _ h)
    · exact hlt.ne (by rw [h])
  have hid : σ k = k := by
    conv_rhs => rw [← id_eq k]
    exact congrFun (hmono.range_inj strictMono_id |>.1 (by
      rw [range_id, (Finite.injective_iff_surjective.1 hmono.injective).range_eq])) k
  have h := hσ k
  rw [hid] at h
  rw [← hfi k, ← h]
  rfl

lemma mem_sideStrands {m : Bool} {s : List (Fin l.genus)} {k : ℕ} {x : Strand l} :
    x ∈ sideStrands m s k ↔
      (∃ i ∈ s, ∃ u, x = .leg i u m) ∨ ∃ j : Fin l.points, j.1 < k ∧ x = .point j m := by
  simp only [sideStrands, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_take_iff_getElem, List.getElem_finRange, List.length_finRange]
  refine or_congr (exists_congr fun i => and_congr_right fun _ => ⟨?_, ?_⟩) ⟨?_, ?_⟩
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨⟩ | ⟨⟩, rfl⟩ <;> simp
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨_, (lt_min_iff.1 hj).1, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, ⟨j.1, lt_min hj j.2, rfl⟩, rfl⟩

lemma sideStrands_succ (m : Bool) (s : List (Fin l.genus)) {k : ℕ} (hk : k < l.points) :
    sideStrands m s (k + 1) = sideStrands m s k ++ [.point ⟨k, hk⟩ m] := by
  simp [sideStrands, List.take_add_one, hk]

variable (C : Colouring l κ)

/-- A slab in which the strands at its sides run through is in order if the rows are. -/
lemma isSlab_of_before {L M R : List (Strand l)} {a b : ℝ}
    (hspan : ∀ x ∈ L ++ R, (branch C x).lo ≤ a ∧ b < (branch C x).hi)
    (hrow : (L ++ R).Pairwise (Before C)) (hLM : ∀ x ∈ L, ∀ z ∈ M, Before C x z)
    (hMR : ∀ z ∈ M, ∀ y ∈ R, Before C z y)
    (hex : ∀ x, ∀ h ∈ Icc a b, h ∈ Icc (branch C x).lo (branch C x).hi →
      x ∈ L ∨ x ∈ M ∨ x ∈ R) :
    IsSlab (branch C) L M R a b := by
  obtain ⟨hL, hR, hLR⟩ := List.pairwise_append.1
    (pairwise_ltOn C hrow (a := a) (b := b) fun x hx => (hspan x hx).2)
  exact isSlab_of_ltOn C (fun x hx => ⟨(hspan x hx).1, (hspan x hx).2.le⟩) hL hR
    (fun x hx z hz h hh h1 h2 => hLM x hx z hz h h1 h2
      (.inl (hh.2.trans_lt (hspan x (List.mem_append_left _ hx)).2)))
    (fun z hz y hy h hh h1 h2 => hMR z hz y hy h h1 h2
      (.inr (hh.2.trans_lt (hspan y (List.mem_append_right _ hy)).2))) hLR hex

variable {C} {B : Boxes C Coupon} (hP : (pieces C B).IsValid)

/-- A slab that shows a maximum in a row. -/
theorem isSlice_rowCap {L R : List (Strand l)} {i j : Strand l} {x : TangleEnd κ}
    {s t : List (TangleEnd κ)} {a b : ℝ} (hs : L.map (fun y => (branch C y).tip) = s)
    (ht : R.map (fun y => (branch C y).tip) = t) (hrow : (L ++ [i, j] ++ R).Pairwise (Before C))
    (hspan : ∀ y ∈ L ++ R, (branch C y).lo ≤ a ∧ b < (branch C y).hi)
    (hex : ∀ y, ∀ h ∈ Icc a b, h ∈ Icc (branch C y).lo (branch C y).hi →
      y ∈ L ∨ y ∈ [i, j] ∨ y ∈ R)
    (hQ : ∀ c ∈ (RibbonPicture.ofGraph hP.toGraph).coupons, ∀ p, c.1 p 1 ∉ Icc a b)
    (hi : (branch C i).tip = x ∧ (branch C i).lo ≤ a)
    (hj : (branch C j).tip = x.flip ∧ (branch C j).lo ≤ a)
    (hm : (branch C i).hi ∈ Ioo a b) (hij : (branch C j).hi = (branch C i).hi)
    (hmeet : (branch C i).point (branch C i).hi = (branch C j).point (branch C i).hi) :
    IsSlice (RibbonPicture.ofGraph hP.toGraph) ⟨s, .cap x, t⟩ a b := by
  obtain ⟨hrow', -, hMR⟩ := List.pairwise_append.1 hrow
  obtain ⟨-, hij', hLM⟩ := List.pairwise_append.1 hrow'
  refine (isBranched hP).isSlice_cap hs ht (isSlab_of_before C hspan
    (hrow.sublist ((List.sublist_append_left L [i, j]).append (List.Sublist.refl R)))
    (fun y hy z hz => hLM y hy z hz) (fun z hz y hy => hMR z (List.mem_append_right _ hz) y hy) hex)
    hm hQ ⟨hi.1, hi.2, rfl⟩ ⟨hj.1, hj.2, hij⟩ hmeet fun y hy => ?_
  exact List.pairwise_pair.1 hij' y ⟨hi.2.trans hy.1, hy.2.le⟩
    ⟨hj.2.trans hy.1, hy.2.le.trans hij.ge⟩ (.inl hy.2)

include hP in
/-- Every place of a coupon is on a branch. -/
lemma exists_branch_port (x : Σ c, ((pieces C B).label c).Port) :
    ∃ i, ∃ y ∈ Icc (branch C i).lo (branch C i).hi,
      (branch C i).point y = (pieces C B).portAt x := by
  obtain ⟨⟨k, b⟩, hk⟩ := hP.port_used x
  obtain ⟨i, y, hy, h⟩ := exists_branch_eq hP (.inr k) (t := ((b : ℕ) : ℝ)) (arcEnd_mem_Icc b)
  exact ⟨i, y, hy, h.trans hk⟩

/-- A slab that shows a coupon in a row. -/
theorem isSlice_box (c : Fin 4) {o : EuclideanSpace ℝ (Fin 3)} {w h : ℝ}
    (hsq : couponSquare l c = flatCoupon o w h) {s t : List (TangleEnd κ)} {box : Coupon s t}
    (hlabel : (pieces C B).label c = ⟨s, t, box⟩) {L R S T : List (Strand l)}
    {u u' : List (TangleEnd κ)} {a b : ℝ} (hw : 0 < w) (hh : 0 < h) (hac : a < o 1)
    (hcb : o 1 + h < b) (hu : L.map (fun y => (branch C y).tip) = u)
    (hu' : R.map (fun y => (branch C y).tip) = u') (hS : S.map (fun y => (branch C y).tip) = s)
    (hT : T.map (fun y => (branch C y).tip) = t)
    (hspan : ∀ y ∈ L ++ R, (branch C y).lo ≤ a ∧ b < (branch C y).hi)
    (hSspan : ∀ y ∈ S, (branch C y).lo ≤ a ∧ (branch C y).hi = o 1)
    (hTspan : ∀ y ∈ T, (branch C y).lo = o 1 + h ∧ b < (branch C y).hi)
    (hrow : (L ++ R).Pairwise (Before C)) (hLM : ∀ y ∈ L, ∀ z ∈ S ++ T, Before C y z)
    (hMR : ∀ z ∈ S ++ T, ∀ y ∈ R, Before C z y)
    (hSsort : S.Pairwise fun y z => ∀ v ∈ Icc a (o 1),
      (branch C y).point v 0 < (branch C z).point v 0)
    (hTsort : T.Pairwise (Before C))
    (hex : ∀ y, ∀ v ∈ Icc a b, v ∈ Icc (branch C y).lo (branch C y).hi →
      y ∈ L ∨ y ∈ S ++ T ∨ y ∈ R)
    (hother : ∀ d ≠ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, couponSquare l d p 1 ∉ Icc a b)
    (hLw : ∀ y ∈ L, ∀ v ∈ Icc (o 1) (o 1 + h), (branch C y).point v 0 < o 0)
    (hRw : ∀ y ∈ R, ∀ v ∈ Icc (o 1) (o 1 + h), o 0 + w < (branch C y).point v 0) :
    IsSlice (RibbonPicture.ofGraph hP.toGraph) ⟨u, .coupon box, u'⟩ a b := by
  have hTsort' : T.Pairwise fun y z => ∀ v ∈ Icc (o 1 + h) b,
      (branch C y).point v 0 < (branch C z).point v 0 :=
    hTsort.imp_of_mem fun hy hz hB v hv =>
      hB v ⟨(hTspan _ hy).1.trans_le hv.1, hv.2.trans (hTspan _ hy).2.le⟩
        ⟨(hTspan _ hz).1.trans_le hv.1, hv.2.trans (hTspan _ hz).2.le⟩
        (.inl (hv.2.trans_lt (hTspan _ hy).2))
  have hused : ∀ p : CouponLabel.Port (⟨s, t, box⟩ : CouponLabel κ Coupon), ∃ i, ∃ y ∈
      Icc (branch C i).lo (branch C i).hi, (branch C i).point y =
        flatCoupon o w h (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) p) := by
    rw [← hlabel, ← hsq]
    exact fun p => exists_branch_port hP ⟨c, p⟩
  have hport : ∀ p : CouponLabel.Port (⟨s, t, box⟩ : CouponLabel κ Coupon), ∃ i ∈ S ++ T, ∃ y,
      y = o 1 + h * (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) p).2 ∧
        y ∈ Icc (branch C i).lo (branch C i).hi ∧ (branch C i).point y =
          flatCoupon o w h (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) p) :=
      fun p => by
    obtain ⟨i, y, hy, hp⟩ := hused p
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := CouponLabel.portPoint_mem _ p
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h0 h1 h2 h3
    have hy1 : y = o 1 + h * (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) p).2 := by
      rw [← branch_point_one C i y, hp]
      simp [Skein.flatCoupon]
    have hab : y ∈ Icc (o 1) (o 1 + h) := by constructor <;> nlinarith
    have hX : o 0 ≤ (branch C i).point y 0 ∧ (branch C i).point y 0 ≤ o 0 + w := by
      rw [hp]
      simp [Skein.flatCoupon]
      constructor <;> nlinarith
    refine ⟨i, ?_, y, hy1, hy, hp⟩
    rcases hex i y ⟨hac.le.trans hab.1, hab.2.trans hcb.le⟩ hy with h' | h' | h'
    · exact absurd (hLw i h' y hab) hX.1.not_gt
    · exact h'
    · exact absurd (hRw i h' y hab) hX.2.not_gt
  have hlen : S.length = s.length ∧ T.length = t.length := ⟨by simp [← hS], by simp [← hT]⟩
  refine (isBranched hP).isSlice_coupon hw hh hac hcb hu hu' hS hT
    (isSlab_of_before C hspan hrow hLM hMR hex) hSspan (fun y hy => ⟨(hTspan y hy).1,
      (hTspan y hy).2.le⟩) hSsort hTsort' (fun k hk => ?_) (fun k hk => ?_)
    ⟨c, Prod.ext (funext fun p => congrFun hsq _) hlabel⟩ (fun d hd p hp => ?_) hLw hRw
  · refine apply_getElem_eq hlen.1 (fun y => (branch C y).point (o 1)) (fun z => z 0)
      (hSsort.imp fun H => H _ ⟨hac.le, le_rfl⟩) (fun k => flatCoupon o w h
        (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) (.inl k))) (fun i j hij => ?_)
      (fun k => ?_) ⟨k, hk⟩
    · simp [Skein.flatCoupon, CouponLabel.portPoint]
      gcongr
      exact_mod_cast hij
    · obtain ⟨i, hi, y, hy, hy', hp⟩ := hport (.inl k)
      obtain rfl : y = o 1 := by simpa [CouponLabel.portPoint] using hy
      rcases List.mem_append.1 hi with hi | hi
      · exact ⟨i, hi, hp⟩
      · linarith [hy'.1, (hTspan i hi).1]
  · refine apply_getElem_eq hlen.2 (fun y => (branch C y).point (o 1 + h)) (fun z => z 0)
      (hTsort'.imp fun H => H _ ⟨le_rfl, hcb.le⟩) (fun k => flatCoupon o w h
        (CouponLabel.portPoint (⟨s, t, box⟩ : CouponLabel κ Coupon) (.inr k))) (fun i j hij => ?_)
      (fun k => ?_) ⟨k, hk⟩
    · simp [Skein.flatCoupon, CouponLabel.portPoint]
      gcongr
      exact_mod_cast hij
    · obtain ⟨i, hi, y, hy, hy', hp⟩ := hport (.inr k)
      obtain rfl : y = o 1 + h := by simpa [CouponLabel.portPoint] using hy
      rcases List.mem_append.1 hi with hi | hi
      · linarith [hy'.2, (hSspan i hi).2]
      · exact ⟨i, hi, hp⟩
  · obtain ⟨d, rfl⟩ := hd
    by_cases hd : d = c
    · subst hd
      exact Prod.ext (funext fun p => congrFun hsq _) hlabel
    · exact absurd hp (hother d hd _ p.2)

end Canon.JohnsonModel

end

import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered

/-!
# Slabs of strands at the places of a square

When the strands at a square stand still at their places from the bottom of a slab to the square
and from the square to the top, their order and their room between the walls are those of the
places, and only the strands beside the square are left to be checked.

## Main statements

* `Canon.Skein.StepStrand.point_eq_bottom`, `point_eq_top`: a point at a place of a square.
* `Canon.Skein.isSlice_coupon_places`: the slab of a square with strands still at its places.
-/

noncomputable section

open Set

namespace Canon.Skein

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A point with the coordinates of a place at the bottom of a square is that place. -/
lemma StepStrand.point_eq_bottom (S : StepStrand κ) (Q : FlatSquare κ Coupon)
    {l : CouponLabel κ Coupon} (i : Fin l.bottom.length)
    (hx : S.x (Q.corner 1) = Q.corner 0 + Q.width * (((i : ℕ) + 1) / (l.bottom.length + 1)))
    (hw : S.w (Q.corner 1) = Q.corner 2) :
    S.point (Q.corner 1) = Q.map (l.portPoint (.inl i)) := by
  ext k
  fin_cases k <;>
    simp [StepStrand.point, FlatSquare.map, RibbonExamples.flatCoupon_apply,
      CouponLabel.portPoint, hx, hw]

/-- A point with the coordinates of a place at the top of a square is that place. -/
lemma StepStrand.point_eq_top (S : StepStrand κ) (Q : FlatSquare κ Coupon)
    {l : CouponLabel κ Coupon} (i : Fin l.top.length)
    (hx : S.x (Q.corner 1 + Q.height) =
      Q.corner 0 + Q.width * (((i : ℕ) + 1) / (l.top.length + 1)))
    (hw : S.w (Q.corner 1 + Q.height) = Q.corner 2) :
    S.point (Q.corner 1 + Q.height) = Q.map (l.portPoint (.inr i)) := by
  ext k
  fin_cases k <;>
    simp [StepStrand.point, FlatSquare.map, RibbonExamples.flatCoupon_apply,
      CouponLabel.portPoint, hx, hw]

/-- Places on a side of a square increase from its left to its right corner. -/
private lemma place_mem {n : ℕ} {c r : ℝ} (hr : 0 < r) (i : Fin n) :
    c < c + r * (((i : ℕ) + 1) / (n + 1)) ∧ c + r * (((i : ℕ) + 1) / (n + 1)) < c + r ∧
      ∀ j, i < j → c + r * (((i : ℕ) + 1) / (n + 1)) < c + r * (((j : ℕ) + 1) / ((n : ℝ) + 1)) := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_, fun j hij => ?_⟩
  · have : ((i : ℕ) + 1 : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    nlinarith
  · have : ((i : ℕ) : ℝ) + 1 < (j : ℕ) + 1 := by exact_mod_cast Nat.succ_lt_succ hij
    gcongr

variable {ι ι' : Type*} {S : ι → StepStrand κ} {Q : ι' → FlatSquare κ Coupon}

/-- A slab with one coupon between two walls, the strands below and above it standing still at
their places. -/
theorem isSlice_coupon_places {l r s t : List (TangleEnd κ)} {box : Coupon s t} {a b : ℝ}
    {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b)) (j₀ : ι')
    (kl : Fin l.length → ι) (kr : Fin r.length → ι) (ks : Fin s.length → ι)
    (kt : Fin t.length → ι)
    (hbox : (Q j₀).label = ⟨s, t, box⟩)
    (hab : a < (Q j₀).corner 1 ∧ (Q j₀).corner 1 + (Q j₀).height < b)
    (hl : IsRow S l.get kl a b) (hr : IsRow S r.get kr a b)
    (hlp : ∀ i, ∀ y ∈ Icc a b, (S (kl i)).x y < p y)
    (hrq : ∀ i, ∀ y ∈ Icc a b, q y < (S (kr i)).x y)
    (hwall : ∀ y ∈ Icc a b, p y < (Q j₀).corner 0 ∧ (Q j₀).corner 0 + (Q j₀).width < q y)
    (hs : ∀ i, (S (ks i)).tip = s.get i ∧ (S (ks i)).lo ≤ a ∧
      (S (ks i)).hi = (Q j₀).corner 1 ∧ (S (ks i)).w ((Q j₀).corner 1) = (Q j₀).corner 2 ∧
      ∀ y ∈ Icc a ((Q j₀).corner 1),
        (S (ks i)).x y = (Q j₀).corner 0 + (Q j₀).width * (((i : ℕ) + 1) / (s.length + 1)))
    (ht : ∀ i, (S (kt i)).tip = t.get i ∧ b ≤ (S (kt i)).hi ∧
      (S (kt i)).lo = (Q j₀).corner 1 + (Q j₀).height ∧
      (S (kt i)).w ((Q j₀).corner 1 + (Q j₀).height) = (Q j₀).corner 2 ∧
      ∀ y ∈ Icc ((Q j₀).corner 1 + (Q j₀).height) b,
        (S (kt i)).x y = (Q j₀).corner 0 + (Q j₀).width * (((i : ℕ) + 1) / (t.length + 1)))
    (hall : ∀ i, (S i).lo ≤ b → a ≤ (S i).hi →
      i ∈ range kl ∨ i ∈ range kr ∨ i ∈ range ks ∨ i ∈ range kt)
    (hQ : ∀ j, j ≠ j₀ → (Q j).corner 1 + (Q j).height < a ∨ b < (Q j).corner 1) :
    IsSlice (stepPicture S Q) ⟨l, .coupon box, r⟩ a b := by
  obtain ⟨ha, hb⟩ := hab
  have hh := (Q j₀).height_pos
  have hr0 := (Q j₀).width_pos
  refine isSlice_coupon_stepPicture hp hq j₀ kl kr ks kt hbox ⟨ha, hb⟩ hl hr
    ⟨fun i => ⟨(hs i).1, (hs i).2.1, (hs i).2.2.1.ge⟩, fun i j hij y hy => ?_⟩
    ⟨fun i => ⟨(ht i).1, (ht i).2.2.1.le, (ht i).2.1⟩, fun i j hij y hy => ?_⟩
    (fun i => ⟨(hs i).2.2.1, (S (ks i)).point_eq_bottom (Q j₀) (l := ⟨s, t, box⟩) i
      ((hs i).2.2.2.2 _ ⟨ha.le, le_rfl⟩) (hs i).2.2.2.1⟩)
    (fun i => ⟨(ht i).2.2.1, (S (kt i)).point_eq_top (Q j₀) (l := ⟨s, t, box⟩) i
      ((ht i).2.2.2.2 _ ⟨le_rfl, hb.le⟩) (ht i).2.2.2.1⟩)
    hlp hrq (fun i y hy => ?_) (fun i y hy => ?_)
    (fun y hy => hwall y ⟨ha.le.trans hy.1, hy.2.trans hb.le⟩) (fun y hy => ?_) hall hQ
  · rw [(hs i).2.2.2.2 y hy, (hs j).2.2.2.2 y hy]
    exact (place_mem hr0 i).2.2 j hij
  · rw [(ht i).2.2.2.2 y hy, (ht j).2.2.2.2 y hy]
    exact (place_mem hr0 i).2.2 j hij
  · obtain ⟨h1, h2⟩ := hwall y ⟨hy.1, by linarith [hy.2]⟩
    obtain ⟨h3, h4, -⟩ := place_mem (c := (Q j₀).corner 0) hr0 i
    rw [(hs i).2.2.2.2 y hy]
    exact ⟨h1.trans h3, h4.trans h2⟩
  · obtain ⟨h1, h2⟩ := hwall y ⟨by linarith [hy.1], hy.2⟩
    obtain ⟨h3, h4, -⟩ := place_mem (c := (Q j₀).corner 0) hr0 i
    rw [(ht i).2.2.2.2 y hy]
    exact ⟨h1.trans h3, h4.trans h2⟩
  · obtain ⟨h1, h2⟩ := hwall y hy
    linarith

end Canon.Skein

end

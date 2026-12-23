import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Curves
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Families that show a drawing

A family shows a picture at a time when outside the boxes over the coupons it has the curves of
the picture and inside each box legs running up or down from the middle to the places, in their
order. Between the levels of a drawing such a family then has the strands of the slices, the
coupons being points.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.Shows`: the family shows the picture.
* `Canon.Skein.RibbonLevel.Strands.Family.IsDrawnWord`: slabs of strands as in a word of slices.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.Shows.isDrawnWord`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.Skein.RibbonLevel.Strands.Family

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} (F : K.Family) (s : ℝ)

/-- Within the region `U` the curves are the strands `γ`, each over an interval of heights, inside
which it has the colour and direction of its end. -/
structure IsLayer {ι : Type*} (U : Set Point) (e : ι → TangleEnd κ) (lo hi : ι → ℝ)
    (γ : ι → ℝ → Point) : Prop where
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc (lo i) (hi i))
  height : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y 1 = y
  cover : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 ∈ U →
    ∃ i, ∃ y ∈ Icc (lo i) (hi i), (F.curve q s t).1 = γ i y
  mem : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y ∈ U ∧
    ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = γ i y
  along : ∀ i, ∀ y ∈ Ioo (lo i) (hi i), ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = γ i y →
    Sum.elim K.loopColour K.edgeColour q = (e i).1 ∧
      bif (e i).2 then 0 < F.velocity q s t 1 else F.velocity q s t 1 < 0

/-- The region holds vertical strands with the ends `l`, from left to right at every height. -/
def IsVerticalLayer (U : Set Point) (l : List (TangleEnd κ)) (a b : ℝ) : Prop :=
  ∃ γ : Fin l.length → ℝ → Point, F.IsLayer s U l.get (fun _ => a) (fun _ => b) γ ∧
    ∀ i j, i < j → ∀ y ∈ Icc a b, γ i y 0 < γ j y 0

/-- The region holds one elementary tangle, a coupon being a point from which its strands leave in
their order. -/
def IsElementaryLayer (U : Set Point) (a b : ℝ) : SlicedTangle.Generator κ Coupon → Prop
  | .crossing x y o => ∃ (γ : Fin 2 → ℝ → Point) (m : ℝ), m ∈ Ioo a b ∧
      F.IsLayer s U ![x, y] (fun _ => a) (fun _ => b) γ ∧
      (∀ t ∈ Ico a m, γ 0 t 0 < γ 1 t 0) ∧ (∀ t ∈ Ioc m b, γ 1 t 0 < γ 0 t 0) ∧
      γ 0 m 0 = γ 1 m 0 ∧ bif o then γ 1 m 2 < γ 0 m 2 else γ 0 m 2 < γ 1 m 2
  | .cup x => ∃ (γ : Fin 2 → ℝ → Point) (m : ℝ), m ∈ Ioo a b ∧
      F.IsLayer s U ![x, x.flip] (fun _ => m) (fun _ => b) γ ∧
      γ 0 m = γ 1 m ∧ ∀ t ∈ Ioc m b, γ 0 t 0 < γ 1 t 0
  | .cap x => ∃ (γ : Fin 2 → ℝ → Point) (m : ℝ), m ∈ Ioo a b ∧
      F.IsLayer s U ![x, x.flip] (fun _ => a) (fun _ => m) γ ∧
      γ 0 m = γ 1 m ∧ ∀ t ∈ Ico a m, γ 0 t 0 < γ 1 t 0
  | @SlicedTangle.Generator.coupon _ _ src tgt box =>
      ∃ (c : Fin K.numCoupons) (γ : Fin src.length ⊕ Fin tgt.length → ℝ → Point),
        K.label c = ⟨src, tgt, box⟩ ∧ F.coupon c s ∈ U ∧ F.coupon c s 1 ∈ Ioo a b ∧
        F.IsLayer s U (Sum.elim src.get tgt.get)
          (Sum.elim (fun _ => a) fun _ => F.coupon c s 1)
          (Sum.elim (fun _ => F.coupon c s 1) fun _ => b) γ ∧
        (∀ p, γ p (F.coupon c s 1) = F.coupon c s) ∧
        (∀ i j, i < j → ∀ y ∈ Ico a (F.coupon c s 1), γ (.inl i) y 0 < γ (.inl j) y 0) ∧
        ∀ i j, i < j → ∀ y ∈ Ioc (F.coupon c s 1) b, γ (.inr i) y 0 < γ (.inr j) y 0

/-- Two walls that the curves avoid separate one elementary tangle from vertical strands, and no
coupon is beside it. -/
def IsDrawnSlice (x : SlicedTangle.Slice κ Coupon) (a b : ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, ContinuousOn p (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
    (∀ y ∈ Icc a b, p y < q y) ∧
    (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve e s t).1 1 ∈ Icc a b →
      (F.curve e s t).1 0 ≠ p ((F.curve e s t).1 1) ∧
        (F.curve e s t).1 0 ≠ q ((F.curve e s t).1 1)) ∧
    (∀ c, F.coupon c s 1 ∈ Icc a b → ∃ src tgt box,
      x.gen = @SlicedTangle.Generator.coupon _ _ src tgt box) ∧
    (∀ c c', F.coupon c s 1 ∈ Icc a b → F.coupon c' s 1 ∈ Icc a b → c = c') ∧
    F.IsVerticalLayer s {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)} x.left a b ∧
    F.IsElementaryLayer s {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)} a b x.gen ∧
    F.IsVerticalLayer s {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0} x.right a b

/-- The family shows the word of slices between the heights `a` and `b`, coupons being points. -/
def IsDrawnWord : List (SlicedTangle.Slice κ Coupon) → List (TangleEnd κ) → ℝ → ℝ → Prop
  | [], l, a, b => F.IsVerticalLayer s {z | z 1 ∈ Icc a b} l a b ∧
      ∀ c, F.coupon c s 1 ∉ Icc a b
  | x :: w, _, a, b => ∃ c ∈ Ioo a b, F.IsDrawnSlice s x a c ∧ IsDrawnWord w x.tgt c b

/-- The box over a flat coupon: what is seen within it. -/
def couponBox (c : Point) (r h : ℝ) : Set Point :=
  {z | z 0 ∈ Icc (c 0) (c 0 + r) ∧ z 1 ∈ Icc (c 1) (c 1 + h)}

/-- The curves in the box over a flat coupon are legs from its middle to its places, in their
order; also at the places they have the colours and directions of these. -/
def HasLegs (c : Point) (r h : ℝ) (l : CouponLabel κ Coupon) : Prop :=
  ∃ L : l.Port → ℝ → Point,
    F.IsLayer s (couponBox c r h) l.portEnd (Sum.elim (fun _ => c 1) fun _ => c 1 + h / 2)
      (Sum.elim (fun _ => c 1 + h / 2) fun _ => c 1 + h) L ∧
    (∀ p, L p (c 1 + h / 2) = flatCoupon c r h (1 / 2, 1 / 2)) ∧
    (∀ p, L p (Sum.elim (fun _ => c 1) (fun _ => c 1 + h) p) =
      flatCoupon c r h (l.portPoint p)) ∧
    (∀ p q, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = flatCoupon c r h (l.portPoint p) →
      Sum.elim K.loopColour K.edgeColour q = (l.portEnd p).1 ∧
        bif (l.portEnd p).2 then 0 < F.velocity q s t 1 else F.velocity q s t 1 < 0) ∧
    (∀ i j, i < j → ∀ y ∈ Ico (c 1) (c 1 + h / 2), L (.inl i) y 0 < L (.inl j) y 0) ∧
    ∀ i j, i < j → ∀ y ∈ Ioc (c 1 + h / 2) (c 1 + h), L (.inr i) y 0 < L (.inr j) y 0

/-- The family shows the picture: it is framed to the left, its coupons are in the middle of the
flat ones of the picture, outside the boxes over these it covers the same points with the same
colours and directions, and inside it has legs. -/
def Shows (P : SpacePicture κ Coupon) : Prop :=
  (∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < F.velocity q s t 0 * (F.curve q s t).2 1 - F.velocity q s t 1 * (F.curve q s t).2 0) ∧
  ∃ (c : Fin K.numCoupons → Point) (r h : Fin K.numCoupons → ℝ),
    P.coupons = range (fun i => ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon (c i) (r i) (h i) p),
      K.label i)) ∧
    (∀ i, 0 < r i ∧ 0 < h i) ∧
    (∀ i, F.coupon i s = flatCoupon (c i) (r i) (h i) (1 / 2, 1 / 2)) ∧
    (∀ i, F.HasLegs s (c i) (r i) (h i) (K.label i)) ∧
    (∀ q, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, (F.curve q s t).1 ∉ couponBox (c i) (r i) (h i)) →
      ∃ d ∈ P.ribbons, d.framed.proj = (F.curve q s t).1 ∧
        d.colour = Sum.elim K.loopColour K.edgeColour q ∧
        (0 < coord 1 d.direction ↔ 0 < F.velocity q s t 1) ∧
        (coord 1 d.direction < 0 ↔ F.velocity q s t 1 < 0)) ∧
    ∀ z ∈ P.ribbonSet, (∀ i, z ∉ couponBox (c i) (r i) (h i)) →
      ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = z

variable {F s}

/-- The box over a flat coupon is what projects into it. -/
theorem exists_flatCoupon_eq {c : Point} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {z : Point}
    (hz : z ∈ couponBox c r h) :
    ∃ p : Icc (0 : ℝ × ℝ) 1, flatCoupon c r h p 0 = z 0 ∧ flatCoupon c r h p 1 = z 1 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
  refine ⟨⟨((z 0 - c 0) / r, (z 1 - c 1) / h), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  all_goals
    simp only [flatCoupon, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
  · exact div_nonneg (by linarith) hr.le
  · exact div_nonneg (by linarith) hh.le
  · rw [div_le_one hr]; linarith
  · rw [div_le_one hh]; linarith
  · simp [mul_div_cancel₀ _ hr.ne']
  · simp [mul_div_cancel₀ _ hh.ne']

theorem flatCoupon_mem_couponBox {c : Point} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : flatCoupon c r h p ∈ couponBox c r h := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h₁ h₂ h₃ h₄
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [flatCoupon] <;> nlinarith

/-- A flat coupon determines its corner, width and height. -/
theorem flatCoupon_injective {c c' : Point} {r r' h h' : ℝ}
    (he : (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p) =
      fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c' r' h' p) :
    c = c' ∧ r = r' ∧ h = h' := by
  have h₀ := congrFun he ⟨0, by simp⟩
  have h₁ := congrArg (fun z : Point => z 0) (congrFun he ⟨(1, 0), by simp [Prod.le_def]⟩)
  have h₂ := congrArg (fun z : Point => z 1) (congrFun he ⟨(0, 1), by simp [Prod.le_def]⟩)
  simp [flatCoupon] at h₀ h₁ h₂
  subst h₀
  exact ⟨rfl, by linarith, by linarith⟩

/-- A layer of strands where the picture has no coupon. -/
theorem isLayer_of_isStrands {P : SpacePicture κ Coupon} {n : ℕ} {c : Fin K.numCoupons → Point}
    {r h : Fin K.numCoupons → ℝ} {U : Set Point} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Point}
    (hout : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, (F.curve q s t).1 ∉ couponBox (c i) (r i) (h i)) →
      ∃ d ∈ P.ribbons, d.framed.proj = (F.curve q s t).1 ∧
        d.colour = Sum.elim K.loopColour K.edgeColour q ∧
        (0 < coord 1 d.direction ↔ 0 < F.velocity q s t 1) ∧
        (coord 1 d.direction < 0 ↔ F.velocity q s t 1 < 0))
    (honto : ∀ z ∈ P.ribbonSet, (∀ i, z ∉ couponBox (c i) (r i) (h i)) →
      ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = z)
    (hU : ∀ i, ∀ z ∈ couponBox (c i) (r i) (h i), z ∉ U)
    (hS : IsStrands (P.restrict U) e lo hi γ) : F.IsLayer s U e lo hi γ := by
  obtain ⟨hc, hy, hset, hrib⟩ := hS
  refine ⟨hc, hy, fun q t ht hU' => ?_, fun i y hyi => ?_, fun i y hyi q t ht he => ?_⟩
  · obtain ⟨d, hd, hp, -⟩ := hout q t ht fun i hb => hU i _ hb hU'
    have hmem : d.framed.proj ∈ (P.restrict U).ribbonSet :=
      ⟨d, ⟨hd, show d.framed.proj ∈ U by rw [hp]; exact hU'⟩, rfl⟩
    rw [hset, mem_iUnion] at hmem
    obtain ⟨i, y, hyi, he⟩ := hmem
    exact ⟨i, y, hyi, hp ▸ he.symm⟩
  · have hmem : γ i y ∈ (P.restrict U).ribbonSet := hset ▸ mem_iUnion.2 ⟨i, y, hyi, rfl⟩
    obtain ⟨d, ⟨hd, hdU⟩, hde⟩ := hmem
    have hU' : γ i y ∈ U := (show d.framed.proj = γ i y from hde) ▸ hdU
    exact ⟨hU', honto _ ⟨d, hd, hde⟩ fun k hb => hU k _ hb hU'⟩
  · have hU' : γ i y ∈ U := by
      have hmem : γ i y ∈ (P.restrict U).ribbonSet :=
        hset ▸ mem_iUnion.2 ⟨i, y, Ioo_subset_Icc_self hyi, rfl⟩
      obtain ⟨d, ⟨-, hdU⟩, hde⟩ := hmem
      exact (show d.framed.proj = γ i y from hde) ▸ hdU
    obtain ⟨d, hd, hp, hcol, hpos, hneg⟩ := hout q t ht fun k hb => hU k _ hb (he ▸ hU')
    obtain ⟨hk, hdir⟩ := (hrib d ⟨hd, show d.framed.proj ∈ U by rw [hp, he]; exact hU'⟩).2 i y
      hyi (hp.trans he)
    refine ⟨hcol ▸ hk, ?_⟩
    cases hb : (e i).2 <;> rw [hb] at hdir <;> simp only [cond_true, cond_false] at hdir ⊢
    · exact hneg.1 hdir
    · exact hpos.1 hdir

/-- A slice of a drawing is a slice of the family that shows it. -/
theorem Shows.isDrawnSlice {P : SpacePicture κ Coupon} (hP : F.Shows s P)
    (hinj : Function.Injective fun i => F.coupon i s) {x : SlicedTangle.Slice κ Coupon} {a b : ℝ}
    (hS : IsSlice P x a b) : F.IsDrawnSlice s x a b := by
  obtain ⟨-, c, r, h, hcoup, hpos, hmid, hlegs, hout, honto⟩ := hP
  obtain ⟨p, q, hp, hq, hpq, havoid, hl, hm, hr⟩ := hS
  set Ul := {z : Point | z 1 ∈ Icc a b ∧ z 0 < p (z 1)} with hUl
  set Um := {z : Point | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)} with hUm
  set Ur := {z : Point | z 1 ∈ Icc a b ∧ q (z 1) < z 0} with hUr
  -- a point of a box and the point of the coupon below it
  have hflat : ∀ i, ∀ z ∈ couponBox (c i) (r i) (h i), z 1 ∈ Icc a b →
      (z 0 ≠ p (z 1) ∧ z 0 ≠ q (z 1)) ∧ ∀ Q : ℝ → ℝ → Prop,
        (P.restrict {w | Q (w 0) (w 1)}).coupons = ∅ → ¬ Q (z 0) (z 1) := by
    intro i z hz hzy
    obtain ⟨w, hw₀, hw₁⟩ := exists_flatCoupon_eq (hpos i).1 (hpos i).2 hz
    have hwP : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon (c i) (r i) (h i) p), K.label i) ∈
        P.coupons := hcoup ▸ mem_range_self i
    refine ⟨?_, fun Q hQ hzQ => ?_⟩
    · have := havoid _ (Or.inr (mem_iUnion₂.2 ⟨_, hwP, w, rfl⟩)) (hw₁.symm ▸ hzy)
      rwa [hw₀, hw₁] at this
    · have hcm : _ ∈ (P.restrict {w | Q (w 0) (w 1)}).coupons :=
        ⟨hwP, w, show Q _ _ by rw [hw₀, hw₁]; exact hzQ⟩
      rw [hQ] at hcm
      exact hcm
  have hUl' : ∀ i, ∀ z ∈ couponBox (c i) (r i) (h i), z ∉ Ul := fun i z hz hzU =>
    (hflat i z hz hzU.1).2 (fun u v => v ∈ Icc a b ∧ u < p v) hl.1 hzU
  have hUr' : ∀ i, ∀ z ∈ couponBox (c i) (r i) (h i), z ∉ Ur := fun i z hz hzU =>
    (hflat i z hz hzU.1).2 (fun u v => v ∈ Icc a b ∧ q v < u) hr.1 hzU
  have hmid' : ∀ i, F.coupon i s ∈ couponBox (c i) (r i) (h i) := fun i =>
    hmid i ▸ flatCoupon_mem_couponBox (hpos i).1 (hpos i).2 (by norm_num [Prod.le_def])
  have hmem : ∀ i, F.coupon i s 1 ∈ Icc a b →
      ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon (c i) (r i) (h i) p), K.label i) ∈
        (P.restrict Um).coupons := by
    intro i hy
    refine ⟨hcoup ▸ mem_range_self i, ?_⟩
    obtain ⟨hne₁, hne₂⟩ := (hflat i _ (hmid' i) hy).1
    refine ⟨⟨(1 / 2, 1 / 2), by norm_num [Prod.le_def]⟩, ?_⟩
    change flatCoupon (c i) (r i) (h i) (1 / 2, 1 / 2) ∈ Um
    rw [← hmid i]
    refine ⟨hy, lt_of_le_of_ne (le_of_not_gt fun hlt => hUl' i _ (hmid' i) ⟨hy, hlt⟩) hne₁.symm,
      lt_of_le_of_ne (le_of_not_gt fun hlt => hUr' i _ (hmid' i) ⟨hy, hlt⟩) hne₂⟩
  have havoid' : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve e s t).1 1 ∈ Icc a b →
      (F.curve e s t).1 0 ≠ p ((F.curve e s t).1 1) ∧
        (F.curve e s t).1 0 ≠ q ((F.curve e s t).1 1) := by
    intro e t ht hy
    by_cases hb : ∃ i, (F.curve e s t).1 ∈ couponBox (c i) (r i) (h i)
    · exact hb.elim fun i hi => (hflat i _ hi hy).1
    · obtain ⟨d, hd, hproj, -⟩ := hout e t ht (not_exists.1 hb)
      exact havoid _ (Or.inl ⟨d, hd, hproj⟩) hy
  obtain ⟨γl, hγl, hol⟩ := hl.2
  obtain ⟨γr, hγr, hor⟩ := hr.2
  have hL : F.IsVerticalLayer s Ul x.left a b :=
    ⟨γl, isLayer_of_isStrands hout honto hUl' hγl, hol⟩
  have hR : F.IsVerticalLayer s Ur x.right a b :=
    ⟨γr, isLayer_of_isStrands hout honto hUr' hγr, hor⟩
  obtain ⟨l, g, r'⟩ := x
  -- no coupon in a crossing, cup or cap
  have hnone : (P.restrict Um).coupons = ∅ → (∀ i, F.coupon i s 1 ∉ Icc a b) ∧
      ∀ i, ∀ z ∈ couponBox (c i) (r i) (h i), z ∉ Um := fun he =>
    ⟨fun i hi => notMem_empty _ (he ▸ hmem i hi), fun i z hz hzU =>
      (hflat i z hz hzU.1).2 (fun u v => v ∈ Icc a b ∧ p v < u ∧ u < q v) he hzU⟩
  refine ⟨p, q, hp, hq, hpq, havoid', ?_⟩
  cases g with
  | crossing u v o =>
    obtain ⟨he, γ, m, hm', hγ, hrest⟩ := hm
    obtain ⟨hn, hU⟩ := hnone he
    exact ⟨fun i hi => absurd hi (hn i), fun i _ hi => absurd hi (hn i), hL,
      ⟨γ, m, hm', isLayer_of_isStrands hout honto hU hγ, hrest⟩, hR⟩
  | cup u =>
    obtain ⟨he, γ, m, hm', hγ, hrest⟩ := hm
    obtain ⟨hn, hU⟩ := hnone he
    exact ⟨fun i hi => absurd hi (hn i), fun i _ hi => absurd hi (hn i), hL,
      ⟨γ, m, hm', isLayer_of_isStrands hout honto hU hγ, hrest⟩, hR⟩
  | cap u =>
    obtain ⟨he, γ, m, hm', hγ, hrest⟩ := hm
    obtain ⟨hn, hU⟩ := hnone he
    exact ⟨fun i hi => absurd hi (hn i), fun i _ hi => absurd hi (hn i), hL,
      ⟨γ, m, hm', isLayer_of_isStrands hout honto hU hγ, hrest⟩, hR⟩
  | @coupon src tgt box =>
    obtain ⟨c₀, r₀, h₀, γ, hr₀, hh₀, ha₀, hb₀, hone, hγ, hb, ht', hob, hot⟩ := hm
    have hmem₀ : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c₀ r₀ h₀ p),
        (⟨src, tgt, box⟩ : CouponLabel κ Coupon)) ∈ (P.restrict Um).coupons := hone ▸ rfl
    obtain ⟨i, hi⟩ := hcoup ▸ hmem₀.1
    obtain ⟨hfun, hlab⟩ := Prod.mk.inj hi
    obtain ⟨hci, hri, hhi⟩ := flatCoupon_injective hfun
    have hlegs' := hlegs i
    rw [hlab, hci, hri, hhi] at hlegs'
    obtain ⟨L, hL', hLm, hLe, hport, hlb, hlt⟩ := hlegs'
    have hm₀ : F.coupon i s = flatCoupon c₀ r₀ h₀ (1 / 2, 1 / 2) := by rw [hmid i, hci, hri, hhi]
    have hy₀ : F.coupon i s 1 = c₀ 1 + h₀ / 2 := by
      rw [hm₀]; simp [flatCoupon]; ring
    have hbox : ∀ z ∈ couponBox c₀ r₀ h₀, z ∈ Um := by
      have hy : ∀ v ∈ Icc (c₀ 1) (c₀ 1 + h₀), v ∈ Icc a b := fun v hv =>
        ⟨ha₀.le.trans hv.1, hv.2.trans hb₀.le⟩
      obtain ⟨w, hw⟩ := hmem₀.2
      have hwb := flatCoupon_mem_couponBox (c := c₀) hr₀ hh₀ w.2
      intro z hz
      refine ⟨hy _ hz.2, ?_, ?_⟩
      · have hne : ∀ v ∈ Icc (c₀ 1) (c₀ 1 + h₀), p v ∉ Icc (c₀ 0) (c₀ 0 + r₀) := fun v hv hu =>
          (hflat i (!₂[p v, v, 0])
            (by rw [hci, hri, hhi]; exact ⟨by simpa using hu, by simpa using hv⟩)
            (by simpa using hy v hv)).1.1 (by simp)
        by_contra hlt
        have h1 : p (flatCoupon c₀ r₀ h₀ w 1) < c₀ 0 := by
          have := hne _ hwb.2
          have hw' : p (flatCoupon c₀ r₀ h₀ w 1) < flatCoupon c₀ r₀ h₀ w 0 := hw.2.1
          by_contra hcon
          exact this ⟨le_of_not_gt hcon, hw'.le.trans hwb.1.2⟩
        have h2 : c₀ 0 ≤ p (z 1) := hz.1.1.trans (le_of_not_gt hlt)
        obtain ⟨v, hv, hv'⟩ := isPreconnected_Icc.intermediate_value₂ hwb.2 hz.2
          ((hp.mono fun v hv => hy v hv)) continuousOn_const h1.le h2
        exact hne v hv ⟨hv'.ge, hv'.le.trans (by linarith)⟩
      · have hne : ∀ v ∈ Icc (c₀ 1) (c₀ 1 + h₀), q v ∉ Icc (c₀ 0) (c₀ 0 + r₀) := fun v hv hu =>
          (hflat i (!₂[q v, v, 0])
            (by rw [hci, hri, hhi]; exact ⟨by simpa using hu, by simpa using hv⟩)
            (by simpa using hy v hv)).1.2 (by simp)
        by_contra hlt
        have h1 : c₀ 0 + r₀ < q (flatCoupon c₀ r₀ h₀ w 1) := by
          have := hne _ hwb.2
          have hw' : flatCoupon c₀ r₀ h₀ w 0 < q (flatCoupon c₀ r₀ h₀ w 1) := hw.2.2
          by_contra hcon
          exact this ⟨hwb.1.1.trans hw'.le, le_of_not_gt hcon⟩
        have h2 : q (z 1) ≤ c₀ 0 + r₀ := (le_of_not_gt hlt).trans hz.1.2
        obtain ⟨v, hv, hv'⟩ := isPreconnected_Icc.intermediate_value₂ hz.2 hwb.2
          ((hq.mono fun v hv => hy v hv)) continuousOn_const h2 h1.le
        exact hne v hv ⟨by linarith, hv'.le⟩
    have huniq : ∀ k, ∀ z ∈ couponBox (c k) (r k) (h k), z ∈ Um → k = i := by
      intro k z hz hzU
      obtain ⟨w, hw₀, hw₁⟩ := exists_flatCoupon_eq (hpos k).1 (hpos k).2 hz
      have hk : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon (c k) (r k) (h k) p), K.label k) ∈
          (P.restrict Um).coupons := by
        refine ⟨hcoup ▸ mem_range_self k, w, ?_⟩
        show _ ∈ Um
        simp only [hUm, mem_ofPred_eq, hw₀, hw₁]
        exact hzU
      obtain ⟨h₁, h₂, h₃⟩ := flatCoupon_injective (Prod.mk.inj (hone ▸ hk :)).1
      exact hinj (by simp only [hmid, h₁, h₂, h₃, hci, hri, hhi])
    have hi' : F.coupon i s 1 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    obtain ⟨hγc, hγy, hγset, hγrib⟩ := hγ
    -- strands joined with legs
    let γ' : Fin src.length ⊕ Fin tgt.length → ℝ → Point := Sum.elim
      (fun j y => if y ≤ c₀ 1 then γ (Fin.castAdd _ j) y else L (.inl j) y)
      (fun j y => if c₀ 1 + h₀ ≤ y then γ (Fin.natAdd _ j) y else L (.inr j) y)
    refine ⟨fun k hk => ⟨src, tgt, box, rfl⟩, fun k k' hk hk' => ?_, hL, ⟨i, γ', hlab,
      hbox _ (by rw [← hci, ← hri, ← hhi]; exact hmid' i), hi', ?_, ?_, ?_, ?_⟩, hR⟩
    · obtain ⟨h₁, h₂, h₃⟩ := flatCoupon_injective (Prod.mk.inj (hone ▸ hmem k hk :)).1
      obtain ⟨h₄, h₅, h₆⟩ := flatCoupon_injective (Prod.mk.inj (hone ▸ hmem k' hk' :)).1
      exact hinj (by simp only [hmid, h₁, h₂, h₃, h₄, h₅, h₆])
    · rw [hy₀]
      have hglue : ∀ {u v w : ℝ} {f g : ℝ → Point}, ContinuousOn f (Icc u v) →
          ContinuousOn g (Icc v w) → f v = g v →
          ContinuousOn (fun y => if y ≤ v then f y else g y) (Icc u w) := by
        intro u v w f g hf hg he
        refine ((hf.congr fun y hy => if_pos hy.2).union_of_isClosed
          (hg.congr fun y hy => ?_) isClosed_Icc isClosed_Icc).mono Icc_subset_Icc_union_Icc
        rcases hy.1.lt_or_eq with hlt | rfl
        · exact if_neg hlt.not_ge
        · simp [he]
      refine ⟨fun j => ?_, fun j y hy => ?_, fun k t ht hU => ?_, fun j y hy => ?_,
        fun j y hy k t ht he => ?_⟩
      · cases j with
        | inl j =>
          refine hglue (by simpa using hγc (Fin.castAdd _ j))
            (by simpa using hL'.continuousOn (.inl j)) ?_
          rw [hb j]; exact (hLe (.inl j)).symm
        | inr j =>
          have hg := hγc (Fin.natAdd src.length j)
          have hl2 := hL'.continuousOn (.inr j)
          simp only [Fin.append_right, Sum.elim_inr] at hg hl2 ⊢
          refine ((hl2.congr fun y hy => ?_).union_of_isClosed (hg.congr fun y hy => if_pos hy.1)
            isClosed_Icc isClosed_Icc).mono Icc_subset_Icc_union_Icc
          rcases hy.2.lt_or_eq with hlt | rfl
          · exact if_neg hlt.not_ge
          · simp only [le_refl, if_true]
            rw [ht' j]; exact (hLe (.inr j)).symm
      · cases j with
        | inl j =>
          simp only [γ', Sum.elim_inl] at hy ⊢
          split_ifs with hle
          · exact hγy _ y (by simpa using ⟨hy.1, hle⟩)
          · exact hL'.height (.inl j) y ⟨(not_le.1 hle).le, hy.2⟩
        | inr j =>
          simp only [γ', Sum.elim_inr] at hy ⊢
          split_ifs with hle
          · exact hγy _ y (by simpa using ⟨hle, hy.2⟩)
          · exact hL'.height (.inr j) y ⟨hy.1, (not_le.1 hle).le⟩
      · by_cases hbk : (F.curve k s t).1 ∈ couponBox c₀ r₀ h₀
        · obtain ⟨j, y, hy, he⟩ := hL'.cover k t ht hbk
          cases j with
          | inl j =>
            simp only [Sum.elim_inl] at hy
            refine ⟨.inl j, y, by simp only [Sum.elim_inl]; exact ⟨by linarith [hy.1], hy.2⟩, ?_⟩
            simp only [γ', Sum.elim_inl]
            split_ifs with hle
            · obtain rfl : y = c₀ 1 := le_antisymm hle hy.1
              rw [he, hb j]; exact hLe (.inl j)
            · exact he
          | inr j =>
            simp only [Sum.elim_inr] at hy
            refine ⟨.inr j, y, by simp only [Sum.elim_inr]; exact ⟨hy.1, by linarith [hy.2]⟩, ?_⟩
            simp only [γ', Sum.elim_inr]
            split_ifs with hle
            · obtain rfl : y = c₀ 1 + h₀ := le_antisymm hy.2 hle
              rw [he, ht' j]; exact hLe (.inr j)
            · exact he
        · have hout' : ∀ k', (F.curve k s t).1 ∉ couponBox (c k') (r k') (h k') := fun k' hk' => by
            have := huniq k' _ hk' hU
            subst this
            exact hbk (by rwa [hci, hri, hhi] at hk')
          obtain ⟨d, hd, hproj, -⟩ := hout k t ht hout'
          have hmem' : d.framed.proj ∈ (P.restrict Um).ribbonSet :=
            ⟨d, ⟨hd, show d.framed.proj ∈ Um by rw [hproj]; exact hU⟩, rfl⟩
          rw [hγset, mem_iUnion] at hmem'
          obtain ⟨j, y, hy, he⟩ := hmem'
          rw [hproj] at he
          induction j using Fin.addCases with
          | left j =>
            simp only [Fin.append_left] at hy
            refine ⟨.inl j, y, ⟨hy.1, by simp only [Sum.elim_inl]; linarith [hy.2]⟩, ?_⟩
            simp [γ', hy.2, he]
          | right j =>
            simp only [Fin.append_right] at hy
            refine ⟨.inr j, y, ⟨by simp only [Sum.elim_inr]; linarith [hy.1], hy.2⟩, ?_⟩
            simp [γ', hy.1, he]
      · -- the strands are curves of the region
        have houter : ∀ z ∈ (P.restrict Um).ribbonSet, z ∉ couponBox c₀ r₀ h₀ →
            z ∈ Um ∧ ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = z := by
          rintro z ⟨d, ⟨hd, hdU⟩, rfl⟩ hzb
          refine ⟨hdU, honto _ ⟨d, hd, rfl⟩ fun k hk => hzb ?_⟩
          obtain rfl := huniq k _ hk hdU
          rwa [hci, hri, hhi] at hk
        cases j with
        | inl j =>
          simp only [γ', Sum.elim_inl] at hy ⊢
          have hleg : c₀ 1 ≤ y → L (.inl j) y ∈ Um ∧
              ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = L (.inl j) y := fun hle =>
            ⟨hbox _ (hL'.mem (.inl j) y ⟨hle, hy.2⟩).1, (hL'.mem (.inl j) y ⟨hle, hy.2⟩).2⟩
          split_ifs with hle
          · rcases hle.lt_or_eq with hlt | rfl
            · refine houter _ (hγset ▸ mem_iUnion.2 ⟨Fin.castAdd _ j, y, ?_, rfl⟩) fun hbx => ?_
              · simpa using ⟨hy.1, hle⟩
              · have := hbx.2.1
                rw [hγy _ y (by simpa using ⟨hy.1, hle⟩)] at this
                linarith
            · rw [hb j, ← show L (.inl j) (c₀ 1) = _ from hLe (.inl j)]
              exact hleg le_rfl
          · exact hleg (not_le.1 hle).le
        | inr j =>
          simp only [γ', Sum.elim_inr] at hy ⊢
          have hleg : y ≤ c₀ 1 + h₀ → L (.inr j) y ∈ Um ∧
              ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, (F.curve q s t).1 = L (.inr j) y := fun hle =>
            ⟨hbox _ (hL'.mem (.inr j) y ⟨hy.1, hle⟩).1, (hL'.mem (.inr j) y ⟨hy.1, hle⟩).2⟩
          split_ifs with hle
          · rcases hle.lt_or_eq with hlt | rfl
            · refine houter _ (hγset ▸ mem_iUnion.2 ⟨Fin.natAdd _ j, y, ?_, rfl⟩) fun hbx => ?_
              · simpa using ⟨hle, hy.2⟩
              · have := hbx.2.2
                rw [hγy _ y (by simpa using ⟨hle, hy.2⟩)] at this
                linarith
            · rw [ht' j, ← show L (.inr j) (c₀ 1 + h₀) = _ from hLe (.inr j)]
              exact hleg le_rfl
          · exact hleg (not_le.1 hle).le
      · -- colours and directions
        have houter : ∀ (m : Fin (src.length + tgt.length)) (z : Point),
            γ m y = z → z ∉ couponBox c₀ r₀ h₀ → z ∈ Um → (F.curve k s t).1 = z →
            y ∈ Ioo (Fin.append (fun _ => a) (fun _ => c₀ 1 + h₀) m)
              (Fin.append (fun _ => c₀ 1) (fun _ => b) m) →
            Sum.elim K.loopColour K.edgeColour k = (Fin.append src.get tgt.get m).1 ∧
              bif (Fin.append src.get tgt.get m).2 then 0 < F.velocity k s t 1
              else F.velocity k s t 1 < 0 := by
          intro m z hz hzb hzU he' hym
          obtain ⟨d, hd, hproj, hcol, hp', hn'⟩ := hout k t ht fun k' hk' => by
            rw [he'] at hk'
            obtain rfl := huniq k' _ hk' hzU
            exact hzb (by rwa [hci, hri, hhi] at hk')
          obtain ⟨hk₁, hdir⟩ := (hγrib d ⟨hd, show d.framed.proj ∈ Um by
            rw [hproj, he']; exact hzU⟩).2 m y hym (hproj.trans (he'.trans hz.symm))
          refine ⟨hcol ▸ hk₁, ?_⟩
          cases hbool : (Fin.append src.get tgt.get m).2 <;> rw [hbool] at hdir <;>
            simp only [cond_true, cond_false] at hdir ⊢
          · exact hn'.1 hdir
          · exact hp'.1 hdir
        have hmemU : γ' j y ∈ (P.restrict Um).ribbonSet → γ' j y ∈ Um := by
          rintro ⟨d, ⟨-, hdU⟩, hde⟩
          exact (show d.framed.proj = γ' j y from hde) ▸ hdU
        cases j with
        | inl j =>
          simp only [γ', Sum.elim_inl] at hy he hmemU ⊢
          split_ifs at he hmemU with hle
          · rcases hle.lt_or_eq with hlt | rfl
            · have hyI : y ∈ Icc a (c₀ 1) := ⟨hy.1.le, hle⟩
              have hnb : γ (Fin.castAdd _ j) y ∉ couponBox c₀ r₀ h₀ := fun hbx => by
                have := hbx.2.1
                rw [hγy _ y (by simpa using hyI)] at this
                linarith
              have := houter (Fin.castAdd _ j) _ rfl hnb
                (hmemU (hγset ▸ mem_iUnion.2 ⟨_, y, by simpa using hyI, rfl⟩)) he
                (by simpa using ⟨hy.1, hlt⟩)
              simpa using this
            · exact hport (.inl j) k t ht (he.trans (hb j))
          · exact hL'.along (.inl j) y ⟨not_le.1 hle, hy.2⟩ k t ht he
        | inr j =>
          simp only [γ', Sum.elim_inr] at hy he hmemU ⊢
          split_ifs at he hmemU with hle
          · rcases hle.lt_or_eq with hlt | rfl
            · have hyI : y ∈ Icc (c₀ 1 + h₀) b := ⟨hle, hy.2.le⟩
              have hnb : γ (Fin.natAdd _ j) y ∉ couponBox c₀ r₀ h₀ := fun hbx => by
                have := hbx.2.2
                rw [hγy _ y (by simpa using hyI)] at this
                linarith
              have := houter (Fin.natAdd _ j) _ rfl hnb
                (hmemU (hγset ▸ mem_iUnion.2 ⟨_, y, by simpa using hyI, rfl⟩)) he
                (by simpa using ⟨hlt, hy.2⟩)
              simpa using this
            · exact hport (.inr j) k t ht (he.trans (ht' j))
          · exact hL'.along (.inr j) y ⟨hy.1, not_le.1 hle⟩ k t ht he
    · rintro (j | j)
      · simp only [γ', Sum.elim_inl, hy₀]
        rw [if_neg (by linarith), hLm, hm₀]
      · simp only [γ', Sum.elim_inr, hy₀]
        rw [if_neg (by linarith), hLm, hm₀]
    · intro j j' hjj y hy
      simp only [γ', Sum.elim_inl]
      split_ifs with hle
      · exact hob j j' hjj y ⟨hy.1, hle⟩
      · exact hlb j j' hjj y ⟨(not_le.1 hle).le, hy₀ ▸ hy.2⟩
    · intro j j' hjj y hy
      simp only [γ', Sum.elim_inr]
      split_ifs with hle
      · exact hot j j' hjj y ⟨hle, hy.2⟩
      · exact hlt j j' hjj y ⟨hy₀ ▸ hy.1, (not_le.1 hle).le⟩

/-- A drawing gives the word of slices to a family that shows it. -/
theorem Shows.isDrawnWord {P : SpacePicture κ Coupon} (hP : F.Shows s P)
    (hinj : Function.Injective fun i => F.coupon i s) :
    ∀ {w : List (SlicedTangle.Slice κ Coupon)} {l : List (TangleEnd κ)} {a b : ℝ},
      IsWordPicture P w l a b → F.IsDrawnWord s w l a b
  | [], l, a, b, hw => by
    obtain ⟨-, c, r, h, hcoup, hpos, hmid, -, hout, honto⟩ := hP
    obtain ⟨he, γ, hγ, ho⟩ := hw
    have hbox : ∀ i, ∀ z ∈ couponBox (c i) (r i) (h i), z 1 ∉ Icc a b := fun i z hz hy => by
      obtain ⟨w, -, hw₁⟩ := exists_flatCoupon_eq (hpos i).1 (hpos i).2 hz
      have hcm : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon (c i) (r i) (h i) p), K.label i) ∈
          (P.restrict {z | z 1 ∈ Icc a b}).coupons :=
        ⟨hcoup ▸ mem_range_self i, w, show _ ∈ Icc a b from hw₁.symm ▸ hy⟩
      rw [he] at hcm
      exact hcm
    refine ⟨⟨γ, isLayer_of_isStrands hout honto hbox hγ, ho⟩, fun i hy => hbox i _ ?_ hy⟩
    exact hmid i ▸ flatCoupon_mem_couponBox (hpos i).1 (hpos i).2 (by norm_num [Prod.le_def])
  | _ :: _, _, _, _, hw => by
    obtain ⟨c, hc, hx, hrest⟩ := hw
    exact ⟨c, hc, hP.isDrawnSlice hinj hx, hP.isDrawnWord hinj hrest⟩

end Canon.Skein.RibbonLevel.Strands.Family

end

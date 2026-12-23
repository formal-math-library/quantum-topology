import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# The crossings of a drawing

The crossings of a drawing of a sliced diagram are the only pairs of its points over one point of
the plane. Near each of them the upper strand changes sides with the lower one, and the weights
of the two strands, multiplied with the sign of the crossing, add up to the exponent of the
diagram.

## Main statements

* `Canon.Skein.RibbonLinking.exists_crossings`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The weight of an end: the degree of its colour, negative for an end pointing down. -/
def endWeight (deg : κ → ℤ) (a : TangleEnd κ) : ℤ := bif a.2 then deg a.1 else -deg a.1

/-- The exponent of a slice: at a crossing the product of the weights with the sign of the
crossing. -/
def sliceExponent (deg : κ → ℤ) (x : SlicedTangle.Slice κ Coupon) : ℤ :=
  match x.gen with
  | .crossing a b o => (bif o then 1 else -1) * (endWeight deg a * endWeight deg b)
  | _ => 0

/-- A decorated point under, one over, and whether the upper comes from the lower left. -/
structure CrossingPoint (κ : Type u) where
  /-- The lower point. -/
  under : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))
  /-- The upper point. -/
  over : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))
  /-- The upper strand comes from the lower left. -/
  fromLeft : Bool

/-- The weight of a ribbon point: the degree of its colour, negative where it runs down. -/
def pointWeight (deg : κ → ℤ) (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : ℤ :=
  (if 0 < coord 1 d.direction then 1 else -1) * deg d.colour

/-- The two ribbons through the crossing change sides there. -/
structure IsCrossingAt (P : SpacePicture κ Coupon) (a b : ℝ) (k : CrossingPoint κ) : Prop where
  under_mem : k.under ∈ P.ribbons
  over_mem : k.over ∈ P.ribbons
  height : k.under.framed.proj 1 ∈ Ioo a b
  shadow : k.over.framed.proj 0 = k.under.framed.proj 0 ∧
    k.over.framed.proj 1 = k.under.framed.proj 1
  depth : k.under.framed.proj 2 < k.over.framed.proj 2
  rising : coord 1 k.under.direction ≠ 0 ∧ coord 1 k.over.direction ≠ 0
  off_coupons : ∀ e ∈ P.coupons, k.under.framed.proj ∉ range e.1 ∧ k.over.framed.proj ∉ range e.1
  sides : ∃ ρ > 0, ∀ p ∈ P.points, ∀ q ∈ P.points, dist p k.under.framed.proj < ρ →
    dist q k.over.framed.proj < ρ → p 1 = q 1 →
      (p 1 < k.under.framed.proj 1 → bif k.fromLeft then q 0 < p 0 else p 0 < q 0) ∧
      (k.under.framed.proj 1 < p 1 → bif k.fromLeft then p 0 < q 0 else q 0 < p 0)

variable {P : SpacePicture κ Coupon}

/-- A point of a picture in a region is a point of the picture cut down to the region. -/
lemma mem_points_restrict {U : Set (EuclideanSpace ℝ (Fin 3))} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ P.points) (hU : z ∈ U) : z ∈ (P.restrict U).points := by
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · exact .inl ⟨d, ⟨hd, hU⟩, rfl⟩
  · obtain ⟨c, hc, q, rfl⟩ := mem_iUnion₂.1 hz
    exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, q, hU⟩, q, rfl⟩)

/-- In a picture without coupons whose ribbons are strands, a point is on a strand at its
height. -/
lemma exists_strand_eq {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : P.coupons = ∅) (h : IsStrands P e lo hi γ)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ P.points) :
    ∃ i, z 1 ∈ Icc (lo i) (hi i) ∧ γ i (z 1) = z := by
  rcases hz with hz | hz
  · rw [h.2.2.1] at hz
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
    rw [h.2.1 i y hy]
    exact ⟨i, hy, rfl⟩
  · simp [hc] at hz

/-- Vertical strands have no two points over one point of the plane. -/
lemma eq_of_isVertical {s : List (TangleEnd κ)} {a b : ℝ} (h : IsVertical P s a b)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P.points) (hq : q ∈ P.points) (h0 : p 0 = q 0)
    (h1 : p 1 = q 1) : p = q := by
  obtain ⟨hc, γ, hs, hord⟩ := h
  obtain ⟨i, hi, ei⟩ := exists_strand_eq hc hs hp
  obtain ⟨j, -, ej⟩ := exists_strand_eq hc hs hq
  have h0' : γ i (p 1) 0 = γ j (p 1) 0 := by rw [ei, h1, ej, h0]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h0' (hord i j hij _ hi).ne
  · rw [← ei, ← ej, h1]
  · exact absurd h0' (hord j i hij _ hi).ne'

/-- Elementary tangles other than crossings have no two points over one point of the plane. -/
lemma eq_of_isElementary {g : SlicedTangle.Generator κ Coupon} {a b : ℝ}
    (h : IsElementary P a b g) (hg : ∀ x y o, g ≠ .crossing x y o)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P.points) (hq : q ∈ P.points) (h0 : p 0 = q 0)
    (h1 : p 1 = q 1) : p = q := by
  cases g with
  | crossing x y o => exact absurd rfl (hg x y o)
  | cup x =>
    obtain ⟨hc, γ, m, -, hs, hm, hord⟩ := h
    obtain ⟨i, hi, ei⟩ := exists_strand_eq hc hs hp
    obtain ⟨j, -, ej⟩ := exists_strand_eq hc hs hq
    rcases hi.1.eq_or_lt with e | hlt
    · rw [← e] at ei
      rw [← h1, ← e] at ej
      rw [← ei, ← ej]
      fin_cases i <;> fin_cases j <;> simp [hm]
    · have h0' : γ i (p 1) 0 = γ j (p 1) 0 := by rw [ei, h1, ej, h0]
      have := hord _ ⟨hlt, hi.2⟩
      rw [← ei, ← ej, ← h1]
      fin_cases i <;> fin_cases j <;> simp at h0' ⊢ <;> exact absurd h0' (by linarith)
  | cap x =>
    obtain ⟨hc, γ, m, -, hs, hm, hord⟩ := h
    obtain ⟨i, hi, ei⟩ := exists_strand_eq hc hs hp
    obtain ⟨j, -, ej⟩ := exists_strand_eq hc hs hq
    rcases hi.2.eq_or_lt with e | hlt
    · rw [e] at ei
      rw [← h1, e] at ej
      rw [← ei, ← ej]
      fin_cases i <;> fin_cases j <;> simp [hm]
    · have h0' : γ i (p 1) 0 = γ j (p 1) 0 := by rw [ei, h1, ej, h0]
      have := hord _ ⟨hi.1, hlt⟩
      rw [← ei, ← ej, ← h1]
      fin_cases i <;> fin_cases j <;> simp at h0' ⊢ <;> exact absurd h0' (by linarith)
  | @coupon s t box =>
    obtain ⟨c, r, k, γ, hr, hk, -, -, hc, hs, hl, hu, hordl, hordu⟩ := h
    let l : CouponLabel κ Coupon := ⟨s, t, box⟩
    -- a point is on the square or on a strand, and at the square's edge on both
    have key : ∀ z ∈ P.points, (∃ w : ℝ × ℝ, z = flatCoupon c r k w ∧ w.2 ∈ Icc (0 : ℝ) 1) ∨
        (∃ i, z 1 < c 1 ∧ z 1 ∈ Icc a (c 1) ∧ γ (Fin.castAdd _ i) (z 1) = z) ∨
        ∃ j, c 1 + k < z 1 ∧ z 1 ∈ Icc (c 1 + k) b ∧ γ (Fin.natAdd _ j) (z 1) = z := by
      rintro z (hz | hz)
      · rw [hs.2.2.1] at hz
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
        rw [hs.2.1 i y hy]
        refine Fin.addCases (fun i hy => ?_) (fun j hy => ?_) i hy
        · simp only [Fin.append_left] at hy
          rcases hy.2.eq_or_lt with rfl | hlt
          · exact .inl ⟨_, hl i, by simp [CouponLabel.portPoint]⟩
          · exact .inr (.inl ⟨i, hlt, hy, rfl⟩)
        · simp only [Fin.append_right] at hy
          rcases hy.1.eq_or_lt with rfl | hlt
          · exact .inl ⟨_, hu j, by simp [CouponLabel.portPoint]⟩
          · exact .inr (.inr ⟨j, hlt, hy, rfl⟩)
      · obtain ⟨_, hc', w, rfl⟩ := mem_iUnion₂.1 hz
        rw [hc] at hc'
        obtain rfl := hc'
        exact .inl ⟨w.1, rfl, w.2.1.2, w.2.2.2⟩
    have hsq : ∀ w : ℝ × ℝ, w.2 ∈ Icc (0 : ℝ) 1 →
        flatCoupon c r k w 1 ∈ Icc (c 1) (c 1 + k) := fun w hw => by
      simp [flatCoupon]
      constructor <;> nlinarith [hw.1, hw.2]
    rcases key p hp with ⟨w, rfl, hw⟩ | ⟨i, hlt, hi, ei⟩ | ⟨i, hlt, hi, ei⟩ <;>
      rcases key q hq with ⟨w', rfl, hw'⟩ | ⟨j, hlt', hj, ej⟩ | ⟨j, hlt', hj, ej⟩
    · simp [flatCoupon] at h0 h1
      rw [show w = w' from Prod.ext (h0.resolve_right hr.ne') (h1.resolve_right hk.ne')]
    · exact absurd h1 (hlt'.trans_le (hsq w hw).1).ne'
    · exact absurd h1 ((hsq w hw).2.trans_lt hlt').ne
    · exact absurd h1 (hlt.trans_le (hsq w' hw').1).ne
    · have h0' : γ (Fin.castAdd _ i) (p 1) 0 = γ (Fin.castAdd _ j) (p 1) 0 := by
        rw [ei, h1, ej, h0]
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact absurd h0' (hordl i j hij _ hi).ne
      · rw [← ei, ← ej, h1]
      · exact absurd h0' (hordl j i hij _ hi).ne'
    · exact absurd h1 (hlt.trans (lt_add_of_pos_right _ hk) |>.trans hlt').ne
    · exact absurd h1 ((hsq w' hw').2.trans_lt hlt).ne'
    · exact absurd h1 ((hlt'.trans (lt_add_of_pos_right _ hk)).trans hlt).ne'
    · have h0' : γ (Fin.natAdd _ i) (p 1) 0 = γ (Fin.natAdd _ j) (p 1) 0 := by
        rw [ei, h1, ej, h0]
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact absurd h0' (hordu i j hij _ hi).ne
      · rw [← ei, ← ej, h1]
      · exact absurd h0' (hordu j i hij _ hi).ne'

/-- A crossing of a lower part of a word is one of the word. -/
lemma IsCrossingAt.mono {a b a' b' : ℝ} {k : CrossingPoint κ} (h : IsCrossingAt P a b k)
    (ha : a' ≤ a) (hb : b ≤ b') : IsCrossingAt P a' b' k :=
  { h with height := ⟨ha.trans_lt h.height.1, h.height.2.trans_le hb⟩ }

/-- The regions left of the walls, between them and right of them contain every point of a slab
that is on neither wall, and two points over one point of the plane lie in the same. -/
lemma eq_or_mem_middle {x : SlicedTangle.Slice κ Coupon} {a c : ℝ} {p q : ℝ → ℝ}
    (hpq : ∀ z ∈ P.points, z 1 ∈ Icc a c → z 0 ≠ p (z 1) ∧ z 0 ≠ q (z 1))
    (hl : IsVertical (P.restrict {z | z 1 ∈ Icc a c ∧ z 0 < p (z 1)}) x.left a c)
    (hr : IsVertical (P.restrict {z | z 1 ∈ Icc a c ∧ q (z 1) < z 0}) x.right a c)
    {z z' : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ P.points) (hz' : z' ∈ P.points)
    (hy : z 1 ∈ Icc a c) (h0 : z 0 = z' 0) (h1 : z 1 = z' 1) :
    z = z' ∨ (z ∈ (P.restrict {w | w 1 ∈ Icc a c ∧ p (w 1) < w 0 ∧ w 0 < q (w 1)}).points ∧
      z' ∈ (P.restrict {w | w 1 ∈ Icc a c ∧ p (w 1) < w 0 ∧ w 0 < q (w 1)}).points) := by
  obtain ⟨hp', hq'⟩ := hpq z hz hy
  rcases lt_or_gt_of_ne hp' with h | h
  · exact .inl (eq_of_isVertical hl (mem_points_restrict hz ⟨hy, h⟩)
      (mem_points_restrict hz' ⟨h1 ▸ hy, by rw [← h0, ← h1]; exact h⟩) h0 h1)
  rcases lt_or_gt_of_ne hq' with h' | h'
  · exact .inr ⟨mem_points_restrict hz ⟨hy, h, h'⟩,
      mem_points_restrict hz' ⟨h1 ▸ hy, by rw [← h0, ← h1]; exact ⟨h, h'⟩⟩⟩
  · exact .inl (eq_of_isVertical hr (mem_points_restrict hz ⟨hy, h'⟩)
      (mem_points_restrict hz' ⟨h1 ▸ hy, by rw [← h0, ← h1]; exact h'⟩) h0 h1)

/-- The crossings of one slice. -/
lemma exists_crossings_slice (deg : κ → ℤ) {x : SlicedTangle.Slice κ Coupon} {a c : ℝ}
    (h : IsSlice P x a c) :
    ∃ K : List (CrossingPoint κ), (∀ k ∈ K, IsCrossingAt P a c k) ∧
      K.Pairwise (fun k k' => k.under.framed.proj 1 ≠ k'.under.framed.proj 1) ∧
      (∀ p ∈ P.points, ∀ q ∈ P.points, p 1 ∈ Icc a c → p 0 = q 0 → p 1 = q 1 → p 2 < q 2 →
        ∃ k ∈ K, p = k.under.framed.proj ∧ q = k.over.framed.proj) ∧
      (K.map fun k => (bif k.fromLeft then 1 else -1) *
        (pointWeight deg k.under * pointWeight deg k.over)).sum = sliceExponent deg x := by
  obtain ⟨pw, qw, hcp, hcq, -, hwall, hl, he, hr⟩ := h
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {w | w 1 ∈ Icc a c ∧ pw (w 1) < w 0 ∧ w 0 < qw (w 1)}
  obtain ⟨xl, g, xr⟩ := x
  by_cases hg : ∀ x y o, g ≠ .crossing x y o
  · refine ⟨[], by simp, List.Pairwise.nil, fun p hp q hq hy h0 h1 h2 => ?_, ?_⟩
    · rcases eq_or_mem_middle hwall hl hr hp hq hy h0 h1 with rfl | ⟨hp', hq'⟩
      · exact absurd h2 (lt_irrefl _)
      · rw [eq_of_isElementary he hg hp' hq' h0 h1] at h2
        exact absurd h2 (lt_irrefl _)
    · cases g with
      | crossing x y o => exact absurd rfl (hg x y o)
      | _ => rfl
  push Not at hg
  obtain ⟨ex, ey, o, rfl⟩ := hg
  obtain ⟨hc, γ, m, hm, hs, hbelow, habove, hmeet, hover⟩ := he
  -- the lower strand `u` and the upper one `v`
  obtain ⟨u, v, huv, hsign⟩ : ∃ u v : Fin 2, γ u m 2 < γ v m 2 ∧
      ((u = 1 ∧ v = 0 ∧ o = true) ∨ (u = 0 ∧ v = 1 ∧ o = false)) := by
    cases o
    exacts [⟨0, 1, hover, .inr ⟨rfl, rfl, rfl⟩⟩, ⟨1, 0, hover, .inl ⟨rfl, rfl, rfl⟩⟩]
  have hmI : m ∈ Icc a c := Ioo_subset_Icc_self hm
  have hsame : γ u m 0 = γ v m 0 := by
    rcases hsign with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    exacts [hmeet.symm, hmeet]
  have hmem : ∀ i, γ i m ∈ U ∧ ∃ d ∈ P.ribbons, d.framed.proj = γ i m ∧
      d.colour = (![ex, ey] i).1 ∧
      bif (![ex, ey] i).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0 := by
    intro i
    have hin : γ i m ∈ (P.restrict U).ribbonSet := by
      rw [hs.2.2.1]
      exact mem_iUnion.2 ⟨i, m, hmI, rfl⟩
    obtain ⟨d, ⟨hd, hdU⟩, hde⟩ := hin
    have hde' : d.framed.proj = γ i m := hde
    exact ⟨hde' ▸ hdU, d, hd, hde', (hs.2.2.2 d ⟨hd, hdU⟩).2 i m hm hde'⟩
  obtain ⟨huU, du, hdu, edu, cu, su⟩ := hmem u
  obtain ⟨hvU, dv, hdv, edv, cv, sv⟩ := hmem v
  have hne : ∀ (i : Fin 2) (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      (bif (![ex, ey] i).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0) →
        coord 1 d.direction ≠ 0 := fun i d h e => by
    cases hb : (![ex, ey] i).2 <;> rw [hb, e] at h <;> exact lt_irrefl _ h
  have hweight : ∀ (i : Fin 2) (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      d.colour = (![ex, ey] i).1 →
      (bif (![ex, ey] i).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0) →
        pointWeight deg d = endWeight deg (![ex, ey] i) := fun i d hd h => by
    cases hb : (![ex, ey] i).2 <;> simp only [hb, cond_true, cond_false] at h
    · simp [pointWeight, endWeight, hb, hd, not_lt.2 h.le]
    · simp [pointWeight, endWeight, hb, hd, h]
  -- near the crossing the two strands are separated and change sides
  have hsides : ∃ ρ > 0, ∀ p ∈ P.points, ∀ q ∈ P.points, dist p (γ u m) < ρ →
      dist q (γ v m) < ρ → p 1 = q 1 →
      (p 1 < m → bif o then q 0 < p 0 else p 0 < q 0) ∧
      (m < p 1 → bif o then p 0 < q 0 else q 0 < p 0) := by
    set D := dist (γ u m) (γ v m)
    have hD : 0 < D := dist_pos.2 fun e => huv.ne (congrArg (· 2) e)
    have hnhds : ∀ i, ∀ᶠ z in 𝓝 (γ i m), z 1 ∈ Ioo a c ∧ pw (z 1) < z 0 ∧ z 0 < qw (z 1) := by
      intro i
      have h1 : γ i m 1 = m := hs.2.1 i m hmI
      obtain ⟨-, hpi, hqi⟩ := (hmem i).1
      have hc0 : ∀ j : Fin 3, ContinuousAt (fun z : EuclideanSpace ℝ (Fin 3) => z j) (γ i m) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt
      have hp : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 3) => pw (z 1)) (γ i m) :=
        ((hcp.continuousAt (Icc_mem_nhds hm.1 hm.2)).comp_of_eq (hc0 1) h1)
      have hq : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 3) => qw (z 1)) (γ i m) :=
        ((hcq.continuousAt (Icc_mem_nhds hm.1 hm.2)).comp_of_eq (hc0 1) h1)
      exact ((hc0 1).eventually_mem (by rw [h1]; exact Ioo_mem_nhds hm.1 hm.2)).and
        ((hp.eventually_lt (hc0 0) hpi).and ((hc0 0).eventually_lt hq hqi))
    have hclose : ∀ i, ∀ᶠ y in 𝓝 m, dist (γ i y) (γ i m) < D / 3 := fun i =>
      ((hs.1 i).continuousAt (Icc_mem_nhds hm.1 hm.2)).eventually
        (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨ρ₁, hρ₁, h₁⟩ := Metric.eventually_nhds_iff.1
      ((hclose u).and (hclose v))
    obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.eventually_nhds_iff.1 (hnhds u)
    obtain ⟨ρ₃, hρ₃, h₃⟩ := Metric.eventually_nhds_iff.1 (hnhds v)
    refine ⟨min (min ρ₁ ρ₂) (min ρ₃ (D / 3)), by positivity, fun p hp q hq hdp hdq hpq => ?_⟩
    simp only [lt_min_iff] at hdp hdq
    have onStrand : ∀ (i j : Fin 2), (∀ k, k = i ∨ k = j) → D = dist (γ i m) (γ j m) →
        ∀ z ∈ P.points, z ∈ U → dist (z 1) m < ρ₁ → dist z (γ i m) < D / 3 → γ i (z 1) = z := by
      intro i j hij hDij z hz hzU hzm hzd
      obtain ⟨k, -, ek⟩ := exists_strand_eq hc hs (mem_points_restrict hz hzU)
      rcases hij k with rfl | rfl
      · exact ek
      · exfalso
        have hk : dist z (γ k m) < D / 3 := by
          obtain ⟨hu', hv'⟩ := h₁ hzm
          rcases hsign with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> fin_cases k <;>
            first
              | (rw [← ek]; exact hu')
              | (rw [← ek]; exact hv')
        linarith [dist_triangle_left (γ i m) (γ k m) z]
    have hcoord : ∀ (z w : EuclideanSpace ℝ (Fin 3)), dist (z 1) (w 1) ≤ dist z w :=
      fun z w => PiLp.dist_apply_le z w 1
    obtain ⟨hp1, hpU⟩ := h₂ hdp.1.2
    obtain ⟨hq1, hqU⟩ := h₃ hdq.2.1
    have hmu : dist (p 1) m < ρ₁ := by
      have := (hcoord p (γ u m)).trans_lt hdp.1.1
      rwa [hs.2.1 u m hmI] at this
    have ep : γ u (p 1) = p := onStrand u v (by
      intro k; rcases hsign with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> fin_cases k <;> simp) rfl p hp
      ⟨Ioo_subset_Icc_self hp1, hpU⟩ hmu hdp.2.2
    have eq : γ v (p 1) = q := by
      rw [hpq]
      exact onStrand v u (by
        intro k; rcases hsign with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> fin_cases k <;> simp)
        (dist_comm _ _) q hq ⟨Ioo_subset_Icc_self hq1, hqU⟩ (hpq ▸ hmu) hdq.2.2
    constructor <;> intro hy
    · have := hbelow _ ⟨hp1.1.le, hy⟩
      rcases hsign with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simpa [ep, eq] using this
    · have := habove _ ⟨hy, hp1.2.le⟩
      rcases hsign with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simpa [ep, eq] using this
  refine ⟨[⟨du, dv, o⟩], ?_, List.pairwise_singleton _ _, fun p hp q hq hy h0 h1 h2 => ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    obtain ⟨ρ, hρ, hρ'⟩ := hsides
    have h1 : du.framed.proj 1 = m := by rw [edu]; exact hs.2.1 u m hmI
    refine ⟨hdu, hdv, by rw [h1]; exact hm, ?_, ?_, ⟨hne u du su, hne v dv sv⟩,
      fun e he' => ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩, ρ, hρ, ?_⟩
    · rw [edu, edv]
      exact ⟨hsame.symm, (hs.2.1 v m hmI).trans (hs.2.1 u m hmI).symm⟩
    · rw [edu, edv]; exact huv
    · exact hc.le (show e ∈ (P.restrict U).coupons from ⟨he', w, by rw [hw, edu]; exact huU⟩)
    · exact hc.le (show e ∈ (P.restrict U).coupons from ⟨he', w, by rw [hw, edv]; exact hvU⟩)
    · simpa only [h1, edu, edv, hs.2.1 u m hmI] using hρ'
  · refine ⟨⟨du, dv, o⟩, by simp, ?_⟩
    rcases eq_or_mem_middle hwall hl hr hp hq hy h0 h1 with rfl | ⟨hp', hq'⟩
    · exact absurd h2 (lt_irrefl _)
    obtain ⟨i, hi, ei⟩ := exists_strand_eq hc hs hp'
    obtain ⟨j, -, ej⟩ := exists_strand_eq hc hs hq'
    rw [← h1] at ej
    have hij : γ i (p 1) 0 = γ j (p 1) 0 := by rw [ei, ej, h0]
    have hpm : p 1 = m := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have := hbelow _ ⟨hi.1, hlt⟩
        fin_cases i <;> fin_cases j <;> simp at hij ei ej <;>
          first | linarith | (rw [ei] at ej; subst ej; exact lt_irrefl _ h2)
      · have := habove _ ⟨hlt, hi.2⟩
        fin_cases i <;> fin_cases j <;> simp at hij ei ej <;>
          first | linarith | (rw [ei] at ej; subst ej; exact lt_irrefl _ h2)
    rw [hpm] at ei ej
    rw [edu, edv]
    rw [← ei, ← ej] at h2 ⊢
    rcases hsign with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> fin_cases i <;> fin_cases j <;>
      simp at h2 ⊢ <;> linarith
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sliceExponent,
      hweight u du cu su, hweight v dv cv sv]
    rcases hsign with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [mul_comm]

/-- A word picture has finitely many crossings, these are all pairs of points over one point of
the plane, and their signs times weights add up to the exponents of the slices. -/
theorem exists_crossings (deg : κ → ℤ) {P : SpacePicture κ Coupon}
    {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ}
    (h : IsWordPicture P w s a b) :
    ∃ K : List (CrossingPoint κ), (∀ k ∈ K, IsCrossingAt P a b k) ∧
      K.Pairwise (fun k k' => k.under.framed.proj 1 ≠ k'.under.framed.proj 1) ∧
      (∀ p ∈ P.points, ∀ q ∈ P.points, p 1 ∈ Icc a b → p 0 = q 0 → p 1 = q 1 → p 2 < q 2 →
        ∃ k ∈ K, p = k.under.framed.proj ∧ q = k.over.framed.proj) ∧
      (K.map fun k => (bif k.fromLeft then 1 else -1) *
        (pointWeight deg k.under * pointWeight deg k.over)).sum =
        (w.map (sliceExponent deg)).sum := by
  induction w generalizing s a with
  | nil =>
    refine ⟨[], by simp, List.Pairwise.nil, fun p hp q hq hy h0 h1 h2 => ?_, by simp⟩
    rw [eq_of_isVertical h (mem_points_restrict hp hy) (mem_points_restrict hq (h1 ▸ hy :)) h0 h1]
      at h2
    exact absurd h2 (lt_irrefl _)
  | cons x w ih =>
    obtain ⟨c, hc, hx, hw⟩ := h
    obtain ⟨K, hK, hKp, hKall, hKsum⟩ := exists_crossings_slice deg hx
    obtain ⟨L, hL, hLp, hLall, hLsum⟩ := ih hw
    refine ⟨K ++ L, fun k hk => ?_, List.pairwise_append.2 ⟨hKp, hLp, fun k hk l hl => ?_⟩,
      fun p hp q hq hy h0 h1 h2 => ?_, by simp [hKsum, hLsum]⟩
    · rcases List.mem_append.1 hk with hk | hk
      exacts [(hK k hk).mono le_rfl hc.2.le, (hL k hk).mono hc.1.le le_rfl]
    · exact ((hK k hk).height.2.trans (hL l hl).height.1).ne
    · rcases le_total (p 1) c with hle | hle
      · obtain ⟨k, hk, e⟩ := hKall p hp q hq ⟨hy.1, hle⟩ h0 h1 h2
        exact ⟨k, List.mem_append_left _ hk, e⟩
      · obtain ⟨k, hk, e⟩ := hLall p hp q hq ⟨hle, hy.2⟩ h0 h1 h2
        exact ⟨k, List.mem_append_right _ hk, e⟩

end Canon.Skein.RibbonLinking

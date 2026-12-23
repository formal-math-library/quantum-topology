import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CouponStrips
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LabelledStrands
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StripSegments
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedLayouts

/-!
# The sides of a tracked strip

In a layout that tracks the strip at a coupon the segments beside the coupon keep to their sides
and their order, so the strip is open, and where legs go through the vertices are dense.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsTracked.isOpenBy`
* `Canon.Skein.RibbonLevel.Layout.IsTracked.dense_below`,
  `Canon.Skein.RibbonLevel.Layout.IsTracked.dense_above`
-/

noncomputable section

open Set Real Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L L' : Layout S} {c : Fin S.numCoupons} {Z : CouponStrip (S.label c)} {r g ρ μ : ℝ}
  {name : Fin S.numSegments → Option Z.Strand}

variable (hZ : Z.IsScale r g ρ μ) (hT : L'.IsTracked c Z r ρ μ name)
  (short : ∀ k, |L'.dir k 1| < g)

include hZ hT in
/-- The heights of the band lie in that of the strip. -/
private theorem IsTracked.mem_band {y : ℝ} (hy : |y - L'.height (.inr c)| ≤ r + g) :
    y ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) := by
  have h1 : |L'.coupon c 1 - Z.centre 1| ≤ dist (L'.coupon c) Z.centre := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (L'.coupon c - Z.centre) 1
  obtain ⟨a, b⟩ := abs_le.1 hy
  obtain ⟨a', b'⟩ := abs_le.1 h1
  have := hT.dist_centre
  have := hZ.add_lt
  have := hZ.gap_pos
  have := hZ.error_pos
  simp only [height, Sum.elim_inr] at a b
  constructor <;> linarith

include short in
/-- A node of a segment is less than the mesh away from a height that the segment reaches. -/
theorem abs_node_sub_lt {k : Fin S.numSegments} {s : ℝ} (hk : L'.Reaches k s) (b : Bool) :
    |L'.pos (S.node k b) 1 - s| < g := by
  obtain ⟨h₀, h₁⟩ := (L'.reaches_iff hk.2).1 hk
  obtain ⟨a, a'⟩ := abs_lt.1 (short k)
  rw [dir_apply_one] at a a'
  rcases L'.nodes_cases k hk.2 with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] at a a' <;> cases b <;>
    simp only [e₀, e₁] <;> rw [abs_lt] <;> constructor <;> linarith

/-- A place of a segment is the combination of its nodes at the parameter of the height. -/
theorem levelPoint_fst_combo (k : Fin S.numSegments) (s s' : ℝ) (z : ℝ × ℝ) :
    (L.levelPoint k s s').1 - z =
      (1 - L.paramAt k s) • (planeCoords (L.pos (S.node k false)) - z) +
        L.paramAt k s • (planeCoords (L.pos (S.node k true)) - z) := by
  simp only [levelPoint, point, dir, planeCoords_add, planeCoords_smul, planeCoords_sub]
  module

include hZ hT short

/-- A segment on a strand beside the coupon is within twice the error of it. -/
private theorem IsTracked.abs_other_sub_lt {k : Fin S.numSegments} {s : ℝ}
    (hs : |s - L'.height (.inr c)| < r) (hk : L'.Reaches k s) {i : Fin Z.num}
    (hn : name k = some (.inl i)) (s' : ℝ) :
    |(L'.levelPoint k s s').1.1 - Z.other i s 0| < 2 * ρ := by
  have node : ∀ b, |L'.pos (S.node k b) 0 - Z.other i s 0| < 2 * ρ := fun b => by
    obtain ⟨hm, hb⟩ := hT.near_other k s hs hk i hn b
    have h := hZ.other_slow i s (hT.mem_band hZ (by linarith [hZ.gap_pos])) _ hm
      (by linarith [abs_node_sub_lt short hk b, hZ.error_pos])
    linarith [abs_sub_le (L'.pos (S.node k b) 0) (Z.other i (L'.pos (S.node k b) 1) 0)
      (Z.other i s 0)]
  have e := congrArg Prod.fst (levelPoint_fst_combo (L := L') k s s' (Z.other i s 0, 0))
  simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, planeCoords] at e
  rw [e]
  obtain ⟨t₀, t₁⟩ := L'.paramAt_mem hk
  exact abs_lt.2 (convex_Ioo (-(2 * ρ)) (2 * ρ) (abs_lt.1 (node false)) (abs_lt.1 (node true))
    (sub_nonneg.2 t₁) t₀ (sub_add_cancel 1 _))

omit hZ short in
/-- The offset of the middle of the strip from the coupon. -/
private theorem IsTracked.abs_centre_sub_lt : |L'.coupon c 0 - Z.centre 0| < ρ := by
  refine lt_of_le_of_lt ?_ hT.dist_centre
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (L'.coupon c - Z.centre) 0

omit hZ hT short in
/-- No strand beside the coupon changes its side. -/
private theorem other_lt (i : Fin Z.num) {y y' : ℝ}
    (hy : y ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius))
    (hy' : y' ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius))
    (h : Z.other i y 0 < Z.centre 0) : Z.other i y' 0 < Z.centre 0 := by
  by_contra hle
  have hc : ContinuousOn (fun y => Z.other i y 0) (uIcc y y') :=
    ((PiLp.continuous_apply 2 _ 0).comp_continuousOn (Z.continuousOn_other i)).mono
      (uIcc_subset_Icc hy hy')
  obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hc
    (show Z.centre 0 ∈ uIcc (Z.other i y 0) (Z.other i y' 0) from
      Icc_subset_uIcc ⟨h.le, not_lt.1 hle⟩)
  have := Z.lt_abs_other i x (uIcc_subset_Icc hy hy' hx)
  simp only at e
  rw [e, sub_self, abs_zero] at this
  linarith [Z.halfWidth_pos]

omit short in
/-- The segments through the height of the coupon are on strands beside it. -/
theorem IsTracked.exists_name_eq (k : L'.Crossing (L'.height (.inr c))) :
    ∃ i, name k.1 = some (.inl i) := by
  have hr : |L'.height (.inr c) - L'.height (.inr c)| < r := by
    rw [sub_self, abs_zero]; linarith [hZ.gap_lt, hZ.gap_pos]
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
    (hT.isSome_name k.1 _ hr (L'.reaches_of_crossing k))
  rcases l with i | p
  · exact ⟨i, hl⟩
  obtain ⟨σ₀, h₀, e₀, -⟩ := hT.near_leg k.1 _ hr (L'.reaches_of_crossing k) p hl false
  obtain ⟨σ₁, h₁, e₁, -⟩ := hT.near_leg k.1 _ hr (L'.reaches_of_crossing k) p hl true
  have := k.2
  rw [e₀, e₁, CouponStrip.legRise, CouponStrip.legRise] at this
  nlinarith [mul_nonneg (mul_nonneg h₀.1 h₁.1)
    (sq_nonneg (Z.boxHeight * (centredPlace (S.label c) p).2))]

variable (hA : L'.IsAdmissible) (hR : L'.IsRegular)

omit short in
include hR in
/-- There is a slab of the coupon inside the band. -/
theorem IsTracked.exists_slab : ∃ p q, L'.height (.inr c) - r < p ∧
    q < L'.height (.inr c) + r ∧ q < 1 ∧ L'.IsSlab (.inr c) p q := by
  have hr : 0 < r := by linarith [hZ.gap_lt, hZ.gap_pos]
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ b : S.EventNode, b ≠ .inr c →
      δ < |L'.height b - L'.height (.inr c)| := by
    refine eventually_all.2 fun b => ?_
    by_cases hb : b = .inr c
    · simp [hb]
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 (hR.ne hb)))] with δ hδ _
    exact hδ.2
  obtain ⟨δ, hδ, hδ₀, hδr⟩ := (ev.and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨a, b⟩ := abs_le.1 (le_refl |L'.height (.inr c)|)
  have := hT.radius_lt
  refine ⟨L'.height (.inr c) - δ, L'.height (.inr c) + δ, by linarith, by linarith, by linarith,
    ⟨by linarith, by linarith, by linarith, by linarith, fun e he => ?_⟩⟩
  by_contra hne
  exact (hδ e hne).not_ge (abs_le.2 ⟨by linarith [he.1], by linarith [he.2]⟩)

omit short in
include hR in
/-- Segments through the height of the coupon have different names. -/
private theorem IsTracked.eq_of_name_eq {k k' : L'.Crossing (L'.height (.inr c))}
    (e : name k.1 = name k'.1) : k = k' := by
  obtain ⟨p, q, -, hq, -, hS⟩ := hT.exists_slab hZ hR
  set s := (L'.height (.inr c) + q) / 2 with hs
  have cross : ∀ k : L'.Crossing (L'.height (.inr c)),
      (L'.pos (S.node k.1 false) 1 - s) * (L'.pos (S.node k.1 true) 1 - s) < 0 := fun k => by
    rw [L'.crossing_iff (L'.reaches_of_crossing k).2]
    obtain ⟨a, b⟩ := hS.crossing_bounds k
    constructor <;> linarith [hS.lt_height, hS.height_lt]
  have hne : s ≠ L'.height (.inr c) := fun h => by linarith [hS.height_lt]
  refine Subtype.ext (congrArg (fun k : L'.Crossing s => k.1) (hT.unique s ?_ hne ⟨k.1, cross k⟩
    ⟨k'.1, cross k'⟩ e))
  rw [abs_of_pos (by linarith [hS.height_lt])]
  linarith [hS.height_lt]

omit hZ short in
/-- A segment that reaches a height in the band is framed to the left. -/
theorem IsTracked.levelPoint_left {k : Fin S.numSegments} {s : ℝ}
    (hs : |s - L'.height (.inr c)| < r) (hk : L'.Reaches k s) (s' : ℝ) :
    bif (L'.segmentEnd k).2 then (L'.levelPoint k s' s).2.1 < 0
      else 0 < (L'.levelPoint k s' s).2.1 := by
  have h₀ := hT.left k s hs hk false
  have h₁ := hT.left k s hs hk true
  obtain ⟨t₀, t₁⟩ := L'.paramAt_mem hk
  have hd := hk.2
  set t := L'.paramAt k s with ht
  have pos : 0 < L'.dir k 0 * L'.frameAt k t 1 - L'.dir k 1 * L'.frameAt k t 0 := by
    simp only [frameAt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases t₀.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [mul_pos e h₁, mul_nonneg (sub_nonneg.2 t₁) h₀.le]
  simp only [segmentEnd, levelPoint, horizontalPart, ← ht, planeCoords, Prod.fst_sub,
    Prod.smul_fst, smul_eq_mul]
  rw [show L'.frameAt k t 0 - L'.frameAt k t 1 / L'.dir k 1 * L'.dir k 0 =
    -(L'.dir k 0 * L'.frameAt k t 1 - L'.dir k 1 * L'.frameAt k t 0) / L'.dir k 1 by
      field_simp; ring]
  by_cases hu : 0 < L'.dir k 1
  · simpa [hu] using div_neg_of_neg_of_pos (neg_neg_of_pos pos) hu
  · simpa [hu] using div_pos_of_neg_of_neg (neg_neg_of_pos pos) (lt_of_le_of_ne (not_lt.1 hu) hd)

include hR in
/-- A segment on the strand of one through the height of the coupon keeps to its side and to the
order of these. -/
theorem IsTracked.side_order {k k' : L'.Crossing (L'.height (.inr c))}
    {l l' : Fin S.numSegments} {s : ℝ} (hs : |s - L'.height (.inr c)| < r)
    (hl : L'.Reaches l s) (hl' : L'.Reaches l' s) (e : name l = name k.1)
    (e' : name l' = name k'.1) :
    (if (L'.levelAt (L'.height (.inr c)) k).1.1 < L'.coupon c 0
      then (L'.levelPoint l s s).1.1 < L'.coupon c 0 - Z.halfWidth
      else L'.coupon c 0 + Z.halfWidth < (L'.levelPoint l s s).1.1) ∧
    ((L'.levelAt (L'.height (.inr c)) k).1.1 < (L'.levelAt (L'.height (.inr c)) k').1.1 →
      (L'.levelPoint l s s).1.1 < (L'.levelPoint l' s s).1.1) := by
  obtain ⟨i, hi⟩ := hT.exists_name_eq hZ k
  obtain ⟨i', hi'⟩ := hT.exists_name_eq hZ k'
  have h₀ : |L'.height (.inr c) - L'.height (.inr c)| < r := by
    rw [sub_self, abs_zero]; linarith [hZ.gap_lt, hZ.gap_pos]
  obtain ⟨a, a'⟩ := abs_lt.1 (hT.abs_other_sub_lt hZ short h₀ (L'.reaches_of_crossing k) hi
    (L'.height (.inr c)))
  obtain ⟨b, b'⟩ := abs_lt.1 (hT.abs_other_sub_lt hZ short h₀ (L'.reaches_of_crossing k') hi'
    (L'.height (.inr c)))
  obtain ⟨x, x'⟩ := abs_lt.1 (hT.abs_other_sub_lt hZ short hs hl (e.trans hi) s)
  obtain ⟨y, y'⟩ := abs_lt.1 (hT.abs_other_sub_lt hZ short hs hl' (e'.trans hi') s)
  obtain ⟨z, z'⟩ := abs_lt.1 (hT.abs_centre_sub_lt)
  have m₀ := hT.mem_band hZ (show |L'.height (.inr c) - L'.height (.inr c)| ≤ r + g by
    linarith [hZ.gap_pos])
  have ms := hT.mem_band hZ (show |s - L'.height (.inr c)| ≤ r + g by
    linarith [hZ.gap_pos])
  have g₀ := hZ.other_beside i _ m₀
  have gs := hZ.other_beside i _ ms
  have hρ := hZ.error_pos
  have hW := Z.halfWidth_pos
  constructor
  · rcases lt_or_ge (Z.other i (L'.height (.inr c)) 0) (Z.centre 0) with hlt | hge
    · rw [abs_of_neg (sub_neg.2 hlt)] at g₀
      rw [abs_of_neg (sub_neg.2 (other_lt i m₀ ms hlt))] at gs
      rw [if_pos (show (L'.levelAt (L'.height (.inr c)) k).1.1 < _ by
        dsimp only [levelAt]; linarith)]
      linarith
    · have hge' : Z.centre 0 ≤ Z.other i s 0 :=
        not_lt.1 fun h => hge.not_gt (other_lt i ms m₀ h)
      rw [abs_of_nonneg (sub_nonneg.2 hge)] at g₀
      rw [abs_of_nonneg (sub_nonneg.2 hge')] at gs
      rw [if_neg (show ¬(L'.levelAt (L'.height (.inr c)) k).1.1 < _ by
        dsimp only [levelAt]; linarith)]
      linarith
  · simp only [levelAt]
    intro hlt
    rcases lt_trichotomy i i' with hii | rfl | hii
    · linarith [hZ.other_apart i i' hii s ms]
    · obtain rfl := hT.eq_of_name_eq hZ hR (hi.trans hi'.symm)
      exact absurd hlt (lt_irrefl _)
    · linarith [hZ.other_apart i' i hii _ m₀]

include hR in
/-- A tracked strip is free of the other strands. -/
theorem IsTracked.isOpenBy : L'.IsOpenBy c Z.halfWidth := by
  have h₀ : |L'.height (.inr c) - L'.height (.inr c)| < r := by
    rw [sub_self, abs_zero]; linarith [hZ.gap_lt, hZ.gap_pos]
  refine ⟨Z.halfWidth_pos, fun k k' e => ?_, fun k =>
    hT.levelPoint_left h₀ (L'.reaches_of_crossing k) _, fun k => ?_⟩
  · obtain ⟨i, hi⟩ := hT.exists_name_eq hZ k
    obtain ⟨i', hi'⟩ := hT.exists_name_eq hZ k'
    refine hT.eq_of_name_eq hZ hR ?_
    have a := abs_lt.1 (hT.abs_other_sub_lt hZ short h₀ (L'.reaches_of_crossing k) hi
      (L'.height (.inr c)))
    have b := abs_lt.1 (hT.abs_other_sub_lt hZ short h₀ (L'.reaches_of_crossing k') hi'
      (L'.height (.inr c)))
    have m := hT.mem_band hZ (show |L'.height (.inr c) - L'.height (.inr c)| ≤ r + g by
      linarith [hZ.gap_pos])
    simp only [levelAt] at e
    rcases lt_trichotomy i i' with h | rfl | h
    · linarith [hZ.other_apart i i' h _ m, hZ.error_pos]
    · exact hi.trans hi'.symm
    · linarith [hZ.other_apart i' i h _ m, hZ.error_pos]
  · obtain ⟨h, -⟩ := hT.side_order hZ short hR (k := k) (k' := k) h₀ (L'.reaches_of_crossing k)
      (L'.reaches_of_crossing k) rfl rfl
    change Z.halfWidth < |(L'.levelPoint k.1 _ _).1.1 - _|
    split_ifs at h with hlt <;> simp only [levelAt] at hlt
    · rw [abs_of_neg] <;> linarith [Z.halfWidth_pos]
    · rw [abs_of_pos] <;> linarith [Z.halfWidth_pos]

include hA hR in
/-- Where a segment of a named strand goes through, vertices are closer than the mesh. -/
private theorem IsTracked.dense {a b h₀ : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hI : ∀ s ∈ Ioo a b, |s - L'.height (.inr c)| < r ∧ s ≠ L'.height (.inr c))
    (hh₀ : h₀ ∈ Ioo a b) (hfree : ∀ e, L'.height e ≠ h₀) (k₀ : L'.Across h₀) {y : ℝ}
    (hy₀ : a ≤ y) (hy₁ : y + g ≤ b) : ∃ e, L'.height e ∈ Ioo y (y + g) := by
  by_contra hno
  have hg := hZ.gap_pos
  have hy : y + g / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨ρ, -⟩ := hA.exists_equiv_of_labels hR ha hb name (fun e he => by
    obtain ⟨h₁, h₂⟩ := hI _ he
    exact hT.pass e (fun eq => h₂ (by rw [eq])) h₁) hh₀ hy hfree
    fun e he => hno ⟨e, by rw [he]; constructor <;> linarith⟩
  -- the segment through the middle would be as long as the mesh
  obtain ⟨k, hlow, hhigh⟩ := ρ k₀
  have outside : ∀ n, L'.pos n 1 ≤ y ∨ y + g ≤ L'.pos n 1 := fun n => by
    obtain ⟨e, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
    · rw [← L'.height_eq]
      by_contra! h
      exact hno ⟨e, h⟩
    · rcases i with i | i
      · exact .inl (by simp [pos]; linarith)
      · exact .inr (by simp [pos]; linarith)
  have h₁ := (outside (L'.lowNode k)).resolve_right (by linarith)
  have h₂ := (outside (L'.highNode k)).resolve_left (by linarith)
  obtain ⟨e₁, e₂⟩ := abs_lt.1 (short k)
  rw [dir_apply_one] at e₁ e₂
  have hd : L'.dir k 1 ≠ 0 := dir_ne_zero_across (L := L') (p := y + g / 2) ⟨k, hlow, hhigh⟩
  rcases L'.nodes_cases k hd with ⟨x₀, x₁⟩ | ⟨x₀, x₁⟩ <;> rw [x₀, x₁] at e₁ e₂ <;> linarith

include hA hR in
/-- In the band below a coupon with legs there the vertices are dense. -/
theorem IsTracked.dense_below (hne : (S.label c).bottom ≠ []) :
    ∀ y ∈ Icc (L'.height (.inr c) - r) (L'.height (.inr c) - g),
      ∃ a, L'.height a ∈ Ioo y (y + g) := fun y hy => by
  obtain ⟨p, q, hp, -, -, hS⟩ := hT.exists_slab hZ hR
  obtain ⟨d, d'⟩ := abs_le.1 (le_refl |L'.height (.inr c)|)
  have := hZ.gap_lt
  have := hZ.gap_pos
  have := hT.radius_lt
  exact hT.dense hZ short hA hR (a := L'.height (.inr c) - r) (b := L'.height (.inr c))
    (by linarith) (by linarith)
    (fun s hs => ⟨abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, hs.2.ne⟩)
    ⟨hp, hS.lt_height⟩ (hS.height_ne (left_mem_Icc.2 (hS.lt_height.le.trans hS.height_lt.le))
      hS.lt_height.ne)
    (belowEquiv hA hS (.inr ⟨0, List.length_pos_of_ne_nil hne⟩)) hy.1 (by linarith [hy.2])

include hA hR in
/-- In the band above a coupon with legs there the vertices are dense. -/
theorem IsTracked.dense_above (hne : (S.label c).top ≠ []) :
    ∀ y ∈ Icc (L'.height (.inr c)) (L'.height (.inr c) + r - g),
      ∃ a, L'.height a ∈ Ioo y (y + g) := fun y hy => by
  obtain ⟨p, q, -, hq, hq₁, hS⟩ := hT.exists_slab hZ hR
  obtain ⟨d, d'⟩ := abs_le.1 (le_refl |L'.height (.inr c)|)
  have := hZ.gap_lt
  have := hZ.gap_pos
  have := hT.radius_lt
  exact hT.dense hZ short hA hR (a := L'.height (.inr c)) (b := L'.height (.inr c) + r)
    (by linarith [hZ.gap_lt, hZ.gap_pos]) (by linarith)
    (fun s hs => ⟨abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, hs.1.ne'⟩)
    ⟨hS.height_lt, hq⟩ (hS.height_ne (right_mem_Icc.2 (hS.lt_height.le.trans hS.height_lt.le))
      hS.height_lt.ne')
    (aboveEquiv hA hS hq₁ (.inr ⟨0, List.length_pos_of_ne_nil hne⟩)) hy.1 (by linarith [hy.2])

omit hZ hT short in
/-- A segment at the coupon that reaches a height reaches those between. -/
theorem reaches_between {k : Fin S.numSegments} {b : Bool}
    (hb : S.node k b = Shape.eventNode (.inr c)) {s t : ℝ} (hk : L'.Reaches k t)
    (hs : s ∈ uIcc t (L'.height (.inr c))) : L'.Reaches k s := by
  have e : L'.pos (S.node k b) 1 = L'.height (.inr c) := by rw [hb, ← L'.height_eq]
  have hlt := L'.pos_lowNode_lt_highNode hk.2
  have hy : L'.height (.inr c) ∈ Icc (L'.pos (L'.lowNode k) 1) (L'.pos (L'.highNode k) 1) := by
    rcases L'.nodes_cases k hk.2 with ⟨x₀, x₁⟩ | ⟨x₀, x₁⟩ <;> cases b <;>
      simp only [x₀, x₁] at e <;> constructor <;> linarith
  exact (L'.reaches_iff hk.2).2 (uIcc_subset_Icc ((L'.reaches_iff hk.2).1 hk) hy hs)

end Layout

end Canon.Skein.RibbonLevel

end

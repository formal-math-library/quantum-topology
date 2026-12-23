import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StraightPlan

/-!
# Two adjacent vertices slid to the position of a drawing

In a window whose models end at a flat one, the slabs of the two vertices slide along the plans
to slices of a drawing of the straight strand among the others. In either order of the two
vertices these cancel to one word, which depends only on the directions at the meeting.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsFlatEnd`: a flat model with the others off the middle.
* `Canon.Skein.RibbonLevel.Layout.straightenedWord`: the common word of the two orders.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsStraightWindow.wordIsotopic_pairWord`: the two slabs up to the
  levels at the edges of the window.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L₀ L : Layout S} {u v : Fin S.numVertices} {h w x₀ μ : ℝ}
  {M : ℝ → PairModel (L₀.Crossing h)} {o : Level (L₀.Crossing h)}

/-- The model `N` is flat with the middle from `x₀` to `x₀ + μ` and the others `o` off it, framed
as in a drawing. -/
structure IsFlatEnd (L₀ : Layout S) (u v : Fin S.numVertices) (h w : ℝ)
    (N : PairModel (L₀.Crossing h)) (x₀ μ : ℝ) (o : Level (L₀.Crossing h)) : Prop where
  pos : 0 < μ
  x_injective : Function.Injective fun i => (o i).1.1
  frame_eq : ∀ i, (o i).2 = drawnFrame (L₀.segmentEnd i.1)
  far : ∀ i, 2 * μ < |(o i).1.1 - x₀|
  eq : N = flatModel (x₀, 0) (μ, 0) (L₀.dir (S.segmentAt u true) 1)
    (-L₀.dir (S.segmentAt v false) 1) o
  short_first : 4 * w < |L₀.dir (S.segmentAt u true) 1|
  short_last : 4 * w < |-L₀.dir (S.segmentAt v false) 1|

/-- The ends left of `x₀` at a flat model. -/
def flatLeft (L₀ : Layout S) {h : ℝ} (x₀ : ℝ) (o : Level (L₀.Crossing h)) : List (TangleEnd κ) :=
  ((listing o).filter fun i => decide ((o i).1.1 < x₀)).map fun i => L₀.segmentEnd i.1

/-- The ends right of `x₀` at a flat model. -/
def flatRight (L₀ : Layout S) {h : ℝ} (x₀ : ℝ) (o : Level (L₀.Crossing h)) : List (TangleEnd κ) :=
  ((listing o).filter fun i => decide (x₀ < (o i).1.1)).map fun i => L₀.segmentEnd i.1

/-- The word of a straight strand through `u` and `v` between the ends `l` and `r`: an extremum
if the strand turns back, nothing otherwise. -/
def straightenedWord (L₀ : Layout S) (u v : Fin S.numVertices) (l r : List (TangleEnd κ)) :
    List (Slice κ Coupon) :=
  if L₀.dir (S.segmentAt u true) 1 < 0 then
    if L₀.dir (S.segmentAt v false) 1 < 0 then []
    else [⟨l, .cup (S.colour (S.segmentAt u false), false), r⟩]
  else if L₀.dir (S.segmentAt v false) 1 < 0 then
    [⟨l, .cap (S.colour (S.segmentAt u false), true), r⟩]
  else []

/-- The ends listed on one side are those of any list of them in order from left to right. -/
private theorem map_filter_listing {a : ℝ} {c : Level (L.Crossing a)} (hc : IsLevel c)
    {x : Fin S.numSegments → ℝ} (hx : ∀ k, (c k).1.1 = x k.1) {p : L.Crossing a → Bool}
    {K : List (Fin S.numSegments)} (hK : K.Pairwise fun m n => x m < x n)
    (hmem : ∀ m, m ∈ K ↔ ∃ hm, p ⟨m, hm⟩ = true) :
    ((listing c).filter p).map (L.crossingEnd a) = K.map L.segmentEnd := by
  rw [filter_listing_eq hc (l := K.pmap Subtype.mk fun m hm => ((hmem m).1 hm).1)
    (hK.pmap _ fun m _ n _ hmn => by rwa [hx, hx]) fun k => ?_]
  · rw [List.map_pmap]
    exact List.pmap_eq_map _
  · simp only [List.mem_pmap, hmem]
    constructor
    · rintro ⟨m, ⟨_, hp⟩, rfl⟩; exact hp
    · exact fun hp => ⟨k.1, ⟨k.2, hp⟩, rfl⟩

namespace IsStraightWindow

variable (T : IsStraightWindow L₀ L u v h w M) (H : S.IsMiddle u v)
  (F : IsFlatEnd L₀ u v h w (M 1) x₀ μ o)
include T

include H in
/-- The plans move continuously. -/
theorem continuous_pairPlan (hne : L.height (.inl u) ≠ L.height (.inl v))
    (k : Fin S.numSegments) : Continuous fun x : ℝ × ℝ × ℝ =>
      pairPlan u v h (M x.1) (L.height (.inl u)) (L.height (.inl v)) k x.2.1 x.2.2 := by
  have cm : Continuous fun x : ℝ × ℝ × ℝ => M x.1 := T.continuous_model.comp continuous_fst
  by_cases h₁ : k = S.segmentAt u true
  · subst h₁
    simp only [pairPlan_first, Arm.line]
    exact continuous_iff_continuousAt.2 fun x => ContinuousAt.linePoint cm.fst.fst.continuousAt
      continuousAt_const cm.fst.snd.fst.continuousAt
      (right_ne_zero_of_mul (T.tight x.1).sign_armA.ne') cm.fst.snd.snd.fst.continuousAt
      cm.fst.snd.snd.snd.continuousAt continuous_snd.fst.continuousAt
      continuous_snd.snd.continuousAt
  by_cases h₂ : k = S.segmentAt u false
  · subst h₂
    simp only [pairPlan_middle H, middleLine]
    exact continuous_iff_continuousAt.2 fun x => ContinuousAt.linePoint cm.fst.fst.continuousAt
      continuousAt_const
      (Continuous.liftPoint (cm.snd.fst.fst.sub cm.fst.fst) continuous_const).continuousAt
      (by simpa using sub_ne_zero.2 hne.symm) cm.fst.snd.snd.fst.continuousAt
      ((continuous_const (y := (L.height (.inl v) - L.height (.inl u))⁻¹)).smul
        (cm.snd.fst.snd.snd.fst.sub cm.fst.snd.snd.fst)).continuousAt
      continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt
  by_cases h₃ : k = S.segmentAt v false
  · subst h₃
    simp only [pairPlan_last H, Arm.line]
    exact continuous_iff_continuousAt.2 fun x => ContinuousAt.linePoint
      cm.snd.fst.fst.continuousAt continuousAt_const cm.snd.fst.snd.fst.continuousAt
      (right_ne_zero_of_mul (T.tight x.1).sign_armB.ne') cm.snd.fst.snd.snd.fst.continuousAt
      cm.snd.fst.snd.snd.snd.continuousAt continuous_snd.fst.continuousAt
      continuous_snd.snd.continuousAt
  by_cases hq : (L₀.pos (S.node k false) 1 - h) * (L₀.pos (S.node k true) 1 - h) < 0
  · simp only [pairPlan, if_neg h₁, if_neg h₂, if_neg h₃, dif_pos hq, otherLine]
    have ci := (continuous_apply (⟨k, hq⟩ : L₀.Crossing h)).comp cm.snd.snd
    exact (ci.fst.fst.add ((continuous_snd.fst.sub continuous_const).smul ci.snd.fst)).prodMk
      (ci.fst.snd.add ((continuous_snd.snd.sub continuous_const).smul ci.snd.snd))
  · simp only [pairPlan, if_neg h₁, if_neg h₂, if_neg h₃, dif_neg hq, Pi.zero_apply]
    exact continuous_const

include H F

/-- At the flat model the arms stay round the ends of the middle and the others where they are. -/
theorem flat_places {x y : ℝ} (hy : y ∈ Icc (h - w) (h + w)) :
    let P := pairPlan u v h (M 1) (L.height (.inl u)) (L.height (.inl v))
    |(P (S.segmentAt u true) y x).1.1 - x₀| < μ / 2 ∧
      |(P (S.segmentAt v false) y x).1.1 - (x₀ + μ)| < μ / 2 ∧
      ∀ i : L₀.Crossing h, (P i.1 y x).1.1 = (o i).1.1 := by
  intro P
  have hw : ∀ {a : ℝ}, a ∈ Ioo (h - w) (h + w) → |y - a| ≤ 2 * w := fun ha =>
    abs_le.2 ⟨by linarith [ha.2, hy.1], by linarith [ha.1, hy.2]⟩
  have key : ∀ {a z : ℝ}, a ∈ Ioo (h - w) (h + w) → 4 * w < |z| →
      |(y - a) / z * μ| < μ / 2 := fun {a z} ha hz => by
    rw [abs_mul, abs_of_pos F.pos, abs_div, div_eq_mul_inv μ]
    have h0 : (0 : ℝ) < |z| := lt_of_le_of_lt (by linarith [ha.1, ha.2]) hz
    rw [mul_comm μ]
    refine mul_lt_mul_of_pos_right ?_ F.pos
    rw [div_lt_iff₀ h0]
    linarith [hw ha]
  refine ⟨?_, ?_, fun i => ?_⟩
  · have := key T.first_mem F.short_first
    convert this using 2
    simp [P, pairPlan_first, F.eq, Arm.line, flatModel, linePoint_vertical, div_eq_mul_inv]
    ring
  · have := key T.last_mem F.short_last
    rw [← abs_neg] at this
    convert this using 2
    simp [P, pairPlan_last H, F.eq, Arm.line, flatModel, linePoint_vertical, div_eq_mul_inv]
    ring
  · obtain ⟨h₁, h₂, h₃⟩ := T.crossing_ne i
    simp [P, pairPlan_rest h₁ h₂ h₃, F.eq, flatModel, otherLine]

/-- The plan at the flat model lists the others among the places of the pair. -/
theorem flat_cases (i : L₀.Crossing h) {x y : ℝ} (hy : y ∈ Icc (h - w) (h + w)) :
    let P := pairPlan u v h (M 1) (L.height (.inl u)) (L.height (.inl v))
    ((o i).1.1 < x₀ ∧ (P i.1 y x).1.1 < (P (S.segmentAt u true) y x).1.1 ∧
        (P i.1 y x).1.1 < (P (S.segmentAt v false) y x).1.1 ∧ (o i).1.1 < x₀ + μ) ∨
      (x₀ < (o i).1.1 ∧ (P (S.segmentAt u true) y x).1.1 < (P i.1 y x).1.1 ∧
        (P (S.segmentAt v false) y x).1.1 < (P i.1 y x).1.1 ∧ x₀ + μ < (o i).1.1) := by
  intro P
  obtain ⟨k₁, k₂, k₃⟩ := T.flat_places H F (x := x) hy
  have hμ := F.pos
  rw [abs_lt] at k₁ k₂
  rw [k₃ i]
  rcases lt_abs.1 (F.far i) with k | k
  · refine .inr ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · refine .inl ⟨?_, ?_, ?_, ?_⟩ <;> linarith

omit F in
/-- When the outer segment of the second vertex passes the height of the first. -/
theorem crossing_outer_last :
    ((L.pos (S.node (S.segmentAt v false) false) 1 - L.height (.inl u)) *
        (L.pos (S.node (S.segmentAt v false) true) 1 - L.height (.inl u)) < 0) ↔
      (L.height (.inl v) - L.height (.inl u)) * L.dir (S.segmentAt v false) 1 < 0 := by
  rw [dir_apply_one, S.node_segmentAt]
  have k₁ := T.first_mem
  have k₂ := T.last_mem
  have e : L.pos (.inl v) 1 = L.height (.inl v) := rfl
  rw [e, mul_neg_iff, mul_neg_iff]
  rcases T.far _ H.last_ne.1 H.last_ne.2 with ⟨_, hf⟩ | ⟨_, hf⟩ <;> constructor <;>
    rintro (⟨_, _⟩ | ⟨_, _⟩) <;>
    first
    | exact .inl ⟨by linarith [k₁.1, k₁.2, k₂.1, k₂.2], by linarith [k₁.1, k₁.2, k₂.1, k₂.2]⟩
    | exact .inr ⟨by linarith [k₁.1, k₁.2, k₂.1, k₂.2], by linarith [k₁.1, k₁.2, k₂.1, k₂.2]⟩

omit F in
/-- When the outer segment of the first vertex passes the height of the second. -/
theorem crossing_outer_first :
    ((L.pos (S.node (S.segmentAt u true) false) 1 - L.height (.inl v)) *
        (L.pos (S.node (S.segmentAt u true) true) 1 - L.height (.inl v)) < 0) ↔
      (L.height (.inl v) - L.height (.inl u)) * L.dir (S.segmentAt u true) 1 < 0 := by
  rw [dir_apply_one, S.node_segmentAt]
  have k₁ := T.first_mem
  have k₂ := T.last_mem
  have e : L.pos (.inl u) 1 = L.height (.inl u) := rfl
  rw [e, mul_neg_iff, mul_neg_iff]
  rcases T.far _ H.first_ne.1 H.first_ne.2 with ⟨_, hf⟩ | ⟨_, hf⟩ <;> constructor <;>
    rintro (⟨_, _⟩ | ⟨_, _⟩) <;>
    first
    | exact .inl ⟨by linarith [k₁.1, k₁.2, k₂.1, k₂.2], by linarith [k₁.1, k₁.2, k₂.1, k₂.2]⟩
    | exact .inr ⟨by linarith [k₁.1, k₁.2, k₂.1, k₂.2], by linarith [k₁.1, k₁.2, k₂.1, k₂.2]⟩

omit T H in
private theorem pairwise_side (p : L₀.Crossing h → Bool) :
    ((listing o).filter p).Pairwise fun i j => (o i).1.1 < (o j).1.1 :=
  (((pairwise_listing o).and (nodup_listing o)).filter p).imp fun {i j} hij => by
    have := hij.1
    simp only [leftOf, decide_eq_true_eq] at this
    exact this.elim id fun e => absurd (F.x_injective e.1) hij.2

/-- The ends through the height of an event read on the plan at the flat model are those of the
others, and the outer segment of the other vertex on its side. -/
theorem flat_sides {a : Fin S.numVertices} (ha : a = u ∨ a = v)
    (hlev : IsLevel fun k : L.Crossing (L.height (.inl a)) =>
      pairPlan u v h (M 1) (L.height (.inl u)) (L.height (.inl v)) k.1 (L.height (.inl a))
        (L.height (.inl a))) :
    let P := fun k : L.Crossing (L.height (.inl a)) =>
      pairPlan u v h (M 1) (L.height (.inl u)) (L.height (.inl v)) k.1 (L.height (.inl a))
        (L.height (.inl a))
    let other := if a = u then S.segmentAt v false else S.segmentAt u true
    let extra : List (TangleEnd κ) :=
      if (L.height (.inl v) - L.height (.inl u)) * L.dir other 1 < 0 then [L.segmentEnd other]
      else []
    let c := if a = u then x₀ else x₀ + μ
    ((listing P).filter fun k => decide ((P k).1.1 < c)).map (L.crossingEnd (L.height (.inl a))) =
        flatLeft L₀ x₀ o ++ (if a = u then [] else extra) ∧
      ((listing P).filter fun k => decide (c < (P k).1.1)).map (L.crossingEnd (L.height (.inl a))) =
        (if a = u then extra else []) ++ flatRight L₀ x₀ o := by
  intro P other extra c
  classical
  let Q := pairPlan u v h (M 1) (L.height (.inl u)) (L.height (.inl v))
  let s := L.height (.inl a)
  have hmem : s ∈ Icc (h - w) (h + w) := by
    rcases ha with rfl | rfl
    exacts [Ioo_subset_Icc_self T.first_mem, Ioo_subset_Icc_self T.last_mem]
  have hvu : v ≠ u := H.ne.symm
  obtain ⟨k₁, k₂, k₃⟩ := T.flat_places H F (x := s) hmem
  rw [abs_lt] at k₁ k₂
  have hμ := F.pos
  have cases : ∀ m : L.Crossing s, m.1 = other ∨
      (L₀.pos (S.node m.1 false) 1 - h) * (L₀.pos (S.node m.1 true) 1 - h) < 0 := fun m => by
    rcases ha with rfl | rfl
    · simpa [other] using T.crossing_first H m.2
    · simpa [other, hvu] using T.crossing_last H m.2
  have rest : ∀ i : L₀.Crossing h,
      (L.pos (S.node i.1 false) 1 - s) * (L.pos (S.node i.1 true) 1 - s) < 0 := fun i => by
    obtain ⟨h₁, h₂, h₃⟩ := T.crossing_ne i
    exact (T.crossing_iff_rest H h₁ h₂ h₃ hmem).1.2 i.2
  have outer : (L.pos (S.node other false) 1 - s) * (L.pos (S.node other true) 1 - s) < 0 ↔
      (L.height (.inl v) - L.height (.inl u)) * L.dir other 1 < 0 := by
    rcases ha with rfl | rfl
    · simpa [other] using T.crossing_outer_last H
    · simpa [other, hvu] using T.crossing_outer_first H
  -- the position of the outer segment
  have side : (a = u → c < (Q other s s).1.1) ∧ (a = v → (Q other s s).1.1 < c) := by
    constructor <;> rintro rfl
    · simp only [c, other, if_pos rfl]; linarith
    · simp only [c, other, if_neg hvu]; linarith
  have iff_c : ∀ i : L₀.Crossing h, ((o i).1.1 < c ↔ (o i).1.1 < x₀) ∧
      (c < (o i).1.1 ↔ x₀ < (o i).1.1) := fun i => by
    simp only [c]
    rcases T.flat_cases H F i (x := s) hmem with ⟨_, -, -, _⟩ | ⟨_, -, -, _⟩ <;> split_ifs <;>
      constructor <;> constructor <;> intro <;> linarith
  have ends : ∀ p : L₀.Crossing h → Bool,
      (((listing o).filter p).map Subtype.val).map L.segmentEnd =
        ((listing o).filter p).map fun i => L₀.segmentEnd i.1 := fun p => by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => T.segmentEnd_rest i
  have pw : ∀ p : L₀.Crossing h → Bool, (((listing o).filter p).map Subtype.val).Pairwise
      fun m n => (Q m s s).1.1 < (Q n s s).1.1 := fun p => List.pairwise_map.2
    ((pairwise_side F p).imp fun hij => by simpa only [Q, k₃] using hij)
  let K : List (Fin S.numSegments) :=
    if (L.height (.inl v) - L.height (.inl u)) * L.dir other 1 < 0 then [other] else []
  have hK : K.map L.segmentEnd = extra := by
    simp only [K, extra]; split_ifs <;> rfl
  have memK : ∀ m, m ∈ K ↔
      m = other ∧ (L.height (.inl v) - L.height (.inl u)) * L.dir other 1 < 0 := fun m => by
    simp only [K]; split_ifs with hh <;> simp [hh]
  constructor
  · rw [map_filter_listing hlev (x := fun m => (Q m s s).1.1) (fun k => rfl)
      (K := ((listing o).filter fun i => decide ((o i).1.1 < x₀)).map Subtype.val ++
        if a = u then [] else K) ?_ fun m => ?_]
    · rw [List.map_append, ends, ← hK]
      split_ifs <;> simp [flatLeft]
    · refine List.pairwise_append.2 ⟨pw _, ?_, fun m hm n hn => ?_⟩
      · simp only [K]; split_ifs <;> simp
      · split_ifs at hn with hau
        · simp at hn
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
        obtain ⟨rfl, -⟩ := (memK n).1 hn
        simp only [List.mem_filter, decide_eq_true_eq] at hi
        rcases T.flat_cases H F i (x := s) hmem with ⟨-, h', -, -⟩ | ⟨h', -, -, -⟩
        · simpa [other, hau] using h'
        · linarith [hi.2]
    · simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨i, ⟨-, hi⟩, rfl⟩ | hm)
        · exact ⟨rest i, (k₃ i).trans_lt ((iff_c i).1.2 hi)⟩
        · split_ifs at hm with hau
          · simp at hm
          obtain ⟨rfl, hx⟩ := (memK m).1 hm
          exact ⟨outer.2 hx, side.2 (ha.resolve_left hau)⟩
      · rintro ⟨hm, hx⟩
        rcases cases ⟨m, hm⟩ with e | e
        · have e' : m = other := e
          subst e'
          rcases ha with hau | hav
          · exact absurd hx (side.1 hau).not_gt
          · refine .inr ?_
            rw [if_neg (hav ▸ hvu)]
            exact (memK _).2 ⟨rfl, outer.1 hm⟩
        · exact .inl ⟨⟨m, e⟩, ⟨mem_listing _ _,
            (iff_c ⟨m, e⟩).1.1 ((k₃ ⟨m, e⟩).symm.trans_lt hx)⟩, rfl⟩
  · rw [map_filter_listing hlev (x := fun m => (Q m s s).1.1) (fun k => rfl)
      (K := (if a = u then K else []) ++
        ((listing o).filter fun i => decide (x₀ < (o i).1.1)).map Subtype.val) ?_ fun m => ?_]
    · rw [List.map_append, ends, ← hK]
      split_ifs <;> simp [flatRight]
    · refine List.pairwise_append.2 ⟨?_, pw _, fun m hm n hn => ?_⟩
      · simp only [K]; split_ifs <;> simp
      · split_ifs at hm with hau
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
          obtain ⟨rfl, -⟩ := (memK m).1 hm
          simp only [List.mem_filter, decide_eq_true_eq] at hi
          rcases T.flat_cases H F i (x := s) hmem with ⟨h', -, -, -⟩ | ⟨-, -, h', -⟩
          · linarith [hi.2]
          · simpa [other, hau] using h'
        · simp at hm
    · simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (hm | ⟨i, ⟨-, hi⟩, rfl⟩)
        · split_ifs at hm with hau
          · obtain ⟨rfl, hx⟩ := (memK m).1 hm
            exact ⟨outer.2 hx, side.1 hau⟩
          · simp at hm
        · exact ⟨rest i, ((iff_c i).2.2 hi).trans_eq (k₃ i).symm⟩
      · rintro ⟨hm, hx⟩
        rcases cases ⟨m, hm⟩ with e | e
        · have e' : m = other := e
          subst e'
          rcases ha with hau | hav
          · refine .inl ?_
            rw [if_pos hau]
            exact (memK _).2 ⟨rfl, outer.1 hm⟩
          · exact absurd hx (side.2 hav).not_gt
        · exact .inr ⟨⟨m, e⟩, ⟨mem_listing _ _,
            (iff_c ⟨m, e⟩).2.1 (hx.trans_eq (k₃ ⟨m, e⟩))⟩, rfl⟩

/-- The slab of the first vertex slides to its slice of the drawing. -/
theorem wordIsotopic_slab_first (hne : L.height (.inl u) ≠ L.height (.inl v)) {p p' : ℝ}
    (hS : L.IsSlab (.inl u) p p') (hp : h - w ≤ p) (hp' : p' ≤ h + w)
    (hab : L.height (.inl u) < L.height (.inl v) →
      p' ≤ (L.height (.inl u) + L.height (.inl v)) / 2)
    (hba : L.height (.inl v) < L.height (.inl u) →
      (L.height (.inl u) + L.height (.inl v)) / 2 ≤ p) :
    WordIsotopic (L.endsAt p)
      (levelEnds (L.acrossEnd p') fun k => pairPlan u v h (M 1) (L.height (.inl u))
        (L.height (.inl v)) k.1 p' p')
      (L.slabWord p p' (.inl u) ++ pairEdge L u v M p')
      (pairEdge L u v M p ++ (L.eventAt (.inl u)).event.drawnWord.map (Slice.whisker ·
        (flatLeft L₀ x₀ o)
        ((if (L.height (.inl v) - L.height (.inl u)) * L.dir (S.segmentAt v false) 1 < 0 then
          [L.segmentEnd (S.segmentAt v false)] else []) ++ flatRight L₀ x₀ o))) := by
  have hL := T.admissible
  have hfar : ∀ i, |μ| < |(o i).1.1 - x₀| ∧ |μ| < |(o i).1.1 - (x₀ + μ)| := fun i => by
    have hμ := F.pos
    rw [abs_of_pos hμ, lt_abs, lt_abs]
    rcases lt_abs.1 (F.far i) with k | k
    · exact ⟨.inl (by linarith), .inl (by linarith)⟩
    · exact ⟨.inr (by linarith), .inr (by linarith)⟩
  have hD := (T.isPairPlan_first H hne 1).isDrawnPlan hL (T.tight 1) hS hp hp' hab hba F.eq
    (by simpa using F.pos) F.short_first F.short_last (Ioo_subset_Icc_self T.last_mem)
    F.x_injective hfar fun i => by rw [F.frame_eq, T.segmentEnd_rest]
  have c₁ : ((M 1).armA.centre) = (x₀, (0 : ℝ)) := by rw [F.eq]; rfl
  obtain ⟨l, r, hl, hr, hw⟩ := hL.wordIsotopic_slabWord_drawn hS (hp'.trans_lt T.lt_one)
    (P := fun r => pairPlan u v h (M r) (L.height (.inl u)) (L.height (.inl v)))
    (c := fun r => (M r).armA.centre) (T.continuous_pairPlan H hne) T.continuous_model.fst.fst
    (fun r => (T.isPairPlan_first H hne r).isSlabPlan hL (T.tight r) hS hp hp' hab hba)
    (by rw [c₁]; exact hD) (by rw [T.model_zero]; rfl)
    (T.pairPlan_zero H ⟨hp, (hS.lt_height.trans hS.height_lt).le.trans hp'⟩)
    (T.pairPlan_zero H ⟨hp.trans (hS.lt_height.trans hS.height_lt).le, hp'⟩)
  have sides := T.flat_sides H F (.inl rfl)
    (hD.isLevel_others _ ⟨hS.lt_height.le, hS.height_lt.le⟩)
  simp only [if_true, List.append_nil] at sides
  simp only [c₁] at hl hr
  rw [sides.1] at hl
  rw [sides.2] at hr
  subst hl hr
  exact hw

/-- The slab of the second vertex slides to its slice of the drawing. -/
theorem wordIsotopic_slab_last (hne : L.height (.inl u) ≠ L.height (.inl v)) {p p' : ℝ}
    (hS : L.IsSlab (.inl v) p p') (hp : h - w ≤ p) (hp' : p' ≤ h + w)
    (hab : L.height (.inl v) < L.height (.inl u) →
      p' ≤ (L.height (.inl v) + L.height (.inl u)) / 2)
    (hba : L.height (.inl u) < L.height (.inl v) →
      (L.height (.inl v) + L.height (.inl u)) / 2 ≤ p) :
    WordIsotopic (L.endsAt p)
      (levelEnds (L.acrossEnd p') fun k => pairPlan u v h (M 1) (L.height (.inl u))
        (L.height (.inl v)) k.1 p' p')
      (L.slabWord p p' (.inl v) ++ pairEdge L u v M p')
      (pairEdge L u v M p ++ (L.eventAt (.inl v)).event.drawnWord.map (Slice.whisker ·
        (flatLeft L₀ x₀ o ++
          if (L.height (.inl v) - L.height (.inl u)) * L.dir (S.segmentAt u true) 1 < 0 then
            [L.segmentEnd (S.segmentAt u true)] else [])
        (flatRight L₀ x₀ o))) := by
  have hL := T.admissible
  have hflat : (M 1).swap = flatModel (x₀ + μ, 0) (-μ, 0) (-L₀.dir (S.segmentAt v false) 1)
      (L₀.dir (S.segmentAt u true) 1) o := by
    rw [F.eq]
    simp [PairModel.swap, flatModel]
  have hfar : ∀ i, |-μ| < |(o i).1.1 - (x₀ + μ)| ∧ |-μ| < |(o i).1.1 - (x₀ + μ + -μ)| :=
    fun i => by
      have hμ := F.pos
      rw [abs_neg, abs_of_pos hμ, lt_abs, lt_abs]
      rcases lt_abs.1 (F.far i) with k | k
      · exact ⟨.inl (by linarith), .inl (by linarith)⟩
      · exact ⟨.inr (by linarith), .inr (by linarith)⟩
  have hD := (T.isPairPlan_last H hne 1).isDrawnPlan hL (T.tight 1).swap hS hp hp' hab hba hflat
    (by simpa using F.pos) F.short_last F.short_first (Ioo_subset_Icc_self T.first_mem)
    F.x_injective hfar fun i => by rw [F.frame_eq, T.segmentEnd_rest]
  have c₁ : ((M 1).swap.armA.centre) = (x₀ + μ, (0 : ℝ)) := by rw [hflat]; rfl
  obtain ⟨l, r, hl, hr, hw⟩ := hL.wordIsotopic_slabWord_drawn hS (hp'.trans_lt T.lt_one)
    (P := fun r => pairPlan u v h (M r) (L.height (.inl u)) (L.height (.inl v)))
    (c := fun r => (M r).swap.armA.centre) (T.continuous_pairPlan H hne)
    T.continuous_model.snd.fst.fst
    (fun r => (T.isPairPlan_last H hne r).isSlabPlan hL (T.tight r).swap hS hp hp' hab hba)
    (by rw [c₁]; exact hD) (by rw [T.model_zero]; rfl)
    (T.pairPlan_zero H ⟨hp, (hS.lt_height.trans hS.height_lt).le.trans hp'⟩)
    (T.pairPlan_zero H ⟨hp.trans (hS.lt_height.trans hS.height_lt).le, hp'⟩)
  have sides := T.flat_sides H F (.inr rfl)
    (hD.isLevel_others _ ⟨hS.lt_height.le, hS.height_lt.le⟩)
  simp only [if_neg H.ne.symm, List.nil_append] at sides
  simp only [c₁] at hl hr
  rw [sides.1] at hl
  rw [sides.2] at hr
  subst hl hr
  exact hw

omit F in
/-- The slices of the two vertices, in either order, come to the straightened word. -/
theorem wordIsotopic_drawnWord
    {pre : List (Slice κ Coupon)} {s t : List (TangleEnd κ)} :
    let D₁ := (L.eventAt (.inl u)).event.drawnWord.map (Slice.whisker · (flatLeft L₀ x₀ o)
      ((if (L.height (.inl v) - L.height (.inl u)) * L.dir (S.segmentAt v false) 1 < 0 then
        [L.segmentEnd (S.segmentAt v false)] else []) ++ flatRight L₀ x₀ o))
    let D₂ := (L.eventAt (.inl v)).event.drawnWord.map (Slice.whisker ·
      (flatLeft L₀ x₀ o ++
        if (L.height (.inl v) - L.height (.inl u)) * L.dir (S.segmentAt u true) 1 < 0 then
          [L.segmentEnd (S.segmentAt u true)] else [])
      (flatRight L₀ x₀ o))
    let W := straightenedWord L₀ u v (flatLeft L₀ x₀ o) (flatRight L₀ x₀ o)
    (L.height (.inl u) < L.height (.inl v) → IsPath s (pre ++ (D₁ ++ D₂)) t →
        WordIsotopic s t (pre ++ (D₁ ++ D₂)) (pre ++ W)) ∧
      (L.height (.inl v) < L.height (.inl u) → IsPath s (pre ++ (D₂ ++ D₁)) t →
        WordIsotopic s t (pre ++ (D₂ ++ D₁)) (pre ++ W)) := by
  intro D₁ D₂ W
  set c := S.colour (S.segmentAt u false) with hc
  set l := flatLeft L₀ x₀ o
  set r := flatRight L₀ x₀ o
  have c₀ : S.colour (S.segmentAt u true) = c := (Shape.colour_segmentAt_eq u).symm
  have c₂ : S.colour (S.segmentAt v false) = c := by
    rw [Shape.colour_segmentAt_eq v, H.segmentAt_eq]
  have cv : S.colour (S.segmentAt v true) = c := by rw [H.segmentAt_eq]
  have dk := H.dir_middle L
  have dv : L.dir (S.segmentAt v true) 1 = L.height (.inl v) - L.height (.inl u) := by
    rw [H.segmentAt_eq, dk]
  -- a zigzag disappears
  have cancel : ∀ {a : TangleEnd κ} {Z : List (Slice κ Coupon)},
      (∀ x y, IsPath x Z y → x = l ++ a :: r ∧ y = l ++ a :: r) →
      WordIsotopic (l ++ a :: r) (l ++ a :: r) Z [] →
      IsPath s (pre ++ Z) t → WordIsotopic s t (pre ++ Z) (pre ++ []) := by
    intro a Z hends hZ hp
    obtain ⟨m, hm, hm'⟩ := isPath_append_iff.1 hp
    obtain ⟨rfl, rfl⟩ := hends _ _ hm'
    exact hZ.appendLeft hm
  have sgn : ∀ {a b : ℝ}, 0 < a * b → (a < 0 ↔ b < 0) ∧ (¬a < 0 → 0 < b) := fun {a b} hab => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨iff_of_false ha.not_gt hb.not_gt, fun _ => hb⟩
    · exact ⟨iff_of_true ha hb, fun h' => absurd ha h'⟩
  obtain ⟨s₀, s₀'⟩ := sgn T.first_sign
  obtain ⟨s₂, s₂'⟩ := sgn T.last_sign
  constructor <;> intro hlt hp
  · have hk : 0 < L.dir (S.segmentAt u false) 1 := by rw [dk]; linarith
    have hv : 0 < L.dir (S.segmentAt v true) 1 := by rw [dv]; linarith
    have ite_iff : ∀ m, ((L.height (.inl v) - L.height (.inl u)) * L.dir m 1 < 0 ↔
        L.dir m 1 < 0) := fun m => by
      rw [mul_neg_iff]
      constructor
      · rintro (⟨_, h'⟩ | ⟨h', _⟩) <;> linarith
      · exact fun h' => .inl ⟨by linarith, h'⟩
    by_cases e₀ : L₀.dir (S.segmentAt u true) 1 < 0 <;>
      by_cases e₂ : L₀.dir (S.segmentAt v false) 1 < 0
    · have f₀ := s₀.1 e₀
      have f₂ := s₂.1 e₂
      simp only [D₁, D₂, W, straightenedWord, L.eventAt_minimum f₀.not_gt hk,
        L.eventAt_maximum hv f₂.not_gt, Event.drawnWord, ite_iff, e₀, e₂, f₀, f₂, if_true,
        List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.append_nil,
        List.cons_append, segmentEnd, f₀.not_gt, f₂.not_gt, decide_false, c₀, c₂, cv] at hp ⊢
      simpa [TangleEnd.flip, l, r] using cancel (fun x y hxy => by
          obtain ⟨h₁, -, h₃⟩ := hxy
          exact ⟨by simpa [Slice.src, Generator.src] using h₁.symm,
            by simpa [Slice.tgt, Generator.tgt, IsPath] using h₃.symm⟩)
        (wordIsotopic_cup_cap_right (c, false) l r) hp
    · have f₀ := s₀.1 e₀
      have f₂ := s₂' e₂
      have : D₁ ++ D₂ = W := by
        simp [D₁, D₂, W, straightenedWord, L.eventAt_minimum f₀.not_gt hk,
          L.eventAt_pass_up hv f₂, Event.drawnWord, ite_iff, e₀, e₂, f₂.not_gt, Slice.whisker,
          c₀, c]
      rw [this] at hp ⊢
      exact .refl hp
    · have f₀ := s₀' e₀
      have f₂ := s₂.1 e₂
      have : D₁ ++ D₂ = W := by
        simp [D₁, D₂, W, straightenedWord, L.eventAt_pass_up f₀ hk,
          L.eventAt_maximum hv f₂.not_gt, Event.drawnWord, ite_iff, e₀, e₂, f₀.not_gt,
          Slice.whisker, cv, c]
      rw [this] at hp ⊢
      exact .refl hp
    · have f₀ := s₀' e₀
      have f₂ := s₂' e₂
      have : D₁ ++ D₂ = W := by
        simp [D₁, D₂, W, straightenedWord, L.eventAt_pass_up f₀ hk, L.eventAt_pass_up hv f₂,
          Event.drawnWord, e₀, e₂]
      rw [this] at hp ⊢
      exact .refl hp
  · have hk : ¬0 < L.dir (S.segmentAt u false) 1 := by rw [dk]; linarith
    have hv : ¬0 < L.dir (S.segmentAt v true) 1 := by rw [dv]; linarith
    have ite_iff : ∀ m, ((L.height (.inl v) - L.height (.inl u)) * L.dir m 1 < 0 ↔
        0 < L.dir m 1) := fun m => by
      rw [mul_neg_iff]
      constructor
      · rintro (⟨h', _⟩ | ⟨_, h'⟩) <;> linarith
      · exact fun h' => .inr ⟨by linarith, h'⟩
    by_cases e₀ : L₀.dir (S.segmentAt u true) 1 < 0 <;>
      by_cases e₂ : L₀.dir (S.segmentAt v false) 1 < 0
    · have f₀ := s₀.1 e₀
      have f₂ := s₂.1 e₂
      have : D₂ ++ D₁ = W := by
        simp [D₁, D₂, W, straightenedWord, L.eventAt_pass_down f₀.not_gt hk,
          L.eventAt_pass_down hv f₂.not_gt, Event.drawnWord, e₀, e₂]
      rw [this] at hp ⊢
      exact .refl hp
    · have f₀ := s₀.1 e₀
      have f₂ := s₂' e₂
      have : D₂ ++ D₁ = W := by
        simp [D₁, D₂, W, straightenedWord, L.eventAt_pass_down f₀.not_gt hk,
          L.eventAt_minimum hv f₂, Event.drawnWord, ite_iff, e₀, e₂, f₀.not_gt, Slice.whisker,
          cv, c]
      rw [this] at hp ⊢
      exact .refl hp
    · have f₀ := s₀' e₀
      have f₂ := s₂.1 e₂
      have : D₂ ++ D₁ = W := by
        simp [D₁, D₂, W, straightenedWord, L.eventAt_maximum f₀ hk,
          L.eventAt_pass_down hv f₂.not_gt, Event.drawnWord, ite_iff, e₀, e₂, f₂.not_gt,
          Slice.whisker, c₀, c]
      rw [this] at hp ⊢
      exact .refl hp
    · have f₀ := s₀' e₀
      have f₂ := s₂' e₂
      simp only [D₁, D₂, W, straightenedWord, L.eventAt_maximum f₀ hk,
        L.eventAt_minimum hv f₂, Event.drawnWord, ite_iff, e₀, e₂, f₀, f₂, if_true, if_false,
        List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.append_nil,
        List.cons_append, segmentEnd, decide_true, c₀, c₂, cv] at hp ⊢
      simpa [TangleEnd.flip, l, r] using cancel (fun x y hxy => by
          obtain ⟨h₁, -, h₃⟩ := hxy
          exact ⟨by simpa [Slice.src, Generator.src] using h₁.symm,
            by simpa [Slice.tgt, Generator.tgt, IsPath] using h₃.symm⟩)
        (wordIsotopic_cup_cap_left (c, true) l r) hp

/-- In either order the two slabs of the pair and the levels above them slide to the levels below
them and the straightened word. -/
theorem wordIsotopic_pairWord {a b : Fin S.numVertices}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (hlt : L.height (.inl a) < L.height (.inl b)) :
    WordIsotopic (L.endsAt (h - w))
      (levelEnds (L.acrossEnd (h + w)) fun k => pairPlan u v h (M 1) (L.height (.inl u))
        (L.height (.inl v)) k.1 (h + w) (h + w))
      (L.pairWord (.inl a) (.inl b) (h - w) (h + w) ++ pairEdge L u v M (h + w))
      (pairEdge L u v M (h - w) ++
        straightenedWord L₀ u v (flatLeft L₀ x₀ o) (flatRight L₀ x₀ o)) := by
  have hL := T.admissible
  have k₁ := T.first_mem
  have k₂ := T.last_mem
  set mid := (L.height (.inl u) + L.height (.inl v)) / 2 with hmid
  have hm₁ : mid < 1 := by linarith [T.lt_one, k₁.2, k₂.2]
  have hm₀ : h - w ≤ mid := by linarith [k₁.1, k₂.1]
  have hm₂ : mid ≤ h + w := by linarith [k₁.2, k₂.2]
  have glue : ∀ {a b : S.EventNode} {A B : List (Slice κ Coupon)},
      L.IsSlab a (h - w) mid →
      WordIsotopic (L.endsAt (h - w))
        (levelEnds (L.acrossEnd mid) fun k => pairPlan u v h (M 1) (L.height (.inl u))
          (L.height (.inl v)) k.1 mid mid)
        (L.slabWord (h - w) mid a ++ pairEdge L u v M mid)
        (pairEdge L u v M (h - w) ++ A) →
      WordIsotopic (L.endsAt mid)
        (levelEnds (L.acrossEnd (h + w)) fun k => pairPlan u v h (M 1) (L.height (.inl u))
          (L.height (.inl v)) k.1 (h + w) (h + w))
        (L.slabWord mid (h + w) b ++ pairEdge L u v M (h + w))
        (pairEdge L u v M mid ++ B) →
      WordIsotopic (L.endsAt (h - w))
        (levelEnds (L.acrossEnd (h + w)) fun k => pairPlan u v h (M 1) (L.height (.inl u))
          (L.height (.inl v)) k.1 (h + w) (h + w))
        (L.slabWord (h - w) mid a ++ L.slabWord mid (h + w) b ++ pairEdge L u v M (h + w))
        (pairEdge L u v M (h - w) ++ (A ++ B)) := by
    intro a b A B hS wA wB
    have pa := hL.isPath_slabWord hS hm₁
    obtain ⟨x, hx, hx'⟩ := isPath_append_iff.1 wB.isPath_right
    obtain ⟨y, hy, hy'⟩ := isPath_append_iff.1 wA.isPath_left
    obtain rfl := pa.tgt_unique hy
    obtain rfl := hy'.tgt_unique hx
    have e₁ := wB.appendLeft pa
    have e₂ := wA.appendRight hx'
    simp only [List.append_assoc] at e₁ e₂ ⊢
    exact e₁.trans e₂
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have sa := (T.isSlab (.inl ⟨rfl, rfl⟩)).1 hlt
    have sb := (T.isSlab (.inr ⟨rfl, rfl⟩)).2 hlt
    have hab' : (L.height (.inl b) + L.height (.inl a)) / 2 = mid := by rw [hmid]; ring
    have := glue sa
      (T.wordIsotopic_slab_first H F hlt.ne sa le_rfl hm₂ (fun _ => le_rfl)
        fun h' => absurd h' hlt.not_gt)
      (T.wordIsotopic_slab_last H F hlt.ne sb hm₀ le_rfl (fun h' => absurd h' hlt.not_gt)
        fun _ => hab'.le)
    exact this.trans ((T.wordIsotopic_drawnWord H).1 hlt this.isPath_right)
  · have sa := (T.isSlab (.inr ⟨rfl, rfl⟩)).1 hlt
    have sb := (T.isSlab (.inl ⟨rfl, rfl⟩)).2 hlt
    have hab' : (L.height (.inl a) + L.height (.inl b)) / 2 = mid := by rw [hmid]; ring
    have := glue sa
      (T.wordIsotopic_slab_last H F hlt.ne' sa le_rfl hm₂ (fun _ => hab'.ge)
        fun h' => absurd h' hlt.not_gt)
      (T.wordIsotopic_slab_first H F hlt.ne' sb hm₀ le_rfl (fun h' => absurd h' hlt.not_gt)
        fun _ => le_rfl)
    rw [pairWord, hab']
    exact this.trans ((T.wordIsotopic_drawnWord H).2 hlt this.isPath_right)

end IsStraightWindow

end Layout

end Canon.Skein.RibbonLevel

end

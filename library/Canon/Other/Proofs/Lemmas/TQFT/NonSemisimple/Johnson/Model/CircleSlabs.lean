import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BranchOrder

/-!
# The slices at a circle of the model graph

From the bottom of the zone of a hole the circle shows a minimum, four crossings with the right leg
and its mirror, behind and then in front, and a maximum.

## Main results

* `Canon.JohnsonModel.isWordPicture_circleWord`
-/

noncomputable section

open Real Set

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)
open Skein (RibbonPicture IsSlab IsWordPicture)
open SlicedTangle (Slice IsPath)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Layout

variable (l : Layout)

/-- The height at which the zone of a hole begins. -/
def bottom (i : ℕ) : ℝ := holeAbscissa i - 7 / 5

/-- The holes that share the side of hole `i` of the upper coupon end here. -/
def zoneTop (i : ℕ) : ℕ := if i ≤ l.pair then l.pair + 1 else l.genus

/-- The height on a circle at a level. -/
def ringLevel (i : ℕ) (σ : ℝ) : ℝ := holeAbscissa i + 3 / 4 + σ / 20

lemma bottom_succ (i : ℕ) : bottom (i + 1) = holeAbscissa i + 8 / 5 := by
  simp only [bottom, holeAbscissa]
  push_cast
  ring

lemma armLevel_ringLevel (i : ℕ) (σ : ℝ) : armLevel i (ringLevel i σ) = σ := by
  simp only [armLevel, ringLevel]
  ring

lemma sqrt_two_mem : √2 ∈ Ioo (7 / 5 : ℝ) (3 / 2) :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-! ### The abscissa of an arm -/

/-- The abscissa of a point of a circle with the given cosine. -/
def armAbscissa (u : ℝ) : ℝ := (l.centre - 1 / 2) * (1 + spread l u)

lemma strictMono_armAbscissa : StrictMono l.armAbscissa := fun u v h => by
  have := spread_strictMono l h
  have := four_le_centre l
  unfold armAbscissa
  nlinarith

lemma armAbscissa_zero : l.armAbscissa 0 = l.centre - 1 / 2 := by
  rw [armAbscissa, spread, zero_add, smoothTransition_half]
  ring

lemma armAbscissa_of_le {u : ℝ} (hu : u ≤ -(1 / 2)) : l.armAbscissa u = (1 + u) / 4 := by
  obtain ⟨m, hm⟩ : ∃ m, m = l.centre - 1 / 2 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by linarith [four_le_centre l]
  rw [armAbscissa, spread, smoothTransition.zero_of_nonpos (by linarith), ← hm]
  field_simp
  ring

lemma armAbscissa_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) :
    l.armAbscissa u = 2 * l.centre - 1 - (1 - u) / 4 := by
  obtain ⟨m, hm⟩ : ∃ m, m = l.centre - 1 / 2 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by linarith [four_le_centre l]
  rw [armAbscissa, spread, smoothTransition.one_of_one_le (by linarith),
    show 2 * l.centre - 1 = 2 * m by linarith, ← hm]
  field_simp
  ring

lemma armCos_mem {σ : ℝ} (hσ : σ ^ 2 ≤ 2) (b : Bool) : armCos b σ ∈ Icc (-1 : ℝ) 1 := by
  have h := armCos_sq hσ b
  constructor <;> nlinarith [sq_nonneg (σ - armCos b σ)]

lemma armAbscissa_mem {σ : ℝ} (hσ : σ ^ 2 ≤ 2) (b : Bool) :
    l.armAbscissa (armCos b σ) ∈ Icc (0 : ℝ) (2 * l.centre - 1) := by
  obtain ⟨h1, h2⟩ := armCos_mem hσ b
  have h0 := l.armAbscissa_of_le (u := -1) (by norm_num)
  have h3 := l.armAbscissa_of_ge (u := 1) (by norm_num)
  constructor
  · linarith [l.strictMono_armAbscissa.monotone h1]
  · linarith [l.strictMono_armAbscissa.monotone h2]

variable {σ : ℝ}

lemma armCos_false_le_neg_half (hσ : σ ≤ 0) : armCos false σ ≤ -(1 / 2) := by
  have := Real.sqrt_nonneg (2 - σ ^ 2)
  simp only [armCos, cond_false]
  rcases le_or_gt σ (-1) with h | h
  · linarith
  · linarith [(Real.one_le_sqrt).2 (show 1 ≤ 2 - σ ^ 2 by nlinarith)]

lemma half_le_armCos_true (hσ : 0 ≤ σ) : 1 / 2 ≤ armCos true σ := by
  have := Real.sqrt_nonneg (2 - σ ^ 2)
  simp only [armCos, cond_true]
  rcases le_or_gt 1 σ with h | h
  · linarith
  · linarith [(Real.one_le_sqrt).2 (show 1 ≤ 2 - σ ^ 2 by nlinarith)]

lemma armCos_true_nonneg (hσ : -1 ≤ σ) : 0 ≤ armCos true σ := by
  have := Real.sqrt_nonneg (2 - σ ^ 2)
  simp only [armCos, cond_true]
  rcases le_or_gt 0 σ with h | h
  · linarith
  · linarith [(Real.one_le_sqrt).2 (show 1 ≤ 2 - σ ^ 2 by nlinarith)]

lemma armCos_true_nonpos (hσ : σ ≤ -1) : armCos true σ ≤ 0 := by
  simp only [armCos, cond_true]
  linarith [(Real.sqrt_le_one).2 (show 2 - σ ^ 2 ≤ 1 by nlinarith)]

lemma armCos_false_nonneg (hσ : 1 ≤ σ) : 0 ≤ armCos false σ := by
  simp only [armCos, cond_false]
  linarith [(Real.sqrt_le_one).2 (show 2 - σ ^ 2 ≤ 1 by nlinarith)]

lemma armCos_false_nonpos (hσ : σ ≤ 1) : armCos false σ ≤ 0 := by
  have := Real.sqrt_nonneg (2 - σ ^ 2)
  simp only [armCos, cond_false]
  rcases le_or_gt σ 0 with h | h
  · linarith
  · linarith [(Real.one_le_sqrt).2 (show 1 ≤ 2 - σ ^ 2 by nlinarith)]

lemma armCos_true_le_of_le (hσ : σ ≤ -(7 / 5)) : armCos true σ ≤ -(3 / 5) := by
  simp only [armCos, cond_true]
  linarith [(Real.sqrt_le_left (show (0 : ℝ) ≤ 1 / 5 by norm_num)).2
    (show 2 - σ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 by nlinarith)]

lemma le_armCos_false_of_ge (hσ : 7 / 5 ≤ σ) : 3 / 5 ≤ armCos false σ := by
  simp only [armCos, cond_false]
  linarith [(Real.sqrt_le_left (show (0 : ℝ) ≤ 1 / 5 by norm_num)).2
    (show 2 - σ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 by nlinarith)]

lemma strictMonoOn_armCos_true : StrictMonoOn (armCos true) (Iic 0) := fun x hx y hy h => by
  simp only [mem_Iic] at hx hy
  simp only [armCos, cond_true]
  linarith [Real.sqrt_le_sqrt (show 2 - x ^ 2 ≤ 2 - y ^ 2 by nlinarith)]

lemma strictMonoOn_armCos_false : StrictMonoOn (armCos false) (Ici 0) := fun x hx y hy h => by
  simp only [mem_Ici] at hx hy
  simp only [armCos, cond_false]
  linarith [Real.sqrt_le_sqrt (show 2 - y ^ 2 ≤ 2 - x ^ 2 by nlinarith)]

end Layout

open Layout (bottom ringLevel armLevel armCos)

variable (C : Colouring l κ)

/-! ### The order in the zone of a hole -/

/-- The strand `x` is left of `y` where both are between the heights `a` and `b`. -/
def LtOn (a b : ℝ) (x y : Strand l) : Prop :=
  ∀ h ∈ Icc a b, h ∈ Icc (branch C x).lo (branch C x).hi →
    h ∈ Icc (branch C y).lo (branch C y).hi →
      (branch C x).point h 0 < (branch C y).point h 0

/-- Rows in order that span a slab, and what lies between them, make a slab. -/
lemma isSlab_of_ltOn {L M R : List (Strand l)} {a b : ℝ}
    (hspan : ∀ x ∈ L ++ R, (branch C x).lo ≤ a ∧ b ≤ (branch C x).hi)
    (hL : L.Pairwise (LtOn C a b)) (hR : R.Pairwise (LtOn C a b))
    (hLM : ∀ x ∈ L, ∀ z ∈ M, LtOn C a b x z) (hMR : ∀ z ∈ M, ∀ y ∈ R, LtOn C a b z y)
    (hLR : ∀ x ∈ L, ∀ y ∈ R, LtOn C a b x y)
    (hex : ∀ x, ∀ h ∈ Icc a b, h ∈ Icc (branch C x).lo (branch C x).hi → x ∈ L ∨ x ∈ M ∨ x ∈ R) :
    IsSlab (branch C) L M R a b := by
  have hs : ∀ x ∈ L ++ R, ∀ h ∈ Icc a b, h ∈ Icc (branch C x).lo (branch C x).hi :=
    fun x hx h hh => ⟨(hspan x hx).1.trans hh.1, hh.2.trans (hspan x hx).2⟩
  refine ⟨fun x hx => hspan x (List.mem_append_left _ hx),
    fun x hx => hspan x (List.mem_append_right _ hx), hL.imp_of_mem fun hx hy h z hz => ?_,
    hR.imp_of_mem fun hx hy h z hz => ?_, fun x hx z hz h hh h' => ?_,
    fun z hz y hy h hh h' => ?_, fun x hx y hy h hh => ?_, hex⟩
  · exact h z hz (hs _ (List.mem_append_left _ hx) z hz) (hs _ (List.mem_append_left _ hy) z hz)
  · exact h z hz (hs _ (List.mem_append_right _ hx) z hz) (hs _ (List.mem_append_right _ hy) z hz)
  · exact hLM x hx z hz h hh (hs x (List.mem_append_left _ hx) h hh) h'
  · exact hMR z hz y hy h hh h' (hs y (List.mem_append_right _ hy) h hh)
  · exact hLR x hx y hy h hh (hs x (List.mem_append_left _ hx) h hh)
      (hs y (List.mem_append_right _ hy) h hh)

lemma pairwise_ltOn {row : List (Strand l)} (h : row.Pairwise (Before C)) {a b : ℝ}
    (hb : ∀ x ∈ row, b < (branch C x).hi) : row.Pairwise (LtOn C a b) :=
  h.imp_of_mem fun hx _ h z hz h1 h2 => h z h1 h2 (.inl (hz.2.trans_lt (hb _ hx)))

variable (i : Fin l.genus)

/-- The strands of the zone beyond its circle, in the spine or, in the same order, its mirror. -/
def zoneHalf (m : Bool) : List (Strand l) :=
  sideStrands m (holes l (i + 1) (l.zoneTop i)) 0 ++ [.leg i false m]

/-- The two arms and the two legs in the middle of a zone. -/
def zoneMiddle : List (Strand l) :=
  [.arm i false, .arm i true, .leg i true false, .leg i true true]

lemma lt_zoneTop : i.1 < l.zoneTop i ∧ l.zoneTop i ≤ l.genus := by
  unfold Layout.zoneTop
  have := i.2
  have := l.pair_lt
  split_ifs <;> omega

lemma holes_zone :
    holes l i (l.zoneTop i) = holes l (i + 1) (l.zoneTop i) ++ [i] :=
  holes_eq_append_singleton (lt_zoneTop i).1 i.2

lemma sideStrands_zone (m : Bool) : sideStrands m (holes l i (l.zoneTop i)) 0 =
    sideStrands m (holes l (i + 1) (l.zoneTop i)) 0 ++ [.leg i false m, .leg i true m] := by
  simp [holes_zone, sideStrands]

lemma rowStrands_zone : rowStrands (holes l i (l.zoneTop i)) 0 =
    zoneHalf i false ++ [.leg i true false, .leg i true true] ++ (zoneHalf i true).reverse := by
  simp [rowStrands, sideStrands_zone, zoneHalf]

lemma mem_zoneHalf {m : Bool} {x : Strand l} (hx : x ∈ zoneHalf i m) :
    ∃ j s, x = .leg j s m ∧ j.1 ∈ Finset.Ico i.1 (l.zoneTop i) ∧ (j = i → s = false) := by
  simp only [zoneHalf, sideStrands, List.take_zero, List.map_nil, List.append_nil, List.mem_append,
    List.mem_flatMap, mem_holes, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨j, ⟨hj, hj'⟩, hx⟩ | rfl
  · obtain ⟨s, rfl⟩ : ∃ s, x = .leg j s m := by rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    exact ⟨j, s, rfl, Finset.mem_Ico.2 ⟨by omega, hj'⟩, fun e => absurd hj (by subst e; omega)⟩
  · exact ⟨i, false, rfl, Finset.mem_Ico.2 ⟨le_rfl, (lt_zoneTop i).1⟩, fun _ => rfl⟩

/-- A top for the zone of a circle: below all ends of legs and above the circle. -/
structure IsCircleTop (e : ℝ) : Prop where
  gt : holeAbscissa i + 3 / 4 + √2 / 20 < e
  le : e ≤ holeAbscissa i + 13 / 10
  lt_endHeight : ∀ m, e < l.endHeight i m

variable {i} {e : ℝ}

lemma zone_span (he : IsCircleTop i e) {j : Fin l.genus}
    (hj : j.1 ∈ Finset.Ico i.1 (l.zoneTop i)) (s m : Bool) :
    (branch C (.leg j s m)).lo ≤ bottom i ∧ e < (branch C (.leg j s m)).hi := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
  constructor
  · show l.startHeight j m ≤ _
    have hi3 := Layout.three_le_holeAbscissa i
    unfold Layout.startHeight Layout.bottom
    unfold Layout.zoneTop at h2
    split_ifs with h3
    · linarith [(Layout.lowerTop_mem m).2]
    · split_ifs at h2 with h4
      · omega
      · linarith [Layout.holeAbscissa_add_three_le (not_le.1 h4), (l.upperTop_mem m).2]
  · show e < l.endHeight j m
    rcases h1.lt_or_eq with h | h
    · have := Layout.holeAbscissa_add_three_le h
      have h0 := he.le
      unfold Layout.endHeight
      split_ifs with h'
      · rw [h'] at this
        linarith [(l.upperBottom_mem m).1]
      · linarith [(Layout.loopTop_mem j m).1]
    · exact h ▸ he.lt_endHeight m

lemma leg_in_band {j : Fin l.genus} {s m : Bool} {h : ℝ} (hij : i ≤ j)
    (hh : h ∈ Icc (holeAbscissa i + 3 / 4 - √2 / 20) (holeAbscissa i + 3 / 4 + √2 / 20)) :
    (if j = i ∧ s = true then fold l m ((branch C (.leg j s m)).point h 0) = 3 / 2
      else fold l m ((branch C (.leg j s m)).point h 0) < -(13 / 10)) := by
  obtain ⟨h1, h2⟩ := Layout.sqrt_two_mem
  have hc : holeAbscissa i ≤ holeAbscissa j := by
    rcases hij.lt_or_eq with h' | h'
    · linarith [Layout.holeAbscissa_add_three_le (show (i : ℕ) < j from h')]
    · rw [h']
  have h3 := Layout.three_le_holeAbscissa i
  rw [fold_branch_leg, Layout.legAbscissa_eq_leg
    (by linarith [(Layout.loopTop_mem j m).1, hh.2])]
  split_ifs with hc'
  · obtain ⟨rfl, rfl⟩ := hc'
    exact l.rightLeg_of_beside ⟨by
      rw [abs_of_nonneg (by linarith [hh.1])]; linarith [hh.1], abs_le.2 ⟨by linarith [hh.1], by
      linarith [hh.2]⟩⟩
  · cases s with
    | false => exact l.leftLeg_lt j.2 fun _ => by linarith [hh.1]
    | true =>
      have hlt : (i : ℕ) < j := lt_of_le_of_ne hij fun e => hc' ⟨(Fin.ext e).symm, rfl⟩
      show l.rightLeg j h < _
      rw [l.rightLeg_of_swing_zero (le_abs.2 (.inr (by
        linarith [Layout.holeAbscissa_add_three_le hlt, hh.2])))]
      exact l.base_lt j.2 fun _ => by linarith [hh.1]

lemma arm_level_sq {b : Bool} {h : ℝ}
    (hh : h ∈ Icc (branch C (.arm i b)).lo (branch C (.arm i b)).hi) :
    armLevel i h ^ 2 ≤ 2 := by
  have h0 : h ∈ Icc (holeAbscissa i + 3 / 4 - √2 / 20) (holeAbscissa i + 3 / 4 + √2 / 20) := hh
  rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg 2),
    abs_le]
  simp only [Layout.armLevel]
  constructor <;> linarith [h0.1, h0.2]

/-- A slab of a zone is in order as soon as its four middle strands are. -/
lemma isSlab_zone (he : IsCircleTop i e) {a b : ℝ} (ha : bottom i ≤ a) (hb : b ≤ e)
    {L M R : List (Strand l)} (hmem : ∀ x, x ∈ zoneMiddle i ↔ x ∈ L ∨ x ∈ M ∨ x ∈ R)
    (hspan : ∀ t, .arm i t ∈ L ++ R → (branch C (.arm i t)).lo ≤ a ∧ b ≤ (branch C (.arm i t)).hi)
    (hL : L.Pairwise (LtOn C a b)) (hR : R.Pairwise (LtOn C a b))
    (hLM : ∀ x ∈ L, ∀ z ∈ M, LtOn C a b x z) (hMR : ∀ z ∈ M, ∀ y ∈ R, LtOn C a b z y)
    (hLR : ∀ x ∈ L, ∀ y ∈ R, LtOn C a b x y) :
    IsSlab (branch C) (zoneHalf i false ++ L) M (R ++ (zoneHalf i true).reverse) a b := by
  have hin : i.1 ∈ Finset.Ico i.1 (l.zoneTop i) := Finset.mem_Ico.2 ⟨le_rfl, (lt_zoneTop i).1⟩
  have hlegs : ∀ {j : Fin l.genus} {s m : Bool}, j.1 ∈ Finset.Ico i.1 (l.zoneTop i) →
      (branch C (.leg j s m)).lo ≤ a ∧ b < (branch C (.leg j s m)).hi := fun {j s m} hj =>
    ⟨(zone_span C he hj s m).1.trans ha, hb.trans_lt (zone_span C he hj s m).2⟩
  have hrow := pairwise_ltOn C (pairwise_rowStrands (C := C)
    (pairwise_holes (l := l) (a := i.1) (b := l.zoneTop i)) 0) (a := a) (b := b) fun x hx => by
      rw [rowStrands_zone] at hx
      simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with (hx | rfl | rfl) | hx
      · obtain ⟨j, s, rfl, hj, -⟩ := mem_zoneHalf i hx; exact (hlegs hj).2
      · exact (hlegs hin).2
      · exact (hlegs hin).2
      · obtain ⟨j, s, rfl, hj, -⟩ := mem_zoneHalf i hx; exact (hlegs hj).2
  rw [rowStrands_zone, List.pairwise_append, List.pairwise_append] at hrow
  obtain ⟨⟨hP0, -, hPR⟩, hQ0, hRQ⟩ := hrow
  have key : ∀ {m : Bool} {x : Strand l} {t : Bool}, x ∈ zoneHalf i m →
      ∀ h ∈ Icc (branch C (.arm i t)).lo (branch C (.arm i t)).hi,
        fold l m ((branch C x).point h 0) < -(13 / 10) ∧
          (branch C (.arm i t)).point h 0 ∈ Icc (0 : ℝ) (2 * l.centre - 1) := by
    intro m x t hx h hh
    obtain ⟨j, s, rfl, hj, hs⟩ := mem_zoneHalf i hx
    have := leg_in_band C (s := s) (m := m)
      (show i ≤ j from (Finset.mem_Ico.1 hj).1) (h := h) hh
    rw [if_neg fun hc => by simp [hs hc.1] at hc] at this
    exact ⟨this, l.armAbscissa_mem (arm_level_sq C hh) t⟩
  have hl : ∀ x ∈ zoneHalf i false, ∀ z ∈ zoneMiddle i, LtOn C a b x z := by
    intro x hx z hz
    simp only [zoneMiddle, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    iterate 2
      intro h _ _ h2
      obtain ⟨k1, k2, -⟩ := key hx h h2
      simp only [fold, cond_false] at k1
      linarith
    all_goals exact hPR x hx _ (by simp)
  have hr : ∀ z ∈ zoneMiddle i, ∀ y ∈ (zoneHalf i true).reverse, LtOn C a b z y := by
    intro z hz y hy
    simp only [zoneMiddle, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    iterate 2
      intro h _ h2 _
      obtain ⟨k1, -, k3⟩ := key (List.mem_reverse.1 hy) h h2
      simp only [fold, cond_true] at k1
      linarith
    all_goals exact hRQ _ (by simp) y hy
  refine isSlab_of_ltOn C (fun x hx => ?_) (List.pairwise_append.2 ⟨hP0, hL, fun x hx z hz =>
    hl x hx z ((hmem z).2 (.inl hz))⟩) (List.pairwise_append.2 ⟨hR, hQ0, fun z hz y hy =>
    hr z ((hmem z).2 (.inr (.inr hz))) y hy⟩) ?_ ?_ ?_ fun x h hh hx => ?_
  · simp only [List.mem_append, List.mem_reverse] at hx
    have hzh : ∀ {m}, x ∈ zoneHalf i m → (branch C x).lo ≤ a ∧ b ≤ (branch C x).hi := fun h => by
      obtain ⟨j, s, rfl, hj, -⟩ := mem_zoneHalf i h
      exact ⟨(hlegs hj).1, (hlegs hj).2.le⟩
    have hmid : x ∈ L ++ R → (branch C x).lo ≤ a ∧ b ≤ (branch C x).hi := fun hx' => by
      have := (hmem x).2 (by simp only [List.mem_append] at hx'; tauto)
      simp only [zoneMiddle, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl
      exacts [hspan _ hx', hspan _ hx', ⟨(hlegs hin).1, (hlegs hin).2.le⟩,
        ⟨(hlegs hin).1, (hlegs hin).2.le⟩]
    rcases hx with (hx | hx) | hx | hx
    exacts [hzh hx, hmid (List.mem_append_left _ hx), hmid (List.mem_append_right _ hx), hzh hx]
  · intro x hx z hz
    rcases List.mem_append.1 hx with hx | hx
    exacts [hl x hx z ((hmem z).2 (.inr (.inl hz))), hLM x hx z hz]
  · intro z hz y hy
    rcases List.mem_append.1 hy with hy | hy
    exacts [hMR z hz y hy, hr z ((hmem z).2 (.inr (.inl hz))) y hy]
  · intro x hx y hy
    rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
    exacts [hl x hx y ((hmem y).2 (.inr (.inr hy))), hRQ x (List.mem_append_left _ hx) y hy,
      hLR x hx y hy, hr x ((hmem x).2 (.inl hx)) y hy]
  · have hzone : h ∈ Icc (bottom i) (holeAbscissa i + 13 / 10) :=
      ⟨ha.trans hh.1, (hh.2.trans hb).trans he.le⟩
    have hmid : x ∈ zoneMiddle i ∨ x ∈ zoneHalf i false ∨ x ∈ zoneHalf i true := by
      rcases branch_of_mem_zone C (i := i.1) ⟨hzone.1, hzone.2.trans (by linarith)⟩ hx with
        ⟨j, s, m, rfl, hij, hside, -⟩ | ⟨t, j, rfl, hj⟩
      · have hj : j.1 < l.zoneTop i := by
          unfold Layout.zoneTop
          split_ifs with hi
          · rcases hside hi with hj | ⟨e, hu⟩
            · omega
            · rw [e] at hzone
              linarith [(l.upperTop_mem m).1, hzone.2]
          · exact j.2
        rcases eq_or_ne j i with rfl | hne
        · cases s <;> cases m <;> simp [zoneMiddle, zoneHalf]
        · have : i < j := lt_of_le_of_ne hij fun e => hne e.symm
          cases s <;> cases m <;>
            simp [zoneHalf, sideStrands, mem_holes, hj, this]
      · obtain rfl := Fin.ext hj
        cases t <;> simp [zoneMiddle]
    rcases hmid with hx' | hx' | hx'
    · rcases (hmem x).1 hx' with h' | h' | h' <;> simp [h']
    · simp [hx']
    · simp [hx']

/-! ### The slices -/

variable {C} {B : Boxes C Coupon} (hP : (pieces C B).IsValid)

/-- The heights of the coupons. -/
lemma coupon_height {d : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × CouponLabel κ Coupon}
    (hd : d ∈ (RibbonPicture.ofGraph hP.toGraph).coupons) (p : Icc (0 : ℝ × ℝ) 1) :
    d.1 p 1 ∈ Icc (-1 : ℝ) (-(3 / 4)) ∨
      d.1 p 1 ∈ Icc (l.upperBottom false) (l.upperTop true) := by
  obtain ⟨c, rfl⟩ := hd
  show couponSquare l c p 1 ∈ _ ∨ couponSquare l c p 1 ∈ _
  obtain ⟨⟨-, h1⟩, -, h2⟩ := p.2
  simp only [Prod.snd_zero, Prod.snd_one] at h1 h2
  have key : ∀ k : Fin 4, couponSquare l k p 1 ∈ Icc (-1 : ℝ) (-(3 / 4)) ∨
      couponSquare l k p 1 ∈ Icc (l.upperBottom false) (l.upperTop true) := by
    intro k
    fin_cases k <;> [left; left; right; right] <;>
      simp [couponSquare, Skein.flatCoupon, Layout.upperBottom, Layout.upperTop] <;>
      constructor <;> linarith
  exact key c

lemma coupon_notMem_zone (he : IsCircleTop i e) {a b : ℝ} (ha : bottom i ≤ a) (hb : b ≤ e) :
    ∀ d ∈ (RibbonPicture.ofGraph hP.toGraph).coupons, ∀ p, d.1 p 1 ∉ Icc a b := by
  intro d hd p hp
  have h3 := Layout.three_le_holeAbscissa i
  have := he.le
  have h0 : bottom i ≤ d.1 p 1 ∧ d.1 p 1 ≤ e := ⟨ha.trans hp.1, hp.2.trans hb⟩
  rcases coupon_height hP hd p with h | h
  · simp only [Layout.bottom] at h0
    linarith [h.2]
  · rcases le_or_gt i.1 l.pair with hi | hi
    · have : holeAbscissa i ≤ holeAbscissa l.pair := by
        rcases hi.lt_or_eq with h' | h'
        · linarith [Layout.holeAbscissa_add_three_le h']
        · rw [h']
      linarith [h.1, (l.upperBottom_mem false).1]
    · simp only [Layout.bottom] at h0
      linarith [h.2, Layout.holeAbscissa_add_three_le hi, (l.upperTop_mem true).2]

lemma point_arm (t : Bool) (h : ℝ) : (branch C (.arm i t)).point h 0 =
    l.armAbscissa (armCos t (armLevel i h)) := rfl

lemma point_right {h : ℝ}
    (hh : h ∈ Icc (holeAbscissa i + 3 / 4 - √2 / 20) (holeAbscissa i + 3 / 4 + √2 / 20)) :
    (branch C (.leg i true false)).point h 0 = 3 / 2 ∧
      (branch C (.leg i true true)).point h 0 = 2 * l.centre - 3 / 2 := by
  have h1 := leg_in_band C (j := i) (s := true) (m := false) le_rfl hh
  have h2 := leg_in_band C (j := i) (s := true) (m := true) le_rfl hh
  simp only [and_self, if_true, fold, cond_false, cond_true] at h1 h2
  exact ⟨h1, by linarith⟩

/-- An arm that moves across a leg of the middle makes a crossing. -/
lemma exists_crossing {t : Bool} {x : Strand l} {T σ₀ σ₁ : ℝ} (hσ : σ₀ < σ₁)
    (hmono : StrictMonoOn (armCos t) (Icc σ₀ σ₁))
    (hx : ∀ h ∈ Icc (ringLevel i σ₀) (ringLevel i σ₁), (branch C x).point h 0 = T)
    (h0 : l.armAbscissa (armCos t σ₀) < T) (h1 : T < l.armAbscissa (armCos t σ₁)) :
    ∃ m ∈ Ioo (ringLevel i σ₀) (ringLevel i σ₁),
      (∀ y ∈ Ico (ringLevel i σ₀) m,
        (branch C (.arm i t)).point y 0 < (branch C x).point y 0) ∧
      (∀ y ∈ Ioc m (ringLevel i σ₁),
        (branch C x).point y 0 < (branch C (.arm i t)).point y 0) ∧
      (branch C (.arm i t)).point m 0 = (branch C x).point m 0 := by
  have hab : ringLevel i σ₀ ≤ ringLevel i σ₁ := by simp only [Layout.ringLevel]; linarith
  set X : ℝ → ℝ := fun h => (branch C (.arm i t)).point h 0
  have hX : StrictMonoOn X (Icc (ringLevel i σ₀) (ringLevel i σ₁)) := fun y hy z hz hyz =>
    l.strictMono_armAbscissa (hmono
      (by simp only [Layout.ringLevel, Layout.armLevel, mem_Icc] at hy ⊢; constructor <;> linarith)
      (by simp only [Layout.ringLevel, Layout.armLevel, mem_Icc] at hz ⊢; constructor <;> linarith)
      (by simp only [Layout.armLevel]; linarith))
  obtain ⟨m, hm, hmT⟩ := intermediate_value_Ioo hab
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_branch C
      (.arm i t))).continuousOn
    (show T ∈ Ioo (X (ringLevel i σ₀)) (X (ringLevel i σ₁)) by
      simp only [X, point_arm, Layout.armLevel_ringLevel]; exact ⟨h0, h1⟩)
  have hmT' : X m = T := hmT
  refine ⟨m, hm, fun y hy => ?_, fun y hy => ?_, hmT'.trans (hx m (Ioo_subset_Icc_self hm)).symm⟩
  · have hy' : y ∈ Icc (ringLevel i σ₀) (ringLevel i σ₁) := ⟨hy.1, hy.2.le.trans hm.2.le⟩
    rw [hx y hy', ← hmT']
    exact hX hy' (Ioo_subset_Icc_self hm) hy.2
  · have hy' : y ∈ Icc (ringLevel i σ₀) (ringLevel i σ₁) := ⟨hm.1.le.trans hy.1.le, hy.2⟩
    rw [hx y hy', ← hmT']
    exact hX (Ioo_subset_Icc_self hm) hy' hy.1

lemma tips_zoneHalf (m : Bool) : (zoneHalf i m).map (fun x => (branch C x).tip) =
    (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i]).map
      fun a => bif m then a.flip else a := by
  rw [zoneHalf, List.map_append, List.map_append, tips_sideStrands]
  simp only [List.take_zero, List.append_nil]
  rfl

lemma tips_reverse_zoneHalf : (zoneHalf i true).reverse.map (fun x => (branch C x).tip) =
    Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i]) := by
  rw [List.map_reverse, tips_zoneHalf, Colouring.mirrorEnds, List.map_reverse]
  rfl

/-! ### The middle of a zone -/

lemma armLevel_mem {σ σ' h : ℝ} (hh : h ∈ Icc (ringLevel i σ) (ringLevel i σ')) :
    armLevel i h ∈ Icc σ σ' := by
  simp only [Layout.ringLevel, mem_Icc] at hh
  simp only [Layout.armLevel, mem_Icc]
  constructor <;> linarith

lemma mem_band {σ σ' h : ℝ} (h1 : -(7 / 5) ≤ σ) (h2 : σ' ≤ 7 / 5)
    (hh : h ∈ Icc (ringLevel i σ) (ringLevel i σ')) :
    h ∈ Icc (holeAbscissa i + 3 / 4 - √2 / 20) (holeAbscissa i + 3 / 4 + √2 / 20) := by
  have := Layout.sqrt_two_mem.1
  simp only [Layout.ringLevel, mem_Icc] at hh ⊢
  constructor <;> linarith

lemma bottom_le_ringLevel {σ : ℝ} (hσ : -(7 / 5) ≤ σ) : bottom i ≤ ringLevel i σ := by
  simp only [Layout.bottom, Layout.ringLevel]
  linarith

lemma ringLevel_le_top (he : IsCircleTop i e) {σ : ℝ} (hσ : σ ≤ 7 / 5) : ringLevel i σ ≤ e := by
  have := Layout.sqrt_two_mem.1
  have := he.gt
  simp only [Layout.ringLevel]
  linarith

variable (C) in
lemma arm_span {σ σ' : ℝ} (h : -(7 / 5) ≤ σ) (h' : σ' ≤ 7 / 5) (t : Bool) :
    (branch C (.arm i t)).lo ≤ ringLevel i σ ∧ ringLevel i σ' ≤ (branch C (.arm i t)).hi := by
  have := Layout.sqrt_two_mem.1
  simp only [branch, Layout.ringLevel]
  constructor <;> linarith

lemma right_span (he : IsCircleTop i e) (u : Bool) {a b : ℝ} (ha : bottom i ≤ a) (hb : b ≤ e) :
    (branch C (.leg i true u)).lo ≤ a ∧ b ≤ (branch C (.leg i true u)).hi := by
  have hin : i.1 ∈ Finset.Ico i.1 (l.zoneTop i) := Finset.mem_Ico.2 ⟨le_rfl, (lt_zoneTop i).1⟩
  exact ⟨(zone_span C he hin true u).1.trans ha, hb.trans (zone_span C he hin true u).2.le⟩

lemma ltOn_rightLegs (he : IsCircleTop i e) {a b : ℝ} (hb : b ≤ e) :
    LtOn C a b (.leg i true false) (.leg i true true) := by
  have hin : i.1 ∈ Finset.Ico i.1 (l.zoneTop i) := Finset.mem_Ico.2 ⟨le_rfl, (lt_zoneTop i).1⟩
  intro h hh h1 h2
  have := pairwise_rowStrands (C := C) (pairwise_holes (l := l) (a := i.1) (b := l.zoneTop i)) 0
  rw [rowStrands_zone, List.pairwise_append, List.pairwise_append] at this
  exact List.pairwise_pair.1 this.1.2.1 h h1 h2
    (.inl ((hh.2.trans hb).trans_lt (zone_span C he hin true false).2))

lemma ltOn_arm_right_low {a b : ℝ} (hb : b ≤ ringLevel i (-(7 / 5))) (t u : Bool) :
    LtOn C a b (.arm i t) (.leg i true u) := by
  intro h hh h1 _
  obtain ⟨p1, p2⟩ := point_right (C := C) (i := i) h1
  have hσ : armLevel i h ≤ -(7 / 5) := by
    have := hh.2.trans hb
    simp only [Layout.ringLevel] at this
    simp only [Layout.armLevel]
    linarith
  have hu : armCos t (armLevel i h) ≤ -(1 / 2) := by
    cases t
    · exact Layout.armCos_false_le_neg_half (by linarith)
    · linarith [Layout.armCos_true_le_of_le hσ]
  have := l.armAbscissa_of_le hu
  have := four_le_centre l
  cases u <;> rw [point_arm] <;> linarith

lemma ltOn_right_arm_high {a b : ℝ} (ha : ringLevel i (7 / 5) ≤ a) (t u : Bool) :
    LtOn C a b (.leg i true u) (.arm i t) := by
  intro h hh _ h2
  obtain ⟨p1, p2⟩ := point_right (C := C) (i := i) h2
  have hσ : 7 / 5 ≤ armLevel i h := by
    have := ha.trans hh.1
    simp only [Layout.ringLevel] at this
    simp only [Layout.armLevel]
    linarith
  have hu : 1 / 2 ≤ armCos t (armLevel i h) := by
    cases t
    · linarith [Layout.le_armCos_false_of_ge hσ]
    · exact Layout.half_le_armCos_true (by linarith)
  have := l.armAbscissa_of_ge hu
  have := four_le_centre l
  cases u <;> rw [point_arm] <;> linarith

lemma ltOn_arms {σ σ' : ℝ} (h1 : -(7 / 5) ≤ σ) (h2 : σ' ≤ 7 / 5) :
    LtOn C (ringLevel i σ) (ringLevel i σ') (.arm i false) (.arm i true) := by
  intro h hh _ _
  obtain ⟨k1, k2⟩ := armLevel_mem hh
  rw [point_arm, point_arm]
  refine l.strictMono_armAbscissa ?_
  have := Real.sqrt_pos.2 (show 0 < 2 - armLevel i h ^ 2 by nlinarith)
  simp only [Layout.armCos, cond_true, cond_false]
  linarith

lemma ltOn_arm_right {σ σ' : ℝ} (h1 : -(7 / 5) ≤ σ) (h2 : σ' ≤ 0) (u : Bool) :
    LtOn C (ringLevel i σ) (ringLevel i σ') (.arm i false) (.leg i true u) := by
  intro h hh _ _
  obtain ⟨p1, p2⟩ := point_right (C := C) (mem_band h1 (by linarith) hh)
  have hu := Layout.armCos_false_le_neg_half (show armLevel i h ≤ 0 by
    linarith [(armLevel_mem hh).2])
  have := l.armAbscissa_of_le hu
  have := four_le_centre l
  cases u <;> rw [point_arm] <;> linarith

lemma ltOn_right_arm {σ σ' : ℝ} (h1 : 0 ≤ σ) (h2 : σ' ≤ 7 / 5) (u : Bool) :
    LtOn C (ringLevel i σ) (ringLevel i σ') (.leg i true u) (.arm i true) := by
  intro h hh _ _
  obtain ⟨p1, p2⟩ := point_right (C := C) (mem_band (by linarith) h2 hh)
  obtain ⟨k1, k2⟩ := armLevel_mem hh
  have hu := Layout.half_le_armCos_true (show 0 ≤ armLevel i h by linarith)
  have := l.armAbscissa_of_ge hu
  have := (Layout.armCos_mem (show armLevel i h ^ 2 ≤ 2 by nlinarith) true).2
  have := four_le_centre l
  cases u <;> rw [point_arm] <;> linarith

lemma back_depth_neg {m : ℝ} (hm : m ∈ Icc (ringLevel i (-(7 / 5))) (ringLevel i 0)) :
    (branch C (.arm i true)).point m 2 < 0 := by
  have h := Layout.armCos_false_le_neg_half (armLevel_mem hm).2
  show 1 + 4 * (armLevel i m - armCos true (armLevel i m)) < 0
  simp only [Layout.armCos, cond_true, cond_false] at h ⊢
  linarith

lemma two_lt_front_depth {m : ℝ} (hm : m ∈ Icc (ringLevel i 0) (ringLevel i (7 / 5))) :
    2 < (branch C (.arm i false)).point m 2 := by
  have h := Layout.half_le_armCos_true (armLevel_mem hm).1
  show 2 < 1 + 4 * (armLevel i m - armCos false (armLevel i m))
  simp only [Layout.armCos, cond_true, cond_false] at h ⊢
  linarith

lemma point_right_two (u : Bool) (m : ℝ) :
    (branch C (.leg i true u)).point m 2 = bif u then Layout.depth else 0 :=
  place_two l _ _ _

lemma tips_append_zoneHalf (L : List (Strand l)) :
    (zoneHalf i false ++ L).map (fun x => (branch C x).tip) =
      C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ C.left i :: L.map fun x =>
        (branch C x).tip := by
  rw [List.map_append, tips_zoneHalf]
  simp

lemma tips_append_reverse (R : List (Strand l)) :
    (R ++ (zoneHalf i true).reverse).map (fun x => (branch C x).tip) =
      R.map (fun x => (branch C x).tip) ++
        Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i]) := by
  rw [List.map_append, tips_reverse_zoneHalf]

variable (he : IsCircleTop i e)
include he

/-- The slice of the minimum of a circle. -/
lemma isSlice_circleCup :
    Skein.IsSlice (RibbonPicture.ofGraph hP.toGraph)
      ⟨C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i], .cup (C.circle i, true),
        C.legEnd i true :: (C.legEnd i true).flip ::
          Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i])⟩
      (bottom i) (ringLevel i (-(7 / 5))) := by
  have hb := ringLevel_le_top he (show -(7 / 5) ≤ (7 / 5 : ℝ) by norm_num)
  obtain ⟨r1, r2⟩ := Layout.sqrt_two_mem
  refine (isBranched hP).isSlice_cup (L := zoneHalf i false ++ [])
    (R := [.leg i true false, .leg i true true] ++ (zoneHalf i true).reverse)
    (i := .arm i false) (j := .arm i true) (m := holeAbscissa i + 3 / 4 - √2 / 20)
    (tips_append_zoneHalf (C := C) []) (tips_append_reverse (C := C) _)
    (isSlab_zone C he le_rfl hb (fun x => by simp [zoneMiddle]; tauto) (by simp) (by simp)
      (List.pairwise_pair.2 (ltOn_rightLegs he hb)) (by simp) ?_ (by simp))
    ⟨by simp only [Layout.bottom]; linarith, by simp only [Layout.ringLevel]; linarith⟩
    (coupon_notMem_zone hP he le_rfl hb) ⟨rfl, (arm_span C le_rfl (by norm_num) false).2, rfl⟩
    ⟨rfl, (arm_span C le_rfl (by norm_num) true).2, rfl⟩ ?_ fun y hy => ?_
  · intro z hz y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hy
    rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;> exact ltOn_arm_right_low le_rfl _ _
  · have e : armLevel i (holeAbscissa i + 3 / 4 - √2 / 20) = -√2 := by
      simp only [Layout.armLevel]; ring
    simp only [branch, Layout.armPoint, e, Layout.armCos, neg_sq,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sub_self, Real.sqrt_zero, mul_zero]
  · rw [point_arm, point_arm]
    refine l.strictMono_armAbscissa ?_
    have hσ : -√2 < armLevel i y ∧ armLevel i y ≤ -(7 / 5) := by
      obtain ⟨y1, y2⟩ := hy
      simp only [Layout.ringLevel] at y2
      simp only [Layout.armLevel]
      constructor <;> linarith
    have := Real.sqrt_pos.2 (show 0 < 2 - armLevel i y ^ 2 by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
    simp only [Layout.armCos, cond_true, cond_false]
    linarith

/-- The slice in which a circle passes behind the right leg. -/
lemma isSlice_circleBack :
    Skein.IsSlice (RibbonPicture.ofGraph hP.toGraph)
      ⟨C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i, (C.circle i, true)],
        .crossing (C.circle i, false) (C.legEnd i true) false,
        (C.legEnd i true).flip ::
          Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i])⟩
      (ringLevel i (-(7 / 5))) (ringLevel i (-1)) := by
  have hb := ringLevel_le_top he (show -1 ≤ (7 / 5 : ℝ) by norm_num)
  have ha := bottom_le_ringLevel (i := i) (le_refl (-(7 / 5)))
  have h0 : armCos true (-1) = 0 := by norm_num [Layout.armCos]
  have := four_le_centre l
  obtain ⟨m, hm, hlt, hgt, hmeet⟩ := exists_crossing (C := C) (i := i) (t := true)
    (x := .leg i true false) (T := 3 / 2) (show -(7 / 5) < (-1 : ℝ) by norm_num)
    (Layout.strictMonoOn_armCos_true.mono fun x hx => by simp only [mem_Iic]; linarith [hx.2])
    (fun h hh => (point_right (mem_band le_rfl (by norm_num) hh)).1)
    (by
      have hu := Layout.armCos_true_le_of_le (le_refl (-(7 / 5) : ℝ))
      linarith [l.armAbscissa_of_le (show armCos true (-(7 / 5)) ≤ -(1 / 2) by linarith)])
    (by rw [h0, l.armAbscissa_zero]; linarith)
  refine (isBranched hP).isSlice_crossing (L := zoneHalf i false ++ [.arm i false])
    (R := [.leg i true true] ++ (zoneHalf i true).reverse)
    (i := .arm i true) (j := .leg i true false)
    (tips_append_zoneHalf (C := C) _)
    (tips_append_reverse (C := C) _)
    (isSlab_zone C he ha hb (fun x => by simp [zoneMiddle]; tauto) ?_ (by simp) (by simp) ?_ ?_ ?_)
    hm (coupon_notMem_zone hP he ha hb) ⟨rfl, arm_span C le_rfl (by norm_num) true⟩
    ⟨rfl, right_span he false ha hb⟩ hlt hgt hmeet ?_
  · rintro t -
    exact arm_span C le_rfl (by norm_num) t
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl z (rfl | rfl)
    exacts [ltOn_arms le_rfl (by norm_num), ltOn_arm_right le_rfl (by norm_num) false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) x rfl
    · intro h hh _ _
      obtain ⟨-, p2⟩ := point_right (C := C)
        (mem_band le_rfl (show (-1 : ℝ) ≤ 7 / 5 by norm_num) hh)
      have := l.strictMono_armAbscissa.monotone (Layout.armCos_true_nonpos (armLevel_mem hh).2)
      rw [l.armAbscissa_zero] at this
      rw [point_arm]
      linarith
    · exact ltOn_rightLegs he hb
  · simpa using ltOn_arm_right le_rfl (show (-1 : ℝ) ≤ 0 by norm_num) true
  · simpa [point_right_two] using back_depth_neg (C := C) ⟨hm.1.le,
      hm.2.le.trans (by simp only [Layout.ringLevel]; linarith)⟩

/-- The slice in which a circle passes behind the mirrored right leg. -/
lemma isSlice_circleBackMirror :
    Skein.IsSlice (RibbonPicture.ofGraph hP.toGraph)
      ⟨C.legPairs (holes l (i + 1) (l.zoneTop i)) ++
          [C.left i, (C.circle i, true), C.legEnd i true],
        .crossing (C.circle i, false) (C.legEnd i true).flip false,
        Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i])⟩
      (ringLevel i (-1)) (ringLevel i 0) := by
  have hb := ringLevel_le_top he (show 0 ≤ (7 / 5 : ℝ) by norm_num)
  have ha := bottom_le_ringLevel (i := i) (show -(7 / 5) ≤ (-1 : ℝ) by norm_num)
  have h0 : armCos true (-1) = 0 := by norm_num [Layout.armCos]
  have := four_le_centre l
  have hu := Layout.half_le_armCos_true (le_refl (0 : ℝ))
  obtain ⟨m, hm, hlt, hgt, hmeet⟩ := exists_crossing (C := C) (i := i) (t := true)
    (x := .leg i true true) (T := 2 * l.centre - 3 / 2) (show (-1 : ℝ) < 0 by norm_num)
    (Layout.strictMonoOn_armCos_true.mono fun x hx => hx.2)
    (fun h hh => (point_right (mem_band (by norm_num) (by norm_num) hh)).2)
    (by rw [h0, l.armAbscissa_zero]; linarith) (by linarith [l.armAbscissa_of_ge hu])
  refine (isBranched hP).isSlice_crossing
    (L := zoneHalf i false ++ [.arm i false, .leg i true false])
    (R := [] ++ (zoneHalf i true).reverse) (i := .arm i true) (j := .leg i true true)
    (tips_append_zoneHalf (C := C) _)
    (tips_append_reverse (C := C) _)
    (isSlab_zone C he ha hb (fun x => by simp [zoneMiddle]; tauto) ?_
      (List.pairwise_pair.2 (ltOn_arm_right (by norm_num) le_rfl false)) (by simp) ?_ (by simp)
      (by simp))
    hm (coupon_notMem_zone hP he ha hb) ⟨rfl, arm_span C (by norm_num) (by norm_num) true⟩
    ⟨rfl, right_span he true ha hb⟩ hlt hgt hmeet ?_
  · rintro t -
    exact arm_span C (by norm_num) (by norm_num) t
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) z (rfl | rfl)
    · exact ltOn_arms (by norm_num) (by norm_num)
    · exact ltOn_arm_right (by norm_num) le_rfl true
    · intro h hh _ _
      obtain ⟨p1, -⟩ := point_right (C := C)
        (mem_band (show -(7 / 5) ≤ (-1 : ℝ) by norm_num) (by norm_num) hh)
      have := l.strictMono_armAbscissa.monotone (Layout.armCos_true_nonneg (armLevel_mem hh).1)
      rw [l.armAbscissa_zero] at this
      rw [point_arm]
      linarith
    · exact ltOn_rightLegs he hb
  · simpa [point_right_two] using (back_depth_neg (C := C) ⟨le_trans
      (by simp only [Layout.ringLevel]; linarith) hm.1.le, hm.2.le⟩).trans Layout.depth_pos

/-- The slice in which a circle passes in front of the right leg. -/
lemma isSlice_circleFront :
    Skein.IsSlice (RibbonPicture.ofGraph hP.toGraph)
      ⟨C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i],
        .crossing (C.circle i, true) (C.legEnd i true) true,
        (C.legEnd i true).flip :: (C.circle i, false) ::
          Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i])⟩
      (ringLevel i 0) (ringLevel i 1) := by
  have hb := ringLevel_le_top he (show 1 ≤ (7 / 5 : ℝ) by norm_num)
  have ha := bottom_le_ringLevel (i := i) (show -(7 / 5) ≤ (0 : ℝ) by norm_num)
  have h0 : armCos false 1 = 0 := by norm_num [Layout.armCos]
  have := four_le_centre l
  have := Layout.depth_lt_two
  have hu := Layout.armCos_false_le_neg_half (le_refl (0 : ℝ))
  obtain ⟨m, hm, hlt, hgt, hmeet⟩ := exists_crossing (C := C) (i := i) (t := false)
    (x := .leg i true false) (T := 3 / 2) (show (0 : ℝ) < 1 by norm_num)
    (Layout.strictMonoOn_armCos_false.mono fun x hx => hx.1)
    (fun h hh => (point_right (mem_band (by norm_num) (by norm_num) hh)).1)
    (by linarith [l.armAbscissa_of_le hu]) (by rw [h0, l.armAbscissa_zero]; linarith)
  refine (isBranched hP).isSlice_crossing (L := zoneHalf i false ++ [])
    (R := [.leg i true true, .arm i true] ++ (zoneHalf i true).reverse)
    (i := .arm i false) (j := .leg i true false)
    (tips_append_zoneHalf (C := C) _) (tips_append_reverse (C := C) _)
    (isSlab_zone C he ha hb (fun x => by simp [zoneMiddle]; tauto) ?_ (by simp)
      (List.pairwise_pair.2 (ltOn_right_arm le_rfl (by norm_num) true)) (by simp) ?_ (by simp))
    hm (coupon_notMem_zone hP he ha hb) ⟨rfl, arm_span C (by norm_num) (by norm_num) false⟩
    ⟨rfl, right_span he false ha hb⟩ hlt hgt hmeet ?_
  · rintro t -
    exact arm_span C (by norm_num) (by norm_num) t
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) x (rfl | rfl)
    · intro h hh _ _
      obtain ⟨-, p2⟩ := point_right (C := C) (mem_band (show -(7 / 5) ≤ (0 : ℝ) by norm_num)
        (show (1 : ℝ) ≤ 7 / 5 by norm_num) hh)
      have := l.strictMono_armAbscissa.monotone (Layout.armCos_false_nonpos (armLevel_mem hh).2)
      rw [l.armAbscissa_zero] at this
      rw [point_arm]
      linarith
    · exact ltOn_arms (by norm_num) (by norm_num)
    · exact ltOn_rightLegs he hb
    · exact ltOn_right_arm le_rfl (by norm_num) false
  · have := two_lt_front_depth (C := C) (i := i)
      ⟨hm.1.le, hm.2.le.trans (by simp only [Layout.ringLevel]; linarith)⟩
    simp [point_right_two]
    linarith

/-- The slice in which a circle passes in front of the mirrored right leg. -/
lemma isSlice_circleFrontMirror :
    Skein.IsSlice (RibbonPicture.ofGraph hP.toGraph)
      ⟨C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i, C.legEnd i true],
        .crossing (C.circle i, true) (C.legEnd i true).flip true,
        (C.circle i, false) ::
          Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i])⟩
      (ringLevel i 1) (ringLevel i (7 / 5)) := by
  have hb := ringLevel_le_top he (le_refl (7 / 5 : ℝ))
  have ha := bottom_le_ringLevel (i := i) (show -(7 / 5) ≤ (1 : ℝ) by norm_num)
  have h0 : armCos false 1 = 0 := by norm_num [Layout.armCos]
  have := four_le_centre l
  have := Layout.depth_lt_two
  have hu := Layout.le_armCos_false_of_ge (le_refl (7 / 5 : ℝ))
  obtain ⟨m, hm, hlt, hgt, hmeet⟩ := exists_crossing (C := C) (i := i) (t := false)
    (x := .leg i true true) (T := 2 * l.centre - 3 / 2) (show (1 : ℝ) < 7 / 5 by norm_num)
    (Layout.strictMonoOn_armCos_false.mono fun x hx => by simp only [mem_Ici]; linarith [hx.1])
    (fun h hh => (point_right (mem_band (by norm_num) le_rfl hh)).2)
    (by rw [h0, l.armAbscissa_zero]; linarith)
    (by linarith [l.armAbscissa_of_ge (show 1 / 2 ≤ armCos false (7 / 5) by linarith)])
  refine (isBranched hP).isSlice_crossing (L := zoneHalf i false ++ [.leg i true false])
    (R := [.arm i true] ++ (zoneHalf i true).reverse)
    (i := .arm i false) (j := .leg i true true)
    (tips_append_zoneHalf (C := C) _)
    (tips_append_reverse (C := C) _)
    (isSlab_zone C he ha hb (fun x => by simp [zoneMiddle]; tauto) ?_ (by simp) (by simp) ?_ ?_ ?_)
    hm (coupon_notMem_zone hP he ha hb) ⟨rfl, arm_span C (by norm_num) le_rfl false⟩
    ⟨rfl, right_span he true ha hb⟩ hlt hgt hmeet ?_
  · rintro t -
    exact arm_span C (by norm_num) le_rfl t
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl z (rfl | rfl)
    · intro h hh _ _
      obtain ⟨p1, -⟩ := point_right (C := C)
        (mem_band (show -(7 / 5) ≤ (1 : ℝ) by norm_num) le_rfl hh)
      have := l.strictMono_armAbscissa.monotone (Layout.armCos_false_nonneg (armLevel_mem hh).1)
      rw [l.armAbscissa_zero] at this
      rw [point_arm]
      linarith
    · exact ltOn_rightLegs he hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) x rfl
    exacts [ltOn_arms (by norm_num) le_rfl, ltOn_right_arm (by norm_num) le_rfl true]
  · simpa using ltOn_right_arm (show (0 : ℝ) ≤ 1 by norm_num) le_rfl false
  · have := two_lt_front_depth (C := C) (i := i)
      ⟨le_trans (by simp only [Layout.ringLevel]; linarith) hm.1.le, hm.2.le⟩
    simp [point_right_two]
    linarith

/-- The slice of the maximum of a circle. -/
lemma isSlice_circleCap :
    Skein.IsSlice (RibbonPicture.ofGraph hP.toGraph)
      ⟨C.legPairs (holes l (i + 1) (l.zoneTop i)) ++
          [C.left i, C.legEnd i true, (C.legEnd i true).flip], .cap (C.circle i, true),
        Colouring.mirrorEnds (C.legPairs (holes l (i + 1) (l.zoneTop i)) ++ [C.left i])⟩
      (ringLevel i (7 / 5)) e := by
  obtain ⟨r1, r2⟩ := Layout.sqrt_two_mem
  have ha := bottom_le_ringLevel (i := i) (show -(7 / 5) ≤ (7 / 5 : ℝ) by norm_num)
  refine (isBranched hP).isSlice_cap
    (L := zoneHalf i false ++ [.leg i true false, .leg i true true])
    (R := [] ++ (zoneHalf i true).reverse) (i := .arm i false) (j := .arm i true)
    (m := holeAbscissa i + 3 / 4 + √2 / 20)
    (tips_append_zoneHalf (C := C) _)
    (tips_append_reverse (C := C) _)
    (isSlab_zone C he ha le_rfl (fun x => by simp [zoneMiddle]; tauto) (by simp)
      (List.pairwise_pair.2 (ltOn_rightLegs he le_rfl)) (by simp) ?_ (by simp) (by simp))
    ⟨by simp only [Layout.ringLevel]; linarith, he.gt⟩ (coupon_notMem_zone hP he ha le_rfl)
    ⟨rfl, (arm_span C (by norm_num) le_rfl false).1, rfl⟩
    ⟨rfl, (arm_span C (by norm_num) le_rfl true).1, rfl⟩ ?_ fun y hy => ?_
  · intro z hz y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hy
    rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;> exact ltOn_right_arm_high le_rfl _ _
  · have e' : armLevel i (holeAbscissa i + 3 / 4 + √2 / 20) = √2 := by
      simp only [Layout.armLevel]; ring
    simp only [branch, Layout.armPoint, e', Layout.armCos,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sub_self, Real.sqrt_zero, mul_zero]
  · rw [point_arm, point_arm]
    refine l.strictMono_armAbscissa ?_
    have hσ : 7 / 5 ≤ armLevel i y ∧ armLevel i y < √2 := by
      obtain ⟨y1, y2⟩ := hy
      simp only [Layout.ringLevel] at y1
      simp only [Layout.armLevel]
      constructor <;> linarith
    have := Real.sqrt_pos.2 (show 0 < 2 - armLevel i y ^ 2 by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
    simp only [Layout.armCos, cond_true, cond_false]
    linarith

include hP in
/-- The slices of a circle, below what follows it. -/
theorem isWordPicture_circleWord {w : List (Slice κ Coupon)}
    {s : List (TangleEnd κ)} {top : ℝ} (het : e < top)
    (hw : IsWordPicture (RibbonPicture.ofGraph hP.toGraph) w
      (Colouring.rowEnds (C.legPairs (holes l i (l.zoneTop i)))) e top) :
    IsWordPicture (RibbonPicture.ofGraph hP.toGraph)
      (circleWord C i (C.legPairs (holes l (i + 1) (l.zoneTop i))) ++ w) s (bottom i) top := by
  have hlt := fun {σ : ℝ} (h : σ ≤ 7 / 5) => (ringLevel_le_top he h).trans_lt het
  simp only [circleWord, SlicedTangle.encirclingWord, SlicedTangle.braidWord,
    SlicedTangle.passRight, List.map_nil, List.map_cons, List.nil_append, List.append_nil,
    List.cons_append, Slice.whisker]
  refine ⟨ringLevel i (-(7 / 5)), ⟨?_, hlt (by norm_num)⟩, ?_, ringLevel i (-1),
    ⟨?_, hlt (by norm_num)⟩, ?_, ringLevel i 0, ⟨?_, hlt (by norm_num)⟩, ?_, ringLevel i 1,
    ⟨?_, hlt (by norm_num)⟩, ?_, ringLevel i (7 / 5), ⟨?_, hlt le_rfl⟩, ?_, e, ⟨?_, het⟩, ?_, ?_⟩
  case _ => simp only [Layout.bottom, Layout.ringLevel]; linarith
  case _ => simpa using isSlice_circleCup hP he
  case _ => simp only [Layout.ringLevel]; linarith
  case _ => simpa using isSlice_circleBack hP he
  case _ => simp only [Layout.ringLevel]; linarith
  case _ => simpa using isSlice_circleBackMirror hP he
  case _ => simp only [Layout.ringLevel]; linarith
  case _ => simpa using isSlice_circleFront hP he
  case _ => simp only [Layout.ringLevel]; linarith
  case _ => simpa using isSlice_circleFrontMirror hP he
  case _ =>
    have := Layout.sqrt_two_mem.1
    have := he.gt
    simp only [Layout.ringLevel]; linarith
  case _ => simpa using isSlice_circleCap hP he
  convert hw using 1
  simp [Slice.tgt, SlicedTangle.Generator.tgt, holes_zone, Colouring.legPairs, Colouring.rowEnds,
    Colouring.mirrorEnds, Colouring.legEnd]

end Canon.JohnsonModel

end

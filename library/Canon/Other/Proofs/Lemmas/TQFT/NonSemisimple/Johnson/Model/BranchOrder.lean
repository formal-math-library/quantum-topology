import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Branches
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Word

/-!
# The order of the branches from left to right

From the left: the legs of the holes from the highest down, the rising sides of the arcs through
the points, the falling sides in the opposite order and the mirrored legs. Near a circle only the
legs of its hole and of higher holes are left, and both its arms run between their left legs.

## Main results

* `Canon.JohnsonModel.pairwise_rowStrands`: the order.
* `Canon.JohnsonModel.branch_of_mem_low`, `Canon.JohnsonModel.branch_of_mem_zone`: which branches
  are at a height.
-/

noncomputable section

open Real Set

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)

variable {l : Layout} {κ : Type u} (C : Colouring l κ)

/-- The strand `x` is to the left of `y` at every height that they share, but for a common top. -/
def Before (x y : Strand l) : Prop :=
  ∀ h ∈ Icc (branch C x).lo (branch C x).hi, h ∈ Icc (branch C y).lo (branch C y).hi →
    (h < (branch C x).hi ∨ h < (branch C y).hi) →
      (branch C x).point h 0 < (branch C y).point h 0

/-- The strands of some holes and points in the spine or, in the same order, in its mirror. -/
def sideStrands (m : Bool) (s : List (Fin l.genus)) (k : ℕ) : List (Strand l) :=
  (s.flatMap fun i => [.leg i false m, .leg i true m]) ++
    ((List.finRange l.points).take k).map (.point · m)

/-- The strands of some holes and points and their mirror, from the left. -/
def rowStrands (s : List (Fin l.genus)) (k : ℕ) : List (Strand l) :=
  sideStrands false s k ++ (sideStrands true s k).reverse

lemma tips_sideStrands (m : Bool) (s : List (Fin l.genus)) (k : ℕ) :
    (sideStrands m s k).map (fun x => (branch C x).tip) =
      (C.legPairs s ++ (List.ofFn C.point).take k).map fun a => bif m then a.flip else a := by
  cases m <;> simp [sideStrands, Colouring.legPairs, List.map_flatMap, List.ofFn_eq_map,
    List.map_take, List.map_map, Function.comp_def, branch]

/-! ### Abscissas in the coordinates of the spine -/

/-- An abscissa in the spine or its mirror, in the coordinates of the spine. -/
def fold (l : Layout) (m : Bool) (X : ℝ) : ℝ := bif m then 2 * l.centre - X else X

lemma fold_branch_leg (i : Fin l.genus) (s m : Bool) (h : ℝ) :
    fold l m ((branch C (.leg i s m)).point h 0) = l.legAbscissa i s m h := by
  cases m <;> simp [fold, branch, place]

namespace Layout

variable {i : ℕ} {s m : Bool} {h : ℝ}

/-- Below its changeover a branch is along its leg. -/
lemma legAbscissa_eq_leg (hh : h + 1 / 100 ≤ loopTop i m) :
    l.legAbscissa i s m h = l.leg i s h := by
  unfold legAbscissa
  split_ifs
  · rfl
  have hp : (1 / 10 : ℝ) ≤ √(loopTop i m - h) := Real.le_sqrt_of_sq_le (by linarith)
  cases s
  · simp only [sideParam, cond_false,
      changeover_of_le (show (0 : ℝ) < 1 / 10 by norm_num) (neg_le_neg hp)]
    ring
  · simp only [sideParam, cond_true, changeover_of_ge (show (0 : ℝ) < 1 / 10 by norm_num) hp]
    ring

lemma isSpot_legAbscissa (hi : i < l.genus) (hh : h ∈ Icc (l.startHeight i m) (l.endHeight i m)) :
    l.IsSpot i m (l.legAbscissa i s m h) h := by
  rcases eq_or_ne i l.pair with rfl | hne
  · rw [legAbscissa, if_pos rfl]
    refine isSpot_leg hi (.inr (.inl ⟨rfl, ?_⟩)) s
    simpa [startHeight, endHeight] using hh
  have hs : l.InSpan i m h := by
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact .inl ⟨h', by simpa [startHeight, endHeight, h'.le, hne] using hh⟩
    · exact .inr (.inr ⟨h', by simpa [startHeight, endHeight, h'.not_ge, hne] using hh⟩)
  rcases le_or_gt (h + 1 / 100) (loopTop i m) with h' | h'
  · rw [legAbscissa_eq_leg h']
    exact isSpot_leg hi hs s
  · rw [legAbscissa, if_neg hne]
    have hhi : h ≤ loopTop i m := by simpa [endHeight, hne] using hh.2
    exact isSpot_between hi hs hne (by linarith [(loopTop_mem i m).1])
      (by linarith [(loopTop_mem i m).2]) (changeover_nonneg _ _) (changeover_le_one _ _)

lemma changeover_sideParam_lt {w H : ℝ} (hw : 0 < w) (hh : h < H) :
    changeover w (sideParam H false h) < 1 / 2 ∧ 1 / 2 < changeover w (sideParam H true h) := by
  have hp := Real.sqrt_pos.2 (sub_pos.2 hh)
  refine ⟨changeover_lt_half hw (by simpa [sideParam] using hp), ?_⟩
  have := changeover_lt_half hw (show -√(H - h) < 0 by linarith)
  simp only [changeover, sideParam, cond_true] at this ⊢
  rw [show 1 / 2 + -√(H - h) / (2 * w) = 1 - (1 / 2 + √(H - h) / (2 * w)) by ring,
    smoothTransition_one_sub] at this
  linarith

/-- The left branch of a hole is to the left of the right one, but for the top of a loop. -/
lemma legAbscissa_false_lt_true (hi : i < l.genus)
    (hh : h < l.endHeight i m ∨ i = l.pair) :
    l.legAbscissa i false m h < l.legAbscissa i true m h := by
  have hlt : l.leg i false h < l.leg i true h := l.leftLeg_lt_rightLeg hi
  rcases eq_or_ne i l.pair with rfl | hne
  · simpa [legAbscissa] using hlt
  · have hh' : h < loopTop i m := by simpa [endHeight, hne] using hh
    obtain ⟨h1, h2⟩ := changeover_sideParam_lt (show (0 : ℝ) < 1 / 10 by norm_num) hh'
    simp only [legAbscissa, if_neg hne]
    nlinarith

/-- Half the place across of a side of an arc through a point, from the centre. -/
lemma fold_pointSide {j : ℕ} (hj : j < l.points) (hh : h ≤ l.pointTop j) (m : Bool) :
    fold l m (l.pointSide j m h 0) ∈ Icc (l.pointLeg j h) l.centre ∧
      (h < l.pointTop j → fold l m (l.pointSide j m h 0) < l.centre) ∧
      (h + (1 / (4 * ((l.points : ℝ) + 1))) ^ 2 ≤ l.pointTop j →
        fold l m (l.pointSide j m h 0) = l.pointLeg j h) := by
  set w := 1 / (4 * ((l.points : ℝ) + 1))
  have hw : 0 < w := by positivity
  set S := changeover w (sideParam (l.pointTop j) m h) with hS
  have hX : l.pointSide j m h 0 = (1 - S) * l.pointLeg j h + S * (2 * l.centre - l.pointLeg j h) :=
    by
    simp [pointSide, archSide, hS, w]
  have hc := l.pointLeg_lt_centre hj (h := h)
  have hS0 := changeover_nonneg w (sideParam (l.pointTop j) m h)
  have hS1 := changeover_le_one w (sideParam (l.pointTop j) m h)
  rw [hX]
  cases m <;> simp only [fold, cond_true, cond_false]
  · have hhalf : S ≤ 1 / 2 := by
      rcases hh.lt_or_eq with h' | h'
      · exact (changeover_sideParam_lt hw h').1.le
      · rw [hS, h', sideParam, sub_self, Real.sqrt_zero, cond_false, neg_zero, changeover, zero_div,
          add_zero, smoothTransition_half]
    refine ⟨⟨by nlinarith, by nlinarith⟩, fun h' => ?_, fun h' => ?_⟩
    · have h2 : S < 1 / 2 := (changeover_sideParam_lt hw h').1
      nlinarith
    · have : S = 0 := changeover_of_le hw (neg_le_neg (Real.le_sqrt_of_sq_le (by linarith)))
      simp [this]
  · have hhalf : 1 / 2 ≤ S := half_le_changeover hw (Real.sqrt_nonneg _)
    refine ⟨⟨by nlinarith, by nlinarith⟩, fun h' => ?_, fun h' => ?_⟩
    · have h2 : 1 / 2 < S := (changeover_sideParam_lt hw h').2
      nlinarith
    · have : S = 1 := changeover_of_ge hw (Real.le_sqrt_of_sq_le (by linarith))
      simp [this]

lemma pointLeg_gt_base (hi : i < l.genus) {j : ℕ} (hj : j < l.points)
    (hh : h ∈ Icc (l.startHeight i m) (l.endHeight i m)) (hh' : h ≤ l.pointTop j) :
    l.legAbscissa i s m h < l.pointLeg j h := by
  have h32 : h ≤ 3 / 2 := hh'.trans (pointTop_mem hj).2.le
  obtain ⟨hip, hX⟩ := (l.isSpot_legAbscissa hi hh (s := s)).abscissa_le_base h32
  exact hX.trans_lt (l.base_lt_pointLeg hip hj (by linarith [three_le_holeAbscissa i]))

end Layout

variable {C}

/-- In one half the branches are in their order and left of the centre. -/
lemma fold_lt_of_pairwise (m : Bool) {s : List (Fin l.genus)} (hs : s.Pairwise fun i j => j < i)
    (k : ℕ) : (sideStrands m s k).Pairwise fun x y =>
      ∀ h ∈ Icc (branch C x).lo (branch C x).hi, h ∈ Icc (branch C y).lo (branch C y).hi →
        (h < (branch C x).hi ∨ h < (branch C y).hi) →
          fold l m ((branch C x).point h 0) < fold l m ((branch C y).point h 0) := by
  rw [sideStrands, List.pairwise_append, List.pairwise_flatMap, List.pairwise_map]
  refine ⟨⟨fun i _ => ?_, hs.imp fun {i j} hij => ?_⟩,
    List.Pairwise.sublist (List.take_sublist _ _) ((List.pairwise_lt_finRange _).imp ?_), ?_⟩
  · refine List.pairwise_pair.2 fun h _ _ hh => ?_
    rw [fold_branch_leg, fold_branch_leg]
    exact Layout.legAbscissa_false_lt_true i.2 (.inl (by simpa [branch] using hh))
  · intro x hx y hy h h1 h2 _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rw [fold_branch_leg, fold_branch_leg] <;>
      exact (l.isSpot_legAbscissa j.2 h2).abscissa_lt (l.isSpot_legAbscissa i.2 h1) hij i.2
  · intro i j hij h h1 h2 _
    have hij' : (i : ℕ) < j := hij
    have hgap := Layout.pointTop_gap (l := l) hij'
    have h2' : h ≤ l.pointTop j := h2.2
    obtain ⟨-, -, hi⟩ := Layout.fold_pointSide i.2 h1.2 m
    obtain ⟨⟨hj, -⟩, -⟩ := Layout.fold_pointSide j.2 h2' m
    exact (hi (by linarith)).trans_lt ((l.pointLeg_lt hij').trans_le hj)
  · intro x hx y hy
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨u, rfl⟩ : ∃ u, x = .leg i u m := by rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    intro h h1 h2 _
    rw [fold_branch_leg]
    exact (Layout.pointLeg_gt_base i.2 j.2 h1 h2.2).trans_le
      (Layout.fold_pointSide j.2 h2.2 m).1.1

lemma fold_le_centre {m : Bool} {s : List (Fin l.genus)} {k : ℕ} {x : Strand l}
    (hx : x ∈ sideStrands m s k) {h : ℝ} (hh : h ∈ Icc (branch C x).lo (branch C x).hi) :
    fold l m ((branch C x).point h 0) ≤ l.centre ∧
      (h < (branch C x).hi → fold l m ((branch C x).point h 0) < l.centre) := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨u, rfl⟩ : ∃ u, x = .leg i u m := by rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    rw [fold_branch_leg]
    have := (abs_lt.1 (l.isSpot_legAbscissa i.2 hh (s := u)).abs_lt_centre).2
    exact ⟨by linarith, fun _ => by linarith⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨(Layout.fold_pointSide j.2 hh.2 m).1.2, fun h' =>
      (Layout.fold_pointSide j.2 hh.2 m).2.1 h'⟩

/-- A row is in its order from left to right. -/
theorem pairwise_rowStrands {s : List (Fin l.genus)} (hs : s.Pairwise fun i j => j < i) (k : ℕ) :
    (rowStrands s k).Pairwise (Before C) := by
  refine List.pairwise_append.2 ⟨fold_lt_of_pairwise false hs k, List.pairwise_reverse.2
    ((fold_lt_of_pairwise (C := C) true hs k).imp fun {x y} h z h1 h2 h3 => ?_),
      fun x hx y hy z h1 h2 h3 => ?_⟩
  · have := h z h2 h1 h3.symm
    simp only [fold, cond_true] at this
    linarith
  · obtain ⟨a1, a2⟩ := fold_le_centre hx h1
    obtain ⟨b1, b2⟩ := fold_le_centre (List.mem_reverse.1 hy) h2
    simp only [fold, cond_true, cond_false] at a1 a2 b1 b2
    rcases h3 with h3 | h3
    · linarith [a2 h3]
    · linarith [b2 h3]

/-! ### Which branches are at a height -/

variable (C)

/-- At the heights of the arcs through the points there are no circles and no higher legs. -/
theorem branch_of_mem_low {x : Strand l} {h : ℝ} (hh : h ≤ 8 / 5)
    (hx : h ∈ Icc (branch C x).lo (branch C x).hi) :
    (∃ i s m, x = .leg i s m ∧ i.1 ≤ l.pair) ∨
      ∃ j m, x = .point j m ∧ h ≤ l.pointTop j := by
  cases x with
  | leg i s m =>
    refine .inl ⟨i, s, m, rfl, ?_⟩
    by_contra hne
    have h1 : l.startHeight i m ≤ h := hx.1
    simp only [Layout.startHeight, if_neg hne] at h1
    linarith [(l.upperTop_mem m).1, Layout.three_le_holeAbscissa l.pair]
  | point j m => exact .inr ⟨j, m, rfl, hx.2⟩
  | arm i b =>
    have h1 : holeAbscissa i + 3 / 4 - √2 / 20 ≤ h := hx.1
    have : √2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith [Layout.three_le_holeAbscissa i]

/-- In the zone of hole `i` there are its circle and the legs of it and of higher holes on its side
of the upper coupon. -/
theorem branch_of_mem_zone {x : Strand l} {i : ℕ} {h : ℝ}
    (hh : h ∈ Icc (holeAbscissa i - 7 / 5) (holeAbscissa i + 8 / 5))
    (hx : h ∈ Icc (branch C x).lo (branch C x).hi) :
    (∃ j s m, x = .leg j s m ∧ i ≤ j.1 ∧
        (i ≤ l.pair → j.1 ≤ l.pair ∨ i = l.pair ∧ l.upperTop m ≤ h) ∧
        (j.1 = l.pair → h ≤ l.upperBottom m)) ∨
      ∃ b j, x = .arm j b ∧ j.1 = i := by
  have hle : √2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h3 := Layout.three_le_holeAbscissa i
  cases x with
  | leg j s m =>
    have h1 : l.startHeight j m ≤ h := hx.1
    have h2 : h ≤ l.endHeight j m := hx.2
    have h2' : h ≤ holeAbscissa j + 3 / 2 := by
      refine h2.trans ?_
      unfold Layout.endHeight
      split_ifs with e
      · rw [e]; linarith [(l.upperBottom_mem m).2]
      · linarith [(Layout.loopTop_mem j m).2]
    have hij : i ≤ j.1 := by
      by_contra hlt
      linarith [Layout.holeAbscissa_add_three_le (not_le.1 hlt), hh.1]
    refine .inl ⟨j, s, m, rfl, hij, fun hi => ?_, fun hj => ?_⟩
    · rcases le_or_gt j.1 l.pair with hj | hj
      · exact .inl hj
      · simp only [Layout.startHeight, if_neg hj.not_ge] at h1
        refine .inr ⟨?_, h1⟩
        by_contra hne
        linarith [Layout.holeAbscissa_add_three_le (lt_of_le_of_ne hi hne), hh.2,
          (l.upperTop_mem m).1]
    · simpa [Layout.endHeight, hj] using h2
  | point j m =>
    have h2 : h ≤ l.pointTop j := hx.2
    linarith [(Layout.pointTop_mem (l := l) j.2).2, hh.1]
  | arm j b =>
    refine .inr ⟨b, j, rfl, ?_⟩
    have h1 : holeAbscissa j + 3 / 4 - √2 / 20 ≤ h := hx.1
    have h2 : h ≤ holeAbscissa j + 3 / 4 + √2 / 20 := hx.2
    rcases lt_trichotomy j.1 i with e | e | e
    · linarith [Layout.holeAbscissa_add_three_le e, hh.1]
    · exact e
    · linarith [Layout.holeAbscissa_add_three_le e, hh.2]

end Canon.JohnsonModel

end

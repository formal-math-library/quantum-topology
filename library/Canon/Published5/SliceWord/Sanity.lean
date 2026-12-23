import Canon.Lemmas.Autonomous.WordCat
import Canon.Lemmas.Published5.SliceWordDrawing
import Canon.Lemmas.Published5.SliceWordUnique
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.TubeAlgebra
import Canon.Published5.SliceWord

/-!
# Tests of words of slices

Laws of the reading of figures as words, figures made of straight ribbons, a circle, and the
drawings `RibbonDiagramB.figure` of the elementary pieces.
-/

namespace Published5

namespace SliceWordSanity

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous.WordCat SliceDrawing
open scoped ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The label of a strand with the signed colour `a`. -/
abbrev lab (a : C × Bool) : (ribbonSig C).Label := ⟨a⟩

/-! ### Laws -/

/-- A figure reads as at most one word between two heights. -/
theorem unique {F : Figure C} {s t : ℝ} {X Y X' Y' : List (ribbonSig C).Label}
    {w w' : List (Slab (ribbonSig C))} (h : IsSliceWord F s t X w Y)
    (h' : IsSliceWord F s t X' w' Y') : X = X' ∧ w = w' ∧ Y = Y' :=
  h.unique h'

/-- The slices of a word fit together: below each slice is the row above the slice before it. -/
theorem isPath {F : Figure C} {s t : ℝ} {X Y : List (ribbonSig C).Label}
    {w : List (Slab (ribbonSig C))} (h : IsSliceWord F s t X w Y) : IsPath X w Y := by
  induction h with
  | strands => rfl
  | slice => exact ⟨rfl, rfl⟩
  | append _ _ _ _ _ _ ih ih' => exact ih.append ih'

/-- Words are read upwards. -/
theorem not_isSliceWord_of_le {F : Figure C} {s t : ℝ} (h : t ≤ s)
    (X Y : List (ribbonSig C).Label) (w : List (Slab (ribbonSig C))) : ¬ IsSliceWord F s t X w Y :=
  fun h' => h'.lt.not_ge h

/-- A ribbon that is read in a word faces the viewer. -/
theorem facing {F : Figure C} {s t : ℝ} {X Y : List (ribbonSig C).Label}
    {w : List (Slab (ribbonSig C))} (h : IsSliceWord F s t X w Y)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ F.1) (hzt : z.1.2.2 ∈ Icc s t) :
    ∃ b > (0 : ℝ), ∃ c : ℝ, z.2.2.1 = b • (1, 0, 0) + c • z.2.1 := by
  induction h with
  | strands _ _ hF =>
    obtain ⟨a, -, ha⟩ := hF.2.1 z hz hzt
    exact ha.2.2.2.1
  | slice hσ =>
    obtain ⟨L, N, R, K, c, d, -, -, hF, -⟩ := hσ
    obtain ⟨a, -, ha⟩ := hF.2.1 z hz hzt
    exact ha.2.2.2.1
  | @append r s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih ih' =>
    rcases le_total z.1.2.2 s with h | h
    · exact ih ⟨hzt.1, h⟩
    · exact ih' ⟨h, hzt.2⟩

/-- The lower base of a coupon that is read in a word runs from left to right. -/
theorem base_lt {F : Figure C} {s t : ℝ} {X Y : List (ribbonSig C).Label}
    {w : List (Slab (ribbonSig C))} (h : IsSliceWord F s t X w Y)
    {e : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (he : e ∈ F.2) {p q r : unitSquare}
    (hr : (e.1 r).2.2 ∈ Icc s t) (hp : p.1.2 = 0) (hq : q.1.2 = 0) (hpq : p.1.1 < q.1.1) :
    (e.1 p).2.1 < (e.1 q).2.1 := by
  induction h with
  | strands _ _ hF => exact (hF.2.2.subset ⟨he, r, hr⟩).elim
  | @slice s t σ hσ =>
    obtain ⟨L, N, R, K, c, d, -, -, hF, -, hN, -⟩ := hσ
    have heK : e ∈ K := hF.2.2.subset ⟨he, r, hr⟩
    match σ.gen, hN with
    | .box (.crossing _ _ _), hN => exact (hN.2.1.subset heK).elim
    | .cup _, hN => exact (hN.2.1.subset heK).elim
    | .cap _, hN => exact (hN.2.1.subset heK).elim
    | .box (.coupon _ _ _), ⟨_, κ, _, _, hK, hκ, _⟩ =>
      obtain rfl := mem_singleton_iff.1 (hK.subset heK)
      exact hκ.2.2.2.2.2 p q (hp.trans hq.symm) (.inl hp) hpq
  | @append r s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih ih' =>
    rcases le_total (e.1 _).2.2 s with h | h
    · exact ih ⟨hr.1, h⟩
    · exact ih' ⟨h, hr.2⟩

/-- **A figure without coupons, such as the one of a link or of a tangle, is cut into crossings,
minima and maxima**, with strands beside them. -/
theorem elementary_of_no_coupon {F : Figure C} (hF : F.2 = ∅) {s t : ℝ}
    {X Y : List (ribbonSig C).Label} {w : List (Slab (ribbonSig C))} (h : IsSliceWord F s t X w Y) :
    ∀ σ ∈ w, (∃ front a b, σ.gen = .box (.crossing front a b)) ∨ (∃ a, σ.gen = .cup a) ∨
      ∃ a, σ.gen = .cap a := by
  induction h with
  | strands => simp
  | @slice s t σ hσ =>
    simp only [List.mem_singleton, forall_eq]
    obtain ⟨L, N, R, K, c, d, -, -, hK, -, hN, -⟩ := hσ
    match σ.gen, hN with
    | .box (.crossing front a b), _ => exact .inl ⟨front, a, b, rfl⟩
    | .cup a, _ => exact .inr (.inl ⟨a, rfl⟩)
    | .cap a, _ => exact .inr (.inr ⟨a, rfl⟩)
    | .box (.coupon _ _ _), ⟨_, κ, _, _, hκ, _⟩ =>
      have h1 := hK.2.2.superset (hκ ▸ mem_singleton _)
      exact (hF.subset h1.1).elim
  | append _ _ _ _ _ _ ih ih' =>
    exact fun σ hσ => (List.mem_append.1 hσ).elim (ih σ) (ih' σ)

/-! ### Straight ribbons -/

/-- The ribbon of the colour `X` along the straight line through `p` with the direction `v`, with
the framing `n`. -/
def line (p v n : ℝ × ℝ × ℝ) (X : C) : Figure C :=
  ({z | ∃ h : ℝ, z = (p + h • v, v, n, X)}, ∅)

/-- Two vertical ribbons of the colour `X`, one on the left, which is directed downwards, and one on
the right and nearer to the viewer, which is directed upwards. -/
def verticals (X : C) : Figure C :=
  line (0, 0, 0) (0, 0, -1) (1, 0, 0) X ⊔ line (1, 1, 0) (0, 0, 1) (1, 0, 0) X

/-- Two vertical ribbons read as the empty word, between rows that are read from left to right. -/
theorem isSliceWord_verticals (X : C) :
    IsSliceWord (verticals X) 0 1 [lab (X, false), lab (X, true)] []
      [lab (X, false), lab (X, true)] := by
  refine .strands one_pos (L := [⟨0, 1, fun _ => (0, 0), lab (X, false)⟩,
    ⟨0, 1, fun _ => (1, 1), lab (X, true)⟩]) ⟨rfl, by simp, ?_⟩ ⟨?_, ?_, by simp [verticals, line]⟩
  · simp [LevelStrand.LeftOf]
  · simp only [List.forall_mem_cons]
    refine ⟨⟨by fun_prop, fun h hh => ⟨_, Or.inl ⟨-h, rfl⟩, by simp, ?_⟩⟩,
      ⟨by fun_prop, fun h hh => ⟨_, Or.inr ⟨h, rfl⟩, by simp, ?_⟩⟩, by simp⟩ <;>
    simp_all [LevelStrand.Carries, LevelStrand.point, LevelStrand.lo, outward]
  · rintro _ (⟨h, rfl⟩ | ⟨h, rfl⟩) hh
    · refine ⟨_, List.mem_cons_self, ?_⟩
      simp_all [LevelStrand.Carries, LevelStrand.point, LevelStrand.lo, outward]
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp_all [LevelStrand.Carries, LevelStrand.point, LevelStrand.lo, outward]

/-- Rows are not read from right to left, and labels are not exchanged with those of the other
direction. -/
theorem not_isSliceWord_verticals (X : C) :
    ¬ IsSliceWord (verticals X) 0 1 [lab (X, true), lab (X, false)] []
      [lab (X, true), lab (X, false)] := fun h => by
  simpa using (unique h (isSliceWord_verticals X)).1

/-- Vertical ribbons do not read as a crossing. -/
theorem not_isSliceWord_verticals_crossing (X : C) :
    ¬ IsSliceWord (verticals X) 0 1 [lab (X, true), lab (X, false)]
      [⟨[], .box (.crossing true (lab (X, true)) (lab (X, false))), []⟩]
      [lab (X, false), lab (X, true)] := fun h => by
  simpa using (unique h (isSliceWord_verticals X)).1

/-- A vertical ribbon that is seen from behind has no word. -/
theorem not_isSliceWord_behind (X : C) (Y Z : List (ribbonSig C).Label)
    (w : List (Slab (ribbonSig C))) :
    ¬ IsSliceWord (line (0, 0, 0) (0, 0, 1) (-1, 0, 0) X) 0 1 Y w Z := fun h => by
  obtain ⟨b, hb, c, hbc⟩ := facing h ⟨0, rfl⟩ (by norm_num)
  norm_num at hbc
  linarith

/-- Two straight ribbons, directed upwards. The ribbon of the colour `X` runs to the right, in front
of the ribbon of the colour `Y`, which runs to the left. -/
def twoLines (X Y : C) : Figure C :=
  line (1, 0, 0) (0, 1, 1) (1, 0, 0) X ⊔ line (0, 0, 0) (0, -1, 1) (1, 0, 0) Y

/-- Two straight ribbons that cross read as one crossing, whose first strand is in front. -/
theorem isSliceWord_twoLines (X Y : C) :
    IsSliceWord (twoLines X Y) (-1) 1 [lab (X, true), lab (Y, true)]
      [⟨[], .box (.crossing true (lab (X, true)) (lab (Y, true))), []⟩]
      [lab (Y, true), lab (X, true)] := by
  refine DrawsPiece.isSliceWord (g := .box (.crossing true (lab (X, true)) (lab (Y, true))))
    (c := 0) (d := 0) (by norm_num) (by norm_num) (N := [⟨-1, 1, fun h => (1, h), lab (X, true)⟩,
      ⟨-1, 1, fun h => (0, -h), lab (Y, true)⟩]) ⟨?_, ?_, by simp [twoLines, line]⟩
    ⟨rfl, rfl, _, _, rfl, fun h hh => by linarith [hh.2], fun h hh => by linarith [hh.1], by simp⟩
  · simp only [List.forall_mem_cons]
    refine ⟨⟨by fun_prop, fun h hh => ⟨_, Or.inl ⟨h, rfl⟩, by simp, ?_⟩⟩,
      ⟨by fun_prop, fun h hh => ⟨_, Or.inr ⟨h, rfl⟩, by simp, ?_⟩⟩, by simp⟩ <;>
    simp_all [LevelStrand.Carries, LevelStrand.point, outward]
  · rintro _ (⟨h, rfl⟩ | ⟨h, rfl⟩) hh
    · refine ⟨_, List.mem_cons_self, ?_⟩
      simp_all [LevelStrand.Carries, LevelStrand.point, outward]
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp_all [LevelStrand.Carries, LevelStrand.point, outward]

/-- A crossing is not read as the crossing with the other strand in front. -/
theorem not_isSliceWord_twoLines (X Y : C) :
    ¬ IsSliceWord (twoLines X Y) (-1) 1 [lab (X, true), lab (Y, true)]
      [⟨[], .box (.crossing false (lab (X, true)) (lab (Y, true))), []⟩]
      [lab (Y, true), lab (X, true)] := fun h =>
  nomatch (unique h (isSliceWord_twoLines X Y)).2.1

/-- A ribbon with a jump at the height `1 / 2`. -/
noncomputable def broken (X : C) : Figure C :=
  ({z | ∃ h : ℝ, z = ((0, if h < 1 / 2 then 0 else 1, h), (0, 0, 1), (1, 0, 0), X)}, ∅)

/-- A ribbon with a jump does not read as a strand. -/
theorem not_isSliceWord_broken (X : C) :
    ¬ IsSliceWord (broken X) 0 1 [lab (X, true)] [] [lab (X, true)] := by
  have key : ∀ {s t : ℝ} {Y Z : List (ribbonSig C).Label} {w : List (Slab (ribbonSig C))},
      IsSliceWord (broken X) s t Y w Z → w = [] → 1 / 2 ∉ Ioc s t := by
    intro s t Y Z w h hw h2
    induction h with
    | @strands s t L Y hst hL hF =>
      obtain ⟨a, ha, hz⟩ := hF.2.1 _ ⟨1 / 2, rfl⟩ ⟨h2.1.le, h2.2⟩
      have h3 : ∀ h ∈ Icc s t, (a.place h).2 = if h < 1 / 2 then 0 else 1 := fun h hh => by
        obtain ⟨_, ⟨h', rfl⟩, rfl, h4⟩ :=
          (hF.1 a ha).2 h (by rwa [(hL.2.1 a ha).1, (hL.2.1 a ha).2])
        exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h4.2.1).symm
      have h4 : ContinuousOn (fun h => (a.place h).2) (Icc s (1 / 2)) :=
        continuous_snd.comp_continuousOn ((hF.1 a ha).1.mono (by
          rw [(hL.2.1 a ha).1, (hL.2.1 a ha).2]
          exact Icc_subset_Icc_right h2.2))
      obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc h2.1.le h4
        (show (1 / 2 : ℝ) ∈ Icc _ _ by
          rw [h3 s ⟨le_rfl, hst.le⟩, h3 _ ⟨h2.1.le, h2.2⟩, if_pos h2.1, if_neg (lt_irrefl _)]
          norm_num)
      simp only [h3 x ⟨hx.1, hx.2.trans h2.2⟩] at hx'
      split_ifs at hx' <;> norm_num at hx'
    | slice => exact absurd hw (List.cons_ne_nil _ _)
    | @append r s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih ih' =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hw
      rcases le_or_gt (1 / 2) s with h | h
      · exact ih rfl ⟨h2.1, h⟩
      · exact ih' rfl ⟨h, h2.2⟩
  exact fun h => key h rfl (by norm_num)

/-- A ribbon that runs upwards, with a horizontal tangent at the height `0`. -/
noncomputable def flat (X : C) : Figure C :=
  ({z | ∃ h : ℝ, z = ((0, √h - √(-h), h), (0, 1, 2 * √|h|), (1, 0, 0), X)}, ∅)

/-- A ribbon that has a horizontal tangent and no minimum or maximum there is not in general
position: it has no word, even if it is cut at this height. -/
theorem not_isSliceWord_flat (X : C) (Y Z : List (ribbonSig C).Label)
    (w : List (Slab (ribbonSig C))) : ¬ IsSliceWord (flat X) (-1) 1 Y w Z := by
  have hrow : ∀ {s t : ℝ} {L : List (LevelStrand C)} {Y : List (ribbonSig C).Label},
      AreParallel L s t Y → IsDrawnBy (flat X) s t L ∅ → 0 ∉ Ioo s t := by
    intro s t L Y hL hF h
    obtain ⟨a, ha, hz⟩ := hF.2.1 _ ⟨0, rfl⟩ (Ioo_subset_Icc_self h)
    simpa using hz.2.2.2.2 (by rwa [(hL.2.1 a ha).1, (hL.2.1 a ha).2])
  have key : ∀ {s t : ℝ} {Y Z : List (ribbonSig C).Label} {w : List (Slab (ribbonSig C))},
      IsSliceWord (flat X) s t Y w Z → 0 ∉ Ioo s t := by
    intro s t Y Z w h h0
    induction h with
    | strands _ hL hF => exact hrow hL hF h0
    | @slice s t σ hσ =>
      obtain ⟨c, d, L, N, R, K, h⟩ := hσ.exists_sliceWith
      have h1 : ∀ a ∈ N, ∀ b ∈ N, ∀ x ∈ Icc a.lo a.hi ∩ Icc b.lo b.hi,
          ¬ (a.place x).2 < (b.place x).2 := by
        have h2 : ∀ a ∈ N, ∀ x ∈ Icc a.lo a.hi, (a.place x).2 = √x - √(-x) := fun a ha x hx => by
          obtain ⟨_, ⟨y, rfl⟩, rfl, h3⟩ := (h.drawn.1 a (by simp [ha])).2 x hx
          exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h3.2.1).symm
        exact fun a ha b hb x hx => ((h2 a ha x hx.1).trans (h2 b hb x hx.2).symm).not_lt
      have h2 := h.lt_low
      have h3 := h.top_lt
      match σ.gen, h.piece with
      | .box (.crossing _ _ _), ⟨hcd, _, P, Q, hN, h4, _⟩ =>
        subst hcd hN
        exact h1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) s
          ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩ (h4 s ⟨le_rfl, h2⟩)
      | .cup _, ⟨hcd, _, P, Q, hN, _, h4⟩ =>
        subst hcd hN
        exact h1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) t
          ⟨⟨h3.le, le_rfl⟩, ⟨h3.le, le_rfl⟩⟩ (h4 t ⟨h3, le_rfl⟩)
      | .cap _, ⟨hcd, _, P, Q, hN, _, h4⟩ =>
        subst hcd hN
        exact h1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) s
          ⟨⟨le_rfl, h2.le⟩, ⟨le_rfl, h2.le⟩⟩ (h4 s ⟨le_rfl, h2⟩)
      | .box (.coupon _ _ _), ⟨_, κ, _, _, hK, _⟩ =>
        exact (h.drawn.2.2.superset (hK ▸ mem_singleton _)).1
    | @append r s t _ _ _ _ _ _ _ _ ha hb hL hF _ _ ih ih' =>
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact ih' ⟨h, h0.2⟩
      · exact hrow hL hF ⟨ha, hb⟩
      · exact ih ⟨h0.1, h⟩
  exact fun h => key h (by norm_num)

/-- A coupon without legs that is seen from behind has no word. -/
theorem not_isSliceWord_mirror (X Y : List (ribbonSig C).Label) (w : List (Slab (ribbonSig C))) :
    ¬ IsSliceWord (∅, {(fun q => (0, -q.1.1, q.1.2), Arrow.mk (𝟙 (𝟙_ C)))}) (-1) 2 X w Y :=
  fun h => by
    have h1 := base_lt h rfl (p := ⟨(0, 0), by simp [unitSquare]⟩)
      (q := ⟨(1, 0), by simp [unitSquare]⟩) (r := ⟨(0, 0), by simp [unitSquare]⟩) (by norm_num) rfl
      rfl (by norm_num)
    norm_num at h1

/-! ### A closed diagram -/

/-- A round ribbon of the colour `X`, which runs counterclockwise and faces the viewer. -/
noncomputable def circle (X : C) : Figure C :=
  ({z | ∃ θ : ℝ, z = ((0, θ.cos, θ.sin), (0, -θ.sin, θ.cos), (1, 0, 0), X)}, ∅)

/-- The left half, for `false`, and the right half of a circle, between two heights. -/
noncomputable def side (X : C) (d : Bool) (lo hi : ℝ) : LevelStrand C :=
  ⟨lo, hi, fun h => (0, outward d * √(1 - h ^ 2)), lab (X, d)⟩

/-- Between two heights a circle consists of a strand on the left, which is directed downwards, and
a strand on the right, which is directed upwards. -/
theorem isDrawnBy_circle (X : C) {s t lo hi : ℝ} (hlo : -1 ≤ lo) (hhi : hi ≤ 1)
    (h : ∀ x ∈ Icc s t, x ∈ Icc (-1) 1 → x ∈ Icc lo hi) :
    IsDrawnBy (circle X) s t [side X false lo hi, side X true lo hi] ∅ := by
  have key : ∀ (d : Bool) (θ : ℝ), θ.sin ∈ Icc lo hi → 0 ≤ outward d * θ.cos →
      (side X d lo hi).Carries ((0, θ.cos, θ.sin), (0, -θ.sin, θ.cos), (1, 0, 0), X) := by
    intro d θ hθ hd
    have h2 : outward d * √(1 - θ.sin ^ 2) = θ.cos := by
      rw [← Real.abs_cos_eq_sqrt_one_sub_sin_sq]
      cases d
      · rw [abs_of_nonpos (by simpa [outward] using hd)]
        simp [outward]
      · rw [abs_of_nonneg (by simpa [outward] using hd)]
        simp [outward]
    refine ⟨hθ, by simp [LevelStrand.point, side, h2], rfl, ⟨1, one_pos, 0, by simp⟩, fun h => ?_⟩
    refine lt_of_le_of_ne hd fun h0 => ?_
    have h3 : θ.cos = 0 := by
      have h4 := mul_eq_zero.1 h0.symm
      cases d <;> simpa [side, outward] using h4
    have h4 := Real.sin_sq_add_cos_sq θ
    have h5 : lo < θ.sin := h.1
    have h6 : θ.sin < hi := h.2
    rw [h3] at h4
    nlinarith
  have hcont : ∀ d, ContinuousOn (side X d lo hi).place (Icc lo hi) := fun d => by
    unfold side
    fun_prop
  have hex : ∀ (d : Bool), ∀ h ∈ Icc lo hi, ∃ z ∈ (circle X).1, z.1.2.2 = h ∧
      (side X d lo hi).Carries z := by
    intro d h hh
    have h1 := Real.sin_arcsin (hlo.trans hh.1) (hh.2.trans hhi)
    have h2 := Real.cos_arcsin h
    cases d
    · have h3 := key false (Real.pi - Real.arcsin h) (by rwa [Real.sin_pi_sub, h1])
        (by rw [Real.cos_pi_sub, h2]; simp [outward])
      exact ⟨_, ⟨_, rfl⟩, by simp [h1], h3⟩
    · have h3 := key true (Real.arcsin h) (by rwa [h1]) (by rw [h2]; simp [outward])
      exact ⟨_, ⟨_, rfl⟩, h1, h3⟩
  refine ⟨?_, ?_, by simp [circle]⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨hcont false, hex false⟩, hcont true, hex true⟩
  · rintro _ ⟨θ, rfl⟩ hθ
    have h1 := h _ hθ ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
    rcases le_total θ.cos 0 with h2 | h2
    · exact ⟨_, List.mem_cons_self, key false θ h1 (by simpa [outward] using h2)⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        key true θ h1 (by simpa [outward] using h2)⟩

/-- A circle reads as a minimum and a maximum. -/
theorem isSliceWord_circle (X : C) :
    IsSliceWord (circle X) (-2) 2 []
      [⟨[], .cup (lab (X, false)), []⟩, ⟨[], .cap (lab (X, true)), []⟩] [] := by
  have hpos : ∀ h ∈ Ioo (-1 : ℝ) 1, outward false * √(1 - h ^ 2) < outward true * √(1 - h ^ 2) := by
    intro h hh
    have h1 : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 (by nlinarith [hh.1, hh.2])
    simp only [outward, Bool.false_eq_true, if_false, if_true]
    linarith
  refine IsSliceWord.append (w := [_]) (w' := [_]) (s := 0) (a := -(1 / 2)) (b := 1 / 2)
    (L := [side X false _ _, side X true _ _]) (by norm_num) (by norm_num) ⟨rfl, by simp [side], ?_⟩
    (isDrawnBy_circle X (by norm_num) (by norm_num) fun x hx _ => hx)
    (DrawsPiece.isSliceWord (g := .cup (lab (X, false))) (c := -1) (d := -1) (by norm_num)
      (by norm_num) (isDrawnBy_circle X le_rfl zero_le_one fun x hx h => ⟨h.1, hx.2⟩)
      ⟨rfl, rfl, _, _, rfl, ?_, fun h hh => hpos h ⟨hh.1, by linarith [hh.2]⟩⟩)
    (DrawsPiece.isSliceWord (g := .cap (lab (X, true))) (c := 1) (d := 1) (by norm_num)
      (by norm_num) (isDrawnBy_circle X (by norm_num) le_rfl fun x hx h => ⟨hx.1, h.2⟩)
      ⟨rfl, rfl, _, _, rfl, ?_, fun h hh => hpos h ⟨by linarith [hh.1], hh.2⟩⟩)
  · refine List.pairwise_pair.2 fun h hh => hpos h ?_
    have h1 : h ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := hh.1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · norm_num
  · norm_num

/-! ### The drawings of one elementary piece -/

/-- The drawing of a strand reads as the empty word. -/
theorem isSliceWord_id (a : C × Bool) :
    IsSliceWord (RibbonDiagramB.id (.of a)).figure 0 1 [lab a] [] [lab a] := by
  obtain ⟨p, -, hp⟩ := exists_isDrawnBy_tubeFigure a (P := fun _ => Block.one) contDiff_const
    fun _ => ⟨1, one_pos, by simp⟩
  refine .strands one_pos (L := [⟨0, 1, p, lab a⟩])
    ⟨rfl, by simp, List.pairwise_singleton _ _⟩ ?_
  have h := hp 0 1
  rwa [Boundary.tubeFigure_one] at h

/-- Two strands that cross in the middle of the cube, the first one in front of the second one for
`true` and behind it for `false`, read as this crossing. -/
theorem isSliceWord_cross (d : Bool) (a b : C × Bool) :
    IsSliceWord
      ((RibbonDiagramB.point a).tubeFigure (Block.cross (half d) Block.lHalf Block.rHalf) ⊔
        (RibbonDiagramB.point b).tubeFigure (Block.cross (half !d) Block.rHalf Block.lHalf))
      0 1 [lab a, lab b] [⟨[], .box (.crossing d (lab a) (lab b)), []⟩] [lab b, lab a] := by
  obtain ⟨p, hp, hp'⟩ := exists_isDrawnBy_tubeFigure a
    (P := Block.cross (half d) Block.lHalf Block.rHalf) (Block.contDiff_slide3 _ _ _ _)
    (cross_lin d (.inl ⟨rfl, rfl⟩))
  obtain ⟨q, hq, hq'⟩ := exists_isDrawnBy_tubeFigure b
    (P := Block.cross (half !d) Block.rHalf Block.lHalf) (Block.contDiff_slide3 _ _ _ _)
    (cross_lin (!d) (.inr ⟨rfl, rfl⟩))
  have hF := (hp' 0 1).sup (hq' 0 1)
  rw [union_self] at hF
  refine DrawsPiece.isSliceWord (g := .box (.crossing d (lab a) (lab b))) (c := 1 / 2) (d := 1 / 2)
    (by norm_num) (by norm_num) hF ⟨rfl, rfl, p, q, rfl, fun h hh => ?_, fun h hh => ?_, ?_⟩
  · rw [hp h ⟨hh.1, by linarith [hh.2]⟩, hq h ⟨hh.1, by linarith [hh.2]⟩, cross_right, cross_left]
    linarith [step_lt_half hh.2]
  · rw [hp h ⟨by linarith [hh.1], hh.2⟩, hq h ⟨by linarith [hh.1], hh.2⟩, cross_right, cross_left]
    linarith [half_lt_step hh.1]
  · rw [hp _ (by norm_num), hq _ (by norm_num), cross_right, cross_left,
      smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
    cases d <;> norm_num [outward]

/-- The drawing of a crossing reads as this crossing, with the first strand in front. -/
theorem isSliceWord_crossing (a b : C × Bool) :
    IsSliceWord (RibbonDiagramB.crossing (.of a) (.of b)).figure 0 1 [lab a, lab b]
      [⟨[], .box (.crossing true (lab a) (lab b)), []⟩] [lab b, lab a] :=
  isSliceWord_cross true a b

/-- The drawing of the inverse of a crossing reads as the crossing with the first strand behind. -/
theorem isSliceWord_crossingInv (a b : C × Bool) :
    IsSliceWord (RibbonDiagramB.crossingInv (.of a) (.of b)).figure 0 1 [lab b, lab a]
      [⟨[], .box (.crossing false (lab b) (lab a)), []⟩] [lab a, lab b] :=
  isSliceWord_cross false b a

/-- The drawing of a coevaluation reads as one minimum. -/
theorem isSliceWord_cup (X : C) :
    IsSliceWord (RibbonDiagramB.cup X).figure 0 1 [] [⟨[], .cup (lab (X, true)), []⟩]
      [lab (X, true), lab (X, false)] := by
  obtain ⟨p, q, h1, h2, h3⟩ := exists_isDrawnBy_arcFigure true X rfl rfl
  refine DrawsPiece.isSliceWord (g := .cup (lab (X, true))) (c := 1 / 2) (d := 1 / 2) (by norm_num)
    (by norm_num) (K := ∅) ?_ ⟨rfl, rfl, p, q, rfl, h1, fun h hh => h2 h ⟨hh.1.le, hh.2⟩ hh.1.ne'⟩
  simp only [RibbonDiagramB.figure, Boundary.arcsFigure, RibbonDiagramB.point, mem_singleton_iff,
    iSup_iSup_eq_left]
  exact h3 0 1

/-- The drawing of an evaluation reads as one maximum. -/
theorem isSliceWord_cap (X : C) :
    IsSliceWord (RibbonDiagramB.cap X).figure 0 1 [lab (X, false), lab (X, true)]
      [⟨[], .cap (lab (X, true)), []⟩] [] := by
  obtain ⟨p, q, h1, h2, h3⟩ := exists_isDrawnBy_arcFigure false X rfl rfl
  refine DrawsPiece.isSliceWord (g := .cap (lab (X, true))) (c := 1 / 2) (d := 1 / 2) (by norm_num)
    (by norm_num) (K := ∅) ?_ ⟨rfl, rfl, p, q, rfl, h1, fun h hh => h2 h ⟨hh.1, hh.2.le⟩ hh.2.ne⟩
  simp only [RibbonDiagramB.figure, Boundary.arcsFigure, RibbonDiagramB.point, mem_singleton_iff,
    iSup_iSup_eq_left]
  exact h3 0 1

/-- The drawing of a coupon with two legs below and one leg above reads as this coupon. -/
theorem isSliceWord_coupon (a b d : C × Bool)
    (f : RibbonDiagramB.obj (.tensor (.of a) (.of b)) ⟶ RibbonDiagramB.obj (.of d)) :
    IsSliceWord (RibbonDiagramB.coupon (.tensor (.of a) (.of b)) (.of d) f).figure 0 1
      [lab a, lab b] [⟨[], .box (.coupon [lab a, lab b] [lab d] f), []⟩] [lab d] := by
  obtain ⟨p, hp, hp'⟩ := exists_isDrawnBy_legFigure false (m := Block.lHalf.comp Block.one)
    (y := 1 / 4) (lo := 0) (hi := 1 / 3) (by norm_num [Block.lHalf, Block.app_comp, Block.app_rect])
    (by norm_num) (by norm_num) a
  obtain ⟨q, hq, hq'⟩ := exists_isDrawnBy_legFigure false (m := Block.rHalf.comp Block.one)
    (y := 3 / 4) (lo := 0) (hi := 1 / 3) (by norm_num [Block.rHalf, Block.app_comp, Block.app_rect])
    (by norm_num) (by norm_num) b
  obtain ⟨r, hr, hr'⟩ := exists_isDrawnBy_legFigure true (m := Block.one) (y := 1 / 2) (lo := 2 / 3)
    (hi := 1) (by simp) (by norm_num) (by norm_num) d
  have hK : IsDrawnBy (C := C) (∅, {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) 0 1
      [] {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)} := by
    refine ⟨by simp, by simp, sep_eq_self_iff_mem_true.2 ?_⟩
    rintro _ rfl
    exact ⟨⟨(0, 0), by simp [unitSquare]⟩, by norm_num [RibbonDiagramB.square]⟩
  have hF : (RibbonDiagramB.coupon (.tensor (.of a) (.of b)) (.of d) f).figure =
      RibbonDiagramB.legFigure false (Block.lHalf.comp Block.one) a ⊔
        RibbonDiagramB.legFigure false (Block.rHalf.comp Block.one) b ⊔
        RibbonDiagramB.legFigure true Block.one d ⊔
        (∅, {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) := by
    have h1 : (RibbonDiagramB.rowIso (.tensor (.of a) (.of b))).hom =
        𝟙 (RibbonDiagramB.signedObj a ⊗ RibbonDiagramB.signedObj b) := by
      change 𝟙 (RibbonDiagramB.signedObj a ⊗ RibbonDiagramB.signedObj b) ≫
        (𝟙 (RibbonDiagramB.signedObj a) ⊗ₘ 𝟙 (RibbonDiagramB.signedObj b)) = _
      simp
    have h2 : (RibbonDiagramB.rowIso (.tensor (.of a) (.of b))).hom ≫ f ≫
        (RibbonDiagramB.rowIso (.of d)).inv = f := by
      rw [h1]
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [RibbonDiagramB.figure, h2]
    simp only [RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons, List.map_nil,
      List.singleton_append, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rfl
  refine DrawsPiece.isSliceWord (g := .box (.coupon [lab a, lab b] [lab d] f)) (c := 1 / 3)
    (d := 2 / 3) (by norm_num) (by norm_num) (hF ▸ (((hp' 0 1).sup (hq' 0 1)).sup (hr' 0 1)).sup hK)
    ⟨by norm_num, unitSquare.domRestrict RibbonDiagramB.square,
      [⟨0, 1 / 3, p, lab a⟩, ⟨0, 1 / 3, q, lab b⟩], [⟨2 / 3, 1, r, lab d⟩],
      by simp only [empty_union]; rfl, ?_, rfl, ⟨rfl, by simp, ?_⟩, ?_,
      ⟨rfl, by simp, List.pairwise_singleton _ _⟩, ?_⟩
  · refine ⟨by unfold RibbonDiagramB.square; fun_prop, fun x y h => ?_, fun x => ?_, fun x hx => ?_,
      fun x hx => ?_, fun x y _ _ h => ?_⟩
    · simp only [RibbonDiagramB.square, Set.domRestrict_apply, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
    · have h1 := x.2.2.1
      have h2 := x.2.2.2
      exact ⟨by simp only [RibbonDiagramB.square, Set.domRestrict_apply]; linarith,
        by simp only [RibbonDiagramB.square, Set.domRestrict_apply]; linarith⟩
    · simp [RibbonDiagramB.square, hx]
    · simp only [RibbonDiagramB.square, Set.domRestrict_apply, hx]
      norm_num
    · simp only [RibbonDiagramB.square, Set.domRestrict_apply]
      linarith
  · refine List.pairwise_pair.2 fun h hh => ?_
    have h3 := smoothStep_nonneg (1 / 3) (2 / 3) (3 * (h - 0))
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) (3 * (h - 0))
    change (p h).2 < (q h).2
    rw [hp h hh.1, hq h hh.1]
    simp only [RibbonDiagramB.leg, Bool.false_eq_true, if_false]
    linarith
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨⟨(1 / 4, 0), by norm_num [unitSquare]⟩, rfl, ?_⟩,
      ⟨⟨(3 / 4, 0), by norm_num [unitSquare]⟩, rfl, ?_⟩⟩
    · change RibbonDiagramB.square _ = ((p (1 / 3)).1, (p (1 / 3)).2, 1 / 3)
      rw [hp (1 / 3) (by norm_num)]
      norm_num [RibbonDiagramB.leg, RibbonDiagramB.square, smoothStep_of_ge]
    · change RibbonDiagramB.square _ = ((q (1 / 3)).1, (q (1 / 3)).2, 1 / 3)
      rw [hq (1 / 3) (by norm_num)]
      norm_num [RibbonDiagramB.leg, RibbonDiagramB.square, smoothStep_of_ge]
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨⟨(1 / 2, 1), by norm_num [unitSquare]⟩, rfl, ?_⟩
    change RibbonDiagramB.square _ = ((r (2 / 3)).1, (r (2 / 3)).2, 2 / 3)
    rw [hr (2 / 3) (by norm_num)]
    norm_num [RibbonDiagramB.leg, RibbonDiagramB.square]

/-- A full turn of a ribbon is not in general position: it has no word. -/
theorem not_isSliceWord_twist (a : C × Bool) (X Y : List (ribbonSig C).Label)
    (w : List (Slab (ribbonSig C))) :
    ¬ IsSliceWord (RibbonDiagramB.twist (.of a)).figure 0 1 X w Y := by
  intro h
  have h1 : ∀ s, Block.tube Block.fullTurn (1 / 2, 1 / 2, s) = (1 / 2, 1 / 2, s) := fun s => by
    simp only [Block.tube, Block.fullTurn, Block.spin, Block.app, Prod.mk.injEq, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, and_true]
    constructor <;> ring
  have h2 : (Block.fullTurn (1 / 2)).lin (1, 0) = (-1 / 2, 0) := by
    have e1 : smoothStep (1 / 9) (2 / 9) (1 / 2) = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
    have e2 : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 :=
      smoothStep_half (by norm_num) (by norm_num)
    have e3 : smoothStep (7 / 9) (8 / 9) (1 / 2) = 0 := smoothStep_of_le (by norm_num) (by norm_num)
    rw [Block.fullTurn, e1, e2, e3, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    norm_num [Block.spin, Block.lin]
  obtain ⟨b, hb, c, hbc⟩ := facing h ((Boundary.mem_tubeFigure_fst _ Block.contDiff_fullTurn _).2
    ⟨_, rfl, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩) (by rw [h1]; norm_num)
  have h3 : deriv (fun s => Block.tube Block.fullTurn (1 / 2, 1 / 2, s)) (1 / 2) = (0, 0, 1) := by
    simp only [h1]
    exact ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  simp only [h2, h3] at hbc
  norm_num at hbc
  linarith

/-! ### A piece next to a strand -/

/-- A crossing on the right of a strand reads as the slice with this strand on the left. -/
theorem isSliceWord_strand_crossing (a b d : C × Bool) :
    IsSliceWord
      (RibbonDiagramB.tensor (.id (.of a)) (.crossing (.of b) (.of d))).figure 0 1
      [lab a, lab b, lab d] [⟨[lab a], .box (.crossing true (lab b) (lab d)), []⟩]
      [lab a, lab d, lab b] := by
  have hlin : ∀ {m : Block}, m = Block.lHalf ∨ m = Block.rHalf → ∀ {v : ℝ × ℝ} {b : ℝ},
      v = (b, 0) → m.lin v = (b, 0) := by
    rintro _ (rfl | rfl) _ b rfl <;> ext <;> simp [Block.lHalf, Block.rHalf, Block.rect, Block.lin]
  obtain ⟨p, hp, hp'⟩ := exists_isDrawnBy_tubeFigure a (P := fun _ => Block.lHalf) contDiff_const
    fun _ => ⟨1, one_pos, hlin (.inl rfl) rfl⟩
  have hdiff : ∀ h m m' : Block, ContDiff ℝ ∞ (Block.cross h m m') := fun _ _ _ =>
    Block.contDiff_slide3 _ _ _ _
  have hcross : ∀ (e : C × Bool) (d : Bool) (m m' : Block),
      (m = Block.lHalf ∧ m' = Block.rHalf ∨ m = Block.rHalf ∧ m' = Block.lHalf) →
      ∃ q : ℝ → ℝ × ℝ, (∀ h ∈ Icc (0 : ℝ) 1,
          q h = Block.rHalf.app ((Block.cross (half d) m m' h).app (1 / 2, 1 / 2))) ∧
        IsDrawnBy (((RibbonDiagramB.point e).tubeFigure (Block.cross (half d) m m')).map
          (Block.tube fun _ => Block.rHalf)) 0 1 [⟨0, 1, q, lab e⟩] ∅ := by
    intro e d m m' hm
    obtain ⟨q, hq, hq'⟩ := exists_isDrawnBy_tubeFigure e
      (P := fun t => Block.rHalf.comp (Block.cross (half d) m m' t))
      (Block.contDiff_comp contDiff_const (hdiff _ _ _)) fun t => by
        obtain ⟨b, hb, h⟩ := cross_lin d hm t
        exact ⟨b, hb, by rw [Block.lin_comp, hlin (.inr rfl) h]⟩
    refine ⟨q, fun h hh => by rw [hq h hh, Block.app_comp], ?_⟩
    rw [Boundary.tubeFigure_map_tube _ contDiff_const (hdiff _ _ _)]
    exact hq' 0 1
  obtain ⟨q, hq, hq'⟩ := hcross b true _ _ (.inl ⟨rfl, rfl⟩)
  obtain ⟨r, hr, hr'⟩ := hcross d false _ _ (.inr ⟨rfl, rfl⟩)
  have hF := (hp' 0 1).sup (hq'.sup hr')
  rw [← Figure.map_sup, union_self, union_self] at hF
  have hσ : IsSlice (RibbonDiagramB.tensor (.id (.of a)) (.crossing (.of b) (.of d))).figure 0 1
      ⟨[lab a], .box (.crossing true (lab b) (lab d)), []⟩ := by
    refine ⟨[⟨0, 1, p, lab a⟩], [⟨0, 1, q, lab b⟩, ⟨0, 1, r, lab d⟩], [], ∅, 1 / 2, 1 / 2,
      by norm_num, by norm_num, hF, ⟨rfl, by simp, List.pairwise_singleton _ _⟩,
      ⟨rfl, rfl, q, r, rfl, fun h hh => ?_, fun h hh => ?_, ?_⟩, ⟨rfl, by simp, .nil⟩, ?_, by simp,
      by simp⟩
    · rw [hq h ⟨hh.1, by linarith [hh.2]⟩, hr h ⟨hh.1, by linarith [hh.2]⟩, cross_right, cross_left]
      simp only [Block.rHalf, Block.app_rect]
      linarith [step_lt_half hh.2]
    · rw [hq h ⟨by linarith [hh.1], hh.2⟩, hr h ⟨by linarith [hh.1], hh.2⟩, cross_right, cross_left]
      simp only [Block.rHalf, Block.app_rect]
      linarith [half_lt_step hh.1]
    · rw [hq _ (by norm_num), hr _ (by norm_num), cross_right, cross_left,
        smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
      norm_num [outward, Block.rHalf, Block.app_rect]
    · simp only [List.mem_singleton, List.append_nil, List.forall_mem_cons, forall_eq]
      refine ⟨fun h hh => ?_, fun h hh => ?_⟩
      · change (p h).2 < (q h).2
        rw [hp h hh.1, hq h hh.1, cross_right]
        simp only [Block.rHalf, Block.lHalf, Block.app_rect]
        linarith [smoothStep_nonneg (4 / 9) (5 / 9) h]
      · change (p h).2 < (r h).2
        rw [hp h hh.1, hr h hh.1, cross_left]
        simp only [Block.rHalf, Block.lHalf, Block.app_rect]
        linarith [smoothStep_le_one (4 / 9) (5 / 9) h]
  exact .slice hσ

end SliceWordSanity

end Published5

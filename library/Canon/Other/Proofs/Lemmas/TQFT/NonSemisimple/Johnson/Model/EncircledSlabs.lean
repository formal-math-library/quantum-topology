import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.TiltedArms

/-!
# The slices of the leaning circle round the last points

Below the maxima of the points the model graph with the leaning circle shows a circle round the
legs of the last points: a minimum on their left, the arm on the right passing behind them to the
right, the arm on the left passing in front of them, and a maximum on their right.

## Main results

* `Canon.JohnsonModel.isWordPicture_encircled`
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open Skein (RibbonPicture SpacePicture IsBranched IsSlab IsSlice IsWordPicture)
open SlicedTangle (Slice encirclingWord)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-! ### Two pictures made of branches -/

/-- Branched pictures that do not meet give a branched picture. -/
lemma isBranched_union {ι ι' : Type*} {P Q : SpacePicture κ Coupon} {β : ι → Skein.Branch κ}
    {γ : ι' → Skein.Branch κ} (hP : IsBranched P β) (hQ : IsBranched Q γ)
    (hd : Disjoint P.ribbonSet Q.ribbonSet) : IsBranched (P.union Q) (Sum.elim β γ) := by
  obtain ⟨n, ε, hc, h1, hset, hdir⟩ := hP
  obtain ⟨m, ε', hc', h1', hset', hdir'⟩ := hQ
  refine ⟨n + m, finSumFinEquiv.symm.trans (ε.sumCongr ε'), ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp [hc, hc']
  · intro i
    induction i using Fin.addCases <;> simp <;>
      [exact fun y a b => h1 _ y ⟨a, b⟩; exact fun y a b => h1' _ y ⟨a, b⟩]
  · rw [show (P.union Q).ribbonSet = P.ribbonSet ∪ Q.ribbonSet from image_union .., hset, hset']
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      exacts [⟨Fin.castAdd m i, by simpa using hi⟩, ⟨Fin.natAdd n i, by simpa using hi⟩]
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, by simpa using hi⟩
      | right i => exact .inr ⟨i, by simpa using hi⟩
  · rintro d (hd' | hd')
    · refine ⟨(hdir d hd').1, fun i y hy he => ?_⟩
      induction i using Fin.addCases with
      | left i => simpa using (hdir d hd').2 i y (by simpa using hy) (by simpa using he)
      | right i =>
        refine (hd.notMem_of_mem_left ⟨d, hd', rfl⟩ ?_).elim
        rw [hset', mem_iUnion]
        exact ⟨i, y, Ioo_subset_Icc_self (by simpa using hy), (by simpa using he.symm)⟩
    · refine ⟨(hdir' d hd').1, fun i y hy he => ?_⟩
      induction i using Fin.addCases with
      | right i => simpa using (hdir' d hd').2 i y (by simpa using hy) (by simpa using he)
      | left i =>
        refine (hd.notMem_of_mem_right ⟨d, hd', rfl⟩ ?_).elim
        rw [hset, mem_iUnion]
        exact ⟨i, y, Ioo_subset_Icc_self (by simpa using hy), (by simpa using he.symm)⟩

/-! ### The row of the slab -/

variable {l : Layout} {C : Colouring l κ} {mid w : ℝ} {u : κ}

variable (C mid w u) in
/-- The branches of the graph with the leaning circle. -/
abbrev slabBranch : Bool ⊕ Strand l → Skein.Branch κ :=
  Sum.elim (armBranch mid w u) (branch C)

variable (C mid w u) in
/-- Left of, at every height of a slab that both reach. -/
def IsLeftOn (a b : ℝ) (x y : Bool ⊕ Strand l) : Prop :=
  ∀ h ∈ Icc a b, h ∈ Icc (slabBranch C mid w u x).lo (slabBranch C mid w u x).hi →
    h ∈ Icc (slabBranch C mid w u y).lo (slabBranch C mid w u y).hi →
    (slabBranch C mid w u x).point h 0 < (slabBranch C mid w u y).point h 0

/-- Rows in order that span a slab, and what lies between them, make a slab. -/
lemma isSlab_of_isLeftOn {L M R : List (Bool ⊕ Strand l)} {a b : ℝ}
    (hspan : ∀ x ∈ L ++ R, (slabBranch C mid w u x).lo ≤ a ∧ b ≤ (slabBranch C mid w u x).hi)
    (hrow : (L ++ R).Pairwise (IsLeftOn C mid w u a b))
    (hLM : ∀ x ∈ L, ∀ z ∈ M, IsLeftOn C mid w u a b x z)
    (hMR : ∀ z ∈ M, ∀ y ∈ R, IsLeftOn C mid w u a b z y)
    (hex : ∀ x, ∀ h ∈ Icc a b, h ∈ Icc (slabBranch C mid w u x).lo (slabBranch C mid w u x).hi →
      x ∈ L ∨ x ∈ M ∨ x ∈ R) :
    IsSlab (slabBranch C mid w u) L M R a b := by
  have hs : ∀ x ∈ L ++ R, ∀ h ∈ Icc a b,
      h ∈ Icc (slabBranch C mid w u x).lo (slabBranch C mid w u x).hi :=
    fun x hx h hh => ⟨(hspan x hx).1.trans hh.1, hh.2.trans (hspan x hx).2⟩
  obtain ⟨hL, hR, hLR⟩ := List.pairwise_append.1 hrow
  exact
    { left_spans := fun x hx => hspan x (List.mem_append_left _ hx)
      right_spans := fun x hx => hspan x (List.mem_append_right _ hx)
      left_sorted := hL.imp_of_mem fun hx hy h z hz => h z hz
        (hs _ (List.mem_append_left _ hx) z hz) (hs _ (List.mem_append_left _ hy) z hz)
      right_sorted := hR.imp_of_mem fun hx hy h z hz => h z hz
        (hs _ (List.mem_append_right _ hx) z hz) (hs _ (List.mem_append_right _ hy) z hz)
      left_middle := fun x hx z hz h hh h' =>
        hLM x hx z hz h hh (hs x (List.mem_append_left _ hx) h hh) h'
      middle_right := fun z hz y hy h hh h' =>
        hMR z hz y hy h hh h' (hs y (List.mem_append_right _ hy) h hh)
      left_right := fun x hx y hy h hh => hLR x hx y hy h hh
        (hs x (List.mem_append_left _ hx) h hh) (hs y (List.mem_append_right _ hy) h hh)
      exhaustive := hex }

/-- The leg through a point at the heights of the circle. -/
lemma point_low (j : Fin l.points) {h : ℝ} (hh : h ∈ Icc (-(3 / 10) : ℝ) (1 / 2)) :
    (branch C (.point j false)).point h = !₂[l.pointTrack j, h, Layout.lift h] := by
  set w' := 1 / (4 * ((l.points : ℝ) + 1))
  have hw' : 0 < w' := by positivity
  have hw1 : w' ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg l.points : (0 : ℝ) ≤ l.points)]
  have h0 : changeover w' (sideParam (l.pointTop j) false h) = 0 :=
    changeover_of_le hw' (neg_le_neg (Real.le_sqrt_of_sq_le (by
      nlinarith [(Layout.pointTop_mem j.2).1, hh.2])))
  simp only [branch, Layout.pointSide, archSide]
  rw [h0]
  simp [l.pointLeg_of_ge hh.1]

/-- The legs of the holes are far left of the points. -/
lemma leg_lt_low (i : Fin l.genus) (s : Bool) {h : ℝ} (hh : h ∈ Icc (-(3 / 10) : ℝ) (3 / 2))
    (hx : h ∈ Icc (branch C (.leg i s false)).lo (branch C (.leg i s false)).hi) :
    (branch C (.leg i s false)).point h 0 < -(13 / 10) := by
  obtain ⟨-, hX⟩ := (l.isSpot_legAbscissa i.2 (s := s) (m := false) hx).abscissa_le_base hh.2
  have hb := l.base_lt (s := true) i.2 (h := h) fun _ => hh.1
  simp only [branch, place, cond_false, PiLp.toLp_apply, Matrix.cons_val]
  linarith

variable (l) in
/-- The strands of the spine left of the legs of the points from `m` on. -/
def outerStrands (m : ℕ) : List (Bool ⊕ Strand l) :=
  (sideStrands false (holes l 0 (l.pair + 1)) m).map .inr

variable (l) in
/-- The strands of the mirror half. -/
def farStrands : List (Bool ⊕ Strand l) :=
  (sideStrands true (holes l 0 (l.pair + 1)) l.points).reverse.map .inr

variable (l) in
/-- The legs of the points from `m` on. -/
def bundleStrands (m : ℕ) : List (Bool ⊕ Strand l) :=
  ((List.finRange l.points).drop m).map fun j => .inr (.point j false)

lemma row_eq (m : ℕ) : outerStrands l m ++ bundleStrands l m ++ farStrands l =
    (rowStrands (holes l 0 (l.pair + 1)) l.points).map .inr := by
  have e : (List.finRange l.points).take l.points =
      (List.finRange l.points).take m ++ (List.finRange l.points).drop m := by
    rw [List.take_append_drop, List.take_of_length_le (by simp)]
  simp only [rowStrands, sideStrands, outerStrands, bundleStrands, farStrands, e, List.map_append,
    List.append_assoc, List.map_map]
  rfl

lemma length_bundleStrands (m : ℕ) : (bundleStrands l m).length = l.points - m := by
  simp [bundleStrands]

lemma getElem_bundleStrands {m k : ℕ} (h : k < (bundleStrands l m).length) :
    (bundleStrands l m)[k] =
      .inr (.point ⟨m + k, by rw [length_bundleStrands] at h; omega⟩ false) := by
  simp [bundleStrands, List.getElem_drop]

lemma mem_bundle_drop {m k : ℕ} {x : Bool ⊕ Strand l} (hx : x ∈ (bundleStrands l m).drop k) :
    ∃ j : Fin l.points, m + k ≤ j ∧ x = .inr (.point j false) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_drop, getElem_bundleStrands]
  exact ⟨_, by show m + k ≤ m + (k + i); omega, rfl⟩

lemma mem_bundle_take {m k : ℕ} {x : Bool ⊕ Strand l} (hx : x ∈ (bundleStrands l m).take k) :
    ∃ j : Fin l.points, m ≤ j ∧ j.1 < m + k ∧ x = .inr (.point j false) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_take, lt_min_iff] at hi
  rw [List.getElem_take, getElem_bundleStrands]
  exact ⟨_, Nat.le_add_right m i, by show m + i < m + k; omega, rfl⟩

lemma mem_bundle {m : ℕ} {x : Bool ⊕ Strand l} (hx : x ∈ bundleStrands l m) :
    ∃ j : Fin l.points, m ≤ j ∧ x = .inr (.point j false) :=
  mem_bundle_drop (k := 0) hx

lemma bundleStrands_eq {m : ℕ} (j : Fin l.points) (hj : m ≤ j) :
    bundleStrands l m = (bundleStrands l m).take (j - m) ++
      .inr (.point j false) :: (bundleStrands l m).drop (j - m + 1) := by
  have h : j.1 - m < (bundleStrands l m).length := by rw [length_bundleStrands]; omega
  conv_lhs => rw [← List.take_append_drop (j.1 - m) (bundleStrands l m),
    List.drop_eq_getElem_cons h, getElem_bundleStrands]
  simp [show m + (j.1 - m) = j by omega]

variable {m : ℕ}

lemma span_row {a b : ℝ} (ha : 1 / 5 ≤ a) (hb : b ≤ l.capLevel l.points) {x : Bool ⊕ Strand l}
    (hx : x ∈ outerStrands l m ++ bundleStrands l m ++ farStrands l) :
    (slabBranch C mid w u x).lo ≤ a ∧ b ≤ (slabBranch C mid w u x).hi := by
  rw [row_eq, List.mem_map] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  have hx' : ∃ t, x ∈ sideStrands t (holes l 0 (l.pair + 1)) l.points := by
    rcases List.mem_append.1 hx with h | h
    exacts [⟨_, h⟩, ⟨_, List.mem_reverse.1 h⟩]
  obtain ⟨t, hx'⟩ := hx'
  simp only [Sum.elim_inr]
  rcases mem_sideStrands.1 hx' with ⟨i, hi, s, rfl⟩ | ⟨k, hk, rfl⟩
  · have hi' := mem_holes.1 hi
    constructor
    · simp only [branch, Layout.startHeight, if_pos (show i.1 ≤ l.pair by omega)]
      linarith [(Layout.lowerTop_mem t).2, ha]
    · simp only [branch]
      linarith [l.two_lt_endHeight i t, (l.capLevel_mem (le_refl l.points)).2]
  · exact ⟨by simp only [branch]; linarith [(Layout.lowerTop_mem t).2, ha],
      hb.trans (l.capLevel_lt_pointTop hk).le⟩

lemma exhaustive_row {L M R : List (Bool ⊕ Strand l)} {a b : ℝ}
    (hb : b ≤ l.capLevel l.points)
    (hrow : ∀ x ∈ outerStrands l m ++ bundleStrands l m ++ farStrands l, x ∈ L ∨ x ∈ M ∨ x ∈ R)
    (harm : ∀ t, .inl t ∈ L ∨ .inl t ∈ M ∨ .inl t ∈ R) (x : Bool ⊕ Strand l) (h : ℝ)
    (hh : h ∈ Icc a b) (hx : h ∈ Icc (slabBranch C mid w u x).lo (slabBranch C mid w u x).hi) :
    x ∈ L ∨ x ∈ M ∨ x ∈ R := by
  rcases x with t | x
  · exact harm t
  refine hrow _ ?_
  rw [row_eq, List.mem_map]
  refine ⟨x, ?_, rfl⟩
  have hlow := (hh.2.trans hb).trans (l.capLevel_mem le_rfl).2
  simp only [rowStrands, List.mem_append, List.mem_reverse]
  rcases branch_of_mem_low C hlow hx with ⟨i, s, t, rfl, hi⟩ | ⟨k, t, rfl, -⟩
  · have : i ∈ holes l 0 (l.pair + 1) := mem_holes.2 ⟨Nat.zero_le _, by omega⟩
    cases t
    exacts [.inl (mem_sideStrands.2 (.inl ⟨i, this, s, rfl⟩)),
      .inr (mem_sideStrands.2 (.inl ⟨i, this, s, rfl⟩))]
  · cases t
    exacts [.inl (mem_sideStrands.2 (.inr ⟨k, k.2, rfl⟩)),
      .inr (mem_sideStrands.2 (.inr ⟨k, k.2, rfl⟩))]

lemma pairwise_row {a b : ℝ} (hb : b ≤ l.capLevel l.points) {X : List (Bool ⊕ Strand l)}
    (hX : X.Sublist (outerStrands l m ++ bundleStrands l m ++ farStrands l)) :
    X.Pairwise (IsLeftOn C mid w u a b) := by
  refine List.Pairwise.sublist hX ?_
  rw [row_eq, List.pairwise_map]
  refine pairwise_ltOn C (pairwise_rowStrands (C := C) pairwise_holes l.points) (a := a) (b := b)
    fun x hx => hb.trans_lt ?_
  rcases List.mem_append.1 hx with h | h
  all_goals
    first
      | replace h := List.mem_reverse.1 h
      | skip
    rcases mem_sideStrands.1 h with ⟨i, -, s, rfl⟩ | ⟨k, hk, rfl⟩
    · simp only [branch]
      linarith [l.two_lt_endHeight i false, l.two_lt_endHeight i true,
        (l.capLevel_mem (le_refl l.points)).2]
    · exact l.capLevel_lt_pointTop hk

lemma tips_outerStrands :
    (outerStrands l m).map (fun x => (slabBranch C mid w u x).tip) = C.pointRow m := by
  simp only [outerStrands, List.map_map, Function.comp_def, Sum.elim_inr, tips_spine,
    Colouring.pointRow]

lemma tips_farStrands :
    (farStrands l).map (fun x => (slabBranch C mid w u x).tip) =
      Colouring.mirrorEnds C.lowerEnds := by
  simp only [farStrands, List.map_map, Function.comp_def, Sum.elim_inr, tips_mirror,
    C.lowerEnds_eq, Colouring.pointRow]

lemma tips_bundleStrands :
    (bundleStrands l m).map (fun x => (slabBranch C mid w u x).tip) =
      (List.ofFn C.point).drop m := by
  simp [bundleStrands, List.map_map, Function.comp_def, branch, List.ofFn_eq_map, List.map_drop]

variable (hw : 0 < w) (hbox : IsBundleBox l m mid w)

include hw hbox in
lemma outer_lt_arm (hlo : -(1 / 2) ≤ mid - 3 / 2 * w) {a b : ℝ} (ha : 1 / 5 ≤ a)
    {x : Bool ⊕ Strand l} (hx : x ∈ outerStrands l m) (t : Bool) :
    IsLeftOn C mid w u a b x (.inl t) := by
  intro h hh hx' ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hm0 := (armPoint_mem (mid := mid) hw t h).1
  have h1 : 1 / 5 ≤ h := ha.trans hh.1
  have h2 : h ≤ 8 / 25 := ht.2
  rcases mem_sideStrands.1 hy with ⟨i, -, s, rfl⟩ | ⟨k, hk, rfl⟩
  · have := leg_lt_low (C := C) i s (h := h) ⟨by linarith, by linarith⟩ hx'
    simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
    linarith
  · simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
    rw [point_low k ⟨by linarith, by linarith⟩]
    simp
    linarith [(hbox k).1 hk]

include hw in
lemma arm_lt_far (hhi : mid + 3 / 2 * w ≤ 1) {a b : ℝ} {x : Bool ⊕ Strand l}
    (hx : x ∈ farStrands l) (t : Bool) : IsLeftOn C mid w u a b (.inl t) x := by
  intro h _ ht hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have h2 : h ≤ 8 / 25 := ht.2
  have hs := (span_row (m := 0) (C := C) (mid := mid) (w := w) (u := u) le_rfl le_rfl
    (List.mem_append_right _ hx)).2
  simp only [Sum.elim_inr] at hs
  have := (fold_le_centre (C := C) (List.mem_reverse.1 hy) (h := h) hx').2
    (by linarith [(l.capLevel_mem (le_refl l.points)).1])
  simp only [fold, cond_true] at this
  simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
  linarith [(armPoint_mem (mid := mid) hw t h).2, four_le_centre l]

/-! ### The levels of the crossings -/

variable (l mid w m) in
/-- A place between the tracks of the points `m + k - 1` and `m + k`, or at an end of their
reach. -/
def gapPlace (k : ℕ) : ℝ :=
  if k = 0 then mid - 21 / 20 * w else
    if m + k = l.points then mid + 21 / 20 * w else
      (l.pointTrack (m + k - 1) + l.pointTrack (m + k)) / 2

variable (l mid w m) in
/-- The levels between the crossings of the arm behind. -/
def behindLevel (k : ℕ) : ℝ :=
  if m + k = l.points then 3 / 10 else passHeight mid w true (gapPlace l mid w m k)

variable (l mid w m) in
/-- The levels between the crossings of the arm in front. -/
def frontLevel (k : ℕ) : ℝ :=
  if k = 0 then 3 / 10 else passHeight mid w false (gapPlace l mid w m k)

lemma pointTrack_lt_pointTrack (l : Layout) {k k' : ℕ} (h : k < k') :
    l.pointTrack k < l.pointTrack k' := by
  have : (k : ℝ) < k' := by exact_mod_cast h
  unfold Layout.pointTrack
  gcongr

include hbox in
lemma bundle_reach {j : ℕ} (hj : m ≤ j) (hj' : j < l.points) : |l.pointTrack j - mid| ≤ w :=
  (hbox ⟨j, hj'⟩).2 hj

include hw hbox in
lemma gapPlace_reach {k : ℕ} (hk : m + k ≤ l.points) :
    |gapPlace l mid w m k - mid| ≤ 21 / 20 * w := by
  simp only [gapPlace]
  split_ifs with h0 h1
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · have a1 := abs_le.1 (bundle_reach hbox (j := m + k - 1) (by omega) (by omega))
    have a2 := abs_le.1 (bundle_reach hbox (j := m + k) (by omega) (by omega))
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

include hw hbox in
lemma gapPlace_lt_pointTrack {k j : ℕ} (hk : m + k ≤ j) (hj : j < l.points) :
    gapPlace l mid w m k < l.pointTrack j := by
  have a1 := abs_le.1 (bundle_reach hbox (j := j) (by omega) hj)
  simp only [gapPlace]
  split_ifs with h0 h1
  · linarith
  · omega
  · rcases hk.lt_or_eq with h | h
    · linarith [pointTrack_lt_pointTrack l h,
        pointTrack_lt_pointTrack l (show m + k - 1 < m + k by omega)]
    · rw [h]
      linarith [pointTrack_lt_pointTrack l (show j - 1 < j by omega)]

include hw hbox in
lemma pointTrack_lt_gapPlace {k j : ℕ} (hj : m ≤ j) (hjk : j < m + k) (hk : m + k ≤ l.points) :
    l.pointTrack j < gapPlace l mid w m k := by
  have a1 := abs_le.1 (bundle_reach hbox hj (by omega))
  simp only [gapPlace, if_neg (show k ≠ 0 by omega)]
  split_ifs with h1
  · linarith
  · rcases (show j ≤ m + k - 1 by omega).lt_or_eq with h | h
    · linarith [pointTrack_lt_pointTrack l h,
        pointTrack_lt_pointTrack l (show m + k - 1 < m + k by omega)]
    · rw [← h]
      linarith [pointTrack_lt_pointTrack l (show j < m + k by omega)]

include hw hbox in
lemma levels_mem {k : ℕ} (hk : m + k ≤ l.points) :
    behindLevel l mid w m k ∈ Ioc (7 / 25 : ℝ) (3 / 10) ∧
      frontLevel l mid w m k ∈ Ico (3 / 10 : ℝ) (8 / 25) := by
  have h := fun b => passHeight_spec hw b (gapPlace_reach hw hbox hk)
  simp only [behindLevel, frontLevel]
  constructor <;> split_ifs
  · norm_num
  · obtain ⟨h1, -, h3, -⟩ := h true
    exact ⟨h3.1, h1.2⟩
  · norm_num
  · obtain ⟨h1, -, h3, -⟩ := h false
    exact ⟨h1.1, h3.2⟩

include hw hbox in
/-- Both arms cross the leg of a point between its levels. -/
lemma crossing_mem_levels (j : Fin l.points) (hj : m ≤ j) :
    passHeight mid w true (l.pointTrack j) ∈
        Ioo (behindLevel l mid w m (j - m)) (behindLevel l mid w m (j - m + 1)) ∧
      passHeight mid w false (l.pointTrack j) ∈
        Ioo (frontLevel l mid w m (j - m)) (frontLevel l mid w m (j - m + 1)) := by
  have hj' := j.2
  have hT : |l.pointTrack j - mid| ≤ 21 / 20 * w := (bundle_reach hbox hj hj').trans (by linarith)
  have hg := gapPlace_reach hw hbox (k := j - m) (by omega)
  have hg' := gapPlace_reach hw hbox (k := j - m + 1) (by omega)
  have l1 := fun b => passHeight_lt_passHeight hw b hg hT
    (gapPlace_lt_pointTrack hw hbox (by omega) hj')
  have l2 := fun b => passHeight_lt_passHeight hw b hT hg'
    (pointTrack_lt_gapPlace hw hbox hj (by omega) (by omega))
  simp only [behindLevel, frontLevel, if_neg (show m + (j - m) ≠ l.points by omega),
    if_neg (Nat.succ_ne_zero (j - m))]
  refine ⟨⟨l1 true, ?_⟩, ⟨?_, l2 false⟩⟩ <;> split_ifs
  · exact lt_of_le_of_ne (passHeight_spec hw true hT).1.2 (passHeight_spec hw true hT).2.1
  · exact l2 true
  · exact lt_of_le_of_ne (passHeight_spec hw false hT).1.1 (passHeight_spec hw false hT).2.1.symm
  · exact l1 false

/-! ### The arms and the bundle -/

include hw hbox in
lemma left_arm_lt_bundle {a b : ℝ} (hb : b ≤ 3 / 10) {x : Bool ⊕ Strand l}
    (hx : x ∈ bundleStrands l m) : IsLeftOn C mid w u a b (.inl false) x := by
  intro h hh h1 _
  obtain ⟨j, hj, rfl⟩ := mem_bundle hx
  simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
  have e1 : 7 / 25 ≤ h := h1.1
  have e2 : h ≤ 8 / 25 := h1.2
  rw [point_low j ⟨by linarith, by linarith⟩]
  have := (armPoint_outside (mid := mid) hw (h := h) h1).1 (hh.2.trans hb)
  simp
  linarith [(abs_le.1 (bundle_reach hbox hj j.2)).1]

include hw hbox in
lemma bundle_lt_right_arm {a b : ℝ} (ha : 3 / 10 ≤ a) {x : Bool ⊕ Strand l}
    (hx : x ∈ bundleStrands l m) : IsLeftOn C mid w u a b x (.inl true) := by
  intro h hh _ h2
  obtain ⟨j, hj, rfl⟩ := mem_bundle hx
  simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
  have e1 : 7 / 25 ≤ h := h2.1
  have e2 : h ≤ 8 / 25 := h2.2
  rw [point_low j ⟨by linarith, by linarith⟩]
  have := (armPoint_outside (mid := mid) hw (h := h) h2).2 (ha.trans hh.1)
  simp
  linarith [(abs_le.1 (bundle_reach hbox hj j.2)).2]

include hw hbox in
lemma right_arm_lt_drop {a : ℝ} {k : ℕ} (hk : m + k ≤ l.points) {x : Bool ⊕ Strand l}
    (hx : x ∈ (bundleStrands l m).drop k) :
    IsLeftOn C mid w u a (behindLevel l mid w m k) (.inl true) x := by
  intro h hh h1 _
  obtain ⟨j, hj, rfl⟩ := mem_bundle_drop hx
  simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
  have e1 : 7 / 25 ≤ h := h1.1
  have e2 : h ≤ 8 / 25 := h1.2
  rw [point_low j ⟨by linarith, by linarith⟩]
  have hr : h ∈ armRange true := ⟨e1, hh.2.trans (levels_mem hw hbox hk).1.2⟩
  have hh' := hh.2
  simp only [behindLevel, if_neg (show m + k ≠ l.points by omega)] at hh'
  have := (armPoint_le_iff hw (gapPlace_reach hw hbox hk) hr).1.1 hh'
  simp
  linarith [gapPlace_lt_pointTrack hw hbox hj j.2]

include hw hbox in
lemma take_lt_right_arm {b : ℝ} {k : ℕ} (hk : m + k ≤ l.points) (hb : b ≤ 3 / 10)
    {x : Bool ⊕ Strand l} (hx : x ∈ (bundleStrands l m).take k) :
    IsLeftOn C mid w u (behindLevel l mid w m k) b x (.inl true) := by
  intro h hh _ h2
  obtain ⟨j, hj, hjk, rfl⟩ := mem_bundle_take hx
  simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
  have e1 : 7 / 25 ≤ h := h2.1
  have e2 : h ≤ 8 / 25 := h2.2
  rw [point_low j ⟨by linarith, by linarith⟩]
  simp only [Matrix.cons_val]
  by_cases hend : m + k = l.points
  · have hh' := hh.1
    simp only [behindLevel, if_pos hend] at hh'
    have := (armPoint_outside (mid := mid) hw (h := h) h2).2 hh'
    linarith [(abs_le.1 (bundle_reach hbox hj j.2)).2]
  · have hr : h ∈ armRange true := ⟨e1, hh.2.trans hb⟩
    have hh' := hh.1
    simp only [behindLevel, if_neg hend] at hh'
    have := (armPoint_le_iff hw (gapPlace_reach hw hbox hk) hr).2.1 hh'
    linarith [pointTrack_lt_gapPlace hw hbox hj hjk hk]

include hw hbox in
lemma take_lt_left_arm {b : ℝ} {k : ℕ} (hk : m + k ≤ l.points) {x : Bool ⊕ Strand l}
    (hx : x ∈ (bundleStrands l m).take k) :
    IsLeftOn C mid w u (frontLevel l mid w m k) b x (.inl false) := by
  intro h hh _ h2
  obtain ⟨j, hj, hjk, rfl⟩ := mem_bundle_take hx
  simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
  have e1 : 7 / 25 ≤ h := h2.1
  have e2 : h ≤ 8 / 25 := h2.2
  rw [point_low j ⟨by linarith, by linarith⟩]
  have hr : h ∈ armRange false := ⟨(levels_mem hw hbox hk).2.1.trans hh.1, e2⟩
  have hh' := hh.1
  simp only [frontLevel, if_neg (show k ≠ 0 by omega)] at hh'
  have := (armPoint_le_iff hw (gapPlace_reach hw hbox hk) hr).2.1 hh'
  simp
  linarith [pointTrack_lt_gapPlace hw hbox hj hjk hk]

include hw hbox in
lemma left_arm_lt_drop {a : ℝ} {k : ℕ} (ha : 3 / 10 ≤ a) (hk : m + k ≤ l.points)
    {x : Bool ⊕ Strand l} (hx : x ∈ (bundleStrands l m).drop k) :
    IsLeftOn C mid w u a (frontLevel l mid w m k) (.inl false) x := by
  intro h hh h1 _
  obtain ⟨j, hj, rfl⟩ := mem_bundle_drop hx
  simp only [Sum.elim_inl, Sum.elim_inr, armBranch]
  have e1 : 7 / 25 ≤ h := h1.1
  have e2 : h ≤ 8 / 25 := h1.2
  rw [point_low j ⟨by linarith, by linarith⟩]
  simp only [Matrix.cons_val]
  have hh' := hh.2
  simp only [frontLevel] at hh'
  split_ifs at hh' with hk0
  · have := (armPoint_outside (mid := mid) hw (h := h) h1).1 hh'
    linarith [(abs_le.1 (bundle_reach hbox (show m ≤ j.1 by omega) j.2)).1]
  · have hr : h ∈ armRange false := ⟨ha.trans hh.1, e2⟩
    have := (armPoint_le_iff hw (gapPlace_reach hw hbox hk) hr).1.1 hh'
    linarith [gapPlace_lt_pointTrack hw hbox hj j.2]

include hw in
lemma arms_ordered {a b : ℝ} (ha : 7 / 25 < a) (hb : b < 8 / 25) :
    IsLeftOn C mid w u a b (.inl false) (.inl true) :=
  fun _ hh _ _ => armPoint_lt hw ⟨ha.trans_le hh.1, hh.2.trans_lt hb⟩

/-! ### The slices -/

variable {P : SpacePicture κ Coupon}
variable (hbr : IsBranched P (Sum.elim (armBranch mid w u) (branch C)))
variable (hP : ∀ c ∈ P.coupons, ∀ p, c.1 p 1 ∉ Icc (1 / 5) (l.capLevel l.points))
variable (hlo : -(1 / 2) ≤ mid - 3 / 2 * w) (hhi : mid + 3 / 2 * w ≤ 1)

include hP in
lemma coupons_avoid {a b : ℝ} (ha : 1 / 5 ≤ a) (hb : b ≤ l.capLevel l.points) :
    ∀ c ∈ P.coupons, ∀ p, c.1 p 1 ∉ Icc a b :=
  fun c hc p hp => hP c hc p ⟨ha.trans hp.1, hp.2.trans hb⟩

include hbr hP hlo hhi hw hbox in
lemma isSlice_encirclingCup (hm : m ≤ l.points) :
    IsSlice P ⟨C.pointRow m, .cup (u, true),
        (List.ofFn C.point).drop m ++ Colouring.mirrorEnds C.lowerEnds⟩ (1 / 5)
      (behindLevel l mid w m 0) := by
  obtain ⟨⟨l1, l2⟩, -⟩ := levels_mem hw hbox (k := 0) (by omega)
  have hcap := (l.capLevel_mem (le_refl l.points)).1
  refine hbr.isSlice_cup (i := .inl false) (j := .inl true) tips_outerStrands
    (R := bundleStrands l m ++ farStrands l)
    (by rw [List.map_append, tips_bundleStrands, tips_farStrands])
    (isSlab_of_isLeftOn ?_ (pairwise_row (m := m) (by linarith) (by simp [List.append_assoc])) ?_ ?_
      (exhaustive_row (m := m) (by linarith) (fun x hx => ?_) fun t => by cases t <;> simp))
    ⟨by linarith, l1⟩ (coupons_avoid hP le_rfl (by linarith))
    ⟨rfl, by show behindLevel l mid w m 0 ≤ 8 / 25; linarith, rfl⟩
    ⟨rfl, by show behindLevel l mid w m 0 ≤ 8 / 25; linarith, rfl⟩
    (armPoint_meet (.inl rfl)) fun y hy => armPoint_lt hw ⟨hy.1, by linarith [hy.2]⟩
  · intro x hx
    exact span_row le_rfl (by linarith) (by simpa [List.append_assoc] using hx)
  · intro x hx z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact outer_lt_arm hw hbox hlo le_rfl hx _
  · intro z hz y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases List.mem_append.1 hy with hy | hy <;> rcases hz with rfl | rfl
    · exact left_arm_lt_bundle hw hbox l2 hy
    · exact right_arm_lt_drop hw hbox (k := 0) (by omega) (by simpa using hy)
    all_goals exact arm_lt_far hw hhi hy _
  · simp only [List.mem_append] at hx ⊢
    tauto

include hbr hP hlo hhi hw hbox in
lemma isSlice_behind (j : Fin l.points) (hj : m ≤ j) :
    IsSlice P ⟨C.pointRow m ++ ((u, true) :: ((List.ofFn C.point).drop m).take (j - m)),
        .crossing (u, false) (C.point j) false,
        ((List.ofFn C.point).drop m).drop (j - m + 1) ++ Colouring.mirrorEnds C.lowerEnds⟩
      (behindLevel l mid w m (j - m)) (behindLevel l mid w m (j - m + 1)) := by
  have hj' := j.2
  obtain ⟨⟨a1, -⟩, -⟩ := levels_mem hw hbox (k := j - m) (by omega)
  obtain ⟨⟨-, b2⟩, -⟩ := levels_mem hw hbox (k := j - m + 1) (by omega)
  obtain ⟨⟨c1, c2⟩, -⟩ := crossing_mem_levels hw hbox j hj
  obtain ⟨q1, -, -, q3, q4⟩ :=
    passHeight_spec hw true ((bundle_reach hbox hj hj').trans (by linarith : w ≤ 21 / 20 * w))
  have hcap := (l.capLevel_mem (le_refl l.points)).1
  have hsub := bundleStrands_eq j hj
  set k := j.1 - m
  set a := behindLevel l mid w m k
  set b := behindLevel l mid w m (k + 1)
  set c := passHeight mid w true (l.pointTrack j)
  have hca : 1 / 5 ≤ a := by linarith
  have hcb : b ≤ l.capLevel l.points := by linarith
  have hmem : ∀ h ∈ Icc a b, h ∈ armRange true := fun h hh =>
    ⟨by linarith [hh.1], hh.2.trans b2⟩
  have hleg : ∀ y ∈ Icc a b, (branch C (.point j false)).point y 0 = l.pointTrack j :=
    fun y hy => by rw [point_low j ⟨by linarith [hy.1], by linarith [hy.2]⟩]; simp
  have hrow := pairwise_row (C := C) (mid := mid) (w := w) (u := u) (m := m) (a := a) hcb
    (List.Sublist.refl _)
  rw [hsub, List.pairwise_append, List.pairwise_append, List.pairwise_append] at hrow
  obtain ⟨⟨hLL, ⟨hTT, hcons, hTD⟩, hLB⟩, hFF, hrest⟩ := hrow
  obtain ⟨hpD, hDD⟩ := List.pairwise_cons.1 hcons
  have hsl := isSlab_of_isLeftOn (C := C) (mid := mid) (w := w) (u := u)
    (L := outerStrands l m ++ .inl false :: (bundleStrands l m).take k)
    (M := [.inl true, .inr (.point j false)])
    (R := (bundleStrands l m).drop (k + 1) ++ farStrands l) (a := a) (b := b) ?_ ?_ ?_ ?_
    (exhaustive_row (m := m) hcb (fun x hx => ?_) fun t => by cases t <;> simp)
  · refine hbr.isSlice_crossing (i := .inl true) (j := .inr (.point j false)) (m := c) ?_ ?_ hsl
      ⟨c1, c2⟩ (coupons_avoid hP hca hcb)
      ⟨rfl, by show (7 / 25 : ℝ) ≤ _; linarith, by show _ ≤ (8 / 25 : ℝ); linarith⟩
      ⟨rfl, span_row hca hcb (m := m) (by rw [hsub]; simp)⟩ (fun y hy => ?_) (fun y hy => ?_) ?_ ?_
    · rw [List.map_append, List.map_cons, tips_outerStrands, List.map_take, tips_bundleStrands]
      rfl
    · rw [List.map_append, List.map_drop, tips_bundleStrands, tips_farStrands]
    · show armPoint mid w true y 0 < _
      rw [Sum.elim_inr, hleg y ⟨hy.1, by linarith [hy.2]⟩, ← q3]
      exact strictMonoOn_armPoint hw true (hmem y ⟨hy.1, by linarith [hy.2]⟩) q1 hy.2
    · show _ < armPoint mid w true y 0
      rw [Sum.elim_inr, hleg y ⟨by linarith [hy.1], hy.2⟩, ← q3]
      exact strictMonoOn_armPoint hw true q1 (hmem y ⟨by linarith [hy.1], hy.2⟩) hy.1
    · show armPoint mid w true c 0 = _
      rw [Sum.elim_inr, hleg c ⟨c1.le, c2.le⟩, q3]
    · show armPoint mid w true c 2 < _
      rw [Sum.elim_inr, point_low j ⟨by linarith, by linarith⟩]
      simpa using q4
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (hx | rfl | hx) | (hx | hx)
    · exact span_row hca hcb (m := m) (by simp [hx])
    · show (7 / 25 : ℝ) ≤ _ ∧ _ ≤ (8 / 25 : ℝ)
      constructor <;> linarith
    · exact span_row hca hcb (m := m) (by simp [List.mem_of_mem_take hx])
    · exact span_row hca hcb (m := m) (by simp [List.mem_of_mem_drop hx])
    · exact span_row hca hcb (m := m) (by simp [hx])
  · rw [List.pairwise_append, List.pairwise_append, List.pairwise_append, List.pairwise_cons]
    refine ⟨⟨hLL, ⟨fun x hx => left_arm_lt_bundle hw hbox b2 (List.mem_of_mem_take hx), hTT⟩,
      ?_⟩, ⟨hDD, hFF, fun x hx y hy => hrest x (by simp [hx]) y hy⟩, ?_⟩
    · rintro x hx y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact outer_lt_arm hw hbox hlo hca hx _
      · exact hLB x hx y (by simp [hy])
    · intro x hx y hy
      simp only [List.mem_append, List.mem_cons] at hx hy
      rcases hy with hy | hy <;> rcases hx with hx | rfl | hx
      · exact hLB x hx y (by simp [hy])
      · exact left_arm_lt_bundle hw hbox b2 (List.mem_of_mem_drop hy)
      · exact hTD x hx y (by simp [hy])
      · exact hrest x (by simp [hx]) y hy
      · exact arm_lt_far hw hhi hy _
      · exact hrest x (by simp [hx]) y hy
  · intro x hx z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hz
    rcases hx with hx | rfl | hx <;> rcases hz with rfl | rfl
    · exact outer_lt_arm hw hbox hlo hca hx _
    · exact hLB x hx _ (by simp)
    · exact arms_ordered hw a1 (by linarith)
    · exact left_arm_lt_bundle hw hbox b2 (by rw [hsub]; simp)
    · exact take_lt_right_arm hw hbox (by omega) b2 hx
    · exact hTD x hx _ (by simp)
  · intro z hz y hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy hz
    rcases hy with hy | hy <;> rcases hz with rfl | rfl
    · exact right_arm_lt_drop hw hbox (by omega) hy
    · exact hpD y hy
    · exact arm_lt_far hw hhi hy _
    · exact hrest _ (by simp) y hy
  · rw [hsub] at hx
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto

include hbr hP hlo hhi hw hbox in
lemma isSlice_front (j : Fin l.points) (hj : m ≤ j) :
    IsSlice P ⟨C.pointRow m ++ ((List.ofFn C.point).drop m).take (j - m),
        .crossing (u, true) (C.point j) true, ((List.ofFn C.point).drop m).drop (j - m + 1) ++
          ((u, false) :: Colouring.mirrorEnds C.lowerEnds)⟩
      (frontLevel l mid w m (j - m)) (frontLevel l mid w m (j - m + 1)) := by
  have hj' := j.2
  obtain ⟨-, ⟨a1, -⟩⟩ := levels_mem hw hbox (k := j - m) (by omega)
  obtain ⟨-, ⟨-, b2⟩⟩ := levels_mem hw hbox (k := j - m + 1) (by omega)
  obtain ⟨-, ⟨c1, c2⟩⟩ := crossing_mem_levels hw hbox j hj
  obtain ⟨q1, -, -, q3, q4⟩ :=
    passHeight_spec hw false ((bundle_reach hbox hj hj').trans (by linarith : w ≤ 21 / 20 * w))
  have hcap := (l.capLevel_mem (le_refl l.points)).1
  have hsub := bundleStrands_eq j hj
  set k := j.1 - m
  set a := frontLevel l mid w m k
  set b := frontLevel l mid w m (k + 1)
  set c := passHeight mid w false (l.pointTrack j)
  have hca : 1 / 5 ≤ a := by linarith
  have hcb : b ≤ l.capLevel l.points := by linarith
  have hmem : ∀ h ∈ Icc a b, h ∈ armRange false := fun h hh =>
    ⟨a1.trans hh.1, by linarith [hh.2]⟩
  have hleg : ∀ y ∈ Icc a b, (branch C (.point j false)).point y 0 = l.pointTrack j :=
    fun y hy => by rw [point_low j ⟨by linarith [hy.1], by linarith [hy.2]⟩]; simp
  have hrow := pairwise_row (C := C) (mid := mid) (w := w) (u := u) (m := m) (a := a) hcb
    (List.Sublist.refl _)
  rw [hsub, List.pairwise_append, List.pairwise_append, List.pairwise_append] at hrow
  obtain ⟨⟨hLL, ⟨hTT, hcons, hTD⟩, hLB⟩, hFF, hrest⟩ := hrow
  obtain ⟨hpD, hDD⟩ := List.pairwise_cons.1 hcons
  have hsl := isSlab_of_isLeftOn (C := C) (mid := mid) (w := w) (u := u)
    (L := outerStrands l m ++ (bundleStrands l m).take k)
    (M := [.inl false, .inr (.point j false)])
    (R := (bundleStrands l m).drop (k + 1) ++ .inl true :: farStrands l) (a := a) (b := b)
    ?_ ?_ ?_ ?_ (exhaustive_row (m := m) hcb (fun x hx => ?_) fun t => by cases t <;> simp)
  · refine hbr.isSlice_crossing (i := .inl false) (j := .inr (.point j false)) (m := c) ?_ ?_ hsl
      ⟨c1, c2⟩ (coupons_avoid hP hca hcb)
      ⟨rfl, by show (7 / 25 : ℝ) ≤ _; linarith, by show _ ≤ (8 / 25 : ℝ); linarith⟩
      ⟨rfl, span_row hca hcb (m := m) (by rw [hsub]; simp)⟩ (fun y hy => ?_) (fun y hy => ?_) ?_ ?_
    · rw [List.map_append, tips_outerStrands, List.map_take, tips_bundleStrands]
    · rw [List.map_append, List.map_cons, List.map_drop, tips_bundleStrands, tips_farStrands]
      rfl
    · show armPoint mid w false y 0 < _
      rw [Sum.elim_inr, hleg y ⟨hy.1, by linarith [hy.2]⟩, ← q3]
      exact strictMonoOn_armPoint hw false (hmem y ⟨hy.1, by linarith [hy.2]⟩) q1 hy.2
    · show _ < armPoint mid w false y 0
      rw [Sum.elim_inr, hleg y ⟨by linarith [hy.1], hy.2⟩, ← q3]
      exact strictMonoOn_armPoint hw false q1 (hmem y ⟨by linarith [hy.1], hy.2⟩) hy.1
    · show armPoint mid w false c 0 = _
      rw [Sum.elim_inr, hleg c ⟨c1.le, c2.le⟩, q3]
    · show _ < armPoint mid w false c 2
      rw [Sum.elim_inr, point_low j ⟨by linarith, by linarith⟩]
      simpa using q4
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (hx | hx) | (hx | rfl | hx)
    · exact span_row hca hcb (m := m) (by simp [hx])
    · exact span_row hca hcb (m := m) (by simp [List.mem_of_mem_take hx])
    · exact span_row hca hcb (m := m) (by simp [List.mem_of_mem_drop hx])
    · show (7 / 25 : ℝ) ≤ _ ∧ _ ≤ (8 / 25 : ℝ)
      constructor <;> linarith
    · exact span_row hca hcb (m := m) (by simp [hx])
  · rw [List.pairwise_append, List.pairwise_append, List.pairwise_append, List.pairwise_cons]
    refine ⟨⟨hLL, hTT, fun x hx y hy => hLB x hx y (by simp [hy])⟩,
      ⟨hDD, ⟨fun y hy => arm_lt_far hw hhi hy _, hFF⟩, ?_⟩, ?_⟩
    · intro x hx y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact bundle_lt_right_arm hw hbox a1 (List.mem_of_mem_drop hx)
      · exact hrest x (by simp [hx]) y hy
    · intro x hx y hy
      simp only [List.mem_append, List.mem_cons] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | rfl | hy
      · exact hLB x hx y (by simp [hy])
      · exact outer_lt_arm hw hbox hlo hca hx _
      · exact hrest x (by simp [hx]) y hy
      · exact hTD x hx y (by simp [hy])
      · exact bundle_lt_right_arm hw hbox a1 (List.mem_of_mem_take hx)
      · exact hrest x (by simp [hx]) y hy
  · intro x hx z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hz
    rcases hx with hx | hx <;> rcases hz with rfl | rfl
    · exact outer_lt_arm hw hbox hlo hca hx _
    · exact hLB x hx _ (by simp)
    · exact take_lt_left_arm hw hbox (by omega) hx
    · exact hTD x hx _ (by simp)
  · intro z hz y hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy hz
    rcases hy with hy | rfl | hy <;> rcases hz with rfl | rfl
    · exact left_arm_lt_drop hw hbox a1 (by omega) hy
    · exact hpD y hy
    · exact arms_ordered hw (by linarith) b2
    · exact bundle_lt_right_arm hw hbox a1 (by rw [hsub]; simp)
    · exact arm_lt_far hw hhi hy _
    · exact hrest _ (by simp) y hy
  · rw [hsub] at hx
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto

include hbr hP hlo hhi hw hbox in
lemma isSlice_encirclingCap (hm : m ≤ l.points) :
    IsSlice P ⟨C.pointRow m ++ (List.ofFn C.point).drop m, .cap (u, true),
        Colouring.mirrorEnds C.lowerEnds⟩
      (frontLevel l mid w m (l.points - m)) (l.capLevel l.points) := by
  obtain ⟨-, ⟨h1, h3⟩⟩ := levels_mem hw hbox (k := l.points - m) (by omega)
  have hcap := (l.capLevel_mem (le_refl l.points)).1
  refine hbr.isSlice_cap (i := .inl false) (j := .inl true)
    (L := outerStrands l m ++ bundleStrands l m)
    (by rw [List.map_append, tips_outerStrands, tips_bundleStrands]) tips_farStrands
    (isSlab_of_isLeftOn ?_ (pairwise_row (m := m) le_rfl (List.Sublist.refl _)) ?_ ?_
      (exhaustive_row (m := m) le_rfl (fun x hx => ?_) fun t => by cases t <;> simp))
    ⟨h3, by linarith⟩ (coupons_avoid hP (by linarith) le_rfl)
    ⟨rfl, by show (7 / 25 : ℝ) ≤ _; linarith, rfl⟩ ⟨rfl, by show (7 / 25 : ℝ) ≤ _; linarith, rfl⟩
    (armPoint_meet (.inr rfl)) fun y hy => armPoint_lt hw ⟨by linarith [hy.1], hy.2⟩
  · exact fun x hx => span_row (by linarith) le_rfl hx
  · intro x hx z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases List.mem_append.1 hx with hx | hx <;> rcases hz with rfl | rfl
    · exact outer_lt_arm hw hbox hlo (by linarith) hx _
    · exact outer_lt_arm hw hbox hlo (by linarith) hx _
    · exact take_lt_left_arm hw hbox (by omega)
        (by rwa [← length_bundleStrands, List.take_length])
    · exact bundle_lt_right_arm hw hbox h1 hx
  · intro z hz y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact arm_lt_far hw hhi hy _
  · simp only [List.mem_append] at hx ⊢
    tauto

include hbr hP hlo hhi hw hbox in
/-- Below the maxima of the points the graph with the leaning circle shows a circle round the last
points, then what it shows without the circle. -/
theorem isWordPicture_encircled (hm : m ≤ l.points) {rest : List (Slice κ Coupon)}
    (hrest : IsWordPicture P rest (Colouring.rowEnds C.lowerEnds) (l.capLevel l.points)
      (Layout.bottom l.genus + 1)) :
    IsWordPicture P
      ((encirclingWord true ((List.ofFn C.point).drop m) u).map
          (Slice.whisker · (C.pointRow m) (Colouring.mirrorEnds C.lowerEnds)) ++ rest)
      (Colouring.rowEnds C.lowerEnds) (1 / 5) (Layout.bottom l.genus + 1) := by
  set g := ((List.ofFn C.point).drop m) with hg
  set n := l.points - m
  have hglen : g.length = n := by simp [g, n]
  have hword : (encirclingWord true g u).map
      (Slice.whisker (Coupon := Coupon) · (C.pointRow m) (Colouring.mirrorEnds C.lowerEnds)) =
    ⟨C.pointRow m, .cup (u, true), g ++ Colouring.mirrorEnds C.lowerEnds⟩ ::
      (List.ofFn (fun k : Fin g.length =>
          (⟨C.pointRow m ++ ((u, true) :: g.take k), .crossing (u, false) (g.get k) false,
            g.drop (k + 1) ++ Colouring.mirrorEnds C.lowerEnds⟩ : Slice κ Coupon)) ++
        (List.ofFn (fun k : Fin g.length =>
          (⟨C.pointRow m ++ g.take k, .crossing (u, true) (g.get k) true,
            g.drop (k + 1) ++ ((u, false) :: Colouring.mirrorEnds C.lowerEnds)⟩ :
              Slice κ Coupon)) ++
          [⟨C.pointRow m ++ g, .cap (u, true), Colouring.mirrorEnds C.lowerEnds⟩])) := by
    simp [encirclingWord, Skein.Encircled.braidWord_singleton_eq, List.map_ofFn, Slice.whisker,
      Function.comp_def]
  rw [hword, List.cons_append, List.append_assoc, List.append_assoc, List.singleton_append]
  have hcap := l.capLevel_mem (le_refl l.points)
  have htop : l.capLevel l.points < Layout.bottom l.genus + 1 := by
    linarith [Layout.bottom_le_bottom (Nat.zero_le l.genus), hcap.2, l.capLevel_zero,
      show l.capLevel 0 = 8 / 5 from rfl]
  have hlev := fun k (hk : k ≤ n) => levels_mem hw hbox (k := k) (show m + k ≤ l.points by omega)
  have hcross := fun k (hk : k < n) => crossing_mem_levels hw hbox ⟨m + k, by omega⟩
    (Nat.le_add_right m k)
  simp only [Nat.add_sub_cancel_left] at hcross
  have hget : ∀ (k : Fin g.length), g.get k =
      C.point ⟨m + k, by have := k.2; omega⟩ := fun k => by simp [g, List.getElem_drop]
  refine ⟨behindLevel l mid w m 0,
    ⟨by linarith [(hlev 0 (Nat.zero_le _)).1.1], by
      linarith [(hlev 0 (Nat.zero_le _)).1.2, hcap.1, htop]⟩,
    isSlice_encirclingCup hw hbox hbr hP hlo hhi hm, ?_⟩
  refine Skein.Encircled.isWordPicture_ofFn_append _ (behindLevel l mid w m)
    (fun k hk => ((hcross k (hglen ▸ hk)).1.1).trans (hcross k (hglen ▸ hk)).1.2)
    (fun k => by
      have := isSlice_behind hw hbox hbr hP hlo hhi ⟨m + k, by have := k.2; omega⟩
        (Nat.le_add_right m k)
      simp only [Nat.add_sub_cancel_left, ← hget k, ← hg] at this
      exact this)
    (by rw [hglen]; linarith [(hlev n le_rfl).1.2, htop, hcap.1]) (fun t => ?_) _
  rw [show behindLevel l mid w m g.length = frontLevel l mid w m 0 by
    simp [behindLevel, frontLevel, show m + g.length = l.points by omega]]
  refine Skein.Encircled.isWordPicture_ofFn_append _ (frontLevel l mid w m)
    (fun k hk => ((hcross k (hglen ▸ hk)).2.1).trans (hcross k (hglen ▸ hk)).2.2)
    (fun k => by
      have := isSlice_front hw hbox hbr hP hlo hhi ⟨m + k, by have := k.2; omega⟩
        (Nat.le_add_right m k)
      simp only [Nat.add_sub_cancel_left, ← hget k, ← hg] at this
      exact this)
    (by rw [hglen]; linarith [(hlev n le_rfl).2.2, htop, hcap.1]) (fun t => ?_) _
  rw [hglen]
  refine ⟨l.capLevel l.points, ⟨by linarith [(hlev n le_rfl).2.2, hcap.1], htop⟩,
    isSlice_encirclingCap hw hbox hbr hP hlo hhi hm, ?_⟩
  have e : Colouring.rowEnds C.lowerEnds =
      C.pointRow m ++ g ++ Colouring.mirrorEnds C.lowerEnds := by
    rw [Colouring.rowEnds, C.lowerEnds_eq]
    congr 1
    simp [Colouring.pointRow, g, List.take_of_length_le]
  simpa [Slice.tgt, SlicedTangle.Generator.tgt, e] using hrest

end Canon.JohnsonModel

end

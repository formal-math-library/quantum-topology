import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Picture

/-!
# A drawing of a circle round a bundle

Horizontal levels cut the picture of a tilted circle round vertical lines into the minimum, the
crossings of the downward arm, those of the upward arm and the maximum, so it is a drawing of the
diagram `encircling`.

## Main results

* `Canon.Skein.Encircled.isDrawing`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein.Encircled

open SlicedTangle RibbonExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-! ### The arms between the lines -/

lemma abs_arm_zero_le (o b : Bool) {y : ℝ} (hy : |y| ≤ 1 / 4) : |arm o b y 0| ≤ 3 / 4 := by
  have hh := halfWidth_sq (abs_four_mul_le hy)
  simp [arm, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  have : |4 / 5 * (4 * y) + side b * (3 / 5) * halfWidth (4 * y)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [side_mul_self b,
      sq_nonneg (3 / 5 * (4 * y) - side b * (4 / 5) * halfWidth (4 * y))]
  linarith

lemma one_le_add_halfWidth {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : 1 ≤ w + halfWidth w := by
  have hh := halfWidth_sq (w := w) (abs_le.2 ⟨by linarith, h₁⟩)
  nlinarith [halfWidth_nonneg w]

/-- The right arm is right of all lines above the middle. -/
lemma le_arm_true (o : Bool) {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1 / 4) :
    9 / 20 ≤ arm o true y 0 := by
  have := one_le_add_halfWidth (w := 4 * y) (by linarith) (by linarith)
  simp [arm, side]
  linarith

/-- The left arm is left of all lines below the middle. -/
lemma arm_false_le (o : Bool) {y : ℝ} (h₀ : -(1 / 4) ≤ y) (h₁ : y ≤ 0) :
    arm o false y 0 ≤ -(9 / 20) := by
  have := one_le_add_halfWidth (w := -(4 * y)) (by linarith) (by linarith)
  rw [show halfWidth (-(4 * y)) = halfWidth (4 * y) by simp [halfWidth]] at this
  simp [arm, side]
  linarith

/-- Where it passes the lines an arm moves to the right as it rises. -/
lemma arm_lt_arm (o b : Bool) {y y' : ℝ} (h : y < y') (hy : |y| ≤ 1 / 4) (hy' : |y'| ≤ 1 / 4)
    (hb : side b * y ≤ 0) (hb' : side b * y' ≤ 0) : arm o b y 0 < arm o b y' 0 := by
  have h₁ := halfWidth_sq (abs_four_mul_le hy)
  have h₂ := halfWidth_sq (abs_four_mul_le hy')
  have n₁ := halfWidth_nonneg (4 * y)
  have n₂ := halfWidth_nonneg (4 * y')
  cases b <;> simp [side] at hb hb' <;> simp [arm, side]
  · have : halfWidth (4 * y') ≤ halfWidth (4 * y) := by nlinarith
    linarith
  · have : halfWidth (4 * y) ≤ halfWidth (4 * y') := by nlinarith
    linarith

lemma arm_le_arm (o b : Bool) {y y' : ℝ} (h : y ≤ y') (hy : |y| ≤ 1 / 4) (hy' : |y'| ≤ 1 / 4)
    (hb : side b * y ≤ 0) (hb' : side b * y' ≤ 0) : arm o b y 0 ≤ arm o b y' 0 := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (arm_lt_arm o b h hy hy' hb hb').le]

/-- The height at which an arm passes the place `x`. -/
def crossHeight (b : Bool) (x : ℝ) : ℝ :=
  (4 / 5 * (4 / 3 * x) - side b * (3 / 5) * halfWidth (4 / 3 * x)) / 4

lemma crossHeight_spec (o b : Bool) {x : ℝ} (hx : |x| < 3 / 8) :
    side b * crossHeight b x < 0 ∧ |crossHeight b x| < 1 / 4 ∧
      arm o b (crossHeight b x) 0 = x ∧
      side o * side b * arm o b (crossHeight b x) 2 < 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.1 hx
  set u := 4 / 3 * x with hu'
  have hh := halfWidth_sq (w := u) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hn : 4 / 5 < halfWidth u := by nlinarith [halfWidth_nonneg u]
  have hb := side_mul_self b
  set w := 4 / 5 * u - side b * (3 / 5) * halfWidth u
  have hs : side b = 1 ∨ side b = -1 := by cases b <;> simp [side]
  have hw : 4 * crossHeight b x = w := by simp only [crossHeight, w, u]; ring
  have hlt : w ^ 2 < 1 := by
    have : w ^ 2 + (3 / 5 * u + side b * (4 / 5) * halfWidth u) ^ 2 = 1 := by
      simp only [w]; linear_combination hh + halfWidth u ^ 2 * hb
    rcases hs with e | e <;> rw [e] at this <;> nlinarith
  have hwidth : halfWidth w = 4 / 5 * halfWidth u + side b * (3 / 5) * u := by
    rw [halfWidth, sqrt_eq_iff_mul_self_eq (by nlinarith)
      (by rcases hs with e | e <;> rw [e] <;> linarith)]
    simp only [w]
    rcases hs with e | e <;> rw [e] <;> nlinarith
  have hneg : side b * w < 0 := by
    rcases (by cases b <;> simp [side] : side b = 1 ∨ side b = -1) with e | e <;>
      simp only [w, e] <;> linarith
  have hq : crossHeight b x = w / 4 := by linarith
  refine ⟨by rw [hq]; linarith [hneg], abs_lt.2 ?_, ?_, ?_⟩
  · rw [hq]; constructor <;> nlinarith
  · simp [arm, hw, hwidth]
    simp only [w]
    linear_combination (9 / 25 * u * 3 / 4) * hb + (3 / 4) * hu'
  · simp [arm, hw, hwidth]
    have he : side o * side b * (side o * (3 / 4) * (3 / 5 * w - side b * (4 / 5) *
        (4 / 5 * halfWidth u + side b * (3 / 5) * u))) = -(3 / 4 * halfWidth u) := by
      simp only [w]
      linear_combination (side o * side o * (3 / 4) *
        (-(9 / 25) * halfWidth u - 16 / 25 * halfWidth u - side b * (12 / 25) * u)) * hb -
        (3 / 4 * halfWidth u) * side_mul_self o
    linarith

/-! ### Walls -/

variable {n : ℕ}

/-- A wall on the left of the lines from `k` on. -/
def lowWall (n k : ℕ) : ℝ := if k = 0 then -(4 / 5) else gap n k - quarter n

/-- A wall on the right of the lines before `k`. -/
def highWall (n k : ℕ) : ℝ := if k = n then 4 / 5 else gap n k + quarter n

lemma gap_add_quarter_lt {k : ℕ} (hk : k ≤ n) :
    gap n k + quarter n < 3 / 8 ∧ -(3 / 8) < gap n k - quarter n := by
  have h1 := gap_le_gap (n := n) hk
  have h2 := gap_le_gap (n := n) (Nat.zero_le k)
  have hp := quarter_pos n
  have e : gap n n + 2 * quarter n = 3 / 8 ∧ gap n 0 - 2 * quarter n = -(3 / 8) := by
    constructor <;> simp [gap, quarter] <;> field_simp <;> ring
  constructor <;> linarith [e.1, e.2]

lemma lane_lt_of_lt {k : ℕ} (j : Fin n) (h : (j : ℕ) < k) :
    lane n j < gap n k - quarter n ∧ lane n j < lowWall n k ∧ lane n j < highWall n k := by
  have h1 := (lane_mem j).2
  have h2 := gap_le_gap (n := n) (Nat.succ_le_of_lt h)
  have hp := quarter_pos n
  have h3 := abs_lt.1 (abs_lane_lt j)
  rw [lowWall, highWall, if_neg (by omega : k ≠ 0)]
  refine ⟨by linarith, by linarith, ?_⟩
  split_ifs <;> linarith

lemma lt_lane_of_le {k : ℕ} (j : Fin n) (h : k ≤ j) :
    gap n k + quarter n < lane n j ∧ lowWall n k < lane n j ∧ highWall n k < lane n j := by
  have h1 := (lane_mem j).1
  have h2 := gap_le_gap (n := n) h
  have hp := quarter_pos n
  have h3 := abs_lt.1 (abs_lane_lt j)
  have hk : k ≠ n := by have := j.2; omega
  rw [lowWall, highWall, if_neg hk]
  refine ⟨by linarith, ?_, by linarith⟩
  split_ifs <;> linarith

/-- The levels between the crossings of the downward arm. -/
def lowerLevel (n k : ℕ) : ℝ := if k = n then 0 else crossHeight true (gap n k)

/-- The levels between the crossings of the upward arm. -/
def upperLevel (n k : ℕ) : ℝ := if k = 0 then 0 else crossHeight false (gap n k)

lemma lowerLevel_mem {k : ℕ} (hk : k ≤ n) : lowerLevel n k ∈ Ioc (-(1 / 4) : ℝ) 0 := by
  rw [lowerLevel]
  split_ifs
  · norm_num
  · obtain ⟨h1, h2, -⟩ := crossHeight_spec true true (abs_gap_lt hk)
    simp [side] at h1
    exact ⟨(abs_lt.1 h2).1, h1.le⟩

lemma upperLevel_mem {k : ℕ} (hk : k ≤ n) : upperLevel n k ∈ Ico (0 : ℝ) (1 / 4) := by
  rw [upperLevel]
  split_ifs
  · norm_num
  · obtain ⟨h1, h2, -⟩ := crossHeight_spec true false (abs_gap_lt hk)
    simp [side] at h1
    exact ⟨h1.le, (abs_lt.1 h2).2⟩

/-- Heights at which an arm passes places are ordered as the places. -/
lemma crossHeight_lt (b : Bool) {x x' : ℝ} (hx : |x| < 3 / 8) (hx' : |x'| < 3 / 8) (h : x < x') :
    crossHeight b x < crossHeight b x' := by
  obtain ⟨h1, h2, h3, -⟩ := crossHeight_spec true b hx
  obtain ⟨k1, k2, k3, -⟩ := crossHeight_spec true b hx'
  by_contra hle
  linarith [arm_le_arm true b (not_lt.1 hle) k2.le h2.le k1.le h1.le]

lemma lane_crossing (j : Fin n) :
    crossHeight true (lane n j) ∈ Ioo (lowerLevel n j) (lowerLevel n (j + 1)) ∧
      crossHeight false (lane n j) ∈ Ioo (upperLevel n j) (upperLevel n (j + 1)) := by
  have hl := abs_lane_lt j
  have hj := j.2
  have hp := quarter_pos n
  have hg := fun b => crossHeight_lt b (abs_gap_lt hj.le) hl (by linarith [(lane_mem j).1])
  have hg' := fun b => crossHeight_lt b hl (abs_gap_lt (Nat.succ_le_of_lt hj))
    (by linarith [(lane_mem j).2])
  obtain ⟨hlo, -⟩ := crossHeight_spec true true hl
  obtain ⟨hup, -⟩ := crossHeight_spec true false hl
  simp [side] at hlo hup
  rw [lowerLevel, lowerLevel, upperLevel, upperLevel, if_neg (by omega : (j : ℕ) ≠ n),
    if_neg (by omega : (j : ℕ) + 1 ≠ 0)]
  refine ⟨⟨hg true, ?_⟩, ?_, hg' false⟩
  · split_ifs
    exacts [hlo, hg' true]
  · split_ifs
    exacts [hup, hg false]

/-- The right arm between two levels. -/
lemma arm_true_mem (o : Bool) {k : ℕ} (hk : k < n) {y : ℝ}
    (hy : y ∈ Icc (lowerLevel n k) (lowerLevel n (k + 1))) :
    gap n k ≤ arm o true y 0 ∧ arm o true y 0 < highWall n (k + 1) := by
  obtain ⟨a1, a2⟩ := lowerLevel_mem hk.le
  obtain ⟨b1, b2⟩ := lowerLevel_mem (Nat.succ_le_of_lt hk)
  have hy4 : |y| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs : side true * y ≤ 0 := by simp [side]; linarith [hy.2]
  obtain ⟨g1, g2, g3, -⟩ := crossHeight_spec o true (abs_gap_lt hk.le)
  have e : lowerLevel n k = crossHeight true (gap n k) := if_neg hk.ne
  constructor
  · exact g3.symm.le.trans (arm_le_arm o true (e ▸ hy.1) g2.le hy4 g1.le hs)
  · rw [highWall]
    split_ifs with h
    · linarith [(abs_le.1 (abs_arm_zero_le o true hy4)).2]
    · obtain ⟨f1, f2, f3, -⟩ := crossHeight_spec o true (abs_gap_lt (Nat.succ_le_of_lt hk))
      have e' : lowerLevel n (k + 1) = crossHeight true (gap n (k + 1)) := if_neg h
      linarith [arm_le_arm o true (e' ▸ hy.2) hy4 f2.le hs f1.le, quarter_pos n]

/-- The left arm between two levels. -/
lemma arm_false_mem (o : Bool) {k : ℕ} (hk : k < n) {y : ℝ}
    (hy : y ∈ Icc (upperLevel n k) (upperLevel n (k + 1))) :
    lowWall n k < arm o false y 0 ∧ arm o false y 0 ≤ gap n (k + 1) := by
  obtain ⟨a1, a2⟩ := upperLevel_mem hk.le
  obtain ⟨b1, b2⟩ := upperLevel_mem (Nat.succ_le_of_lt hk)
  have hy4 : |y| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs : side false * y ≤ 0 := by simp [side]; linarith [hy.1]
  obtain ⟨g1, g2, g3, -⟩ := crossHeight_spec o false (abs_gap_lt (Nat.succ_le_of_lt hk))
  have e : upperLevel n (k + 1) = crossHeight false (gap n (k + 1)) := if_neg k.succ_ne_zero
  constructor
  · rw [lowWall]
    split_ifs with h
    · linarith [(abs_le.1 (abs_arm_zero_le o false hy4)).1]
    · obtain ⟨f1, f2, f3, -⟩ := crossHeight_spec o false (abs_gap_lt hk.le)
      have e' : upperLevel n k = crossHeight false (gap n k) := if_neg h
      linarith [arm_le_arm o false (e' ▸ hy.1) f2.le hy4 f1.le hs, quarter_pos n]
  · exact (arm_le_arm o false (e ▸ hy.2) hy4 g2.le hs g1.le).trans g3.le

/-! ### The drawing -/

lemma braidWord_singleton_eq (o : Bool) (x : TangleEnd κ) (s : List (TangleEnd κ)) :
    braidWord (Coupon := Coupon) o [x] s = List.ofFn fun k : Fin s.length =>
      ⟨s.take k, .crossing x (s.get k) o, s.drop (k + 1)⟩ := by
  have e : braidWord (Coupon := Coupon) o [x] s = passRight x o s := by
    simp [braidWord, Slice.whisker]
  rw [e]
  clear e
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [passRight, ih, List.map_ofFn]
    refine (congrArg₂ List.cons ?_ ?_).trans List.ofFn_succ.symm
    · simp
    · congr 1
      funext k
      simp [Slice.whisker]

/-- The slices of consecutive levels, followed by further ones. -/
lemma isWordPicture_ofFn_append {P : SpacePicture κ Coupon} :
    ∀ {n : ℕ} (w : Fin n → Slice κ Coupon) (g : ℕ → ℝ), (∀ k, k < n → g k < g (k + 1)) →
      (∀ k : Fin n, IsSlice P (w k) (g k) (g (k + 1))) →
      ∀ {rest : List (Slice κ Coupon)} {b : ℝ}, g n < b →
        (∀ t, IsWordPicture P rest t (g n) b) →
        ∀ t, IsWordPicture P (List.ofFn w ++ rest) t (g 0) b
  | 0, _, _, _, _, _, _, _, h, t => by simpa using h t
  | n + 1, w, g, hg, hs, rest, b, hb, h, t => by
    rw [List.ofFn_succ, List.cons_append]
    have hmono : ∀ m, m ≤ n + 1 → ∀ i, i ≤ m → g i ≤ g m := fun m hm i hi => by
      induction m with
      | zero => rw [Nat.le_zero.1 hi]
      | succ m ih =>
        rcases hi.eq_or_lt with rfl | hi
        exacts [le_rfl, (ih (by omega) (Nat.lt_succ_iff.1 hi)).trans (hg m (by omega)).le]
    exact ⟨g 1, ⟨hg 0 n.succ_pos, (hmono (n + 1) le_rfl 1 (by omega)).trans_lt hb⟩, hs 0,
      isWordPicture_ofFn_append (fun k => w k.succ) (fun k => g (k + 1))
        (fun k hk => hg (k + 1) (by omega)) (fun k => hs k.succ) hb h _⟩

variable {o : Bool} {s : List (TangleEnd κ)} {f : Fin s.length → ℝ} {A : ℝ → Space} {δ : κ}

/-- The lines before `k`. -/
private abbrev linesBefore (n k : ℕ) : List (Fin n ⊕ Bool) :=
  ((List.finRange n).take k).map Sum.inl

/-- The lines from `k` on. -/
private abbrev linesFrom (n k : ℕ) : List (Fin n ⊕ Bool) :=
  ((List.finRange n).drop k).map Sum.inl

lemma mem_take_finRange {n k : ℕ} {j : Fin n} : j ∈ (List.finRange n).take k ↔ (j : ℕ) < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp at hi ⊢
    omega
  · intro h
    exact ⟨j, by simp [h], by simp⟩

lemma mem_drop_finRange {n k : ℕ} {j : Fin n} : j ∈ (List.finRange n).drop k ↔ k ≤ (j : ℕ) := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
    exact ⟨i, by simp; omega, by ext; simp; omega⟩

lemma map_linesBefore (k : ℕ) :
    (linesBefore s.length k).map (strandEnd s δ) = s.take k := by
  rw [List.map_map, List.map_take]
  exact congrArg (List.take k) ((List.ofFn_eq_map (f := s.get)).symm.trans (List.ofFn_get s))

lemma map_linesFrom (k : ℕ) :
    (linesFrom s.length k).map (strandEnd s δ) = s.drop k := by
  rw [List.map_map, List.map_drop]
  exact congrArg (List.drop k) ((List.ofFn_eq_map (f := s.get)).symm.trans (List.ofFn_get s))

lemma pairwise_finRange_lane (o : Bool) (y : ℝ) (n : ℕ) :
    ((List.finRange n).map Sum.inl).Pairwise fun i j : Fin n ⊕ Bool =>
      strand o i y 0 < strand o j y 0 := by
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange n).imp fun {i j} h => ?_
  show lane n i < lane n j
  rw [lane_eq, lane_eq]
  linarith [gap_lt_gap (n := n) (show (i : ℕ) < j from h)]

variable (hf : ∀ j, 0 < f j) (hA : IsPlanarFraming o A)
include hf hA

/-- A point of the picture is a point of a strand. -/
lemma exists_strand_of_mem_points {z : Space}
    (hz : z ∈ (picture o s f A δ : SpacePicture κ Coupon).points) :
    ∃ (i : Fin s.length ⊕ Bool) (y : ℝ), |y| ≤ height i ∧ z = strand o i y := by
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · obtain ⟨i, y, hy, hp, -⟩ := exists_strand_of_mem hf hA hd
    exact ⟨i, y, hy, hp⟩
  · simp only [mem_iUnion] at hz
    obtain ⟨c, hc, -⟩ := hz
    exact hc.elim

/-- The minimum. -/
lemma isSlice_cup : IsSlice (picture o s f A δ : SpacePicture κ Coupon)
    ⟨[], .cup (δ, true), s⟩ (-1) (lowerLevel s.length 0) := by
  set m := lowerLevel s.length 0
  obtain ⟨hm₁, hm₂⟩ := lowerLevel_mem (n := s.length) (k := 0) (Nat.zero_le _)
  set q := highWall s.length 0
  have hwall : ∀ (i : Fin s.length ⊕ Bool) (y : ℝ), |y| ≤ height i → y ∈ Icc (-1) m →
      (∀ b, i = .inr b → -(4 / 5) < strand o i y 0 ∧ strand o i y 0 < q ∧ -(1 / 4) ≤ y) ∧
      ∀ j, i = .inl j → q < strand o i y 0 := by
    intro i y hy hyI
    refine ⟨?_, fun j hj => hj ▸ (lt_lane_of_le j (Nat.zero_le _)).2.2⟩
    rintro b rfl
    change |y| ≤ 1 / 4 at hy
    obtain ⟨y₁, y₂⟩ := abs_le.1 hy
    have ha := abs_le.1 (abs_arm_zero_le o b hy)
    have hq : -(3 / 8) < q := by
      simp only [q, highWall]
      split_ifs
      · norm_num
      · linarith [(gap_add_quarter_lt (n := s.length) (Nat.zero_le s.length)).2,
          quarter_pos s.length]
    refine ⟨by simp only [strand]; linarith, ?_, y₁⟩
    show arm o b y 0 < q
    cases b
    · linarith [arm_false_le o y₁ (hyI.2.trans hm₂)]
    · simp only [q, highWall]
      split_ifs with h
      · linarith
      · obtain ⟨g1, g2, g3, -⟩ := crossHeight_spec o true
          (abs_gap_lt (n := s.length) (Nat.zero_le s.length))
        have e : m = crossHeight true (gap s.length 0) := if_neg h
        linarith [arm_le_arm o true (e ▸ hyI.2) hy g2.le
          (by simp [side]; linarith [hyI.2]) g1.le, quarter_pos s.length]
  have hq : -(4 / 5) < q := by
    simp only [q, highWall]
    split_ifs
    · norm_num
    · linarith [(gap_add_quarter_lt (n := s.length) (Nat.zero_le s.length)).2, quarter_pos s.length]
  refine ⟨fun _ => -(4 / 5), fun _ => q, continuousOn_const, continuousOn_const,
    fun _ _ => hq, fun z hz hzI => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, y, hy, rfl⟩ := exists_strand_of_mem_points hf hA hz
    rw [strand_one] at hzI
    rcases i with j | b
    · have h := (hwall _ y hy hzI).2 j rfl
      exact ⟨fun e => by linarith, h.ne'⟩
    · obtain ⟨h₁, h₂, -⟩ := (hwall _ y hy hzI).1 b rfl
      exact ⟨h₁.ne', h₂.ne⟩
  · refine isVertical_restrict hf hA [] rfl (fun _ _ => .nil) (fun _ h => nomatch h)
      (fun _ h => nomatch h) fun i y hy hU => ?_
    obtain ⟨hyI, h⟩ := hU
    rw [strand_one] at hyI
    rcases i with j | b
    · linarith [(hwall _ y hy hyI).2 j rfl, hq, show strand o (Sum.inl j) y 0 < -(4 / 5) from h]
    · linarith [((hwall _ y hy hyI).1 b rfl).1, show strand o (Sum.inr b) y 0 < -(4 / 5) from h]
  · refine ⟨by simp [RibbonPicture.restrict, RibbonPicture.coupons, picture],
      fun k => strand o ((![.inr false, .inr true] : Fin 2 → Fin s.length ⊕ Bool) k), -(1 / 4),
      ⟨by norm_num, hm₁⟩, ?_, ?_,
      fun t ht => ?_⟩
    · refine isStrands_restrict hf hA (![.inr false, .inr true] : Fin 2 → Fin s.length ⊕ Bool)
        (fun _ => rfl)
        (fun k => by fin_cases k <;> rfl) (fun k y hy => ?_) (fun k b hb y hy => ?_)
        fun i y hy hU => ?_
      · obtain ⟨b, hb⟩ : ∃ b, (![.inr false, .inr true] : Fin 2 → Fin s.length ⊕ Bool) k =
            .inr b := by
          fin_cases k <;> exact ⟨_, rfl⟩
        rw [hb]
        have hy4 : |y| ≤ 1 / 4 := abs_le.2 ⟨hy.1, by linarith [hy.2]⟩
        have hI : y ∈ Icc (-1) m := ⟨by linarith [hy.1], hy.2⟩
        obtain ⟨h₁, h₂, -⟩ := (hwall (.inr b) y hy4 hI).1 b rfl
        exact ⟨hy4, by rw [mem_ofPred_eq, strand_one]; exact ⟨hI, h₁, h₂⟩⟩
      · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
      · obtain ⟨hyI, h₁, h₂⟩ := hU
        rw [strand_one] at hyI h₁ h₂
        rcases i with j | b
        · linarith [(hwall _ y hy hyI).2 j rfl]
        · cases b
          · exact ⟨0, ⟨((hwall _ y hy hyI).1 _ rfl).2.2, hyI.2⟩, rfl⟩
          · exact ⟨1, ⟨((hwall _ y hy hyI).1 _ rfl).2.2, hyI.2⟩, rfl⟩
    · exact (arm_quarter o (by norm_num)).symm
    · have := halfWidth_pos (w := 4 * t) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simp [strand, arm, side]
      linarith
  · refine isVertical_restrict hf hA (linesFrom s.length 0) ?_ (fun y _ => ?_) ?_ ?_
      fun i y hy hU => ?_
    · simpa using map_linesFrom (s := s) (δ := δ) 0
    · exact (pairwise_finRange_lane o y s.length).sublist ((List.drop_sublist _ _).map _)
    · intro i hi y hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy.1, by linarith [hy.2]⟩
      refine ⟨hy1, ?_⟩
      rw [mem_ofPred_eq, strand_one]
      exact ⟨hy, (hwall (.inl j) y hy1 hy).2 j rfl⟩
    · intro c hc
      simp at hc
    · obtain ⟨hyI, h⟩ := hU
      rw [strand_one] at hyI h
      rcases i with j | b
      · exact ⟨List.mem_map_of_mem (mem_drop_finRange.2 (Nat.zero_le _)), hyI⟩
      · linarith [((hwall _ y hy hyI).1 b rfl).2.1]

/-- An arm passing one line. -/
lemma isSlice_pass (b : Bool) (k : Fin s.length) {a c p q : ℝ}
    (hI : ∀ y ∈ Icc a c, |y| ≤ 1 / 4 ∧ side b * y ≤ 0) (hint : ∀ y ∈ Ioo a c, |y| < 1 / 4)
    (hm : crossHeight b (lane s.length k) ∈ Ioo a c)
    (hb : ∀ y ∈ Icc a c, arm o b y 0 ∈ Ioo p q)
    (hc : ∀ y ∈ Icc a c, bif b then arm o false y 0 < p else q < arm o true y 0)
    (hl : ∀ j : Fin s.length, (j : ℕ) < k → lane s.length j < p)
    (hk : lane s.length k ∈ Ioo p q) (hr : ∀ j : Fin s.length, (k : ℕ) < j → q < lane s.length j) :
    IsSlice (picture o s f A δ : SpacePicture κ Coupon)
      ⟨(bif b then [(δ, true)] else []) ++ s.take k,
        .crossing (δ, !b) (s.get k) (bif b then !o else o),
        s.drop (k + 1) ++ bif b then [] else [(δ, false)]⟩ a c := by
  obtain ⟨hm₁, hm₂, hm₃, hm₄⟩ := crossHeight_spec o b (abs_lane_lt k)
  have hpq : p < q := hk.1.trans hk.2
  have hnot : ∀ (i : Fin s.length ⊕ Bool) (y : ℝ), y ∈ Icc a c →
      (strand o i y 0 < p ∨ strand o i y 0 ∈ Ioo p q ∨ q < strand o i y 0) ∧
      (strand o i y 0 < p → i ∈ (bif b then [Sum.inr false] else []) ++ linesBefore s.length k) ∧
      (strand o i y 0 ∈ Ioo p q → i = .inr b ∨ i = .inl k) ∧
      (q < strand o i y 0 →
        i ∈ linesFrom s.length (k + 1) ++ bif b then [] else [Sum.inr true]) := by
    intro i y hy
    rcases i with j | b'
    · rcases lt_trichotomy (j : ℕ) k with h | h | h
      · have := hl j h
        refine ⟨.inl this, fun _ => List.mem_append_right _
          (List.mem_map_of_mem (mem_take_finRange.2 h)), fun h' => ?_, fun h' => ?_⟩ <;>
          simp only [strand, PiLp.toLp_apply, Matrix.cons_val_zero] at h' <;>
          first | linarith [h'.1] | linarith
      · obtain rfl := Fin.ext h
        refine ⟨.inr (.inl hk), fun h' => ?_, fun _ => .inr rfl, fun h' => ?_⟩ <;>
          simp only [strand, PiLp.toLp_apply, Matrix.cons_val_zero] at h' <;>
          linarith [hk.1, hk.2]
      · have := hr j h
        refine ⟨.inr (.inr this), fun h' => ?_, fun h' => ?_, fun _ => List.mem_append_left _
          (List.mem_map_of_mem (mem_drop_finRange.2 h))⟩ <;>
          simp only [strand, PiLp.toLp_apply, Matrix.cons_val_zero] at h' <;>
          first | linarith [h'.2] | linarith
    · have h₁ := hb y hy
      have h₂ := hc y hy
      by_cases e : b' = b
      · subst e
        refine ⟨.inr (.inl h₁), fun h' => ?_, fun _ => .inl rfl, fun h' => ?_⟩ <;>
          change _ < _ at h' <;> simp only [strand] at h' <;> linarith [h₁.1, h₁.2]
      · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
        cases b <;> simp only [cond_true, cond_false] at h₂
        · refine ⟨.inr (.inr h₂), fun h' => ?_, fun h' => ?_, fun _ => by simp⟩ <;>
            simp only [strand, Bool.not_false] at h' <;> first | linarith [h'.2] | linarith
        · refine ⟨.inl h₂, fun _ => by simp, fun h' => ?_, fun h' => ?_⟩ <;>
            simp only [strand, Bool.not_true] at h' <;> first | linarith [h'.1] | linarith
  have hrange : ∀ (i : Fin s.length ⊕ Bool), ∀ y ∈ Icc a c, |y| ≤ height i := fun i y hy => by
    rcases i with j | b'
    · exact (hI y hy).1.trans (by norm_num [height])
    · exact (hI y hy).1
  refine ⟨fun _ => p, fun _ => q, continuousOn_const, continuousOn_const, fun _ _ => hpq,
    fun z hz hzI => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, y, hy, rfl⟩ := exists_strand_of_mem_points hf hA hz
    rw [strand_one] at hzI
    rcases (hnot i y hzI).1 with h | h | h
    · exact ⟨h.ne, (h.trans hpq).ne⟩
    · exact ⟨h.1.ne', h.2.ne⟩
    · exact ⟨(hpq.trans h).ne', h.ne'⟩
  · refine isVertical_restrict hf hA (L :=
      (bif b then [Sum.inr false] else []) ++ linesBefore s.length k)
      ?_ (fun y hy => ?_) (fun i hi y hy => ⟨hrange i y hy, ?_⟩) (fun _ _ => hint)
      fun i y hy hU => ?_
    · rw [List.map_append, map_linesBefore]
      cases b <;> rfl
    · have hlist := (pairwise_finRange_lane o y s.length).sublist
        ((List.take_sublist k _).map Sum.inl)
      cases b
      · exact hlist
      · refine List.pairwise_cons.2 ⟨fun i hi => ?_, hlist⟩
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
        have h := hc y hy
        simp only [cond_true] at h
        show arm o false y 0 < lane s.length j
        have := hI y hy
        linarith [arm_false_le o (abs_le.1 this.1).1 (by simpa [side] using this.2),
          (abs_lt.1 (abs_lane_lt j)).1]
    · rw [mem_ofPred_eq, strand_one]
      refine ⟨hy, ?_⟩
      rcases List.mem_append.1 hi with h | h
      · cases b <;> simp at h
        subst h
        simpa [strand] using hc y hy
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
        exact hl j (mem_take_finRange.1 hj)
    · obtain ⟨hyI, h⟩ := hU
      rw [strand_one] at hyI
      exact ⟨(hnot i y hyI).2.1 h, hyI⟩
  · refine ⟨by simp [RibbonPicture.restrict, RibbonPicture.coupons, picture],
      fun i => strand o ((![.inr b, .inl k] : Fin 2 → Fin s.length ⊕ Bool) i),
      crossHeight b (lane s.length k), hm, ?_, fun t ht => ?_, fun t ht => ?_, hm₃, ?_⟩
    · refine isStrands_restrict hf hA (![.inr b, .inl k] : Fin 2 → Fin s.length ⊕ Bool)
        (fun _ => rfl) (fun i => by fin_cases i <;> rfl)
        (fun i y hy => ⟨hrange _ y hy, ?_⟩) (fun _ _ _ => hint) fun i y hy hU => ?_
      · rw [mem_ofPred_eq, strand_one]
        refine ⟨hy, ?_⟩
        fin_cases i
        exacts [hb y hy, hk]
      · obtain ⟨hyI, h⟩ := hU
        rw [strand_one] at hyI
        rcases (hnot i y hyI).2.2.1 h with rfl | rfl
        exacts [⟨0, hyI, rfl⟩, ⟨1, hyI, rfl⟩]
    · have h := hI t (Ico_subset_Icc_self ⟨ht.1, ht.2.trans hm.2⟩)
      exact (arm_lt_arm o b ht.2 h.1 hm₂.le h.2 hm₁.le).trans_eq hm₃
    · have h := hI t (Ioc_subset_Icc_self ⟨hm.1.trans ht.1, ht.2⟩)
      exact hm₃.symm.trans_lt (arm_lt_arm o b ht.1 hm₂.le h.1 hm₁.le h.2)
    · show bif _ then (strand o (Sum.inl k : Fin s.length ⊕ Bool) _) 2 < _ else _ < _
      cases b <;> cases o <;> simp [strand, side] at hm₄ ⊢ <;> linarith
  · refine isVertical_restrict hf hA
      (linesFrom s.length (k + 1) ++ bif b then [] else [Sum.inr true]) ?_ (fun y hy => ?_)
      (fun i hi y hy => ⟨hrange i y hy, ?_⟩) (fun _ _ => hint) fun i y hy hU => ?_
    · rw [List.map_append, map_linesFrom]
      cases b <;> rfl
    · have hlist := (pairwise_finRange_lane o y s.length).sublist
        ((List.drop_sublist (k + 1) _).map Sum.inl)
      cases b
      · refine List.pairwise_append.2 ⟨hlist, List.pairwise_singleton _ _, fun i hi i' hi' => ?_⟩
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
        obtain rfl := List.mem_singleton.1 hi'
        show lane s.length j < arm o true y 0
        have := hI y hy
        have h0 : 0 ≤ y := by simpa [side] using this.2
        linarith [le_arm_true o h0 (abs_le.1 this.1).2, (abs_lt.1 (abs_lane_lt j)).2]
      · simpa using hlist
    · rw [mem_ofPred_eq, strand_one]
      refine ⟨hy, ?_⟩
      rcases List.mem_append.1 hi with h | h
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
        exact hr j (mem_drop_finRange.1 hj)
      · cases b <;> simp at h
        subst h
        simpa [strand] using hc y hy
    · obtain ⟨hyI, h⟩ := hU
      rw [strand_one] at hyI
      exact ⟨(hnot i y hyI).2.2.2 h, hyI⟩

/-- The downward arm passing one line. -/
lemma isSlice_lower (k : Fin s.length) : IsSlice (picture o s f A δ : SpacePicture κ Coupon)
    ⟨(δ, true) :: s.take k, .crossing (δ, false) (s.get k) !o, s.drop (k + 1)⟩
    (lowerLevel s.length k) (lowerLevel s.length (k + 1)) := by
  have hk := k.2
  obtain ⟨a₁, -⟩ := lowerLevel_mem hk.le
  obtain ⟨-, b₂⟩ := lowerLevel_mem (Nat.succ_le_of_lt hk)
  have hq := quarter_pos s.length
  have hI : ∀ y ∈ Icc (lowerLevel s.length k) (lowerLevel s.length (k + 1)),
      |y| ≤ 1 / 4 ∧ side true * y ≤ 0 := fun y hy =>
    ⟨abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, by simp [side]; linarith [hy.2]⟩
  have := isSlice_pass (Coupon := Coupon) (δ := δ) hf hA true k hI
    (fun y hy => abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (lane_crossing k).1
    (p := gap s.length k - quarter s.length) (q := highWall s.length (k + 1))
    (fun y hy => ⟨by linarith [(arm_true_mem o hk hy).1], (arm_true_mem o hk hy).2⟩)
    (fun y hy => by
      show arm o false y 0 < _
      linarith [arm_false_le o (abs_le.1 (hI y hy).1).1 (hy.2.trans b₂),
        (gap_add_quarter_lt hk.le).2])
    (fun j hj => (lane_lt_of_lt j hj).1)
    ⟨by linarith [(lt_lane_of_le k le_rfl).1], (lane_lt_of_lt k (Nat.lt_succ_self _)).2.2⟩
    (fun j hj => (lt_lane_of_le j hj).2.2)
  simpa using this

/-- The upward arm passing one line. -/
lemma isSlice_upper (k : Fin s.length) : IsSlice (picture o s f A δ : SpacePicture κ Coupon)
    ⟨s.take k, .crossing (δ, true) (s.get k) o, s.drop (k + 1) ++ [(δ, false)]⟩
    (upperLevel s.length k) (upperLevel s.length (k + 1)) := by
  have hk := k.2
  obtain ⟨a₁, -⟩ := upperLevel_mem hk.le
  obtain ⟨-, b₂⟩ := upperLevel_mem (Nat.succ_le_of_lt hk)
  have hq := quarter_pos s.length
  have hI : ∀ y ∈ Icc (upperLevel s.length k) (upperLevel s.length (k + 1)),
      |y| ≤ 1 / 4 ∧ side false * y ≤ 0 := fun y hy =>
    ⟨abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, by simp [side]; linarith [hy.1]⟩
  have := isSlice_pass (Coupon := Coupon) (δ := δ) hf hA false k hI
    (fun y hy => abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (lane_crossing k).2
    (p := lowWall s.length k) (q := gap s.length (k + 1) + quarter s.length)
    (fun y hy => ⟨(arm_false_mem o hk hy).1, by linarith [(arm_false_mem o hk hy).2]⟩)
    (fun y hy => by
      show _ < arm o true y 0
      linarith [le_arm_true o (a₁.trans hy.1) (abs_le.1 (hI y hy).1).2,
        (gap_add_quarter_lt (Nat.succ_le_of_lt hk)).1])
    (fun j hj => (lane_lt_of_lt j hj).2.1)
    ⟨(lt_lane_of_le k le_rfl).2.1, by linarith [(lane_lt_of_lt k (Nat.lt_succ_self _)).1]⟩
    (fun j hj => (lt_lane_of_le j hj).1)
  simpa using this

/-- The maximum. -/
lemma isSlice_cap : IsSlice (picture o s f A δ : SpacePicture κ Coupon)
    ⟨s, .cap (δ, true), []⟩ (upperLevel s.length s.length) (1 / 2) := by
  set m := upperLevel s.length s.length
  obtain ⟨hm₁, hm₂⟩ := upperLevel_mem (n := s.length) le_rfl
  set p := lowWall s.length s.length
  have hp : p < 3 / 8 := by
    simp only [p, lowWall]
    split_ifs
    · norm_num
    · linarith [(gap_add_quarter_lt (n := s.length) le_rfl).1, quarter_pos s.length]
  have hwall : ∀ (i : Fin s.length ⊕ Bool) (y : ℝ), |y| ≤ height i → y ∈ Icc m (1 / 2) →
      (∀ b, i = .inr b → p < strand o i y 0 ∧ strand o i y 0 < 4 / 5 ∧ y ≤ 1 / 4) ∧
      ∀ j, i = .inl j → strand o i y 0 < p := by
    intro i y hy hyI
    refine ⟨?_, fun j hj => hj ▸ (lane_lt_of_lt j j.2).2.1⟩
    rintro b rfl
    change |y| ≤ 1 / 4 at hy
    obtain ⟨y₁, y₂⟩ := abs_le.1 hy
    have ha := abs_le.1 (abs_arm_zero_le o b hy)
    refine ⟨?_, by simp only [strand]; linarith, y₂⟩
    show p < arm o b y 0
    cases b
    · simp only [p, lowWall]
      split_ifs with h
      · linarith
      · obtain ⟨g1, g2, g3, -⟩ :=
          crossHeight_spec o false (abs_gap_lt (n := s.length) (k := s.length) le_rfl)
        have e : m = crossHeight false (gap s.length s.length) := if_neg h
        linarith [arm_le_arm o false (e ▸ hyI.1) g2.le hy g1.le
          (by simp [side]; linarith [hyI.1]), quarter_pos s.length]
    · linarith [le_arm_true o (hm₁.trans hyI.1) y₂]
  have hpq : p < 4 / 5 := by linarith
  refine ⟨fun _ => p, fun _ => 4 / 5, continuousOn_const, continuousOn_const,
    fun _ _ => hpq, fun z hz hzI => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, y, hy, rfl⟩ := exists_strand_of_mem_points hf hA hz
    rw [strand_one] at hzI
    rcases i with j | b
    · have h := (hwall _ y hy hzI).2 j rfl
      exact ⟨h.ne, fun e => by linarith⟩
    · obtain ⟨h₁, h₂, -⟩ := (hwall _ y hy hzI).1 b rfl
      exact ⟨h₁.ne', h₂.ne⟩
  · refine isVertical_restrict hf hA (linesBefore s.length s.length) ?_ (fun y _ => ?_) ?_ ?_
      fun i y hy hU => ?_
    · simpa using map_linesBefore (s := s) (δ := δ) s.length
    · exact (pairwise_finRange_lane o y s.length).sublist ((List.take_sublist _ _).map _)
    · intro i hi y hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine ⟨hy1, ?_⟩
      rw [mem_ofPred_eq, strand_one]
      exact ⟨hy, (hwall (.inl j) y hy1 hy).2 j rfl⟩
    · intro c hc
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hc
      exact absurd hj (by simp)
    · obtain ⟨hyI, h⟩ := hU
      rw [strand_one] at hyI h
      rcases i with j | b
      · exact ⟨List.mem_map_of_mem (mem_take_finRange.2 j.2), hyI⟩
      · linarith [((hwall _ y hy hyI).1 b rfl).1]
  · refine ⟨by simp [RibbonPicture.restrict, RibbonPicture.coupons, picture],
      fun k => strand o ((![.inr false, .inr true] : Fin 2 → Fin s.length ⊕ Bool) k), 1 / 4,
      ⟨hm₂, by norm_num⟩, ?_, ?_, fun t ht => ?_⟩
    · refine isStrands_restrict hf hA (![.inr false, .inr true] : Fin 2 → Fin s.length ⊕ Bool)
        (fun _ => rfl)
        (fun k => by fin_cases k <;> rfl) (fun k y hy => ?_) (fun k b hb y hy => ?_)
        fun i y hy hU => ?_
      · obtain ⟨b, hb⟩ : ∃ b, (![.inr false, .inr true] : Fin 2 → Fin s.length ⊕ Bool) k =
            .inr b := by
          fin_cases k <;> exact ⟨_, rfl⟩
        rw [hb]
        have hy4 : |y| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
        have hI : y ∈ Icc m (1 / 2) := ⟨hy.1, by linarith [hy.2]⟩
        obtain ⟨h₁, h₂, -⟩ := (hwall (.inr b) y hy4 hI).1 b rfl
        exact ⟨hy4, by rw [mem_ofPred_eq, strand_one]; exact ⟨hI, h₁, h₂⟩⟩
      · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
      · obtain ⟨hyI, h₁, h₂⟩ := hU
        rw [strand_one] at hyI h₁ h₂
        rcases i with j | b
        · linarith [(hwall _ y hy hyI).2 j rfl]
        · cases b
          · exact ⟨0, ⟨hyI.1, ((hwall _ y hy hyI).1 _ rfl).2.2⟩, rfl⟩
          · exact ⟨1, ⟨hyI.1, ((hwall _ y hy hyI).1 _ rfl).2.2⟩, rfl⟩
    · exact (arm_quarter o (by norm_num)).symm
    · have := halfWidth_pos (w := 4 * t) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simp [strand, arm, side]
      linarith
  · refine isVertical_restrict hf hA [] rfl (fun _ _ => .nil) (fun _ h => nomatch h)
      (fun _ h => nomatch h) fun i y hy hU => ?_
    obtain ⟨hyI, h⟩ := hU
    rw [strand_one] at hyI h
    rcases i with j | b
    · linarith [(hwall _ y hy hyI).2 j rfl]
    · linarith [((hwall _ y hy hyI).1 b rfl).2.1]

omit hA hf in
lemma abs_arm_two_le (o b : Bool) {y : ℝ} (hy : |y| ≤ 1 / 4) : |arm o b y 2| ≤ 3 / 4 := by
  have hh := halfWidth_sq (abs_four_mul_le hy)
  simp [arm]
  have : |3 / 5 * (4 * y) - side b * (4 / 5) * halfWidth (4 * y)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [side_mul_self b,
      sq_nonneg (4 / 5 * (4 * y) + side b * (3 / 5) * halfWidth (4 * y))]
  have h1 : |side o| = 1 := by cases o <;> simp [side]
  rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith

/-- The lines and the tilted circle round them are a drawing of the circle round the bundle. -/
theorem isDrawing : IsDrawing (picture o s f A δ : SpacePicture κ Coupon)
    (encircling o s δ) := by
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨i, y, hy, rfl⟩ := exists_strand_of_mem_points hf hA hz
    rw [strand_one]
    rcases i with j | b
    · refine ⟨?_, hy, by simp [strand]⟩
      simp only [strand, PiLp.toLp_apply, Matrix.cons_val_zero]
      linarith [abs_lane_lt j]
    · change |y| ≤ 1 / 4 at hy
      exact ⟨lt_of_le_of_lt (abs_arm_zero_le o b hy) (by norm_num),
        by linarith, lt_of_le_of_lt (abs_arm_two_le o b hy) (by norm_num)⟩
  · show IsWordPicture _ (encirclingWord o s δ) s (-1) 1
    rw [encirclingWord, braidWord_singleton_eq, braidWord_singleton_eq, List.map_ofFn,
      List.map_ofFn]
    refine ⟨lowerLevel s.length 0,
      ⟨by linarith [(lowerLevel_mem (Nat.zero_le s.length)).1],
        by linarith [(lowerLevel_mem (Nat.zero_le s.length)).2]⟩, isSlice_cup hf hA, ?_⟩
    refine isWordPicture_ofFn_append _ (lowerLevel s.length)
      (fun k hk => (lane_crossing ⟨k, hk⟩).1.1.trans (lane_crossing ⟨k, hk⟩).1.2)
      (fun k => ?_) (by linarith [(lowerLevel_mem (n := s.length) le_rfl).2]) (fun t => ?_) _
    · simpa [Slice.whisker] using isSlice_lower hf hA k
    rw [show lowerLevel s.length s.length = upperLevel s.length 0 by
      simp [lowerLevel, upperLevel]]
    refine isWordPicture_ofFn_append _ (upperLevel s.length)
      (fun k hk => (lane_crossing ⟨k, hk⟩).2.1.trans (lane_crossing ⟨k, hk⟩).2.2)
      (fun k => ?_) (by linarith [(upperLevel_mem (n := s.length) le_rfl).2]) (fun t' => ?_) _
    · simpa [Slice.whisker] using isSlice_upper hf hA k
    refine ⟨1 / 2, ⟨by linarith [(upperLevel_mem (n := s.length) le_rfl).2], by norm_num⟩,
      isSlice_cap hf hA, ?_⟩
    show IsVertical _ (Slice.tgt _) _ _
    refine isVertical_restrict hf hA (linesBefore s.length s.length) ?_ (fun y _ => ?_)
      (fun i hi y hy => ?_) (fun c hc => ?_) fun i y hy hU => ?_
    · simpa [Slice.tgt, Generator.tgt] using map_linesBefore (s := s) (δ := δ) s.length
    · exact (pairwise_finRange_lane o y s.length).sublist ((List.take_sublist _ _).map _)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      exact ⟨show |y| ≤ 1 from abs_le.2 ⟨by linarith [hy.1], hy.2⟩,
        by rw [mem_ofPred_eq, strand_one]; exact hy⟩
    · obtain ⟨j, -, hj⟩ := List.mem_map.1 hc
      exact absurd hj (by simp)
    · rw [mem_ofPred_eq, strand_one] at hU
      rcases i with j | b
      · exact ⟨List.mem_map_of_mem (mem_take_finRange.2 j.2), hU⟩
      · change |y| ≤ 1 / 4 at hy
        linarith [hU.1, (abs_le.1 hy).2]
  · have hlb : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (laneBand s f j) (Icc 0 1) := fun j =>
      (contMDiff_framedPoint
        (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
        contDiff_const).contMDiffOn
    refine RibbonPicture.isOfArcs_of_finite (ι := Fin s.length ⊕ Unit)
      (b := Sum.elim (laneBand s f) fun _ => circleBand o A)
      (x := Sum.elim (fun j => (s.get j).1) fun _ => δ) ?_ ?_ ?_
    · rintro (j | -)
      exacts [hlb j,
        (contMDiff_framedPoint (contDiff_circlePoint o) hA.smooth).contMDiffOn]
    · have hne : ∀ (j : Fin s.length) (t u : ℝ),
          (laneBand s f j t).proj ≠ (circleBand o A u).proj := fun j t u e => by
        obtain ⟨hy, he⟩ := circlePoint_eq_arm o u
        change (!₂[lane s.length j, side (s.get j).2 * (2 * t - 1), 0] : Space) = circlePoint o u
          at e
        have h1 := congrArg (fun p : Space => p 1) e
        simp at h1
        exact arm_ne_lane o _ hy j (he.symm.trans (e.symm.trans (by
          simp [← h1])))
      intro i j a ha c hc e
      rcases i with i | u <;> rcases j with j | u
      · change (!₂[_, _, 0] : Space) = !₂[_, _, 0] at e
        have h0 := congrArg (fun p : Space => p 0) e
        have h1 := congrArg (fun p : Space => p 1) e
        simp at h0 h1
        obtain rfl := lane_injective _ h0
        obtain rfl : a = c := by
          rcases (by cases (s.get i).2 <;> simp [side] :
            side (s.get i).2 = 1 ∨ side (s.get i).2 = -1) with h | h <;>
            simp only [List.get_eq_getElem] at h <;> rw [h] at h1 <;> linarith
        rfl
      · exact absurd e (hne i a c)
      · exact absurd e.symm (hne j c a)
      · change circlePoint o a = circlePoint o c at e
        have h0 := congrArg (fun p : Space => p 0) e
        have h2 := congrArg (fun p : Space => p 2) e
        simp [circlePoint] at h0 h2
        have hs : sin (2 * π * a) = sin (2 * π * c) := by
          rcases h2 with h2 | h2
          · exact h2
          · cases o <;> simp [side] at h2
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj h0 hs)
        have hac : a = c + k * 1 := mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)
        have hA' : A a = A c := by rw [hac]; exact hA.periodic.int_mul k c
        show framedPoint (circlePoint o a) (A a) = framedPoint (circlePoint o c) (A c)
        rw [e, hA']
    · show (⋃ j, _) ∪ _ = _
      rw [iUnion_sum]
      simp [iUnion_const]

end Canon.Skein.Encircled

end

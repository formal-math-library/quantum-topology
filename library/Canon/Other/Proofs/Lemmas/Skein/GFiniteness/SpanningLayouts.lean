import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningAlgebra
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningDiagrams

/-!
# Layouts of the diagrams of states

Pictures in the cube of one coupon, of a coupon over squares on its legs, and of a coupon whose two
upper legs end in squares that fan out to the top face. The ends on the faces and the squares next
to them have any given places, sizes and heights; the coupon in the middle of the cube is fixed.

## Main definitions

* `Canon.Skein.CouponShape`, `Canon.Skein.LegShape`, `Canon.Skein.BranchShape`: the places.

## Main statements

* `Canon.Skein.CouponShape.isDrawing`: the drawing of one coupon.
* `Canon.Skein.LegShape.isDrawing`: the drawing of a coupon over squares on its legs.
* `Canon.Skein.BranchShape.isDrawing_branchDiagram`: the drawing of a branching diagram.
* `Canon.Skein.isDrawing_identityStar`: the drawing of a coupon over identities.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open SlicedTangle (Slice IsPath)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A strand at a constant place is at that place. -/
lemma StepStrand.vertical_point (e : TangleEnd κ) {ν : ℝ} (hν : 0 < ν) (c : ℝ) {lo hi : ℝ}
    (h : lo < hi) (y : ℝ) : (StepStrand.vertical e hν c h).point y = !₂[c, y, 0] := rfl

/-- The point of a ramp. -/
lemma rampStrand_point (e : TangleEnd κ) {ν : ℝ} (hν : 0 < ν) (u v : ℝ) {A B lo hi : ℝ}
    (hl : lo ≤ A) (hAB : A < B) (hh : B ≤ hi) (y : ℝ) :
    (rampStrand e hν u v hl hAB hh).point y = !₂[u + (v - u) * heightRamp A B y, y, 0] := rfl

variable {ι : Type*} {S : ι → StepStrand κ}

/-- Strands in different places at a height are apart there. -/
lemma point_ne_of_x_ne {S S' : StepStrand κ} {y : ℝ} (h : S.x y ≠ S'.x y) :
    S.point y ≠ S'.point y := fun e => h (congrArg (fun p : RibbonExamples.Space => p 0) e)

/-- Ramps over the same heights from different places of two strictly ordered rows are apart. -/
lemma ramp_ne {n : ℕ} {f g : Fin n → ℝ} (hf : StrictMono f) (hg : StrictMono g) {i j : Fin n}
    (h : i ≠ j) (A B y : ℝ) :
    f i + (g i - f i) * heightRamp A B y ≠ f j + (g j - f j) * heightRamp A B y :=
  (lt_or_gt_of_ne h).elim (fun hl => (ramp_lt (hf hl) (hg hl) A B y).ne)
    fun hl => (ramp_lt (hf hl) (hg hl) A B y).ne'

/-- The places on a side of a square are in strict order. -/
lemma strictMono_portPlace {c d : ℝ} (hd : 0 < d) (n : ℕ) :
    StrictMono fun i : Fin n => portPlace c d n i := fun _ _ h => portPlace_lt hd h

/-- Two rows side by side make one row. -/
lemma IsRow.append {l r : List (TangleEnd κ)} {kl : Fin l.length → ι} {kr : Fin r.length → ι}
    {a b : ℝ} (hl : IsRow S l.get kl a b) (hr : IsRow S r.get kr a b)
    (hlt : ∀ i j, ∀ y ∈ Icc a b, (S (kl i)).x y < (S (kr j)).x y) :
    IsRow S (l ++ r).get (Fin.append kl kr ∘ Fin.cast List.length_append) a b := by
  have key : ∀ i : Fin (l.length + r.length), (l ++ r).get (Fin.cast List.length_append.symm i) =
      Fin.append l.get r.get i := by
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · rw [Fin.append_left]
      simp [List.getElem_append_left]
    · rw [Fin.append_right]
      simp [List.getElem_append_right]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i', Fin.cast List.length_append.symm i' = i :=
      ⟨Fin.cast List.length_append i, rfl⟩
    rw [key]
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id]
    revert i
    exact Fin.addCases (fun i => by simpa using hl.1 i) fun i => by simpa using hr.1 i
  · obtain ⟨i, rfl⟩ : ∃ i', Fin.cast List.length_append.symm i' = i :=
      ⟨Fin.cast List.length_append i, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j', Fin.cast List.length_append.symm j' = j :=
      ⟨Fin.cast List.length_append j, rfl⟩
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id]
    have hij' : i < j := hij
    revert i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) <;> intro _ h y hy <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hl.2 i j h y hy
    · exact hlt i j y hy
    · exact absurd h (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
    · exact hr.2 i j (by simp only [Fin.lt_def, Fin.val_natAdd] at h ⊢; omega) y hy

/-- Places in the cube for the ends of one coupon on the bottom and on the top face. -/
structure CouponShape (m n : ℕ) where
  /-- The places on the bottom face. -/
  below : Fin m → ℝ
  /-- The places on the top face. -/
  above : Fin n → ℝ
  below_strictMono : StrictMono below
  above_strictMono : StrictMono above
  below_mem : ∀ i, below i ∈ Ioo (-1 : ℝ) 1
  above_mem : ∀ i, above i ∈ Ioo (-1 : ℝ) 1

namespace CouponShape

variable {s t : List (TangleEnd κ)} (L : CouponShape s.length t.length) {ν : ℝ} (hν : 0 < ν)

/-- The strands: from below to the bottom of the coupon and from its top upwards. -/
def strand : Fin s.length ⊕ Fin t.length → StepStrand κ
  | .inl i => rampStrand (s.get i) hν (L.below i) (portPlace 0 (1 / 2) s.length i)
      (lo := -2) (A := -1 / 2) (B := -1 / 4) (hi := -1 / 4) (by norm_num) (by norm_num) le_rfl
  | .inr i => rampStrand (t.get i) hν (portPlace 0 (1 / 2) t.length i) (L.above i)
      (lo := 1 / 4) (A := 1 / 4) (B := 1 / 2) (hi := 2) le_rfl (by norm_num) (by norm_num)

/-- The coupon. -/
def square (box : Coupon s t) : Unit → FlatSquare κ Coupon := fun _ =>
  centredSquare 0 (d := 1 / 2) one_half_pos (-1 / 4) (h := 1 / 2) one_half_pos ⟨s, t, box⟩

/-- The strands and the coupon draw the diagram of the coupon. -/
theorem isDrawing (box : Coupon s t) (D : SlicedTangle κ Coupon s t)
    (hD : D.slices = [⟨[], .coupon box, []⟩]) :
    IsDrawing ((stepPicture (L.strand hν) (square box)).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1})
      D := by
  have hP : ∀ {n i : ℕ}, i < n → portPlace 0 (1 / 2) n i ∈ Ioo (-1 : ℝ) 1 := fun hi =>
    ⟨by linarith [(portPlace_mem (c := 0) one_half_pos hi).1],
      by linarith [(portPlace_mem (c := 0) one_half_pos hi).2]⟩
  refine isDrawing_stepPicture (fun i y _ _ => ?_) (fun j => ?_) (fun i _ _ => ?_)
    (fun i i' hne y hy hy' => point_ne_of_x_ne ?_) ?_
  · rcases i with i | i
    · exact ⟨abs_lt.2 (ramp_mem (L.below_mem i) (hP i.2) _ _ y), by simp [strand, rampStrand]⟩
    · exact ⟨abs_lt.2 (ramp_mem (hP i.2) (L.above_mem i) _ _ y), by simp [strand, rampStrand]⟩
  · norm_num [square, centredSquare]
    rfl
  · rcases i with i | i <;> norm_num [strand, rampStrand]
  · rcases i with i | i <;> rcases i' with i' | i' <;>
      simp only [strand, rampStrand, mem_Icc] at hy hy' ⊢
    · exact ramp_ne L.below_strictMono (strictMono_portPlace one_half_pos _)
        (fun h => hne (congrArg Sum.inl h)) _ _ _
    · linarith
    · linarith
    · exact ramp_ne (strictMono_portPlace one_half_pos _) L.above_strictMono
        (fun h => hne (congrArg Sum.inr h)) _ _ _
  rw [hD]
  refine ⟨3 / 4, by norm_num, ?_, ?_⟩
  · refine isSlice_fan one_half_pos one_half_pos () rfl (by norm_num) (L := -1) (R := 1)
      (by norm_num) Fin.elim0 Fin.elim0 Sum.inl Sum.inr (isRow_nil _ _ _) (isRow_nil _ _ _)
      (fun i => i.elim0) (fun i => i.elim0) L.below_strictMono L.above_strictMono L.below_mem
      L.above_mem (A := -1 / 2) (B := -1 / 4) (A' := 1 / 4) (B' := 1 / 2) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (fun i => ⟨rfl, by norm_num [strand, rampStrand], rfl⟩)
      (fun i => ⟨rfl, by norm_num [strand, rampStrand], by norm_num [strand, rampStrand]⟩)
      (fun i y _ => rfl) (fun i y _ => rfl) (fun i _ _ => ?_) fun j h => absurd rfl h
    rcases i with i | i
    exacts [.inr (.inr (.inl ⟨i, rfl⟩)), .inr (.inr (.inr ⟨i, rfl⟩))]
  · rw [show (⟨[], .coupon box, []⟩ : Slice κ Coupon).tgt = t from List.append_nil t]
    refine isWordPicture_nil_stepPicture (S := L.strand hν) (s := t) Sum.inr
        ⟨fun i => ⟨rfl, ?_, ?_⟩,
      fun i j hij y _ => ?_⟩ (fun i _ h => ?_) fun j => .inl ?_
    · norm_num [strand, rampStrand]
    · norm_num [strand, rampStrand]
    · exact ramp_lt (portPlace_lt one_half_pos hij) (L.above_strictMono hij) _ _ _
    · rcases i with i | i
      · norm_num [strand, rampStrand] at h
      · exact ⟨i, rfl⟩
    · norm_num [square, centredSquare]

end CouponShape

/-- Places in the cube for squares on `n` legs that come from the bottom face, each square in a
layer of its own, from left to right and upwards, all below the middle. -/
structure LegShape (n : ℕ) where
  /-- The places of the legs. -/
  place : Fin n → ℝ
  /-- Half the widths of the squares. -/
  halfWidth : Fin n → ℝ
  /-- The lower sides of the squares. -/
  bottom : Fin n → ℝ
  /-- The heights of the squares. -/
  height : Fin n → ℝ
  /-- The levels between the squares. -/
  level : ℕ → ℝ
  level_zero : level 0 = -1
  level_le : level n ≤ 0
  mem_level : ∀ i : Fin n, level i < bottom i ∧ bottom i + height i < level (i + 1)
  halfWidth_pos : ∀ i, 0 < halfWidth i
  height_pos : ∀ i, 0 < height i
  mem : ∀ i, -1 < place i - halfWidth i ∧ place i + halfWidth i < 1
  sep : ∀ i j, i < j → place i + halfWidth i < place j - halfWidth j

namespace LegShape

variable {n : ℕ} (L : LegShape n)

/-- The legs are in their order. -/
lemma strictMono_place : StrictMono L.place := fun i j h => by
  linarith [L.sep i j h, L.halfWidth_pos i, L.halfWidth_pos j]

/-- The levels rise. -/
lemma level_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ n → L.level i ≤ L.level j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    linarith [(L.mem_level ⟨j, hj⟩).1, (L.mem_level ⟨j, hj⟩).2, L.height_pos ⟨j, hj⟩]

/-- The squares lie between the bottom face and the middle. -/
lemma bottom_mem (i : Fin n) : -1 < L.bottom i ∧ L.bottom i + L.height i < 0 := by
  have h1 := L.level_mono (Nat.zero_le i) i.2.le
  rw [L.level_zero] at h1
  exact ⟨h1.trans_lt (L.mem_level i).1,
    ((L.mem_level i).2.trans_le (L.level_mono i.2 le_rfl)).trans_le L.level_le⟩

variable {s : List (TangleEnd κ)} (L : LegShape s.length) {ν : ℝ} (hν : 0 < ν)

/-- The strands: from below to the squares, and from these to the coupon above. -/
def strand : Fin s.length ⊕ Fin s.length → StepStrand κ
  | .inl i => StepStrand.vertical (s.get i) hν (L.place i) (lo := -2) (hi := L.bottom i)
      (by linarith [(L.bottom_mem i).1])
  | .inr i => rampStrand (s.get i) hν (L.place i) (portPlace 0 (1 / 2) s.length i)
      (lo := L.bottom i + L.height i) (A := 1 / 4) (B := 1 / 2) (hi := 1 / 2)
      (by linarith [(L.bottom_mem i).2]) (by norm_num) le_rfl

/-- The squares on the legs and the coupon over them. -/
def square (lab : Fin s.length → CouponLabel κ Coupon) (box : Coupon s []) :
    Fin s.length ⊕ Unit → FlatSquare κ Coupon
  | .inl i => centredSquare (L.place i) (L.halfWidth_pos i) (L.bottom i) (L.height_pos i) (lab i)
  | .inr _ => centredSquare 0 (d := 1 / 2) one_half_pos (1 / 2) (h := 1 / 4) (by norm_num)
      ⟨s, [], box⟩

/-- The strands, the squares on them and the coupon draw the squares below the coupon. -/
theorem isDrawing {w : List (Slice κ Coupon)} (hw : IsPath s w s) (hlen : w.length = s.length)
    (lab : Fin s.length → CouponLabel κ Coupon)
    (hlab : ∀ i, ∃ (e : TangleEnd κ) (g : Coupon [e] [e]), e = s.get i ∧ lab i = ⟨[e], [e], g⟩ ∧
      w[(i : ℕ)]'(by rw [hlen]; exact i.2) = ⟨s.take i, .coupon g, s.drop ((i : ℕ) + 1)⟩)
    (box : Coupon s []) (D : SlicedTangle κ Coupon s [])
    (hD : D.slices = w ++ [⟨[], .coupon box, []⟩]) :
    IsDrawing ((stepPicture (L.strand hν) (L.square lab box)).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) D := by
  have hP : ∀ i : Fin s.length, portPlace 0 (1 / 2) s.length i ∈ Ioo (-1 : ℝ) 1 := fun i =>
    ⟨by linarith [(portPlace_mem (c := 0) one_half_pos i.2).1],
      by linarith [(portPlace_mem (c := 0) one_half_pos i.2).2]⟩
  have hI : ∀ i, L.place i ∈ Ioo (-1 : ℝ) 1 := fun i =>
    ⟨by linarith [(L.mem i).1, L.halfWidth_pos i], by linarith [(L.mem i).2, L.halfWidth_pos i]⟩
  refine isDrawing_stepPicture (fun i y _ _ => ?_) (fun j => ?_) (fun i _ _ => ?_)
    (fun i i' hne y hy hy' => point_ne_of_x_ne ?_) ?_
  · rcases i with i | i
    · exact ⟨abs_lt.2 (hI i), by simp [strand, StepStrand.vertical]⟩
    · exact ⟨abs_lt.2 (ramp_mem (hI i) (hP i) _ _ y), by simp [strand, rampStrand]⟩
  · rcases j with j | j
    · have h1 := L.mem j
      have h2 := L.bottom_mem j
      simp [square, centredSquare]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · norm_num [square, centredSquare]
      rfl
  · rcases i with i | i <;>
      simp only [strand, rampStrand, StepStrand.vertical] <;>
      constructor <;> linarith
          [L.bottom_mem i, L.height_pos i, (L.bottom_mem i).1, (L.bottom_mem i).2]
  · rcases i with i | i <;> rcases i' with i' | i' <;>
      simp only [strand, rampStrand, StepStrand.vertical, mem_Icc] at hy hy' ⊢
    · exact fun e => hne (congrArg Sum.inl (L.strictMono_place.injective e))
    · rw [heightRamp_of_le (by norm_num) (by linarith [(L.bottom_mem i).2, L.height_pos i]),
        mul_zero, add_zero]
      rintro e
      obtain rfl := L.strictMono_place.injective e
      linarith [L.height_pos i]
    · rw [heightRamp_of_le (by norm_num) (by linarith [(L.bottom_mem i').2, L.height_pos i']),
        mul_zero, add_zero]
      rintro e
      obtain rfl := L.strictMono_place.injective e
      linarith [L.height_pos i]
    · exact ramp_ne L.strictMono_place (strictMono_portPlace one_half_pos _)
        (fun h => hne (congrArg Sum.inr h)) _ _ _
  rw [hD, ← L.level_zero]
  have hlast : L.level s.length < 7 / 8 := L.level_le.trans_lt (by norm_num)
  refine isWordPicture_row hw hlen L.strictMono_place L.mem
    (fun i j h => by linarith [L.sep i j h, L.halfWidth_pos j])
    (fun i j h => by linarith [L.sep i j h, L.halfWidth_pos i]) L.halfWidth_pos L.height_pos lab
    hlab Sum.inl (fun i => rfl) L.level L.mem_level (b := 1) (by linarith) Sum.inl Sum.inr
    (fun i => ⟨rfl, ?_, rfl⟩) (fun i => ⟨rfl, rfl, ?_⟩) (fun i y hy => ⟨rfl, ?_⟩)
    (fun j _ _ => ?_) (fun j hj => ?_) ⟨7 / 8, ⟨hlast, by norm_num⟩, ?_, ?_⟩
  · rw [L.level_zero]
    norm_num [strand, StepStrand.vertical]
  · exact L.level_le.trans (by norm_num [strand, rampStrand])
  · rw [strand, rampStrand_point, heightRamp_of_le (by norm_num)
      (hy.2.trans (L.level_le.trans (by norm_num))), mul_zero, add_zero]
  · rcases j with j | j
    exacts [.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩]
  · rcases j with j | j
    · exact absurd rfl (hj j)
    · exact .inr (L.level_le.trans_lt (by norm_num [square, centredSquare]))
  · refine isSlice_fan one_half_pos (by norm_num) (Sum.inr ()) rfl
      ⟨L.level_le.trans_lt (by norm_num), by norm_num⟩ (L := -1) (R := 1)
      (by norm_num) Fin.elim0 Fin.elim0 Sum.inr Fin.elim0 (isRow_nil _ _ _) (isRow_nil _ _ _)
      (fun i => i.elim0) (fun i => i.elim0) L.strictMono_place (v := Fin.elim0)
      (fun i => i.elim0) hI (fun i => i.elim0)
      (A := 1 / 4) (B := 1 / 2) (A' := 3 / 4) (B' := 1) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (fun i => ⟨rfl, ?_, rfl⟩) (fun i => i.elim0) (fun i y _ => rfl)
      (fun i => i.elim0) (fun i hb ha => ?_) fun j hj => ?_
    · exact ((L.mem_level i).2.trans_le (L.level_mono i.2 le_rfl)).le
    · rcases i with i | i
      · exfalso
        change L.level s.length ≤ L.bottom i at ha
        linarith [(L.mem_level i).2, L.level_mono i.2 le_rfl, L.height_pos i]
      · exact .inr (.inr (.inl ⟨i, rfl⟩))
    · rcases j with j | j
      · refine .inl ?_
        show L.bottom j + L.height j < _
        exact (L.mem_level j).2.trans_le (L.level_mono j.2 le_rfl)
      · exact absurd rfl hj
  · refine isWordPicture_nil_stepPicture (s := []) Fin.elim0 (isRow_nil _ _ _) (fun i _ h => ?_)
      fun j => .inl ?_
    · exfalso
      rcases i with i | i
      · change (7 / 8 : ℝ) ≤ L.bottom i at h
        linarith [(L.bottom_mem i).2, L.height_pos i]
      · change (7 / 8 : ℝ) ≤ 1 / 2 at h
        norm_num at h
    · rcases j with j | j
      · show L.bottom j + L.height j < _
        linarith [(L.bottom_mem j).2]
      · norm_num [square, centredSquare]

end LegShape

/-- Places in the cube for a coupon with two upper legs that end in squares, left and right of a
wall, which fan out to places on the top face. -/
structure BranchShape (m n : ℕ) where
  /-- The places on the top face left of the wall. -/
  leftPlace : Fin m → ℝ
  /-- The places on the top face right of the wall. -/
  rightPlace : Fin n → ℝ
  /-- The place of the wall. -/
  wall : ℝ
  /-- The places of the two squares. -/
  centre : Bool → ℝ
  /-- Half the widths of the two squares. -/
  halfWidth : Bool → ℝ
  /-- The lower sides of the two squares. -/
  bottom : Bool → ℝ
  /-- The heights of the two squares. -/
  height : Bool → ℝ
  /-- The height above which all strands are vertical. -/
  rampEnd : ℝ
  leftPlace_strictMono : StrictMono leftPlace
  rightPlace_strictMono : StrictMono rightPlace
  leftPlace_mem : ∀ i, leftPlace i ∈ Ioo (-1) wall
  rightPlace_mem : ∀ i, rightPlace i ∈ Ioo wall 1
  wall_mem : wall ∈ Ioo (-1 : ℝ) 1
  left_mem : -1 < centre false - halfWidth false ∧ centre false + halfWidth false < wall
  right_mem : wall < centre true - halfWidth true ∧ centre true + halfWidth true < 1
  halfWidth_pos : ∀ k, 0 < halfWidth k
  height_pos : ∀ k, 0 < height k
  bottom_pos : ∀ k, 0 < bottom k
  top_lt : ∀ k, bottom k + height k < rampEnd
  rampEnd_le : rampEnd ≤ 1

namespace BranchShape

variable {x y : TangleEnd κ} {l r : List (TangleEnd κ)} (L : BranchShape l.length r.length)
  {ν : ℝ} (hν : 0 < ν)

/-- The strands: the two legs of the coupon and the fans of the two squares. -/
def strand (x y : TangleEnd κ) : Bool ⊕ (Fin l.length ⊕ Fin r.length) → StepStrand κ
  | .inl k => rampStrand (bif k then y else x) hν (portPlace 0 (1 / 2) 2 (bif k then 1 else 0))
      (L.centre k) (lo := -1 / 2) (A := -1 / 2) (B := -1 / 4) (hi := L.bottom k) le_rfl
      (by norm_num) (by linarith [L.bottom_pos k])
  | .inr (.inl i) => rampStrand (l.get i) hν
      (portPlace (L.centre false) (L.halfWidth false) l.length i) (L.leftPlace i)
      (lo := L.bottom false + L.height false) (A := L.bottom false + L.height false)
      (B := L.rampEnd) (hi := 2) le_rfl (L.top_lt false) (by linarith [L.rampEnd_le])
  | .inr (.inr i) => rampStrand (r.get i) hν
      (portPlace (L.centre true) (L.halfWidth true) r.length i) (L.rightPlace i)
      (lo := L.bottom true + L.height true) (A := L.bottom true + L.height true)
      (B := L.rampEnd) (hi := 2) le_rfl (L.top_lt true) (by linarith [L.rampEnd_le])

/-- The three squares. -/
def square (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r) :
    Option Bool → FlatSquare κ Coupon
  | none => centredSquare 0 (d := 1 / 2) one_half_pos (-3 / 4) (h := 1 / 4) (by norm_num)
      ⟨[], [x, y], e⟩
  | some false => centredSquare (L.centre false) (L.halfWidth_pos false) (L.bottom false)
      (L.height_pos false) ⟨[x], l, f⟩
  | some true => centredSquare (L.centre true) (L.halfWidth_pos true) (L.bottom true)
      (L.height_pos true) ⟨[y], r, g⟩

/-- A leg is at the place of its square above the middle. -/
lemma leg_point (k : Bool) {t : ℝ} (ht : -1 / 4 ≤ t) :
    (L.strand hν x y (.inl k)).point t = !₂[L.centre k, t, 0] := by
  rw [strand, rampStrand_point, heightRamp_of_ge (by norm_num) ht]
  simp

/-- The left fan stays left of the wall. -/
lemma left_lt (i : Fin l.length) (t : ℝ) : (L.strand hν x y (.inr (.inl i))).x t ∈ Ioo (-1) L.wall
    :=
  ramp_mem ⟨L.left_mem.1.trans (portPlace_mem (L.halfWidth_pos false) i.2).1,
    (portPlace_mem (L.halfWidth_pos false) i.2).2.trans L.left_mem.2⟩ (L.leftPlace_mem i) _ _ t

/-- The right fan stays right of the wall. -/
lemma lt_right (i : Fin r.length) (t : ℝ) : (L.strand hν x y (.inr (.inr i))).x t ∈ Ioo L.wall 1 :=
  ramp_mem ⟨L.right_mem.1.trans (portPlace_mem (L.halfWidth_pos true) i.2).1,
    (portPlace_mem (L.halfWidth_pos true) i.2).2.trans L.right_mem.2⟩ (L.rightPlace_mem i) _ _ t

/-- The strands that meet the cube meet it in more than an end. -/
lemma cut_strand (i : Bool ⊕ (Fin l.length ⊕ Fin r.length))
    (_ : (L.strand hν x y i).lo ≤ 1) (_ : -1 ≤ (L.strand hν x y i).hi) :
    (L.strand hν x y i).lo < 1 ∧ -1 < (L.strand hν x y i).hi := by
  have hf := L.top_lt false
  have ht := L.top_lt true
  have := L.rampEnd_le
  rcases i with k | i | i <;> simp only [strand, rampStrand]
  · exact ⟨by norm_num, by linarith [L.bottom_pos k]⟩
  · exact ⟨by linarith, by norm_num⟩
  · exact ⟨by linarith, by norm_num⟩

/-- The strands are apart. -/
lemma strand_point_ne (i j : Bool ⊕ (Fin l.length ⊕ Fin r.length)) (hne : i ≠ j) (t : ℝ)
    (hi : t ∈ Icc (L.strand hν x y i).lo (L.strand hν x y i).hi)
    (hj : t ∈ Icc (L.strand hν x y j).lo (L.strand hν x y j).hi) :
    (L.strand hν x y i).point t ≠ (L.strand hν x y j).point t := by
  have hleg : ∀ k, -1 / 4 ≤ t → (L.strand hν x y (.inl k)).x t = L.centre k := fun k ht =>
    congrArg (fun p : RibbonExamples.Space => p 0) (L.leg_point (x := x) (y := y) hν k ht)
  have hw : L.centre false < L.centre true := by
    linarith [L.left_mem.2, L.right_mem.1, L.halfWidth_pos false, L.halfWidth_pos true]
  -- a leg and a fan, a fan on the left and one on the right
  have key : ∀ k a, t ∈ Icc (L.strand hν x y (.inl k)).lo (L.strand hν x y (.inl k)).hi →
      t ∈ Icc (L.strand hν x y (.inr a)).lo (L.strand hν x y (.inr a)).hi →
      (L.strand hν x y (.inl k)).x t ≠ (L.strand hν x y (.inr a)).x t := by
    intro k a hk ha
    have hk2 : t ≤ L.bottom k := hk.2
    rcases a with i | i
    · have ha1 : L.bottom false + L.height false ≤ t := ha.1
      cases k
      · linarith [L.height_pos false]
      · rw [hleg _ (by linarith [L.bottom_pos false, L.height_pos false])]
        linarith [(L.left_lt (x := x) (y := y) hν i t).2, L.right_mem.1, L.halfWidth_pos true]
    · have ha1 : L.bottom true + L.height true ≤ t := ha.1
      cases k
      · rw [hleg _ (by linarith [L.bottom_pos true, L.height_pos true])]
        linarith [(L.lt_right (x := x) (y := y) hν i t).1, L.left_mem.2, L.halfWidth_pos false]
      · linarith [L.height_pos true]
  refine point_ne_of_x_ne ?_
  rcases i with k | i | i <;> rcases j with k' | j | j
  · have h01 : portPlace 0 (1 / 2) 2 0 < portPlace 0 (1 / 2) 2 1 :=
      portPlace_lt one_half_pos one_pos
    cases k <;> cases k'
    · exact absurd rfl hne
    · exact (ramp_lt h01 hw _ _ _).ne
    · exact (ramp_lt h01 hw _ _ _).ne'
    · exact absurd rfl hne
  · exact key k _ hi hj
  · exact key k _ hi hj
  · exact (key k' _ hj hi).symm
  · exact ramp_ne (strictMono_portPlace (L.halfWidth_pos false) _) L.leftPlace_strictMono
      (fun h => hne (by rw [h])) _ _ _
  · exact ((L.left_lt (x := x) (y := y) hν i t).2.trans (L.lt_right (x := x) (y := y) hν j t).1).ne
  · exact (key k' _ hj hi).symm
  · exact ((L.left_lt (x := x) (y := y) hν j t).2.trans (L.lt_right (x := x) (y := y) hν i t).1).ne'
  · exact ramp_ne (strictMono_portPlace (L.halfWidth_pos true) _) L.rightPlace_strictMono
      (fun h => hne (by rw [h])) _ _ _

/-- The strands and squares keep off the sides of the cube. -/
lemma isDrawing_of_isWordPicture (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r)
    (D : SlicedTangle κ Coupon [] (l ++ r))
    (h : IsWordPicture (stepPicture (L.strand hν x y) (L.square e f g)) D.slices [] (-1) 1) :
    IsDrawing ((stepPicture (L.strand hν x y) (L.square e f g)).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) D := by
  obtain ⟨w0, w1⟩ := L.wall_mem
  refine isDrawing_stepPicture (fun i t _ _ => ⟨abs_lt.2 ?_, ?_⟩) (fun j => ?_) (L.cut_strand hν)
    (L.strand_point_ne hν) h
  · rcases i with k | i | i
    · have hp := portPlace_mem (c := 0) (d := 1 / 2) one_half_pos
        (show (bif k then 1 else 0) < 2 by cases k <;> simp)
      refine ramp_mem ⟨by linarith [hp.1], by linarith [hp.2]⟩ ?_ _ _ t
      cases k
      · exact ⟨by linarith [L.left_mem.1, L.halfWidth_pos false],
          by linarith [L.left_mem.2, L.halfWidth_pos false]⟩
      · exact ⟨by linarith [L.right_mem.1, L.halfWidth_pos true],
          by linarith [L.right_mem.2, L.halfWidth_pos true]⟩
    · exact ⟨(L.left_lt hν i t).1, (L.left_lt hν i t).2.trans w1⟩
    · exact ⟨w0.trans (L.lt_right hν i t).1, (L.lt_right hν i t).2⟩
  · rcases i with k | i | i <;> simp [strand, rampStrand]
  · rcases j with _ | _ | _
    · norm_num [square, centredSquare]
      rfl
    all_goals
      simp [square, centredSquare]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        linarith [L.left_mem.1, L.left_mem.2, L.right_mem.1, L.right_mem.2, L.bottom_pos false,
          L.bottom_pos true, L.top_lt false, L.top_lt true, L.rampEnd_le, L.halfWidth_pos false,
          L.halfWidth_pos true]

/-- The slab of the lowest coupon. -/
lemma isSlice_stem (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r) :
    IsSlice (stepPicture (L.strand hν x y) (L.square e f g)) ⟨[], .coupon e, []⟩ (-1) 0 := by
  have hxy : ∀ i : Fin [x, y].length, (i : ℕ) = 0 ∨ (i : ℕ) = 1 := fun i => by
    have : (i : ℕ) < 2 := i.2
    omega
  refine isSlice_fan one_half_pos (by norm_num) none rfl (by norm_num) (L := -1) (R := 1)
    (by norm_num) Fin.elim0 Fin.elim0 Fin.elim0 (fun i => .inl (decide ((i : ℕ) = 1)))
    (isRow_nil _ _ _) (isRow_nil _ _ _) (fun i => i.elim0) (fun i => i.elim0) (u := Fin.elim0)
    (v := fun i => L.centre (decide ((i : ℕ) = 1))) (fun i => i.elim0) ?_ (fun i => i.elim0) ?_
    (A := -1) (B := -3 / 4) (A' := -1 / 2) (B' := -1 / 4) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (fun i => i.elim0) (fun i => ?_) (fun i => i.elim0) (fun i t _ => ?_)
    (fun i h0 _ => ?_) fun j hj => .inr ?_
  · intro i j hij
    rcases hxy i with hi | hi <;> rcases hxy j with hj | hj <;>
      rw [Fin.lt_def] at hij <;> simp_all
    linarith [L.left_mem.2, L.right_mem.1, L.halfWidth_pos false, L.halfWidth_pos true]
  · intro i
    obtain ⟨w0, w1⟩ := L.wall_mem
    rcases hxy i with hi | hi <;> simp [hi] <;> constructor <;>
      linarith [L.left_mem.1, L.left_mem.2, L.right_mem.1, L.right_mem.2, L.halfWidth_pos false,
        L.halfWidth_pos true]
  · fin_cases i <;> exact ⟨rfl, by norm_num [strand, rampStrand],
      (L.bottom_pos _).le.trans_eq rfl⟩
  · fin_cases i <;> rfl
  · rcases i with k | i | i
    · exact .inr (.inr (.inr ⟨⟨bif k then 1 else 0, by cases k <;> simp⟩, by cases k <;> rfl⟩))
    all_goals
      exfalso
      simp [strand, rampStrand] at h0
      linarith [L.bottom_pos false, L.bottom_pos true, L.height_pos false, L.height_pos true]
  · rcases j with _ | _ | _
    · exact absurd rfl hj
    all_goals exact L.bottom_pos _

/-- The slab of the left square between levels that keep away from the right square. -/
lemma isSlice_left (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r) {a b : ℝ}
    (ha : 0 ≤ a) (haf : a < L.bottom false) (hfb : L.bottom false + L.height false < b)
    (hb : b ≤ 1) {rs : List (TangleEnd κ)}
    (kr : Fin rs.length → Bool ⊕ (Fin l.length ⊕ Fin r.length))
    (hr : IsRow (L.strand hν x y) rs.get kr a b)
    (hrW : ∀ i, ∀ t ∈ Icc a b, L.wall < (L.strand hν x y (kr i)).x t)
    (hall : ∀ i, (L.strand hν x y i).lo ≤ b → a ≤ (L.strand hν x y i).hi →
      i = .inl false ∨ (∃ j, i = .inr (.inl j)) ∨ i ∈ range kr)
    (hg : L.bottom true + L.height true < a ∨ b < L.bottom true) :
    IsSlice (stepPicture (L.strand hν x y) (L.square e f g)) ⟨[], .coupon f, rs⟩ a b := by
  refine isSlice_fan (L.halfWidth_pos false) (L.height_pos false) (some false) rfl ⟨haf, hfb⟩
    (L := -1) (R := L.wall) L.left_mem Fin.elim0 kr (fun _ => .inl false) (fun j => .inr (.inl j))
    (isRow_nil _ _ _) hr (fun i => i.elim0) hrW (u := fun _ => L.centre false) ?_
    L.leftPlace_strictMono (fun _ => ⟨by linarith [L.left_mem.1, L.halfWidth_pos false],
      by linarith [L.left_mem.2, L.halfWidth_pos false]⟩) L.leftPlace_mem
    (A := a - 1) (B := a) (A' := L.bottom false + L.height false) (B' := L.rampEnd) (by linarith)
    haf.le (L.top_lt false) le_rfl (fun i => ⟨?_, ?_, rfl⟩)
    (fun j => ⟨rfl, rfl, hb.trans (by norm_num [strand, rampStrand])⟩) (fun i t ht => ?_)
    (fun j t _ => rfl) (fun i h1 h2 => ?_) fun j hj => ?_
  · intro i j hij
    fin_cases i
    fin_cases j
    exact absurd hij (lt_irrefl _)
  · fin_cases i
    rfl
  · exact (show (-1 / 2 : ℝ) ≤ a by linarith)
  · fin_cases i
    rw [L.leg_point hν false (by linarith [ht.1])]
    simp [portPlace_one]
  · rcases hall i h1 h2 with rfl | ⟨j, rfl⟩ | h
    exacts [.inr (.inr (.inl ⟨0, rfl⟩)), .inr (.inr (.inr ⟨j, rfl⟩)), .inr (.inl h)]
  · rcases j with _ | _ | _
    · refine .inl ?_
      norm_num [square, centredSquare]
      linarith
    · exact absurd rfl hj
    · exact hg

/-- The slab of the right square between levels that keep away from the left square. -/
lemma isSlice_right (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r) {a b : ℝ}
    (ha : 0 ≤ a) (hag : a < L.bottom true) (hgb : L.bottom true + L.height true < b)
    (hb : b ≤ 1) {ls : List (TangleEnd κ)}
    (kl : Fin ls.length → Bool ⊕ (Fin l.length ⊕ Fin r.length))
    (hl : IsRow (L.strand hν x y) ls.get kl a b)
    (hlW : ∀ i, ∀ t ∈ Icc a b, (L.strand hν x y (kl i)).x t < L.wall)
    (hall : ∀ i, (L.strand hν x y i).lo ≤ b → a ≤ (L.strand hν x y i).hi →
      i = .inl true ∨ (∃ j, i = .inr (.inr j)) ∨ i ∈ range kl)
    (hf : L.bottom false + L.height false < a ∨ b < L.bottom false) :
    IsSlice (stepPicture (L.strand hν x y) (L.square e f g)) ⟨ls, .coupon g, []⟩ a b := by
  refine isSlice_fan (L.halfWidth_pos true) (L.height_pos true) (some true) rfl ⟨hag, hgb⟩
    (L := L.wall) (R := 1) L.right_mem kl Fin.elim0 (fun _ => .inl true) (fun j => .inr (.inr j))
    hl (isRow_nil _ _ _) hlW (fun i => i.elim0) (u := fun _ => L.centre true) ?_
    L.rightPlace_strictMono (fun _ => ⟨by linarith [L.right_mem.1, L.halfWidth_pos true],
      by linarith [L.right_mem.2, L.halfWidth_pos true]⟩) L.rightPlace_mem
    (A := a - 1) (B := a) (A' := L.bottom true + L.height true) (B' := L.rampEnd) (by linarith)
    hag.le (L.top_lt true) le_rfl (fun i => ⟨?_, ?_, rfl⟩)
    (fun j => ⟨rfl, rfl, hb.trans (by norm_num [strand, rampStrand])⟩) (fun i t ht => ?_)
    (fun j t _ => rfl) (fun i h1 h2 => ?_) fun j hj => ?_
  · intro i j hij
    fin_cases i
    fin_cases j
    exact absurd hij (lt_irrefl _)
  · fin_cases i
    rfl
  · exact (show (-1 / 2 : ℝ) ≤ a by linarith)
  · fin_cases i
    rw [L.leg_point hν true (by linarith [ht.1])]
    simp [portPlace_one]
  · rcases hall i h1 h2 with rfl | ⟨j, rfl⟩ | h
    exacts [.inr (.inr (.inl ⟨0, rfl⟩)), .inr (.inr (.inr ⟨j, rfl⟩)), .inl h]
  · rcases j with _ | _ | _
    · refine .inl ?_
      norm_num [square, centredSquare]
      linarith
    · exact hf
    · exact absurd rfl hj

/-- Above both squares the two fans make one row. -/
lemma isWordPicture_top (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r) {c : ℝ}
    (hc : ∀ k, L.bottom k + L.height k < c) :
    IsWordPicture (stepPicture (L.strand hν x y) (L.square e f g)) [] (l ++ r) c 1 := by
  refine isWordPicture_nil_stepPicture (S := L.strand hν x y) (s := l ++ r) _ (IsRow.append
    (kl := fun i : Fin l.length => (.inr (.inl i) : Bool ⊕ (Fin l.length ⊕ Fin r.length)))
    (kr := fun i : Fin r.length => (.inr (.inr i) : Bool ⊕ (Fin l.length ⊕ Fin r.length)))
    ⟨fun i => ⟨rfl, (hc false).le, by norm_num [strand, rampStrand]⟩, fun i j hij t _ =>
      ramp_lt (portPlace_lt (L.halfWidth_pos false) hij) (L.leftPlace_strictMono hij) _ _ _⟩
    ⟨fun i => ⟨rfl, (hc true).le, by norm_num [strand, rampStrand]⟩, fun i j hij t _ =>
      ramp_lt (portPlace_lt (L.halfWidth_pos true) hij) (L.rightPlace_strictMono hij) _ _ _⟩
    fun i j t _ => (L.left_lt hν i t).2.trans (L.lt_right hν j t).1) (fun i _ h => ?_) fun j => ?_
  · rcases i with k | i | i
    · exfalso
      change c ≤ L.bottom k at h
      linarith [hc k, L.height_pos k]
    · exact ⟨Fin.cast List.length_append.symm (Fin.castAdd _ i), by simp⟩
    · exact ⟨Fin.cast List.length_append.symm (Fin.natAdd _ i), by simp⟩
  · refine .inl ?_
    rcases j with _ | _ | _
    · norm_num [square, centredSquare]
      linarith [hc true, L.bottom_pos true, L.height_pos true]
    all_goals exact hc _

/-- With the left square lower the picture draws the left square first. -/
theorem isDrawing_leftFirst (h : L.bottom false + L.height false < L.bottom true)
    (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r)
    (D : SlicedTangle κ Coupon [] (l ++ r))
    (hD : D.slices = [⟨[], .coupon e, []⟩, ⟨[], .coupon f, [y]⟩, ⟨l, .coupon g, []⟩]) :
    IsDrawing ((stepPicture (L.strand hν x y) (L.square e f g)).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) D := by
  set c₂ := (L.bottom false + L.height false + L.bottom true) / 2 with hc₂
  set c₃ := (L.bottom true + L.height true + L.rampEnd) / 2 with hc₃
  have := L.bottom_pos false
  have := L.height_pos false
  have := L.height_pos true
  have := L.top_lt true
  have := L.rampEnd_le
  refine L.isDrawing_of_isWordPicture hν e f g D ?_
  rw [hD]
  refine ⟨0, by norm_num, L.isSlice_stem hν e f g, c₂, ⟨by linarith, by linarith⟩,
    L.isSlice_left hν e f g le_rfl (L.bottom_pos false) (by linarith) (by linarith)
      (fun _ => .inl true) ⟨fun i => ?_, fun i j hij => ?_⟩ (fun i t ht => ?_)
      (fun i h1 h2 => ?_) (.inr (by linarith)),
    c₃, ⟨by linarith, by linarith⟩,
    L.isSlice_right hν e f g (by linarith) (by linarith) (by linarith) (by linarith)
      (fun j => .inr (.inl j)) ⟨fun j => ⟨rfl, ?_, ?_⟩, fun i j hij t _ => ?_⟩
      (fun i t _ => (L.left_lt hν i t).2) (fun i h1 h2 => ?_) (.inl (by linarith)), ?_⟩
  · fin_cases i
    exact ⟨rfl, by norm_num [strand, rampStrand], (show c₂ ≤ L.bottom true by linarith)⟩
  · fin_cases i
    fin_cases j
    exact absurd hij (lt_irrefl _)
  · show L.wall < ((L.strand hν x y (.inl true)).point t) 0
    rw [L.leg_point hν true (by linarith [ht.1])]
    show L.wall < L.centre true
    linarith [L.right_mem.1, L.halfWidth_pos true]
  · rcases i with (_ | _) | i | i
    · exact .inl rfl
    · exact .inr (.inr ⟨0, rfl⟩)
    · exact .inr (.inl ⟨i, rfl⟩)
    · exfalso
      change L.bottom true + L.height true ≤ c₂ at h1
      linarith
  · exact (show L.bottom false + L.height false ≤ c₂ by linarith)
  · exact (show c₃ ≤ 2 by linarith)
  · exact ramp_lt (portPlace_lt (L.halfWidth_pos false) hij) (L.leftPlace_strictMono hij) _ _ _
  · rcases i with (_ | _) | i | i
    · exfalso
      change c₂ ≤ L.bottom false at h2
      linarith
    · exact .inl rfl
    · exact .inr (.inr ⟨i, rfl⟩)
    · exact .inr (.inl ⟨i, rfl⟩)
  · convert L.isWordPicture_top hν e f g (c := c₃) fun k => by cases k <;> linarith using 1
    simp [Slice.tgt, SlicedTangle.Generator.tgt]

/-- With the right square lower the picture draws the right square first. -/
theorem isDrawing_rightFirst (h : L.bottom true + L.height true < L.bottom false)
    (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r)
    (D : SlicedTangle κ Coupon [] (l ++ r))
    (hD : D.slices = [⟨[], .coupon e, []⟩, ⟨[x], .coupon g, []⟩, ⟨[], .coupon f, r⟩]) :
    IsDrawing ((stepPicture (L.strand hν x y) (L.square e f g)).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) D := by
  set c₂ := (L.bottom true + L.height true + L.bottom false) / 2 with hc₂
  set c₃ := (L.bottom false + L.height false + L.rampEnd) / 2 with hc₃
  have := L.bottom_pos true
  have := L.height_pos false
  have := L.height_pos true
  have := L.top_lt false
  have := L.rampEnd_le
  refine L.isDrawing_of_isWordPicture hν e f g D ?_
  rw [hD]
  refine ⟨0, by norm_num, L.isSlice_stem hν e f g, c₂, ⟨by linarith, by linarith⟩,
    L.isSlice_right hν e f g le_rfl (L.bottom_pos true) (by linarith) (by linarith)
      (fun _ => .inl false) ⟨fun i => ?_, fun i j hij => ?_⟩ (fun i t ht => ?_)
      (fun i h1 h2 => ?_) (.inr (by linarith)),
    c₃, ⟨by linarith, by linarith⟩,
    L.isSlice_left hν e f g (by linarith) (by linarith) (by linarith) (by linarith)
      (fun j => .inr (.inr j)) ⟨fun j => ⟨rfl, ?_, ?_⟩, fun i j hij t _ => ?_⟩
      (fun i t _ => (L.lt_right hν i t).1) (fun i h1 h2 => ?_) (.inl (by linarith)), ?_⟩
  · fin_cases i
    exact ⟨rfl, by norm_num [strand, rampStrand], (show c₂ ≤ L.bottom false by linarith)⟩
  · fin_cases i
    fin_cases j
    exact absurd hij (lt_irrefl _)
  · show ((L.strand hν x y (.inl false)).point t) 0 < L.wall
    rw [L.leg_point hν false (by linarith [ht.1])]
    show L.centre false < L.wall
    linarith [L.left_mem.2, L.halfWidth_pos false]
  · rcases i with (_ | _) | i | i
    · exact .inr (.inr ⟨0, rfl⟩)
    · exact .inl rfl
    · exfalso
      change L.bottom false + L.height false ≤ c₂ at h1
      linarith
    · exact .inr (.inl ⟨i, rfl⟩)
  · exact (show L.bottom true + L.height true ≤ c₂ by linarith)
  · exact (show c₃ ≤ 2 by linarith)
  · exact ramp_lt (portPlace_lt (L.halfWidth_pos true) hij) (L.rightPlace_strictMono hij) _ _ _
  · rcases i with (_ | _) | i | i
    · exact .inl rfl
    · exfalso
      change c₂ ≤ L.bottom true at h2
      linarith
    · exact .inr (.inl ⟨i, rfl⟩)
    · exact .inr (.inr ⟨i, rfl⟩)
  · convert L.isWordPicture_top hν e f g (c := c₃) fun k => by cases k <;> linarith using 1
    simp [Slice.tgt, SlicedTangle.Generator.tgt]

end BranchShape

/-! ### The diagrams of states -/

open CategoryTheory MonoidalCategory

section Category

universe w

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The layout of a branching diagram draws it, the lower square first. -/
theorem BranchShape.isDrawing_branchDiagram {x y : TangleEnd V} {l r : List (TangleEnd V)}
    (L : BranchShape l.length r.length) {ν : ℝ} (hν : 0 < ν) (e : CouponColour V [] [x, y])
    (f : CouponColour V [x] l) (g : CouponColour V [y] r) (b : Bool)
    (h : L.bottom (!b) + L.height (!b) < L.bottom b) :
    IsDrawing ((stepPicture (L.strand hν x y) (L.square e f g)).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) (branchDiagram e f g b) := by
  cases b
  · exact L.isDrawing_rightFirst hν h e f g _ (by simp [branchDiagram, couponDiagram,
      SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, Slice.whisker])
  · exact L.isDrawing_leftFirst hν h e f g _ (by simp [branchDiagram, couponDiagram,
      SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, Slice.whisker])

/-- The label of a square on a strand with an endomorphism of its object. -/
abbrev squareLabel (a : TangleEnd V) (P : endObject id a ⟶ endObject id a) :
    CouponLabel V (CouponColour V) := ⟨[a], [a], endColour a P⟩

/-- The slices of squares on a line are these squares from left to right. -/
theorem slices_squareLine {α : Type*} (e : α → TangleEnd V)
    (P : ∀ a, endObject id (e a) ⟶ endObject id (e a)) : ∀ s : List α,
    ∃ hlen : (squareLine e P s).slices.length = s.length, ∀ (i : ℕ) (hi : i < s.length),
      (squareLine e P s).slices[i]'(hlen ▸ hi) =
        ⟨(s.map e).take i, .coupon (endColour (e s[i]) (P s[i])), (s.map e).drop (i + 1)⟩
  | [] => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | a :: s => by
    obtain ⟨hlen, h⟩ := slices_squareLine e P s
    refine ⟨by simpa [squareLine, couponDiagram, SlicedTangle.comp, SlicedTangle.whiskerLeft,
      SlicedTangle.whiskerRight] using hlen, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp [squareLine, couponDiagram, SlicedTangle.comp, SlicedTangle.whiskerLeft,
        SlicedTangle.whiskerRight, Slice.whisker]
    | succ i =>
      have := h i (by simpa using hi)
      simp [squareLine, couponDiagram, SlicedTangle.comp, SlicedTangle.whiskerLeft,
        SlicedTangle.whiskerRight, Slice.whisker, this]

variable [BraidedCategory V] [RibbonCategory V]

/-- The layout of squares on legs under a coupon draws a coupon over identities. -/
theorem isDrawing_identityStar (s : List (TangleEnd V)) (L : LegShape s.length) {ν : ℝ}
    (hν : 0 < ν) (f : CouponColour V s []) :
    IsDrawing ((stepPicture (L.strand hν)
      (L.square (fun i => squareLabel (s.get i) (𝟙 _)) f)).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) (identityStar s f) := by
  obtain ⟨hlen, h⟩ := slices_squareLine id (fun a => 𝟙 (endObject id a)) s
  exact L.isDrawing hν
    ((squareLine id (fun a => 𝟙 (endObject id a)) s).copy (List.map_id s) (List.map_id s)).isPath
    hlen _ (fun i => ⟨_, _, rfl, rfl, by simpa using h i i.2⟩) _ _ rfl

namespace SkeinColours

variable [Preadditive V] {R : Type w} [CommRing R] [Linear R V] (C : SkeinColours V R)

end SkeinColours

end Category

end Canon.Skein

end

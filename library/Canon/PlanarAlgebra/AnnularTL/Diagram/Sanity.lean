import Canon.PlanarAlgebra.AnnularTL.Diagram
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests of annular diagrams

Cups, caps, rotations and closed curves are diagrams with the expected arcs; interlacing pairings
and closed curves beside a curve joining the circles are not diagrams; the reflection and the
turning of the inner circle obey their laws and have the expected values.
-/

namespace AnnularTL.DiagramSanity

open Sum

/-- The two points of a circle with two points are joined by the short arc from `0` to `1`. -/
def cup : Diagram 0 2 where
  arc := Sum.elim (fun x => x.2.elim0) fun x => inr (x.1, Equiv.swap 0 1 x.2)
  arc_arc x := by
    rcases x with x | x
    · exact x.2.elim0
    · simp
  arc_ne x := by
    rcases x with x | ⟨q, i⟩; · exact x.2.elim0
    fin_cases i <;> simp
  arc_translate c x := by
    rcases x with x | x
    · exact x.2.elim0
    · rfl
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with x | ⟨q, i⟩; · exact x.2.elim0
    rcases y with y | ⟨r, j⟩; · exact y.2.elim0
    fin_cases i <;> fin_cases j <;>
      simp [Boundary.Before, Point.pos] at h₁ h₂ h₃ <;> omega
  loops := 0
  loops_eq_zero x := x.2.elim0

/-- A curve with both ends on one circle may lie beside closed curves around the hole. -/
theorem exists_loop_beside_cup : ∃ D : Diagram 0 2,
    D.loops = 1 ∧ D.arc (inr (0, 0)) = inr (0, 1) :=
  ⟨{ cup with loops := 1, loops_eq_zero := fun x => x.2.elim0 }, rfl, rfl⟩

/-- The cup joins the point `1` to `0`, not to `2`. -/
theorem cup_arc_one : cup.arc (inr (0, 1)) = inr (0, 0) := rfl

/-- Turning the inner circle of the cap by one point gives the other cap, from `1` to `2`. -/
theorem shiftInner_cap_arc :
    (cup.adjoint.shiftInner 1).arc (inl (0, 1)) = inl (1, 0) ∧
      (cup.adjoint.shiftInner 1).arc (inl (0, 0)) = inl (-1, 1) := by decide

/-- Turning the cap by one point gives another diagram, by two points the same one. -/
theorem shiftInner_cap :
    cup.adjoint.shiftInner 1 ≠ cup.adjoint ∧ cup.adjoint.shiftInner 2 = cup.adjoint := by
  constructor
  · intro h
    have := congrArg (fun D : Diagram 2 0 => D.arc (inl (0, 1))) h
    revert this; decide
  · ext1
    · funext x
      have hx : ∀ y : Point 2, y.shift 2 = y.translate 1 := fun y =>
        Point.pos_injective (by simp [Point.pos_shift, Point.pos_translate])
      have hy : ∀ y : Point 2, y.shift (-2) = y.translate (-1) := fun y =>
        Point.pos_injective (by simp [Point.pos_shift, Point.pos_translate])
      rcases x with x | x
      · show ((cup.adjoint).arc (inl (x.shift 2))).shiftInner (-2) = _
        rw [hx, show (inl (x.translate 1) : Boundary 2 0) = Boundary.translate 1 (inl x) from rfl,
          cup.adjoint.arc_translate]
        rcases cup.adjoint.arc (inl x) with y | y
        · refine congrArg inl ?_
          rw [hy]
          exact Prod.ext (by simp [Point.translate]) rfl
        · exact y.2.elim0
      · exact x.2.elim0
    · rfl

/-- The cap has no through curves, the radial diagram has all of them. -/
theorem throughCount_values :
    cup.adjoint.throughCount = 0 ∧ (Diagram.id 3).throughCount = 3 ∧
      (Diagram.rotation 4 1).throughCount = 4 := by decide

/-- Four inner points cannot be joined in interlacing pairs. -/
theorem not_interlacing (D : Diagram 4 0) :
    ¬ (D.arc (inl (0, 0)) = inl (0, 2) ∧ D.arc (inl (0, 1)) = inl (0, 3)) := by
  rintro ⟨h₀, h₁⟩
  refine D.noncrossing (inl (0, 0)) (inl (0, 1)) (by decide) ?_ ?_
  · rw [h₀]; decide
  · rw [h₀, h₁]; decide

/-- An inner arc cannot cross a curve from inside it to the outer circle. -/
theorem not_through_under_arc (D : Diagram 3 1) :
    ¬ (D.arc (inl (0, 0)) = inl (0, 2) ∧ D.arc (inl (0, 1)) = inr (0, 0)) := by
  rintro ⟨h₀, h₁⟩
  refine D.noncrossing (inl (0, 0)) (inl (0, 1)) (by decide) ?_ ?_
  · rw [h₀]; decide
  · rw [h₀, h₁]; trivial

/-- Two curves to the outer circle keep their cyclic order. -/
theorem not_through_crossing (D : Diagram 2 2) :
    ¬ (D.arc (inl (0, 0)) = inr (0, 1) ∧ D.arc (inl (0, 1)) = inr (0, 0)) := by
  rintro ⟨h₀, h₁⟩
  refine D.noncrossing (inl (0, 0)) (inl (0, 1)) (by decide) ?_ ?_
  · rw [h₀]; trivial
  · rw [h₀, h₁]; decide

/-- No arc spans a whole turn of the annulus. -/
theorem not_full_turn (D : Diagram 2 0) : D.arc (inl (0, 0)) ≠ inl (1, 0) := by
  intro h
  have h₁ := D.arc_translate 1 (inl (0, 0))
  have h₂ := D.arc_arc (inl (0, 0))
  rw [h] at h₂
  have e : Boundary.translate 1 (inl ((0, 0) : Point 2) : Boundary 2 0) = inl (1, 0) := rfl
  rw [e, h, h₂] at h₁
  revert h₁; decide

/-- A closed curve around the hole excludes curves joining the two circles. -/
theorem no_loop_beside_through (D : Diagram 1 1) (h : D.arc (inl (0, 0)) = inr (0, 0)) :
    D.loops = 0 :=
  D.loops_eq_zero (0, 0) (by rw [h]; rfl)

/-- There is no diagram with one inner and no outer point. -/
theorem isEmpty_one_zero : IsEmpty (Diagram 1 0) := by
  refine ⟨fun D => ?_⟩
  rcases h : D.arc (inl (0, 0)) with ⟨q, i⟩ | y
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h₁ := D.arc_translate q (inl (0, 0))
    have h₂ := D.arc_arc (inl (0, 0))
    rw [h] at h₂
    have e : Boundary.translate q (inl ((0, 0) : Point 1) : Boundary 1 0) = inl (q, 0) := by
      simp [Boundary.translate, Point.translate]
    rw [e, h, h₂] at h₁
    have hq : q = 0 := by
      have := congrArg (Sum.elim (fun x => x.1) fun _ => 0) h₁
      simp [Boundary.translate, Point.translate] at this
      omega
    subst hq
    exact D.arc_ne _ h
  · exact y.2.elim0

/-- The number of closed curves tells concentric diagrams apart. -/
theorem concentric_injective : Function.Injective Diagram.concentric :=
  fun _ _ h => congrArg Diagram.loops h

/-- The rotation takes the inner point `j` to the outer point `j + c`. -/
theorem rotation_arc {n : ℕ} (c : ℤ) (x : Point n) :
    (Diagram.rotation n c).arc (inl x) = inr (x.shift c) ∧
      (Diagram.rotation n c).arc (inr (x.shift c)) = inl x := by
  refine ⟨rfl, ?_⟩
  show (Boundary.shiftInner (-c) (inl (x.shift c)) : Boundary n n) = inl x
  simp [Boundary.shiftInner, Point.shift_shift, Point.shift_zero]

/-- Concrete values of a rotation, across the period too. -/
theorem rotation_values :
    (Diagram.rotation 4 1).arc (inl (0, 1)) = inr (0, 2) ∧
      (Diagram.rotation 4 1).arc (inl (0, 3)) = inr (1, 0) ∧
      (Diagram.rotation 4 1).arc (inr (0, 0)) = inl (-1, 3) := by decide

/-- The radial diagram joins equal numbers. -/
theorem id_arc (n : ℕ) (x : Point n) : (Diagram.id n).arc (inl x) = inr x := rfl

/-- Reflecting twice gives back the diagram. -/
theorem adjoint_adjoint {n p : ℕ} (D : Diagram n p) : D.adjoint.adjoint = D := by
  ext1
  · funext x
    show ((D.arc x.swap.swap).swap).swap = D.arc x
    rw [Sum.swap_swap, Sum.swap_swap]
  · rfl

/-- The reflection keeps angles: it inverts a rotation, and fixes the radial diagram. -/
theorem adjoint_rotation (n : ℕ) (c : ℤ) :
    (Diagram.rotation n c).adjoint = Diagram.rotation n (-c) ∧
      (Diagram.id n).adjoint = Diagram.id n := by
  constructor
  · ext1
    · funext x
      rcases x with x | x <;>
        simp [Diagram.adjoint, Diagram.rotation, Diagram.shiftInner, Diagram.id,
          Boundary.shiftInner]
    · rfl
  · ext1
    · funext x; rcases x with x | x <;> rfl
    · rfl

/-- The reflection keeps closed curves. -/
theorem adjoint_concentric (e : ℕ) : (Diagram.concentric e).adjoint.loops = e := rfl

/-- Turning the inner circle is an action of the integers. -/
theorem shiftInner_add {n p : ℕ} (D : Diagram n p) (a b : ℤ) :
    (D.shiftInner a).shiftInner b = D.shiftInner (a + b) ∧ D.shiftInner 0 = D := by
  constructor <;> ext1
  · funext x
    show ((D.arc ((x.shiftInner b).shiftInner a)).shiftInner (-a)).shiftInner (-b) = _
    rw [Boundary.shiftInner_shiftInner, Boundary.shiftInner_shiftInner]
    show _ = (D.arc (x.shiftInner (a + b))).shiftInner (-(a + b))
    rw [add_comm b a, neg_add]
  · rfl
  · funext x
    show (D.arc (x.shiftInner 0)).shiftInner (-0) = _
    rw [neg_zero, Boundary.shiftInner_zero, Boundary.shiftInner_zero]
  · rfl

/-- A whole turn of the inner circle is loosely equivalent to the radial diagram. -/
theorem rotation_full_turn (n : ℕ) :
    Diagram.LooselyEquivalent (Diagram.id n) (Diagram.rotation n n) :=
  ⟨1, by simp [Diagram.twist, Diagram.rotation]⟩

/-- Rotation by one of four points is not loosely equivalent to the radial diagram, and the
Dehn twist moves the radial diagram. -/
theorem not_looselyEquivalent :
    ¬ Diagram.LooselyEquivalent (Diagram.id 4) (Diagram.rotation 4 1) ∧
      (Diagram.id 4).twist 1 ≠ Diagram.id 4 := by
  constructor
  · rintro ⟨c, h⟩
    have h' : Point.shift (c * 4) ((0, 0) : Point 4) = Point.shift 1 ((0, 0) : Point 4) :=
      Sum.inr_injective (β := Point 4) (α := Point 4)
        (congrArg (fun D : Diagram 4 4 => D.arc (inl (0, 0))) h)
    have h'' := congrArg Point.pos h'
    rw [Point.pos_shift, Point.pos_shift] at h''
    omega
  · intro h
    have := congrArg (fun D : Diagram 4 4 => D.arc (inl (0, 0))) h
    revert this; decide

/-- Loose equivalence is an equivalence relation: turns in both directions are allowed. -/
theorem looselyEquivalent_equivalence (n p : ℕ) :
    Equivalence (Diagram.LooselyEquivalent (n := n) (p := p)) := by
  refine ⟨fun D => ⟨0, ?_⟩, ?_, ?_⟩
  · rw [Diagram.twist, zero_mul, (shiftInner_add D 0 0).2]
  · rintro D D' ⟨c, rfl⟩
    refine ⟨-c, ?_⟩
    rw [Diagram.twist, Diagram.twist, (shiftInner_add D _ _).1, neg_mul, add_neg_cancel,
      (shiftInner_add D 0 0).2]
  · rintro D D' D'' ⟨c, rfl⟩ ⟨c', rfl⟩
    refine ⟨c + c', ?_⟩
    rw [Diagram.twist, Diagram.twist, Diagram.twist, (shiftInner_add D _ _).1, add_mul]

/-- A turn by minus one period is allowed too. -/
theorem looselyEquivalent_negative_turn :
    Diagram.LooselyEquivalent (Diagram.rotation 4 4) (Diagram.id 4) := by
  refine (looselyEquivalent_equivalence 4 4).symm ?_
  exact rotation_full_turn 4

/-- Up to whole turns of the boundary circles the rotation of `n` points has period `n`: Jones's
rotation of the annulus. -/
theorem looselyEquivalent_rotation_iff {n : ℕ} (hn : n ≠ 0) (a b : ℤ) :
    Diagram.LooselyEquivalent (Diagram.rotation n a) (Diagram.rotation n b) ↔ (n : ℤ) ∣ b - a := by
  have h : ∀ c : ℤ, (Diagram.rotation n a).twist c = Diagram.rotation n (a + c * n) := fun c =>
    (shiftInner_add (Diagram.id n) a (c * n)).1
  constructor
  · rintro ⟨c, hc⟩
    rw [h c] at hc
    have h0 := congrArg (fun D : Diagram n n => D.arc (inl (0, ⟨0, Nat.pos_of_ne_zero hn⟩))) hc
    simp only [(rotation_arc _ _).1] at h0
    have h' := congrArg Point.pos (Sum.inr_injective h0)
    rw [Point.pos_shift, Point.pos_shift] at h'
    exact ⟨c, by linarith⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [h c, mul_comm, ← hc, add_sub_cancel]⟩

/-- An arc on the inner circle beside a curve to the outer one: the inner points `0` and `1` are
joined, and `2` goes to the outer point. -/
def capBesideThrough : Diagram 3 1 where
  arc := Sum.elim (fun x => if x.2 = 0 then inl (x.1, 1) else if x.2 = 1 then inl (x.1, 0)
    else inr (x.1, 0)) fun x => inl (x.1, 2)
  arc_arc x := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;> fin_cases i <;> simp
  arc_ne x := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;> fin_cases i <;> simp
  arc_translate c x := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;> fin_cases i <;>
      simp [Boundary.translate, Point.translate]
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;> rcases y with ⟨r, j⟩ | ⟨r, j⟩ <;> fin_cases i <;>
      fin_cases j <;> simp [Boundary.Before, Point.pos] at h₁ h₂ h₃ <;> omega
  loops := 0
  loops_eq_zero _ _ := rfl

/-- Its values: one curve crosses, and its reflection has one crossing curve too. -/
theorem capBesideThrough_values :
    capBesideThrough.throughCount = 1 ∧ capBesideThrough.arc (inl (0, 0)) = inl (0, 1) ∧
      capBesideThrough.adjoint.arc (inl (0, 0)) = inr (0, 2) ∧
      capBesideThrough.adjoint.throughCount = 1 := by
  decide

/-- A whole turn counts the points of the inner circle, also when the outer one has another
number: it moves the crossing curve back by one period and keeps the arc beside it. -/
theorem twist_capBesideThrough :
    (capBesideThrough.twist 1).arc (inr (0, 0)) = inl (-1, 2) ∧
      (capBesideThrough.twist 1).arc (inl (0, 0)) = inl (0, 1) := by
  decide

/-- A diagram in which no curve joins the circles is unchanged by whole turns, whatever the two
numbers of points. -/
theorem twist_eq_of_no_through {n p : ℕ} (D : Diagram n p) (c : ℤ)
    (h : ∀ x, ¬ (D.arc (inl x)).isRight) : D.twist c = D := by
  have e : ∀ y : Point n, y.shift (c * n) = y.translate c := fun y =>
    Point.pos_injective (by rw [Point.pos_shift, Point.pos_translate])
  have e' : ∀ y : Point n, y.shift (-(c * n)) = y.translate (-c) := fun y =>
    Point.pos_injective (by rw [Point.pos_shift, Point.pos_translate, neg_mul])
  ext x
  · show (D.arc (x.shiftInner (c * n))).shiftInner (-(c * n)) = D.arc x
    rcases x with x | x
    · show (D.arc (inl (x.shift (c * n)))).shiftInner (-(c * n)) = _
      rw [e, show (inl (x.translate c) : Boundary n p) = Boundary.translate c (inl x) from rfl,
        D.arc_translate]
      rcases hx : D.arc (inl x) with y | y
      · show inl ((y.translate c).shift (-(c * n))) = inl y
        rw [e']; simp [Point.translate]
      · exact absurd (by rw [hx]; rfl) (h x)
    · show (D.arc (inr x)).shiftInner (-(c * n)) = D.arc (inr x)
      rcases hx : D.arc (inr x) with y | y
      · exact absurd (by rw [← hx, D.arc_arc]; rfl) (h y)
      · rfl
  · rfl

/-- The translation of a point adds a period, the shift a number. -/
theorem point_values :
    Point.shift 1 ((0, 3) : Point 4) = (1, 0) ∧ Point.translate 1 ((0, 3) : Point 4) = (1, 3) ∧
      Point.pos ((-1, 2) : Point 4) = -2 := by decide

/-- The through strings keep their cyclic order. -/
theorem through_lt {n p : ℕ} (D : Diagram n p) {a a' : Point n} {b b' : Point p}
    (h : D.arc (inl a) = inr b) (h' : D.arc (inl a') = inr b') (hlt : a.pos < a'.pos) :
    b.pos < b'.pos := by
  rcases lt_trichotomy b.pos b'.pos with hb | hb | hb
  · exact hb
  · have e := congrArg D.arc (congrArg inr (Point.pos_injective hb) :
      (inr b : Boundary n p) = inr b')
    rw [← h, ← h', D.arc_arc, D.arc_arc] at e
    rw [Sum.inl_injective e] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact (D.noncrossing (inl a) (inl a') hlt (by rw [h]; trivial) (by rw [h, h']; exact hb)).elim

/-- The lifted points strictly between two numbers on one line. -/
def between {n : ℕ} (a : Point n) (r : ℤ) : Finset (Point n) :=
  (Finset.Ioo a.pos r).image fun j => a.shift (j - a.pos)

theorem mem_between {n : ℕ} {a : Point n} {r : ℤ} {z : Point n} :
    z ∈ between a r ↔ a.pos < z.pos ∧ z.pos < r := by
  simp only [between, Finset.mem_image, Finset.mem_Ioo]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Point.pos_shift, add_sub_cancel]
    exact hj
  · intro h
    exact ⟨z.pos, h, Point.pos_injective (by rw [Point.pos_shift, add_sub_cancel])⟩

theorem card_between {n : ℕ} (a : Point n) (r : ℤ) :
    (between a r).card = (r - a.pos - 1).toNat := by
  rw [between, Finset.card_image_of_injective, Int.card_Ioo]
  intro i j h
  have h' := congrArg Point.pos h
  simp only [Point.pos_shift] at h'
  linarith

/-- A finite set of boundary points that the curves pair among themselves is even. -/
theorem even_card_of_paired {n p : ℕ} (D : Diagram n p) (T : Finset (Boundary n p))
    (h : ∀ z ∈ T, D.arc z ∈ T) : Even T.card := by
  have h0 : (∑ _z ∈ T, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun z _ => D.arc z) (fun _ _ => by decide)
      (fun z _ _ => D.arc_ne z) (fun z hz => h z hz) (fun z _ => D.arc_arc z)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
  exact ZMod.natCast_eq_zero_iff_even.mp h0

/-- A curve with both ends on the inner circle has an even number of points under it, so that it
joins points of opposite parity, as a checkerboard shading needs. -/
theorem turnback_odd {n p : ℕ} (D : Diagram n p) {a b : Point n}
    (h : D.arc (inl a) = inl b) (hlt : a.pos < b.pos) : Odd (b.pos - a.pos) := by
  have hb : D.arc (inl b) = inl a := by rw [← h, D.arc_arc]
  have hT : Even ((between a b.pos).map ⟨inl, Sum.inl_injective⟩ : Finset (Boundary n p)).card := by
    refine even_card_of_paired D _ ?_
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_between]
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    rcases hw : D.arc (inl z) with w | w
    · have hzw : D.arc (inl w) = inl z := by rw [← hw, D.arc_arc]
      refine ⟨w, ⟨?_, ?_⟩, rfl⟩
      · rcases lt_trichotomy a.pos w.pos with hc | hc | hc
        · exact hc
        · rw [← Point.pos_injective hc, h] at hzw
          rw [Sum.inl_injective hzw] at hz'
          exact absurd hz' (lt_irrefl _)
        · exact (D.noncrossing (inl w) (inl a) hc (by rw [hzw]; exact hz)
            (by rw [hzw, h]; exact hz')).elim
      · rcases lt_trichotomy w.pos b.pos with hc | hc | hc
        · exact hc
        · rw [Point.pos_injective hc, hb] at hzw
          rw [Sum.inl_injective hzw] at hz
          exact absurd hz (lt_irrefl _)
        · exact (D.noncrossing (inl a) (inl z) hz (by rw [h]; exact hz')
            (by rw [h, hw]; exact hc)).elim
    · exact (D.noncrossing (inl a) (inl z) hz (by rw [h]; exact hz')
        (by rw [h, hw]; trivial)).elim
  rw [Finset.card_map, card_between] at hT
  obtain ⟨k, hk⟩ := hT
  exact ⟨k, by omega⟩

/-- The region between two through strings: the inner points between them are joined to such
points or to outer points between them. -/
theorem between_through {n p : ℕ} (D : Diagram n p) {a a' z : Point n} {b b' : Point p}
    (h : D.arc (inl a) = inr b) (h' : D.arc (inl a') = inr b')
    (hz : a.pos < z.pos) (hz' : z.pos < a'.pos) :
    (∀ w, D.arc (inl z) = inl w → a.pos < w.pos ∧ w.pos < a'.pos) ∧
      ∀ w, D.arc (inl z) = inr w → b.pos < w.pos ∧ w.pos < b'.pos := by
  refine ⟨fun w hw => ?_, fun w hw => ⟨through_lt D h hw hz, through_lt D hw h' hz'⟩⟩
  have hzw : D.arc (inl w) = inl z := by rw [← hw, D.arc_arc]
  constructor
  · rcases lt_trichotomy a.pos w.pos with hc | hc | hc
    · exact hc
    · rw [← Point.pos_injective hc, h] at hzw
      exact absurd hzw nofun
    · exact (D.noncrossing (inl w) (inl a) hc (by rw [hzw]; exact hz)
        (by rw [hzw, h]; trivial)).elim
  · rcases lt_trichotomy w.pos a'.pos with hc | hc | hc
    · exact hc
    · rw [Point.pos_injective hc, h'] at hzw
      exact absurd hzw nofun
    · exact (D.noncrossing (inl z) (inl a') hz' (by rw [hw]; exact hc)
        (by rw [hw, h']; trivial)).elim

/-- All through strings agree on whether they keep parity: with even numbers of points on both
circles every diagram has a checkerboard shading, as the annular tangles of the source. -/
theorem through_parity {n p : ℕ} (D : Diagram n p) {a a' : Point n} {b b' : Point p}
    (h : D.arc (inl a) = inr b) (h' : D.arc (inl a') = inr b') (hlt : a.pos < a'.pos) :
    Even (a.pos + b.pos) ↔ Even (a'.pos + b'.pos) := by
  have hlt' := through_lt D h h' hlt
  have e : D.adjoint.arc (inl b) = inr a :=
    show (D.arc (inr b)).swap = inr a by rw [← h, D.arc_arc]; rfl
  have e' : D.adjoint.arc (inl b') = inr a' :=
    show (D.arc (inr b')).swap = inr a' by rw [← h', D.arc_arc]; rfl
  have hT : Even ((between a a'.pos).disjSum (between b b'.pos)).card := by
    refine even_card_of_paired D _ ?_
    rintro (z | z) hz
    · rw [Finset.inl_mem_disjSum, mem_between] at hz
      have hc := between_through D h h' hz.1 hz.2
      rcases hw : D.arc (inl z) with w | w
      · rw [Finset.inl_mem_disjSum, mem_between]; exact hc.1 w hw
      · rw [Finset.inr_mem_disjSum, mem_between]; exact hc.2 w hw
    · rw [Finset.inr_mem_disjSum, mem_between] at hz
      have hc := between_through D.adjoint e e' hz.1 hz.2
      rcases hw : D.arc (inr z) with w | w
      · rw [Finset.inl_mem_disjSum, mem_between]
        exact hc.2 w (show (D.arc (inr z)).swap = inr w by rw [hw]; rfl)
      · rw [Finset.inr_mem_disjSum, mem_between]
        exact hc.1 w (show (D.arc (inr z)).swap = inl w by rw [hw]; rfl)
  rw [Finset.card_disjSum, card_between, card_between, Nat.even_iff] at hT
  rw [Int.even_iff, Int.even_iff]
  omega

/-- Jones's tangle `ε₁` in every size: the inner points `0` and `1` are joined and the point
`r + 2` goes to the outer point `r`. -/
def eps (n : ℕ) : Diagram (n + 2) n where
  arc := Sum.elim
    (fun x => if h : 2 ≤ x.2.val then inr (x.1, ⟨x.2.val - 2, by omega⟩)
      else inl (x.1, ⟨1 - x.2.val, by omega⟩))
    fun y => inl (y.1, ⟨y.2.val + 2, by omega⟩)
  arc_arc x := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩
    · by_cases h : 2 ≤ r
      · simp [h, show r - 2 + 2 = r by omega]
      · simp [h, show ¬ 2 ≤ 1 - r by omega, show 1 - (1 - r) = r by omega]
    · simp
  arc_ne x := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩
    · by_cases h : 2 ≤ r
      · simp [h]
      · simp [h]
        omega
    · simp
  arc_translate c x := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩
    · by_cases h : 2 ≤ r <;> simp [h, Boundary.translate, Point.translate]
    · rfl
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩ <;> rcases y with ⟨s, t, ht⟩ | ⟨s, t, ht⟩
    all_goals
      simp only [Sum.elim_inl, Sum.elim_inr] at h₂ h₃
      try split_ifs at h₂ h₃
    all_goals simp [Boundary.Before, Point.pos] at h₁ h₂ h₃
    all_goals
      have e₁ : q * ((n : ℤ) + 2) = q * n + 2 * q := by ring
      have e₂ : s * ((n : ℤ) + 2) = s * n + 2 * s := by ring
      rcases lt_trichotomy q s with hqs | hqs | hqs
      · have : q * (n : ℤ) + n ≤ s * n := by nlinarith
        omega
      · subst hqs
        omega
      · have : s * (n : ℤ) + n ≤ q * n := by nlinarith
        omega
  loops := 0
  loops_eq_zero _ _ := rfl

/-- `ε₁` joins the first inner point to the second and the third to the first outer one, and it
has all the other points as through strings. -/
theorem eps_values (n : ℕ) (q : ℤ) (r : Fin n) :
    (eps n).arc (inl (q, 0)) = inl (q, ⟨1, by omega⟩) ∧
      (eps n).arc (inl (q, ⟨r.val + 2, by omega⟩)) = inr (q, r) ∧
      (eps n).throughCount = n := by
  refine ⟨by simp [eps], by simp [eps], ?_⟩
  rw [Diagram.throughCount, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [eps]

/-- Turned by `i` points, `ε₁` joins the inner points `i` and `i + 1`, and reflected it is the
tangle with the turnback on the outer circle. -/
theorem eps_turned (n : ℕ) (i : ℤ) :
    ((eps n).shiftInner (-i)).arc (inl (Point.shift i (0, ⟨0, by omega⟩))) =
        inl (Point.shift i (0, ⟨1, by omega⟩)) ∧
      (eps n).adjoint.arc (inr (0, ⟨0, by omega⟩)) = inr (0, ⟨1, by omega⟩) :=
  ⟨by simp [Diagram.shiftInner, Boundary.shiftInner, Point.shift_shift, Point.shift_zero, eps],
    by simp [Diagram.adjoint, eps]⟩

/-- A checkerboard shading with the interval in front of the point `0` unshaded on both circles:
the intervals in front of `a` and `b` agree for a through string from `a` to `b`, and a curve
returning to its circle changes the parity. -/
def checkerboard {n p : ℕ} (D : Diagram n p) : Prop :=
  (∀ a b, D.arc (inl a) = inr b → Even (a.pos + b.pos)) ∧
    (∀ a b, D.arc (inl a) = inl b → Odd (a.pos + b.pos)) ∧
      ∀ a b, D.arc (inr a) = inr b → Odd (a.pos + b.pos)

theorem odd_add_of_turnback {n p : ℕ} (D : Diagram n p) {a b : Point n}
    (h : D.arc (inl a) = inl b) : Odd (a.pos + b.pos) := by
  rcases lt_trichotomy a.pos b.pos with hc | hc | hc
  · obtain ⟨k, hk⟩ := turnback_odd D h hc
    exact ⟨a.pos + k, by linarith⟩
  · exact absurd (h.trans (congrArg inl (Point.pos_injective hc).symm)) (D.arc_ne _)
  · obtain ⟨k, hk⟩ := turnback_odd D (show D.arc (inl b) = inl a by rw [← h, D.arc_arc]) hc
    exact ⟨b.pos + k, by linarith⟩

/-- Among diagrams with a through string the source's shaded tangles are the checkerboard ones,
and one parity condition cuts them out: it holds as soon as one through string keeps parity. -/
theorem checkerboard_iff {n p : ℕ} (D : Diagram n p) {a : Point n} {b : Point p}
    (h : D.arc (inl a) = inr b) : checkerboard D ↔ Even (a.pos + b.pos) := by
  refine ⟨fun H => H.1 a b h, fun he => ⟨fun a' b' h' => ?_, fun _ _ h' => odd_add_of_turnback D h',
    fun a' b' h' => odd_add_of_turnback D.adjoint
      (show (D.arc (inr a')).swap = inl b' by rw [h']; rfl)⟩⟩
  rcases lt_trichotomy a.pos a'.pos with hc | hc | hc
  · exact (through_parity D h h' hc).1 he
  · rw [← Point.pos_injective hc, h] at h'
    rw [← hc, ← Sum.inr_injective h']
    exact he
  · exact (through_parity D h' h hc).2 he

/-- Of a diagram with a through string and of the same diagram turned by one point exactly one is
checkerboard; Jones's `ρ`, the rotation by two, is, and the rotation by one is not. -/
theorem checkerboard_turned {n p : ℕ} (D : Diagram n p) {a : Point n} {b : Point p}
    (h : D.arc (inl a) = inr b) : checkerboard D ↔ ¬ checkerboard (D.shiftInner 1) := by
  have h' : (D.shiftInner 1).arc (inl (a.shift (-1))) = inr b := by
    simp [Diagram.shiftInner, Boundary.shiftInner, Point.shift_shift, Point.shift_zero, h]
  rw [checkerboard_iff D h, checkerboard_iff _ h', Point.pos_shift, Int.not_even_iff_odd,
    Int.even_iff, Int.odd_iff]
  omega

theorem checkerboard_rho (m : ℕ) :
    checkerboard (Diagram.rotation (m + 1) 2) ∧ ¬ checkerboard (Diagram.rotation (m + 1) 1) := by
  constructor
  · rw [checkerboard_iff _ (rotation_arc 2 (0, 0)).1, Point.pos_shift]
    exact ⟨Point.pos ((0, 0) : Point (m + 1)) + 1, by ring⟩
  · rw [checkerboard_iff _ (rotation_arc 1 (0, 0)).1, Point.pos_shift, Int.even_iff]
    omega

/-- Jones's tangle `F₁` in every size: the points `0` and `1` are joined on each circle, and all
other inner points go to the outer points with the same numbers. -/
def twoTurnbacks (n : ℕ) : Diagram (n + 2) (n + 2) where
  arc := Sum.elim
    (fun x => if 2 ≤ x.2.val then inr x else inl (x.1, ⟨(1 - x.2.val) % (n + 2), Nat.mod_lt _ (by omega)⟩))
    fun x => if 2 ≤ x.2.val then inl x else inr (x.1, ⟨(1 - x.2.val) % (n + 2), Nat.mod_lt _ (by omega)⟩)
  arc_arc x := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩ <;> by_cases h : 2 ≤ r <;>
      simp [h, Nat.mod_eq_of_lt (show 1 - r < n + 2 by omega),
        Nat.mod_eq_of_lt (show 1 - (1 - r) < n + 2 by omega),
        show ¬ 2 ≤ 1 - r by omega] <;> omega
  arc_ne x := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩ <;> by_cases h : 2 ≤ r <;>
      simp [h, Nat.mod_eq_of_lt (show 1 - r < n + 2 by omega)] <;> omega
  arc_translate c x := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩ <;> by_cases h : 2 ≤ r <;>
      simp [h, Boundary.translate, Point.translate]
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with ⟨q, r, hr⟩ | ⟨q, r, hr⟩ <;> rcases y with ⟨s, t, ht⟩ | ⟨s, t, ht⟩
    all_goals
      simp only [Sum.elim_inl, Sum.elim_inr] at h₂ h₃
      split_ifs at h₂ h₃
    all_goals simp [Boundary.Before, Point.pos] at h₁ h₂ h₃
    all_goals
      try rw [Int.emod_eq_of_lt (by omega) (by omega)] at *
    all_goals
      rcases lt_trichotomy q s with hqs | hqs | hqs
      · have : q * ((n : ℤ) + 2) + (n + 2) ≤ s * ((n : ℤ) + 2) := by nlinarith
        omega
      · subst hqs
        omega
      · have : s * ((n : ℤ) + 2) + (n + 2) ≤ q * ((n : ℤ) + 2) := by nlinarith
        omega
  loops := 0
  loops_eq_zero _ _ := rfl

/-- `F₁` has turnbacks on both circles and is checkerboard, `n` curves crossing. -/
theorem twoTurnbacks_values (n : ℕ) :
    (twoTurnbacks n).arc (inl (0, 0)) = inl (0, ⟨1, by omega⟩) ∧
      (twoTurnbacks n).arc (inr (0, 0)) = inr (0, ⟨1, by omega⟩) ∧
      (twoTurnbacks n).throughCount = n ∧
      ∀ r : Fin n, (twoTurnbacks n).arc (inl (0, ⟨r.val + 2, by omega⟩)) =
        inr (0, ⟨r.val + 2, by omega⟩) := by
  refine ⟨by simp [twoTurnbacks], by simp [twoTurnbacks], ?_, fun r => by simp [twoTurnbacks]⟩
  rw [Diagram.throughCount, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [twoTurnbacks]

/-- The source's tangles on `2k` points: the rotation by two points is checkerboard and `k` of
its turns make a whole one, while the rotation by one point is no such tangle. -/
theorem checkerboard_rho_period (k : ℕ) :
    checkerboard (Diagram.rotation (2 * (k + 1)) 2) ∧
      ¬ checkerboard (Diagram.rotation (2 * (k + 1)) 1) ∧
      (Diagram.id (2 * (k + 1))).LooselyEquivalent
        (Diagram.rotation (2 * (k + 1)) (2 * ((k : ℤ) + 1))) :=
  ⟨(checkerboard_rho (2 * k + 1)).1, (checkerboard_rho (2 * k + 1)).2,
    ⟨1, by simp [Diagram.twist, Diagram.rotation]⟩⟩

end AnnularTL.DiagramSanity

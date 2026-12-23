/-
Tests for the elementary operations of a shaded planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Basis
import Canon.PlanarAlgebra.Shaded.Subfactor
import Canon.PlanarAlgebra.Shaded.TemperleyLieb
import Canon.Published3.PlanarAlgebra.ElementaryOperations

/-!
# Tests for the elementary operations of a shaded planar algebra

The values on pairings of points in the Temperley–Lieb planar algebra, and, in any planar algebra,
the relations between capping, adding an arc and inserting: the two zigzags, the closed loop, the
insertion of the empty diagram and the insertion of an arc.
-/

namespace Published3

namespace ShadedPlanar

namespace ElementaryOperationsSanity

open _root_.ShadedPlanar TemperleyLiebB

/-- The pairing (0 3)(1 2). -/
def nested : Diagram 0 4 :=
  ⟨Sum.map _root_.id Fin.rev, by decide⟩

/-- The pairing (0 1)(2 3). -/
def besides : Diagram 0 4 :=
  ⟨Sum.map _root_.id ![1, 0, 3, 2], by decide⟩

/-- The pairing (0 1)(2 5)(3 4). -/
def lopsided : Diagram 0 6 :=
  ⟨Sum.map _root_.id ![1, 0, 5, 4, 3, 2], by decide⟩

variable (δ : ℝ)

/-! ### Values in the Temperley–Lieb planar algebra -/

/-- Value. Capping the two ends of an arc closes a loop, worth `δ`. -/
theorem cap_zero_besides :
    cap (temperleyLieb δ) (s := false) (n := 1) (some 0) (Finsupp.single besides 1) =
      Finsupp.single Diagram.arcUp (δ : ℂ) := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (false, 1))
    δ _ (fun _ => besides) (D := Diagram.arcUp) (k := 1) ?_).trans (by rw [pow_one])
  decide +kernel

/-- Value. Capping the ends of two different arcs joins them into one arc. -/
theorem cap_one_besides :
    cap (temperleyLieb δ) (s := false) (n := 1) (some 1) (Finsupp.single besides 1) =
      Finsupp.single Diagram.arcUp 1 := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (false, 1))
    δ _ (fun _ => besides) (D := Diagram.arcUp) (k := 0) ?_).trans (by rw [pow_zero])
  decide +kernel

/-- Value. Capping the last point and the first one of (0 3)(1 2) closes a loop around the inner
arc. -/
theorem cap_none_nested :
    cap (temperleyLieb δ) (s := false) (n := 1) none (Finsupp.single nested 1) =
      Finsupp.single Diagram.arcUp (δ : ℂ) := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (true, 1))
    δ _ (fun _ => nested) (D := Diagram.arcUp) (k := 1) ?_).trans (by rw [pow_one])
  decide +kernel

/-- Value. Capping the last point and the first one of (0 1)(2 5)(3 4) joins the points `1` and `2`,
which become the first two ones. -/
theorem cap_none_lopsided :
    cap (temperleyLieb δ) (s := false) (n := 2) none (Finsupp.single lopsided 1) =
      Finsupp.single besides 1 := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 3) : Colour)) (Y := (true, 2))
    δ _ (fun _ => lopsided) (D := besides) (k := 0) ?_).trans (by rw [pow_zero])
  decide +kernel

/-- Value. The marked points are counted from the left: capping the first two points of
(0 1)(2 5)(3 4) closes a loop. -/
theorem cap_zero_lopsided :
    cap (temperleyLieb δ) (s := false) (n := 2) (some 0) (Finsupp.single lopsided 1) =
      Finsupp.single nested (δ : ℂ) := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 3) : Colour)) (Y := (false, 2))
    δ _ (fun _ => lopsided) (D := nested) (k := 1) ?_).trans (by rw [pow_one])
  decide +kernel

/-- Value. An arc added behind the first point of an arc lies inside it, and an arc added before the
first point lies beside it. -/
theorem cup_arc :
    cup (temperleyLieb δ) (s := false) (n := 1) 1 (by decide) (Finsupp.single Diagram.arcUp 1) =
        Finsupp.single nested 1 ∧
      cup (temperleyLieb δ) (s := false) (n := 1) 0 (by decide) (Finsupp.single Diagram.arcUp 1) =
        Finsupp.single besides 1 := by
  constructor
  · refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 1) : Colour))
      (Y := (false, 2)) δ _ (fun _ => Diagram.arcUp) (D := nested) (k := 0) ?_).trans
      (by rw [pow_zero])
    decide +kernel
  · refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 1) : Colour))
      (Y := (false, 2)) δ _ (fun _ => Diagram.arcUp) (D := besides) (k := 0) ?_).trans
      (by rw [pow_zero])
    decide +kernel

/-- Value. The place of a new arc is counted from the left: an arc added behind the first three
points of (0 1)(2 3) lies inside the second arc. -/
theorem cup_three :
    cup (temperleyLieb δ) (s := false) (n := 2) 3 (by decide) (Finsupp.single besides 1) =
      Finsupp.single lopsided 1 := by
  refine (temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 2) : Colour)) (Y := (false, 3))
    δ _ (fun _ => besides) (D := lopsided) (k := 0) ?_).trans (by rw [pow_zero])
  decide +kernel

/-- Two pairings as the contents of the two discs of an insertion. -/
def contents (s : Bool) {n m : ℕ} (p : ℕ) (x : Diagram 0 (2 * n)) (y : Diagram 0 (2 * m)) :
    ∀ i, Diagram 0 (2 * (insertColour s n m p i).2)
  | false => x
  | true => y

/-- The insertion of a pairing into another one, from its computed pairing. -/
theorem insert_single {s : Bool} {n m p : ℕ} (hp : p ≤ 2 * n) (x : Diagram 0 (2 * n))
    (y : Diagram 0 (2 * m)) (D : Diagram 0 (2 * (n + m)))
    (h : stackDiagrams (contents s p x y) 0 (insertTangle s n m p hp).word _
      (insertTangle s n m p hp).valid (Diagram.id 0, 0) = (D, 0)) :
    insert (temperleyLieb δ) p hp (Finsupp.single x 1 : TemperleyLiebSpace (s, n))
      (Finsupp.single y 1 : TemperleyLiebSpace (shade s p, m)) = Finsupp.single D 1 := by
  refine Eq.trans (congrArg ((temperleyLieb δ).act (insertTangle s n m p hp)) (funext fun i => ?_))
    ((temperleyLieb_act_single_eq δ _ (contents s p x y) h).trans (by rw [pow_zero]))
  cases i <;> rfl

/-- Value. Inserting (0 3)(1 2) into an arc, behind both of its points, gives (0 1)(2 5)(3 4). -/
theorem insert_two :
    insert (temperleyLieb δ) 2 (by decide)
      (Finsupp.single Diagram.arcUp 1 : TemperleyLiebSpace (false, 1))
      (Finsupp.single nested 1 : TemperleyLiebSpace (false, 2)) = Finsupp.single lopsided 1 := by
  refine insert_single δ _ _ _ _ ?_
  decide +kernel

/-- Value. Inserting an arc into an arc, between its two points, gives two nested arcs; the inner
arc has its distinguished interval in a region of the other shading. -/
theorem insert_one :
    insert (temperleyLieb δ) 1 (by decide)
      (Finsupp.single Diagram.arcUp 1 : TemperleyLiebSpace (false, 1))
      (Finsupp.single Diagram.arcUp 1 : TemperleyLiebSpace (true, 1)) =
        Finsupp.single nested 1 := by
  refine insert_single δ _ _ _ _ ?_
  decide +kernel

/-- Non-example. Capping at other points gives another element: at the points `0`, `1` the two
adjacent arcs close a loop, at the points `1`, `2` they do not. -/
theorem cap_ne :
    cap (temperleyLieb 2) (s := false) (n := 1) (some 0) (Finsupp.single besides 1) ≠
      cap (temperleyLieb 2) (s := false) (n := 1) (some 1) (Finsupp.single besides 1) := by
  rw [cap_zero_besides, cap_one_besides]
  intro h
  have h' := DFunLike.congr_fun h Diagram.arcUp
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at h'
  norm_num at h'

/-! ### Relations in any planar algebra -/

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {s : Bool} {n m p : ℕ}

/-- The tangle of one disc, named by a pair, whose strands all go straight up. -/
def straight (s : Bool) (n : ℕ) :
    Picture (fun _ : (_ : Unit) × Unit => ((s, n) : Colour)) (s, n) :=
  (Picture.one (s, n)).relabel ⟨fun _ => (), fun _ => ⟨(), ()⟩, fun _ => rfl, fun _ => rfl⟩

theorem act_straight (h : IsPlanarAlgebra O) (x : P (s, n)) :
    O.act (straight s n) (fun _ => x) = x :=
  (h.act_relabel (Picture.one (s, n)) _ fun _ => x).trans (h.act_one _)

/-- Property. An arc that is added and then capped is a closed loop. -/
theorem cap_cup (h : IsPlanarAlgebra O) {d : ℂ} (hd : HasLoopValue O d) (hp : p ≤ 2 * n)
    (x : P (s, n)) : cap O (some ⟨p, Nat.lt_succ_of_le hp⟩) (cup O p hp x) = d • x := by
  refine (h.act_glue (capTangle s n (some ⟨p, Nat.lt_succ_of_le hp⟩)) (fun _ => cupTangle s n p hp)
    fun _ => x).symm.trans ?_
  refine (hd (straight s n) _ [Slice.disc 0 ⟨(), ()⟩] [] p ?_ rfl _).trans
    (congrArg (d • ·) (act_straight h x))
  simp [Picture.glue, glueWord, capTangle, cupTangle, Slice.shift, Slice.map, Slice.setPos,
    Slice.pos]

/-- Property. An arc that is added and then capped at one of its ends straightens, on either
side. -/
theorem cap_cup_zigzag (h : IsPlanarAlgebra O) (hp : p + 1 ≤ 2 * n) (x : P (s, n)) :
    cap O (some ⟨p + 1, Nat.lt_succ_of_le hp⟩) (cup O p (Nat.le_of_succ_le hp) x) = x ∧
      cap O (some ⟨p, Nat.lt_succ_of_lt hp⟩) (cup O (p + 1) hp x) = x := by
  constructor
  · refine (h.act_glue (capTangle s n (some ⟨p + 1, _⟩)) (fun _ => cupTangle s n p _)
      fun _ => x).symm.trans ((h.isotopic (T' := straight s n) ?_ _).trans (act_straight h x))
    refine Relation.EqvGen.rel _ _ ⟨[Slice.disc 0 ⟨(), ()⟩], [], [Slice.min p, Slice.max (p + 1)],
      [], ?_, rfl, Or.inl ⟨⟨p, Or.inl rfl⟩, rfl⟩⟩
    simp [Picture.glue, glueWord, capTangle, cupTangle, Slice.shift, Slice.map, Slice.setPos,
      Slice.pos]
  · refine (h.act_glue (capTangle s n (some ⟨p, _⟩)) (fun _ => cupTangle s n (p + 1) hp)
      fun _ => x).symm.trans ((h.isotopic (T' := straight s n) ?_ _).trans (act_straight h x))
    refine Relation.EqvGen.rel _ _ ⟨[Slice.disc 0 ⟨(), ()⟩], [], [Slice.min (p + 1), Slice.max p],
      [], ?_, rfl, Or.inl ⟨⟨p, Or.inr rfl⟩, rfl⟩⟩
    simp [Picture.glue, glueWord, capTangle, cupTangle, Slice.shift, Slice.map, Slice.setPos,
      Slice.pos]

/-- Property. In the Temperley–Lieb planar algebra adding an arc is inserting the diagram of one
arc. -/
theorem cup_eq_insert (hp : p ≤ 2 * n) (x : TemperleyLiebSpace (s, n)) :
    cup (temperleyLieb δ) p hp x = insert (temperleyLieb δ) p hp x
      (Finsupp.single Diagram.arcUp 1 : TemperleyLiebSpace (shade s p, 1)) :=
  rfl

end ElementaryOperationsSanity

end ShadedPlanar

end Published3

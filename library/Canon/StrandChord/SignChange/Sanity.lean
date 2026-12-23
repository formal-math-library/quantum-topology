/-
Tests for the sign-change operations on chord diagrams on `p` lines.
-/
import Canon.StrandChord.SignChange
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.BraidWeight

/-!
# Tests for the sign-change operations `S_i`

* The formula: `S_i` sends the class of a diagram `D` with `k` end points on the line `i` to
  `(-1) ^ k` times the class of the diagram in which the end point at the height `h` of the line
  `i` is moved to the height `k - 1 - h` (`signChange_cls`).  A diagram without end points on
  the line `i` is fixed.
* `S_i` is the gluing map of the library for the gluing that turns exactly the line `i` upside
  down (`signChange_eq_glue`); the properties below come from the rules for gluing.
* Examples: a chord joining two lines changes sign under the operation of either line; a chord
  with both ends on the line is fixed; on one line two crossing chords below a third chord go to
  two crossing chords above it; on three lines the operation of the middle line exchanges the
  two products of the chords joining it to the other lines.
* `S_i` is not the identity, not even up to sign, and it is not multiplicative.
* Properties: `S_i` fixes the unit, keeps the degree, is its own inverse, and the operations of
  two lines commute.  It is multiplicative when one factor has no end point on the line `i`,
  and it reverses a product of two diagrams that share no other line; on one line it reverses
  every product.
-/

namespace StrandChord

namespace SignChangeSanity

open Diagram

/-- The class in `A(p)` of a chord diagram on the `p` lines. -/
noncomputable abbrev cls (R : Type*) [CommRing R] {p : ℕ} (D : Diagram (Fin p)) :
    LinesAlgebra R p :=
  ChordAlgebra.of R (Fin p) D

/-- The diagram `D` with the line `i` reversed: the end point at the height `h` of the line `i`
is moved to the height `k - 1 - h`, where `k` is the number of end points of `D` on that line;
the other end points, and the chords as pairs of end points, stay. -/
def reverseLine {p : ℕ} (D : Diagram (Fin p)) (i : Fin p) : Diagram (Fin p) :=
  ofRaw (D.chords.image (Sym2.map fun z => if z.1 = i then (z.1, D.count i - 1 - z.2) else z))

/-- Every line is the only piece of itself: different lines are different pieces. -/
theorem injective_self (p : ℕ) : Function.Injective (fun s : Fin p => (s, 0)) :=
  fun _ _ h => (Prod.mk.inj h).1

/-- The operation `S_i` is the gluing map `ChordAlgebra.glue` for the gluing in which every line
is the only piece of itself and exactly the line `i` is turned upside down. -/
theorem signChange_eq_glue (R : Type*) [CommRing R] (p : ℕ) (i : Fin p) :
    signChange R p i = ChordAlgebra.glue R (fun s => (s, 0)) (fun s => decide (s = i)) :=
  ChordAlgebra.liftLinear_turnLine R i

/-! ### The formula on diagrams -/

/-- The operation `S_i` on the class of a diagram `D`: the class of `D` with the line `i`
reversed, times `-1` to the number of end points of `D` on the line `i`. -/
theorem signChange_cls (R : Type*) [CommRing R] {p : ℕ} (i : Fin p) (D : Diagram (Fin p)) :
    signChange R p i (cls R D) = (-1 : ℤ) ^ D.count i • cls R (reverseLine D i) := by
  rw [signChange, ChordAlgebra.liftLinear_of]
  rfl

/-- A diagram without end points on the line `i` is its own reversal at `i`. -/
theorem reverseLine_of_count_eq_zero {p : ℕ} {D : Diagram (Fin p)} {i : Fin p}
    (h : D.count i = 0) : reverseLine D i = D := by
  unfold reverseLine
  rw [Raw.image_map_eq_self, ofRaw_chords]
  intro x hx
  have hxi : x.1 ≠ i := by
    intro hxi
    have h1 : x.2 < D.count i := (D.mem_points_iff i x.2).mp (hxi ▸ hx)
    omega
  exact if_neg hxi

/-- The operation `S_i` fixes the class of a diagram without end points on the line `i`. -/
theorem signChange_cls_of_count_eq_zero (R : Type*) [CommRing R] {p : ℕ} {i : Fin p}
    {D : Diagram (Fin p)} (h : D.count i = 0) : signChange R p i (cls R D) = cls R D := by
  rw [signChange_cls, h, pow_zero, one_smul, reverseLine_of_count_eq_zero h]

/-! ### Examples -/

/-- On two lines, the chord joining them has one end point on the line `0`, alone on that line:
the operation of the line `0` changes the sign of its class. -/
theorem signChange_chord_zero_one :
    signChange ℚ 2 0 (cls ℚ (chord 0 1)) = -cls ℚ (chord 0 1) := by
  rw [signChange_cls, show (chord (0 : Fin 2) 1).count 0 = 1 by decide,
    show reverseLine (chord (0 : Fin 2) 1) 0 = chord 0 1 by decide, pow_one, neg_smul, one_smul]

/-- The same chord under the operation of the line `1`. -/
theorem signChange_one_chord_zero_one :
    signChange ℚ 2 1 (cls ℚ (chord 0 1)) = -cls ℚ (chord 0 1) := by
  rw [signChange_cls, show (chord (0 : Fin 2) 1).count 1 = 1 by decide,
    show reverseLine (chord (0 : Fin 2) 1) 1 = chord 0 1 by decide, pow_one, neg_smul, one_smul]

/-- A chord with both end points on the line `0` is fixed by the operation of that line: the
two signs cancel and the reversed diagram is the same diagram. -/
theorem signChange_chord_self :
    signChange ℚ 2 0 (cls ℚ (chord 0 0)) = cls ℚ (chord 0 0) := by
  rw [signChange_cls, show (chord (0 : Fin 2) 0).count 0 = 2 by decide,
    show reverseLine (chord (0 : Fin 2) 0) 0 = chord 0 0 by decide]
  norm_num

/-- A chord on the line `0` is fixed by the operation of the line `1`, on which it has no end
point. -/
theorem signChange_one_chord_self :
    signChange ℚ 2 1 (cls ℚ (chord 0 0)) = cls ℚ (chord 0 0) :=
  signChange_cls_of_count_eq_zero ℚ (by decide)

/-- A diagram of three chords on one line: two crossing chords below a third chord. -/
def crossedBelow : Diagram (Fin 1) :=
  ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3)), s((0, 4), (0, 5))}

/-- A diagram of three chords on one line: two crossing chords above a third chord. -/
def crossedAbove : Diagram (Fin 1) :=
  ofRaw {s((0, 0), (0, 1)), s((0, 2), (0, 4)), s((0, 3), (0, 5))}

/-- On one line, two crossing chords below a third chord: three chords, six end points, and the
reversed diagram is a different diagram, with the third chord below the crossing chords. -/
theorem signChange_crossedBelow :
    signChange ℚ 1 0 (cls ℚ crossedBelow) = cls ℚ crossedAbove ∧
      crossedBelow ≠ crossedAbove := by
  refine ⟨?_, by decide⟩
  rw [signChange_cls, show crossedBelow.count 0 = 6 by decide,
    show reverseLine crossedBelow 0 = crossedAbove by decide]
  norm_num

/-- On three lines, the chord joining the lines `0` and `1` on top of the chord joining the
lines `1` and `2`: the operation of the line `1` gives the two chords in the other order, with
the sign `(-1) ^ 2`. -/
theorem signChange_chord_mul_chord :
    signChange ℚ 3 1 (cls ℚ (chord 0 1) * cls ℚ (chord 1 2)) =
      cls ℚ (chord 1 2) * cls ℚ (chord 0 1) := by
  rw [← map_mul, ← map_mul, signChange_cls,
    show (chord 0 1 * chord 1 2 : Diagram (Fin 3)).count 1 = 2 by decide,
    show reverseLine (chord 0 1 * chord 1 2 : Diagram (Fin 3)) 1 = chord 1 2 * chord 0 1 by decide]
  norm_num

/-- The same product under the operation of the line `0`, on which it has one end point: only
the sign changes. -/
theorem signChange_zero_chord_mul_chord :
    signChange ℚ 3 0 (cls ℚ (chord 1 2) * cls ℚ (chord 0 1)) =
      -(cls ℚ (chord 1 2) * cls ℚ (chord 0 1)) := by
  rw [← map_mul, signChange_cls,
    show (chord 1 2 * chord 0 1 : Diagram (Fin 3)).count 0 = 1 by decide,
    show reverseLine (chord 1 2 * chord 0 1 : Diagram (Fin 3)) 0 = chord 1 2 * chord 0 1 by decide,
    pow_one, neg_smul, one_smul]

/-! ### The operation is not the identity and not multiplicative -/

/-- On three lines the two products of the chord joining the lines `0`, `1` and the chord
joining the lines `1`, `2` are different elements of the algebra, and neither is minus the
other: a weight system takes the values `1` and `0` on them. -/
theorem chord_mul_chord_ne :
    cls ℚ (chord (1 : Fin 3) 2) * cls ℚ (chord 0 1) ≠
        cls ℚ (chord 0 1) * cls ℚ (chord 1 2) ∧
      cls ℚ (chord (1 : Fin 3) 2) * cls ℚ (chord 0 1) ≠
        -(cls ℚ (chord 0 1) * cls ℚ (chord 1 2)) := by
  have h0 : ChordAlgebra.braidFunctional ℚ
      (cls ℚ (chord (1 : Fin 3) 2) * cls ℚ (chord 0 1)) = 0 := by
    rw [← map_mul, ChordAlgebra.braidFunctional_of,
      show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide, Int.cast_zero]
  have h1 : ChordAlgebra.braidFunctional ℚ
      (cls ℚ (chord (0 : Fin 3) 1) * cls ℚ (chord 1 2)) = 1 := by
    rw [← map_mul, ChordAlgebra.braidFunctional_of,
      show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide, Int.cast_one]
  constructor
  · intro h
    have h2 := congrArg (ChordAlgebra.braidFunctional ℚ) h
    rw [h0, h1] at h2
    norm_num at h2
  · intro h
    have h2 := congrArg (ChordAlgebra.braidFunctional ℚ) h
    rw [h0, map_neg, h1] at h2
    norm_num at h2

/-- The operation of the middle one of three lines is not the identity, and not minus the
identity: it moves the product of the two chords that meet this line to another element. -/
theorem signChange_ne_self :
    signChange ℚ 3 1 (cls ℚ (chord 0 1) * cls ℚ (chord 1 2)) ≠
        cls ℚ (chord 0 1) * cls ℚ (chord 1 2) ∧
      signChange ℚ 3 1 (cls ℚ (chord 0 1) * cls ℚ (chord 1 2)) ≠
        -(cls ℚ (chord 0 1) * cls ℚ (chord 1 2)) := by
  rw [signChange_chord_mul_chord]
  exact chord_mul_chord_ne

/-- The operation is not multiplicative: each of the two chords changes sign, so the product of
their images is their product, and the image of the product is the product in the other
order. -/
theorem signChange_mul_ne :
    signChange ℚ 3 1 (cls ℚ (chord 0 1) * cls ℚ (chord 1 2)) ≠
      signChange ℚ 3 1 (cls ℚ (chord 0 1)) * signChange ℚ 3 1 (cls ℚ (chord 1 2)) := by
  have h1 : signChange ℚ 3 1 (cls ℚ (chord 0 1)) = -cls ℚ (chord 0 1) := by
    rw [signChange_cls, show (chord (0 : Fin 3) 1).count 1 = 1 by decide,
      show reverseLine (chord (0 : Fin 3) 1) 1 = chord 0 1 by decide, pow_one, neg_smul,
      one_smul]
  have h2 : signChange ℚ 3 1 (cls ℚ (chord 1 2)) = -cls ℚ (chord 1 2) := by
    rw [signChange_cls, show (chord (1 : Fin 3) 2).count 1 = 1 by decide,
      show reverseLine (chord (1 : Fin 3) 2) 1 = chord 1 2 by decide, pow_one, neg_smul,
      one_smul]
  rw [signChange_chord_mul_chord, h1, h2, neg_mul_neg]
  exact chord_mul_chord_ne.1

/-! ### Properties -/

section Properties

variable (R : Type*) [CommRing R] (p : ℕ)

/-- The operation fixes the unit, the class of the diagram without chords. -/
theorem signChange_one (i : Fin p) : signChange R p i 1 = 1 := by
  rw [signChange_eq_glue]
  exact ChordAlgebra.glue_one (injective_self p) _

/-- The operation keeps the degree: it maps the span of the classes of the diagrams with `n`
chords to itself. -/
theorem signChange_mem_degreePart (i : Fin p) (n : ℕ) {x : LinesAlgebra R p}
    (hx : x ∈ ChordAlgebra.degreePart R (Fin p) n) :
    signChange R p i x ∈ ChordAlgebra.degreePart R (Fin p) n := by
  rw [signChange_eq_glue]
  exact ChordAlgebra.glue_mem_degreePart R _ _ n x hx

/-- The operation is its own inverse: reversing a line twice gives back the diagram, and the
two signs cancel. -/
theorem signChange_signChange (i : Fin p) (x : LinesAlgebra R p) :
    signChange R p i (signChange R p i x) = x := by
  rw [signChange_eq_glue, ChordAlgebra.glue_glue R (injective_self p) (injective_self p) _ _
    (q := fun s => (s, 0)) (injective_self p) (t := fun _ => false) (fun _ => rfl)
    (fun a b _ h => absurd h (lt_irrefl _)) (fun a => (Bool.xor_self _).symm)]
  exact ChordAlgebra.glue_self R (fun _ => 0) x

/-- The operation is a linear bijection of the algebra. -/
theorem signChange_bijective (i : Fin p) : Function.Bijective (signChange R p i) :=
  Function.Involutive.bijective (signChange_signChange R p i)

/-- The operations of two lines commute. -/
theorem signChange_comm (i j : Fin p) (x : LinesAlgebra R p) :
    signChange R p i (signChange R p j x) = signChange R p j (signChange R p i x) := by
  have key : ∀ a b : Fin p, ∀ y : LinesAlgebra R p,
      signChange R p a (signChange R p b y) =
        ChordAlgebra.glue R (fun s : Fin p => (s, 0))
          (fun s => xor (decide (s = a)) (decide (s = b))) y := fun a b y => by
    rw [signChange_eq_glue, signChange_eq_glue]
    exact ChordAlgebra.glue_glue R (injective_self p) (injective_self p) _ _ (injective_self p)
      (fun _ => rfl) (fun _ _ _ h => absurd h (lt_irrefl _)) (fun _ => Bool.xor_comm _ _) y
  have hr : (fun s : Fin p => xor (decide (s = i)) (decide (s = j))) =
      fun s => xor (decide (s = j)) (decide (s = i)) := funext fun s => Bool.xor_comm _ _
  rw [key i j, key j i, hr]

/-- The operation is multiplicative on the classes of two diagrams when the second one has no
end point on the line `i`. -/
theorem signChange_mul_of_count_eq_zero (i : Fin p) (D : Diagram (Fin p)) {E : Diagram (Fin p)}
    (hE : E.count i = 0) :
    signChange R p i (cls R D * cls R E) =
      signChange R p i (cls R D) * signChange R p i (cls R E) := by
  rw [signChange_eq_glue]
  exact ChordAlgebra.glue_of_mul_of_of_below (injective_self p) _ fun a b _ hb hab => by
    have hab' : a = b := hab
    refine Or.inr ⟨hab', ?_⟩
    have hai : a ≠ i := by
      rintro rfl
      exact hb (hab' ▸ hE)
    simpa using hai

/-- The operation reverses the product of the classes of two diagrams when the line `i` is the
only line on which both have end points. -/
theorem signChange_mul_of_forall_eq (i : Fin p) {D E : Diagram (Fin p)}
    (h : ∀ a, D.count a ≠ 0 → E.count a ≠ 0 → a = i) :
    signChange R p i (cls R D * cls R E) =
      signChange R p i (cls R E) * signChange R p i (cls R D) := by
  rw [signChange_eq_glue]
  exact ChordAlgebra.glue_of_mul_of_of_above (injective_self p) _ fun a b ha hb hab => by
    have hab' : a = b := hab
    refine Or.inr ⟨hab', ?_⟩
    have hai : a = i := h a ha (hab' ▸ hb)
    simpa using hai

/-- On one line the operation reverses every product: it is an anti-automorphism of `A(1)`. -/
theorem signChange_mul_one_line (x y : LinesAlgebra R 1) :
    signChange R 1 0 (x * y) = signChange R 1 0 y * signChange R 1 0 x := by
  rw [signChange_eq_glue]
  exact ChordAlgebra.glue_mul_of_last_turned (injective_self 1) (S := Set.univ)
    (fun b _ => ⟨by simp [Subsingleton.elim b 0],
      fun a hab => absurd (Subsingleton.elim a b) hab⟩)
    x (ChordAlgebra.mem_supportedOn_univ y)

end Properties

end SignChangeSanity

end StrandChord

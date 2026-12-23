import Canon.TemperleyLieb.Linearization

/-!
# Tests for the linearization functor

A flat tangle is given by its cups and caps, read from top to bottom. The tests compute the
circle removal on the vertical strands, the two arcs, the circle, the turn-back, a zigzag, two
circles side by side and two nested circles, a circle on either side of two strands and between
them, and a cup on either side of two strands; they show that the circle removal of a stack
stacks the circle-free diagrams and adds the loops that close. The functor `lin` is the identity
on objects, sends a tangle without circles to its crossingless diagram and the circle to
`q + q⁻¹` times the identity of `0`: not to the identity, and not to `q - q⁻¹` times it. Two
circles, nested or side by side, go to `q² + 2 + q⁻²` times the identity, and at `q = 1` a tangle
with `i` circles counts `2 ^ i`. No tangle goes to zero, so the functor is not full.
-/

namespace TemperleyLiebB.LinSanity

open CategoryTheory TemperleyLiebB PlanarAlgebraB

open scoped LaurentPolynomial

/-- The natural number `n` as an object of the Temperley–Lieb category of flat tangles. -/
abbrev obj (n : ℕ) : flatTangleCat :=
  n

/-- The flat tangle from `n` to `m` of a list of cups and caps that fits between `2 m` upper and
`2 n` lower end points. -/
def ofSlices {n m : ℕ} (w : List (Slice NoLabel)) (h : Valid false (2 * m) w (2 * n)) :
    obj n ⟶ obj m :=
  TangleB.ofWord w h

/-- The arc with both ends on the upper line, a flat tangle from `0` to `1`. -/
def upperArc : obj 0 ⟶ obj 1 :=
  ofSlices [Slice.cup 0] (by decide)

/-- The arc with both ends on the lower line, a flat tangle from `1` to `0`. -/
def lowerArc : obj 1 ⟶ obj 0 :=
  ofSlices [Slice.cap 0] (by decide)

/-- The circle, a flat tangle without end points. -/
def circle : obj 0 ⟶ obj 0 :=
  ofSlices [Slice.cap 0, Slice.cup 0] (by decide)

/-- Two circles, one inside the other. -/
def nestedCircles : obj 0 ⟶ obj 0 :=
  ofSlices [Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0] (by decide)

/-! ### The circle removal -/

/-- The vertical strands have no circle, and their diagram is the identity diagram. -/
theorem removeCircles_id (n : ℕ) : lin.removeCircles (𝟙 (obj n)) = (Diagram.id (2 * n), 0) :=
  rfl

/-- The upper arc has no circle, and its diagram joins the two top points. -/
theorem removeCircles_upperArc : lin.removeCircles upperArc = (Diagram.rainbowCup 1, 0) := by
  decide

/-- The lower arc has no circle, and its diagram joins the two bottom points. -/
theorem removeCircles_lowerArc : lin.removeCircles lowerArc = (Diagram.rainbowCap 1, 0) := by
  decide

/-- The circle has one circle, and the empty diagram is left. -/
theorem removeCircles_circle : lin.removeCircles circle = (Diagram.id (2 * 0), 1) := by
  decide

/-- The turn-back, the upper arc stacked on the lower arc, has no circle; its diagram joins the
two bottom points and the two top points. -/
theorem removeCircles_turnBack :
    lin.removeCircles (lowerArc ≫ upperArc) = (Diagram.cupCap 0 one_lt_two, 0) := by
  decide

/-- A zigzag is straightened: it has no circle, and its diagram is the identity diagram. -/
theorem removeCircles_zigzag :
    lin.removeCircles (ofSlices (n := 1) (m := 1) [Slice.cap 0, Slice.cup 1] (by decide)) =
      (Diagram.id (2 * 1), 0) := by
  decide

/-- Two nested circles are two circles. -/
theorem removeCircles_nestedCircles :
    lin.removeCircles nestedCircles = (Diagram.id (2 * 0), 2) := by
  decide

/-- Two circles side by side, two caps above two cups, are two circles. -/
theorem removeCircles_two_circles :
    lin.removeCircles (ofSlices (n := 0) (m := 0)
      [Slice.cap 0, Slice.cap 2, Slice.cup 2, Slice.cup 0] (by decide)) =
      (Diagram.id (2 * 0), 2) := by
  decide

/-- A circle on the left of two strands: one circle, and the two strands are left. -/
theorem removeCircles_circle_left :
    lin.removeCircles (ofSlices (n := 1) (m := 1) [Slice.cap 0, Slice.cup 0] (by decide)) =
      (Diagram.id (2 * 1), 1) := by
  decide

/-- A circle between two strands: one circle, and the two strands are left. -/
theorem removeCircles_circle_between :
    lin.removeCircles (ofSlices (n := 1) (m := 1) [Slice.cap 1, Slice.cup 1] (by decide)) =
      (Diagram.id (2 * 1), 1) := by
  decide

/-- A circle on the right of two strands: one circle, and the two strands are left. -/
theorem removeCircles_circle_right :
    lin.removeCircles (ofSlices (n := 1) (m := 1) [Slice.cap 2, Slice.cup 2] (by decide)) =
      (Diagram.id (2 * 1), 1) := by
  decide

/-- An arc on the left of two strands, both ends on the upper line: no circle, and the diagram
joins the first two top points. -/
theorem removeCircles_cup_left :
    lin.removeCircles (ofSlices (n := 1) (m := 2) [Slice.cup 0] (by decide)) =
      ((Diagram.rainbowCup 1).tensor (Diagram.id 2), 0) := by
  decide

/-- An arc on the right of two strands, both ends on the upper line: no circle, and the diagram
joins the last two top points. -/
theorem removeCircles_cup_right :
    lin.removeCircles (ofSlices (n := 1) (m := 2) [Slice.cup 2] (by decide)) =
      ((Diagram.id 2).tensor (Diagram.rainbowCup 1), 0) := by
  decide

/-- The circle removal of a stack: the circle-free diagrams are stacked, and the circles are
those of the two tangles together with the loops that the stacking closes. -/
theorem removeCircles_comp {n m p : ℕ} (a : obj n ⟶ obj m) (b : obj m ⟶ obj p) :
    lin.removeCircles (a ≫ b) =
      ((lin.removeCircles a).1.comp (lin.removeCircles b).1,
        (lin.removeCircles a).2 + (lin.removeCircles b).2 +
          (lin.removeCircles a).1.loops (lin.removeCircles b).1) :=
  lin.removeCircles_comp b a

/-- The lower arc stacked on the upper arc closes one loop: it is the circle. -/
theorem removeCircles_upperArc_comp_lowerArc :
    lin.removeCircles (upperArc ≫ lowerArc) = (Diagram.id (2 * 0), 1) := by
  decide

/-! ### The functor -/

/-- The functor is the identity on objects. -/
theorem lin_obj (n : ℕ) : lin.obj (obj n) = LTL.obj n :=
  rfl

/-- The image of a flat tangle is its circle-free diagram with the coefficient `(q + q⁻¹) ^ i`,
where `i` is the number of its circles. -/
theorem lin_map_eq_single {n m : ℕ} (a : obj n ⟶ obj m) :
    lin.map a =
      (Finsupp.single (lin.removeCircles a).1
        ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (lin.removeCircles a).2) :
        Diagram (2 * n) (2 * m) →₀ ℤ[T;T⁻¹]) := by
  show (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (lin.removeCircles a).2 •
    (Finsupp.single (lin.removeCircles a).1 1 : Diagram (2 * n) (2 * m) →₀ ℤ[T;T⁻¹]) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A flat tangle without circles goes to its crossingless diagram. -/
theorem lin_map_of_circles_eq_zero {n m : ℕ} (a : obj n ⟶ obj m)
    (h : (lin.removeCircles a).2 = 0) : lin.map a = LTL.basis n m (lin.removeCircles a).1 := by
  rw [lin_map_eq_single, h, pow_zero]
  rfl

/-- The upper arc goes to the diagram that joins the two top points. -/
theorem lin_map_upperArc : lin.map upperArc = LTL.basis 0 1 (Diagram.rainbowCup 1) := by
  rw [lin_map_of_circles_eq_zero upperArc (congrArg Prod.snd removeCircles_upperArc),
    removeCircles_upperArc]

/-- The lower arc goes to the diagram that joins the two bottom points. -/
theorem lin_map_lowerArc : lin.map lowerArc = LTL.basis 1 0 (Diagram.rainbowCap 1) := by
  rw [lin_map_of_circles_eq_zero lowerArc (congrArg Prod.snd removeCircles_lowerArc),
    removeCircles_lowerArc]

/-- The circle goes to `q + q⁻¹` times the identity of `0`. -/
theorem lin_map_circle :
    lin.map circle =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • 𝟙 (LTL.obj 0) := by
  have h := removeCircles_circle
  show (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (lin.removeCircles circle).2 •
    (Finsupp.single (lin.removeCircles circle).1 1 : Diagram (2 * 0) (2 * 0) →₀ ℤ[T;T⁻¹]) = _
  rw [h, pow_one]
  rfl

/-- The images of the upper arc and of the lower arc compose to `q + q⁻¹` times the identity of
`0`: the circle that the stack closes is counted. -/
theorem lin_map_upperArc_comp_lin_map_lowerArc :
    lin.map upperArc ≫ lin.map lowerArc =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • 𝟙 (LTL.obj 0) := by
  rw [← lin.map_comp]
  exact lin_map_circle

/-- The value of `q + q⁻¹` at `q = 1` is `2`. -/
theorem eval_loopValue :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = 2 := by
  rw [map_add, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
  simp

/-- The multiples of the identity of `0` in the linear Temperley–Lieb category by two Laurent
polynomials agree only if the polynomials do. -/
theorem smul_id_injective :
    Function.Injective fun r : ℤ[T;T⁻¹] => r • 𝟙 (LTL.obj 0) := by
  intro r s h
  have h' := congrArg (fun f => (LTL.basis 0 0).repr f (Diagram.id (2 * 0))) h
  have hid : 𝟙 (LTL.obj 0) = LTL.basis 0 0 (Diagram.id (2 * 0)) := rfl
  simpa [hid] using h'

/-- The circle does not go to the identity of `0`: a circle is not worth `1`. -/
theorem lin_map_circle_ne_id : lin.map circle ≠ 𝟙 (LTL.obj 0) := by
  rw [lin_map_circle]
  intro h
  have h1 : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = 1 :=
    smul_id_injective (h.trans (one_smul _ _).symm)
  have h2 := eval_loopValue
  rw [h1, map_one] at h2
  omega

/-- The circle does not go to `q - q⁻¹` times the identity of `0`. -/
theorem lin_map_circle_ne_sub :
    lin.map circle ≠
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • 𝟙 (LTL.obj 0) := by
  rw [lin_map_circle]
  intro h
  have h1 : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := smul_id_injective h
  have h2 := eval_loopValue
  rw [h1, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T] at h2
  simp at h2

/-- Two nested circles go to `q² + 2 + q⁻²` times the identity of `0`. -/
theorem lin_map_nestedCircles :
    lin.map nestedCircles =
      (LaurentPolynomial.T 2 + 2 + LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • 𝟙 (LTL.obj 0) := by
  have h : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ 2 =
      LaurentPolynomial.T 2 + 2 + LaurentPolynomial.T (-2) := by
    have h1 : (LaurentPolynomial.T 1 * LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; rfl
    have h2 : (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T (-2) := by rw [← LaurentPolynomial.T_add]; rfl
    have h3 : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = 1 := by
      rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
    calc (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ 2
        = LaurentPolynomial.T 1 * LaurentPolynomial.T 1 +
            2 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) +
            LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) := by ring
      _ = _ := by rw [h1, h2, h3, mul_one]
  have h0 := removeCircles_nestedCircles
  show (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^
      (lin.removeCircles nestedCircles).2 •
    (Finsupp.single (lin.removeCircles nestedCircles).1 1 :
      Diagram (2 * 0) (2 * 0) →₀ ℤ[T;T⁻¹]) = _
  rw [h0, h]
  rfl

/-- At `q = 1` a flat tangle with `i` circles counts `2 ^ i`: the coefficient of its circle-free
diagram in its image takes the value `2 ^ i`. -/
theorem eval_repr_lin_map {n m : ℕ} (a : obj n ⟶ obj m) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
      ((LTL.basis n m).repr (lin.map a) (lin.removeCircles a).1) =
      2 ^ (lin.removeCircles a).2 := by
  have h : (LTL.basis n m).repr (lin.map a) (lin.removeCircles a).1 =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (lin.removeCircles a).2 :=
    (congrArg (fun f : Diagram (2 * n) (2 * m) →₀ ℤ[T;T⁻¹] => f (lin.removeCircles a).1)
      (lin_map_eq_single a)).trans Finsupp.single_eq_same
  exact (congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h).trans
    ((map_pow _ _ _).trans (congrArg (· ^ (lin.removeCircles a).2) eval_loopValue))

/-- The image of a flat tangle is not zero. -/
theorem lin_map_ne_zero {n m : ℕ} (a : obj n ⟶ obj m) : lin.map a ≠ 0 := by
  intro h
  have h' : (Finsupp.single (lin.removeCircles a).1
      ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (lin.removeCircles a).2) :
      Diagram (2 * n) (2 * m) →₀ ℤ[T;T⁻¹]) = 0 := (lin_map_eq_single a).symm.trans h
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
    (Finsupp.single_eq_zero.mp h')
  simp only [map_pow, eval_loopValue, map_zero] at h1
  exact (pow_ne_zero _ (two_ne_zero (α := ℤ))) h1

/-- The functor is not full: the zero endomorphism of `0` is not the image of a flat tangle. -/
theorem not_lin_full : ¬ lin.Full := by
  intro hfull
  obtain ⟨a, ha⟩ := hfull.map_surjective (X := obj 0) (Y := obj 0) 0
  exact lin_map_ne_zero a ha

end TemperleyLiebB.LinSanity

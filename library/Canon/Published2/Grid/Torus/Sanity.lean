/-
Tests for the circles and the dots of a toroidal grid diagram.
-/
import Canon.Lemmas.Links2.TorusArcs
import Canon.Published2.Grid.Torus
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for toroidal grid diagrams

* The gluing: `point n` identifies two points of the plane exactly when both their coordinates
  differ by multiples of `n`, so on the square `[0, n) × [0, n)` it is injective.
* The circles: the horizontal circle `j` is the image of the line of height `j`, the vertical
  circle `i` the image of the line at distance `i`; the circles of one family are disjoint and two
  circles of different families meet in one point.
* Examples: a point of the torus of grid number four, the circles and the dots of the grid diagrams
  of grid number two, and the dots of a column in a diagram of grid number three.
* Non-example: no dot lies on a circle, and no white dot is a black one.
-/

namespace Published2.ToroidalGrid.Sanity

open HeegaardFloer Real Set TorusArcs

/-- Example. On the torus of grid number four the point `(1, 2)` has the coordinates `i` and `-1`.
-/
theorem point_four : ((point 4 1 2).1 : ℂ) = Complex.I ∧ ((point 4 1 2).2 : ℂ) = -1 := by
  have h : ((2 * π * 1 / 4 : ℝ) : ℂ) = π / 2 := by push_cast; ring
  have h' : ((2 * π * 2 / 4 : ℝ) : ℂ) = π := by push_cast; ring
  simp only [point, AngleTorus.mk, Circle.coe_exp, Nat.cast_ofNat, h, h', Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I, and_self]

/-- Two points of the plane are glued exactly when both coordinates differ by multiples of `n`. -/
theorem point_eq_point_iff {n : ℕ} (hn : n ≠ 0) {x y x' y' : ℝ} :
    point n x y = point n x' y' ↔ (∃ k : ℤ, x = x' + k * n) ∧ ∃ l : ℤ, y = y' + l * n := by
  rw [← exp_eq_exp_iff hn, ← exp_eq_exp_iff hn]
  exact Prod.ext_iff

/-- Every point of the circle is the point of angle `2πx / n` for some `x`. -/
theorem exists_exp_eq {n : ℕ} (hn : n ≠ 0) (u : Circle) :
    ∃ x : ℝ, Circle.exp (2 * π * x / n) = u := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨(u : ℂ).arg * n / (2 * π), Eq.trans (congrArg _ ?_) (Circle.exp_arg u)⟩
  field_simp

/-- The horizontal circle `j` is the image of the horizontal line of height `j`. -/
theorem range_horizontal {n : ℕ} (j : Fin n) :
    range (horizontal n j) = range fun x => point n x j := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨x, rfl⟩ := exists_exp_eq j.pos.ne' u
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

/-- The vertical circle `i` is the image of the vertical line at distance `i`. -/
theorem range_vertical {n : ℕ} (i : Fin n) : range (vertical n i) = range (point n i) := by
  ext q
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨y, rfl⟩ := exists_exp_eq i.pos.ne' v
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩

/-- A horizontal and a vertical circle meet in one point, the image of the lattice point. -/
theorem horizontal_inter_vertical {n : ℕ} (i j : Fin n) :
    range (horizontal n j) ∩ range (vertical n i) = {point n i j} := by
  ext q
  constructor
  · rintro ⟨⟨u, rfl⟩, v, h⟩
    exact Prod.ext (congrArg Prod.fst h).symm rfl
  · rintro rfl
    exact ⟨⟨_, rfl⟩, _, rfl⟩

/-- The circles of one family are disjoint. -/
theorem disjoint_circles {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Disjoint (range (horizontal n i)) (range (horizontal n j)) ∧
      Disjoint (range (vertical n i)) (range (vertical n j)) := by
  simp only [Set.disjoint_left]
  constructor
  · rintro _ ⟨u, rfl⟩ ⟨v, h'⟩
    exact h (exp_injective n (congrArg Prod.snd h').symm)
  · rintro _ ⟨u, rfl⟩ ⟨v, h'⟩
    exact h (exp_injective n (congrArg Prod.fst h').symm)

/-- Example. The second horizontal circle of the grid number two is the circle `v = -1`, and the
second vertical one is the circle `u = -1`. -/
theorem circles_two (u : Circle) :
    horizontal 2 1 u = AngleTorus.mk u (-1) ∧ vertical 2 1 u = AngleTorus.mk (-1) u := by
  have h : Circle.exp (2 * π * (1 : Fin 2) / (2 : ℕ)) = -1 := Circle.ext (by simp [Circle.coe_exp])
  exact ⟨congrArg (AngleTorus.mk u) h, congrArg (AngleTorus.mk · u) h⟩

/-! ### The dots -/

/-- The middles of the two arcs between `1` and `-1` are `i` and `-i`. -/
theorem exp_middle_two (j : Fin 2) :
    (Circle.exp (2 * π * (j + 1 / 2) / (2 : ℕ)) : ℂ) = (-1) ^ (j : ℕ) * Complex.I := by
  have h : ((2 * π * (j + 1 / 2) / (2 : ℕ) : ℝ) : ℂ) * Complex.I =
      (j : ℕ) * (π * Complex.I) + π / 2 * Complex.I := by push_cast; ring
  rw [Circle.coe_exp, h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]

/-- Example. In a diagram of grid number two, of which there are two, the dots are the points
`(±i, ±i)`: the sign of the first coordinate is the column, that of the second one the row. -/
theorem dots_two (G : Grid.Diagram 2) (i : Fin 2) :
    ((whiteDot G i).1 : ℂ) = (-1) ^ (i : ℕ) * Complex.I ∧
      ((whiteDot G i).2 : ℂ) = (-1) ^ (G.O i : ℕ) * Complex.I ∧
      ((blackDot G i).1 : ℂ) = (-1) ^ (i : ℕ) * Complex.I ∧
      ((blackDot G i).2 : ℂ) = (-1) ^ (G.X i : ℕ) * Complex.I :=
  ⟨exp_middle_two i, exp_middle_two _, exp_middle_two i, exp_middle_two _⟩

/-- Example. In the diagram of grid number three whose `O`s lie one row above the diagonal and whose
`X`s lie one row below it, the dots of column `0` lie over the squares of the rows `1` and `2`. -/
theorem dots_three :
    let G : Grid.Diagram 3 := ⟨finRotate 3, (finRotate 3)⁻¹, by decide⟩
    (whiteDot G 0 = point 3 (1 / 2) (3 / 2) ∧ whiteDot G 0 ≠ point 3 (1 / 2) (5 / 2)) ∧
      blackDot G 0 = point 3 (1 / 2) (5 / 2) ∧ blackDot G 0 ≠ point 3 (1 / 2) (3 / 2) := by
  intro G
  have hO : whiteDot G 0 = point 3 (1 / 2) (3 / 2) := by
    rw [whiteDot, show G.O 0 = 1 from rfl]
    congr <;> norm_num
  have hX : blackDot G 0 = point 3 (1 / 2) (5 / 2) := by
    rw [blackDot, show G.X 0 = 2 from rfl]
    congr <;> norm_num
  have hne : point 3 (1 / 2) (3 / 2) ≠ point 3 (1 / 2) (5 / 2) := fun h => by
    obtain ⟨-, l, hl⟩ := (point_eq_point_iff three_ne_zero).1 h
    have h3 : ((3 * l : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h3
    omega
  exact ⟨⟨hO, hO ▸ hne⟩, hX, hX ▸ hne.symm⟩

/-- Non-example. No dot lies on a circle of the grid. -/
theorem dots_notMem {n : ℕ} (G : Grid.Diagram n) (i j : Fin n) :
    whiteDot G i ∉ range (horizontal n j) ∪ range (vertical n j) ∧
      blackDot G i ∉ range (horizontal n j) ∪ range (vertical n j) := by
  have h : ∀ a b : Fin n, point n (a + 1 / 2) (b + 1 / 2) ∉
      range (horizontal n j) ∪ range (vertical n j) := by
    rintro a b (⟨u, h⟩ | ⟨u, h⟩)
    · exact exp_ne_middle j b (congrArg Prod.snd h)
    · exact exp_ne_middle j a (congrArg Prod.fst h)
  exact ⟨h i (G.O i), h i (G.X i)⟩

/-- Non-example. No white dot is a black one. -/
theorem whiteDot_ne_blackDot {n : ℕ} (G : Grid.Diagram n) (i j : Fin n) :
    whiteDot G i ≠ blackDot G j := fun h => by
  obtain rfl : i = j := middle_injective n (congrArg Prod.fst h)
  exact G.O_ne_X i (middle_injective n (congrArg Prod.snd h))

end Published2.ToroidalGrid.Sanity

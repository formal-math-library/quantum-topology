/-
The torus of a grid diagram with its circles and dots.
-/
import Canon.Grid.Diagram
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# Toroidal grid diagrams

A planar grid diagram of grid number `n` fills the square `[0, n] × [0, n]`.  Gluing the opposite
sides of this square gives a torus, on which the lines of the grid become `n` horizontal and `n`
vertical circles.  The torus is here the torus of two angles: the point `(x, y)` of the plane goes
to the point of angles `2πx / n` and `2πy / n`.

## Main definitions

* `Published2.ToroidalGrid.point`: the point of the torus over a point of the plane.
* `Published2.ToroidalGrid.horizontal`, `Published2.ToroidalGrid.vertical`: the two families of
  circles.
* `Published2.ToroidalGrid.whiteDot`, `Published2.ToroidalGrid.blackDot`: the dots of a grid
  diagram as points of the torus.
-/

namespace Published2.ToroidalGrid

open HeegaardFloer Real

/-- The point of the torus on which the point `(x, y)` of the plane comes to lie when the opposite
sides of the square `[0, n] × [0, n]` are glued.

See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: the torus is the product of two circles; the angles of the point are 2πx/n and 2πy/n; for n = 0 all points go to (1, 1). -/
noncomputable def point (n : ℕ) (x y : ℝ) : AngleTorus :=
  AngleTorus.mk (Circle.exp (2 * π * x / n)) (Circle.exp (2 * π * y / n))

/-- The `j`-th *horizontal circle* of a toroidal grid diagram of grid number `n`: the circle made of
the horizontal line of height `j`.  It is parametrised by the first angle.

See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: the lines are numbered 0 to n - 1 from the bottom, the topmost one being glued to the line 0. -/
noncomputable def horizontal (n : ℕ) (j : Fin n) (u : Circle) : AngleTorus :=
  AngleTorus.mk u (Circle.exp (2 * π * j / n))

/-- The `i`-th *vertical circle* of a toroidal grid diagram of grid number `n`: the circle made of
the vertical line at distance `i` from the left.  It is parametrised by the second angle.

See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: the lines are numbered 0 to n - 1 from the left, the rightmost one being glued to the line 0. -/
noncomputable def vertical (n : ℕ) (i : Fin n) (v : Circle) : AngleTorus :=
  AngleTorus.mk (Circle.exp (2 * π * i / n)) v

variable {n : ℕ}

/-- The *white dot* in column `i` of a grid diagram, as a point of the torus: the middle of the
square of that column which carries the `O`.

See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: white dots are the `O`s of `Grid.Diagram`. -/
noncomputable def whiteDot (G : Grid.Diagram n) (i : Fin n) : AngleTorus :=
  point n (i + 1 / 2) (G.O i + 1 / 2)

/-- The *black dot* in column `i` of a grid diagram, as a point of the torus: the middle of the
square of that column which carries the `X`.

See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: black dots are the `X`s of `Grid.Diagram`. -/
noncomputable def blackDot (G : Grid.Diagram n) (i : Fin n) : AngleTorus :=
  point n (i + 1 / 2) (G.X i + 1 / 2)

end Published2.ToroidalGrid

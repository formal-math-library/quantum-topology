/-
The classical trace of a closed curve on a triangulated surface.
-/
import Canon.QuantumTrace.SLn.Monodromy
import Mathlib.Data.List.Cycle

/-!
# The classical trace in shear coordinates

A hyperbolic structure on a punctured surface with an ideal triangulation has a shear coordinate for
each edge. The monodromy of a closed curve is a product of matrices in the square roots of the shear
coordinates: a diagonal matrix for each edge that the curve crosses, and a unitriangular matrix for
each triangle through which it passes, which depends only on whether it turns left or right there.
The trace of the product is a Laurent polynomial in the square roots.

The curve enters through its crossing word, the cyclic sequence of its passages through triangles.
The passage `(f, a, left)` enters the triangle `f` through the side `a` and leaves it through the
side `Surface.exitSide a left`, which is `a + 2` for a left turn and `a + 1` for a right turn, the
sides being numbered counterclockwise.

## Main definitions

* `Published2.ShearMonodromy.turnMatrix R left`: the matrix of a left or a right turn.
* `Published2.ShearMonodromy.shearMatrix z`: the matrix of an edge whose shear coordinate is
  `z ^ 2`.
* `Published2.ShearMonodromy.IsCrossingWord side l`: `l` is a crossing word.
* `Published2.ShearMonodromy.classicalTrace side z l`: the classical trace of a curve with the
  crossing word `l`.
-/

namespace Published2

namespace ShearMonodromy

variable {R : Type*} [CommRing R] {F E : Type*}

variable (R) in
/-- The **turn matrix** of a left turn is `!![1, 1; 0, 1]`, that of a right turn is
`!![1, 0; 1, 1]`.

See more: hiatt-quantum-traces p.5 -/
def turnMatrix (left : Bool) : Matrix (Fin 2) (Fin 2) R :=
  bif left then !![1, 1; 0, 1] else !![1, 0; 1, 1]

/-- The **shear matrix** of an edge is the diagonal matrix with the entries `z` and `z⁻¹`, where the
unit `z` is the square root of the shear coordinate of the edge. For the generator `z` of the edge
in the commutative Chekhov–Fock algebra its entries are Laurent monomials.

See more: hiatt-quantum-traces p.5 ; bonahon-wong-quantum-traces p.6
Convention: the square root of the coordinate is given, a unit of a commutative ring; the sources have positive real numbers or variables. -/
def shearMatrix (z : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![(z : R), 0; 0, ((z⁻¹ : Rˣ) : R)]

/-- The list `l` of passages through triangles is a **crossing word** of closed curves transverse to
the edges of a triangulation, which is given by a labelling `side : F → Fin 3 → E` of the sides of
its triangles by edges. It is not empty, and each passage leaves its triangle through a side to
which the side is glued through which the next one enters; the first passage follows the last one.

See more: hiatt-quantum-traces p.5 ; bonahon-wong-quantum-traces p.5
Convention: a passage turns left or right; a curve that leaves a triangle through the side by which it has entered has no crossing word. -/
def IsCrossingWord (side : F → Fin 3 → E) (l : List (F × Fin 3 × Bool)) : Prop :=
  l ≠ [] ∧ Cycle.Chain (fun s s' => side s.1 (Surface.exitSide s.2.1 s.2.2) = side s'.1 s'.2.1 ∧
    (s.1, Surface.exitSide s.2.1 s.2.2) ≠ (s'.1, s'.2.1)) (l : Cycle (F × Fin 3 × Bool))

/-- The **classical trace** of a closed curve with the crossing word `l`, in terms of the square
roots `z e` of the shear coordinates of the edges `e`: the trace of the product, in the order of the
curve, of the shear matrix of each edge that it crosses and the turn matrix of the passage that
follows. If the `z e` are variables, this is a Laurent polynomial with the square roots of the shear
coordinates as its indeterminates.

See more: hiatt-quantum-traces p.5 ; bonahon-wong-quantum-traces p.6
Convention: the formula is stated for all lists of passages; it is the trace of a curve if the list is a crossing word. -/
def classicalTrace (side : F → Fin 3 → E) (z : E → Rˣ) (l : List (F × Fin 3 × Bool)) : R :=
  (l.map fun s => shearMatrix (z (side s.1 s.2.1)) * turnMatrix R s.2.2).prod.trace

end ShearMonodromy

end Published2

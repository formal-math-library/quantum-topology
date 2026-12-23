import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Pairs that satisfy the relations of the punctured torus

The curves of slopes `(1, 0)`, `(0, 1)` and `(1, 1)` of the punctured torus satisfy three deformed
commutator relations, so the third is the deformed bracket of the first two, and the loop round
the puncture is a polynomial in them. A twist along the first curve fixes it and carries the
second to the third; a twist along the second in the other sense carries the first to the third.

## Main definitions

* `Canon.TwistMonodromy.torusBracket`: the deformed bracket;
* `Canon.TwistMonodromy.torusBoundary`: the loop round the puncture;
* `Canon.TwistMonodromy.IsTorusPair`: the relations;
* `Canon.TwistMonodromy.turnFirst`, `Canon.TwistMonodromy.turnSecond`: the twists;
* `Canon.TwistMonodromy.blockFirst`, `Canon.TwistMonodromy.blockSecond`: the pair in dimension
  two at the colour five below the parameter.
-/

noncomputable section

namespace Canon.TwistMonodromy

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The deformed bracket `(A a b - A⁻¹ b a) / (A² - A⁻²)` of two elements. -/
def torusBracket (A : ℂˣ) (a b : B) : B :=
  ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2)⁻¹ • ((A : ℂ) • (a * b) - (↑A⁻¹ : ℂ) • (b * a))

/-- The loop round the puncture in terms of the first two curves. -/
def torusBoundary (A : ℂˣ) (a b : B) : B :=
  (A : ℂ) • (a * b * torusBracket A a b) - ((A : ℂ) ^ 2) • a ^ 2 - ((↑A⁻¹ : ℂ) ^ 2) • b ^ 2 -
    ((A : ℂ) ^ 2) • torusBracket A a b ^ 2 + ((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) • 1

/-- The elements `a` and `b` and their bracket satisfy the three deformed commutator relations,
and the loop round the puncture acts by the scalar `e`. -/
structure IsTorusPair (A : ℂˣ) (e : ℂ) (a b : B) : Prop where
  /-- The bracket of the second and the third curve is the first. -/
  bracket_second : torusBracket A b (torusBracket A a b) = a
  /-- The bracket of the third and the first curve is the second. -/
  bracket_first : torusBracket A (torusBracket A a b) a = b
  /-- The loop round the puncture is scalar. -/
  boundary_eq : torusBoundary A a b = e • 1

/-- The twist along the first curve. -/
def turnFirst (A : ℂˣ) (p : B × B) : B × B := (p.1, torusBracket A p.1 p.2)

/-- The twist along the second curve in the other sense. -/
def turnSecond (A : ℂˣ) (p : B × B) : B × B := (torusBracket A p.1 p.2, p.2)

/-- The first curve on the block of the colour five below the parameter. -/
def blockFirst (A : ℂˣ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3, 0; 0, (A : ℂ) + ↑A⁻¹]

/-- The second curve on that block, for a sign `ε`. -/
def blockSecond (A : ℂˣ) (ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -(((A : ℂ) + ↑A⁻¹) * ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3)),
    ε * (((A : ℂ) + ↑A⁻¹) * ((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))]

end Canon.TwistMonodromy

end

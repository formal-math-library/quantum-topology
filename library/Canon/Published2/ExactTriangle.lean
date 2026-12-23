/-
Exact triangles of modules.
-/
import Mathlib.Algebra.Exact.Basic

/-!
# Exact triangles of modules

A long exact sequence that repeats after three steps is an exact triangle. The long exact sequence
of the homology groups of a pair, without the grading, is the standard example.

## Main definition

* `Published2.IsExactTriangle α β γ`: three linear maps form an exact triangle.
-/

namespace Published2

/-- The linear maps `α : A → B`, `β : B → C` and `γ : C → A` form an **exact triangle** of modules:
the kernel of `β` is the image of `α`, the kernel of `γ` is the image of `β`, and the kernel of `α`
is the image of `γ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.57.
See more: Stacks Project, Tag 011P
Convention: over any ring, for left modules and without gradings. -/
structure IsExactTriangle {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C] (α : A →ₗ[R] B) (β : B →ₗ[R] C)
    (γ : C →ₗ[R] A) : Prop where
  /-- The kernel of `β` is the image of `α`. -/
  exact_left : Function.Exact α β
  /-- The kernel of `γ` is the image of `β`. -/
  exact_middle : Function.Exact β γ
  /-- The kernel of `α` is the image of `γ`. -/
  exact_right : Function.Exact γ α

end Published2

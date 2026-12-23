import Canon.Algebra.Star.TracialState
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Towers of finite-dimensional C*-algebras with a trace

The standard invariant of a subfactor and its commuting squares are built from increasing sequences
of finite-dimensional C*-algebras on which a trace is given coherently.

## Main definition

* `Published2.FiniteTower`: increasing sequences of finite-dimensional C*-algebras with a trace.
-/

namespace Published2

universe u

/-- A *tower of finite-dimensional C*-algebras with a coherent trace*: finite-dimensional complex
`*`-algebras `A 0`, `A 1`, `A 2`, …, each with a faithful tracial state, and for every `n` a unital
`*`-homomorphism of `A n` to `A (n + 1)` under which the trace of `A (n + 1)` restricts to that of
`A n`.

The algebras carry no norm.  A finite-dimensional `*`-algebra with a faithful tracial state is a
C*-algebra for exactly one norm, and the homomorphisms are injective because the traces are
faithful.

See more: jones-morrison-snyder-index-5 p.9
Convention: the algebras are unital, the inclusions preserve the units, and the trace takes the value one at the unit and is faithful. -/
structure FiniteTower where
  /-- The algebras of the tower. -/
  Level : ℕ → Type u
  [ring : ∀ n, Ring (Level n)]
  [starRing : ∀ n, StarRing (Level n)]
  [algebra : ∀ n, Algebra ℂ (Level n)]
  [starModule : ∀ n, StarModule ℂ (Level n)]
  [finiteDimensional : ∀ n, FiniteDimensional ℂ (Level n)]
  /-- The inclusion of an algebra in the next. -/
  incl : ∀ n, Level n →⋆ₐ[ℂ] Level (n + 1)
  /-- The traces of the algebras. -/
  tr : ∀ n, Level n →ₗ[ℂ] ℂ
  /-- They are faithful tracial states. -/
  isFaithfulTracialState : ∀ n, (tr n).IsFaithfulTracialState
  /-- They are coherent. -/
  tr_incl : ∀ n a, tr (n + 1) (incl n a) = tr n a

namespace FiniteTower

variable (T : FiniteTower) (n : ℕ)

instance : Ring (T.Level n) := T.ring n

instance : StarRing (T.Level n) := T.starRing n

instance : Algebra ℂ (T.Level n) := T.algebra n

instance : StarModule ℂ (T.Level n) := T.starModule n

instance : FiniteDimensional ℂ (T.Level n) := T.finiteDimensional n

end FiniteTower

end Published2

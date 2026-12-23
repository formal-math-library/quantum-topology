/-
Even simple diagrams, by intersection numbers modulo two.
-/
import Canon.Surface.Multicurve
import Canon.Surface.Intersection
import Mathlib.Data.ZMod.Basic

/-!
# Even simple diagrams

Frohman, Kania-Bartoszynska and Lê reduce the geometric intersection number `i(α, β)` of two
curve systems of a surface modulo `2`, write `i₂(α, β)` for the class in `ℤ/2ℤ`, and call a
simple diagram `α` even when `i₂(α, β) = 0` for every simple loop `β`.  The isotopy classes of
the even simple diagrams span the subspace of the skein algebra that is shown to be a
subalgebra, the same for the parameters `ζ` and `-ζ`.

As in `Canon.Surface.Multicurve` the notion is stated for subsets of an arbitrary topological
space; a simple diagram is a `Surface.IsMulticurve`, a simple loop a
`Surface.IsSimpleClosedCurve`.

## Main definitions

* `Surface.IsEvenSimpleDiagram α`: `α` is a simple diagram and `i₂(α, β) = 0` in `ℤ/2ℤ` for
  every simple loop `β`.
-/

namespace Surface

/-- A subset `α` of a space `X` is an *even simple diagram* if it is a simple diagram (a
multicurve) and, for every simple loop `β` of `X`, the geometric intersection number `i(α, β)`
is a natural number whose class `i₂(α, β)` in `ℤ/2ℤ` is zero.

See more: fkl-unicity p.13
See more: fkl-dimension-trace p.7
Convention: `α` is a subset of any topological space; the intersection number lies in `ℕ∞`, and a diagram with an infinite intersection number against some simple loop is not even. -/
def IsEvenSimpleDiagram {X : Type*} [TopologicalSpace X] (α : Set X) : Prop :=
  IsMulticurve α ∧ ∀ β : Set X, IsSimpleClosedCurve β →
    ∃ n : ℕ, geometricIntersection α β = n ∧ (n : ZMod 2) = 0

end Surface

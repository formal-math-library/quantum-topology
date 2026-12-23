import Canon.Published2.LegLabels.Reparametrize
import Mathlib.Data.Set.Finite.Basic

/-!
# Setting colours to zero, splitting and scaling colours

Three linear changes of the variables on the legs of open Jacobi diagrams that have a direct
description: some variables are set to zero, a variable is replaced by the sum of several new
ones, and a variable is multiplied by a scalar.

## Main definitions

* `Published2.LegLabels.setZero X`: the variables in `X` are set to zero.
* `Published2.LegLabels.splitColours f hf`: every variable is replaced by the sum of the variables
  that lie over it.
* `Published2.LegLabels.scaleLegs a`: every variable `c` is multiplied by `a c`.
-/

noncomputable section

namespace Published2.LegLabels

open FiniteTypeFoundations

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

open Classical in
/-- **Setting the variables in `X` to zero**, `D ↦ D / (x → 0 for x ∈ X)`, on open Jacobi diagrams
with coloured legs: a diagram with a leg whose colour lies in `X` goes to zero, and a diagram
without such a leg stays as it is.

See more: bgrt-aarhus-integral-rational p.13
Convention: any set of colours, finite or not; the other colours stay available, so the map goes from the space of diagrams with colours in `C` to itself. -/
def setZero (X : Set C) : DiagramSpace k C →ₐ[k] DiagramSpace k C :=
  reparametrize fun c => if c ∈ X then 0 else Finsupp.single c 1

/-- **Splitting the colours** of the legs along a map `f` of colours: a diagram with colours in
`C'` goes to the sum of all diagrams that arise when the colour `c'` of each leg is replaced, for
each leg separately, by one of the colours `c` with `f c = c'`. When the `n` colours
`x₁, …, xₙ` lie over `x`, and one colour over every other one, this is the map `Δ` that turns the
variable `x` into `x₁ + ⋯ + xₙ`.

See more: bar-natan-le-thurston-wheels p.16
Convention: several colours may be split at once; over each colour there are finitely many colours, and a diagram with a leg of a colour over which there is none goes to zero. Components without legs are allowed, and there is no skeleton besides the coloured points. -/
def splitColours (f : C → C') (hf : ∀ c', (f ⁻¹' {c'}).Finite) :
    DiagramSpace k C' →ₐ[k] DiagramSpace k C :=
  reparametrize fun c' => ∑ c ∈ (hf c').toFinset, Finsupp.single c 1

/-- **Scaling the variables**: the change of variables `c → a c • c` on open Jacobi diagrams with
coloured legs. It multiplies a diagram by the product, over its legs, of the scalars `a c` of their
colours `c`; with `a x = n` at one colour `x` and `1` elsewhere, a diagram with `j` legs of colour
`x` is multiplied by `n ^ j`.

See more: bar-natan-le-thurston-wheels p.17
See more: bgrt-aarhus-integral-rational p.14
Convention: one scalar for each colour, from any commutative ring. -/
def scaleLegs (a : C → k) : DiagramSpace k C →ₐ[k] DiagramSpace k C :=
  reparametrize fun c => Finsupp.single c (a c)

end Published2.LegLabels

end

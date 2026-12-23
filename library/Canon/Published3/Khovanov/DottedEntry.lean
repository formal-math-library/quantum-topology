/-
The matrices of a rank two field theory on dotted cobordisms between collections of circles.
-/
import Canon.BarNatan.DottedCobordism
import Canon.Khovanov.RankTwo
import Mathlib.Data.Fintype.Powerset

/-!
# The field theory of a rank two Frobenius algebra on dotted surfaces

The commutative Frobenius algebra `A = R[X]/(X² - hX - t)`, with the counit `ε 1 = 0`, `ε X = 1`,
has a two-dimensional field theory.  It sends a collection of circles to the tensor power of `A`
over the circles, and it extends to dotted surfaces, a dot standing for multiplication by `X`.

In the bases of the pure tensors of `1` and `X` the matrix of a dotted surface is a product over
its components.  A connected surface multiplies the labels of its incoming circles, then by `X`
for each dot and by the handle element `2X - h` for each handle, and takes the iterated coproduct
on the outgoing circles.  Since `X - h`, `1` is the basis dual to `1`, `X` for the pairing
`ε (a b)`, the coefficient of a pure tensor in this coproduct is a value of `ε`.

## Main definitions

* `Published3.dottedEntry h t C S S'`: the matrix entry of the dotted cobordism `C` between the
  states `S` and `S'`.
-/

namespace Published3

open BarNatan Finset KhovanovB
open scoped QuadraticAlgebra

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- The value of `ε` at the product of `X ^ n`, of `(2X - h) ^ g` and of `(X - h) ^ m` in the
algebra `A = R[X]/(X² - hX - t)`: what a component of genus `g` contributes to a matrix entry
when its dots and its incoming circles with the label `X` are `n` in number and its outgoing
circles with the label `1` are `m`. -/
def componentValue (g n m : ℕ) : R :=
  rankTwoCounit h t
    (ω ^ n * (2 * ω - algebraMap R _ h) ^ g * (ω - algebraMap R _ h) ^ m)

variable {O O' : Smoothing 0}

/-- The **matrix entry of a dotted cobordism** between two collections of circles, for the
two-dimensional field theory of the Frobenius algebra `A = R[X]/(X² - hX - t)` in which a dot
stands for multiplication by `X`: the coefficient of the pure tensor of the state `S'` of the top
in the image of the pure tensor of the state `S` of the bottom.  A state of a collection of circles
is the set of the circles that carry `X`, the other circles carrying `1`.

The entry is the product, over the components of the surface, of the values of `ε` at the product
of the labels of the incoming circles, of `X` for each dot, of the handle element `2X - h` for each
handle and of the dual basis vectors of the labels of the outgoing circles, which are `X - h` for
`1` and `1` for `X`.

See more: khovanov-link-homology-frobenius p.4
Convention: the source's parameters `h`, `t` are any two elements of a commutative ring; the matrix has its rows at the states of the bottom and its columns at those of the top, as for `BarNatan.Cobordism.khovanovEntry`, the case `h = t = 0` without dots. -/
def dottedEntry (C : DottedCobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : R :=
  (∏ r ∈ univ.image C.toCobordism.cls,
      componentValue h t (r.sup C.genus) (r.sup C.dots + #{l ∈ S | Sum.inr (Sum.inl l) ∈ r})
        #{l ∈ S'ᶜ | Sum.inr (Sum.inr l) ∈ r}) *
    (C.closed.map fun c => componentValue h t c.1 c.2 0).prod

end Published3

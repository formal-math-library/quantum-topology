import Canon.AlgebraicTopology.EulerCharacteristic

/-!
# The weighted Euler characteristic of a function

A function on a space is integrated against the Euler characteristic by adding up its values, each
multiplied by the Euler characteristic of the set of points where it is taken.

## Main definitions

* `Published2.WeightedEulerChar.weightedEulerChar f`: the integral `∫ f dχ`.
-/

namespace Published2.WeightedEulerChar

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup A]

/-- The **weighted Euler characteristic** `∫ f dχ` of a function `f` on a topological space, with
values in an abelian group: the sum over the values `a` of `χ(f⁻¹(a)) • a`.

See more: maulik-stable-pairs-homfly p.2
Convention: `χ` is the topological Euler characteristic, as on the page; the source's constructible functions take finitely many values, and a function for which infinitely many terms are not zero gets the value `0`. -/
noncomputable def weightedEulerChar (f : X → A) : A :=
  ∑ᶠ a : A, AlgebraicTopology.eulerCharacteristic (f ⁻¹' {a}) • a

end Published2.WeightedEulerChar

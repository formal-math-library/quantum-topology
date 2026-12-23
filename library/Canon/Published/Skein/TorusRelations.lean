/-
The relations of Bullock and Przytycki for the skein algebra of the torus.
-/
import Canon.Published.Skein.CubicRelator
import Canon.Skein.Torus.CyclicCommutator

/-!
# The relations of the skein algebra of the torus

Let `A` be a unit of a commutative ring `R`.  Bullock and Przytycki present the Kauffman bracket
skein algebra of the torus, over `R` at `A`, by three generators and four relations.  The generators
are the classes of three simple closed curves that meet in pairs in one point, such as those of
slopes `(1, 0)`, `(0, 1)` and `(1, 1)`.  The first three relations say that the deformed commutators
of the generators are multiples of the generators; they alone present the skein algebra of the torus
with one hole.  The last relation is cubic.

## Main definitions

* `Published.Skein.torusRelators A x`: the set of the elements that the four relations set to zero,
  for three elements `x 0`, `x 1`, `x 2` of any algebra.
-/

namespace Published.Skein

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The relators of the skein algebra of the torus for three elements `x₁`, `x₂`, `x₃` of an algebra
over a commutative ring with a unit `A`: the three elements `[xᵢ, xᵢ₊₁]_A - (A² - A⁻²) xᵢ₊₂`, with
indices modulo `3`, in which `[a, b]_A = A a b - A⁻¹ b a` is the deformed commutator, and the cubic
relator `A² x₁² + A⁻² x₂² + A² x₃² - A x₁ x₂ x₃ - 2 A² - 2 A⁻²`.  The elements are given as a family
`x` indexed by `Fin 3`, with `x 0`, `x 1`, `x 2` for `x₁`, `x₂`, `x₃`.

For the generators of the free algebra on three letters these are the defining relations of the
skein algebra of the torus: it is the quotient by the ideal that they generate.

See more: bullock-przytycki-multiplicative p.3 -/
def torusRelators (A : Rˣ) (x : Fin 3 → B) : Set B :=
  insert (cubicRelator A x) (_root_.Skein.cyclicCommutatorRelators A x)

end Published.Skein

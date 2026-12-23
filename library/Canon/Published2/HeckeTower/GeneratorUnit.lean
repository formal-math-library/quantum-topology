import Canon.Hecke.BraidHom

/-!
# The generators of the type A Hecke algebra as invertible elements

When the parameter `b` of the quadratic relation `T i ^ 2 = a T i + b` is invertible, every
generator of the Hecke algebra is invertible, and its inverse is `b⁻¹ (T i - a)`.

## Main definition

* `Published2.HeckeTower.generatorUnit a b i`: the generator `T i` as an invertible element.
-/

namespace Published2.HeckeTower

variable {R : Type*} [CommRing R] (a b : R) [Invertible b] {n : ℕ}

/-- The **generator** `T i` of the Hecke algebra on `n` strands **as an invertible element**, for an
invertible parameter `b`.  Its inverse is `b⁻¹ (T i - a)`.

See more: lusztig-hecke-unequal-parameters p.24
Convention: the source's relation is the one with `(a, b) = (v - v⁻¹, 1)`; generators are numbered from 0. -/
def generatorUnit (i : Fin (n - 1)) : (HeckeAlgebraB R a b n)ˣ :=
  HeckeAlgebraB.unitT a b n i

end Published2.HeckeTower

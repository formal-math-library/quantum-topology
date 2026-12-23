import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# The PBW filtration of a universal enveloping algebra

The universal enveloping algebra of a Lie algebra `L` is filtered by the number of factors from `L`
that are needed to write an element as a sum of products.
-/

namespace Published2.PBWFiltration

open UniversalEnvelopingAlgebra

/-- The **PBW filtration** of the universal enveloping algebra `U(L)` of a Lie algebra `L` over a
commutative ring `R`, also called its standard, canonical or Lie filtration: its `p`-th term is
spanned over `R` by the products of at most `p` elements of `L`. The empty product is the unit, so
the term of degree `0` consists of the scalars.

See more: standard textbooks
Convention: the filtration is indexed by all integers, and its terms of negative degree are zero. -/
def filtration (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (p : ℤ) :
    Submodule R (UniversalEnvelopingAlgebra R L) :=
  Submodule.span R {u | ∃ l : List L, l.length ≤ p ∧ (l.map (ι R)).prod = u}

end Published2.PBWFiltration

import Canon.TemperleyLieb.Category
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Diagrams as morphisms of the Temperley–Lieb category

* `Published2.TemperleyLieb.homBasis`: the morphisms given by single diagrams, a basis of the
  morphisms from `m` to `n`.
* `Published2.TemperleyLieb.integralHom`: the combinations of diagrams with coefficients in a
  subring.
-/

namespace Published2.TemperleyLieb

open CategoryTheory TemperleyLiebB

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The **morphism of a diagram**: a Temperley–Lieb diagram with `m` bottom and `n` top points,
taken with coefficient one, as a morphism from `m` to `n` of the Temperley–Lieb category.  These
morphisms are a basis of the module of morphisms from `m` to `n`.

See more: rozansky-infinite-torus-braid p.3
Convention: the coefficients lie in any commutative ring, and the loop value is any element of it. -/
noncomputable def homBasis (m n : ℕ) :
    Module.Basis (Diagram m n) k (TLCat.obj k δ m ⟶ TLCat.obj k δ n) :=
  Finsupp.basisSingleOne

/-- The **integral morphisms** from `m` to `n`: the combinations of diagrams whose coefficients lie
in a subring `R` of the ring `k` of coefficients.  If the loop value is in `R`, then these are the
morphisms of the Temperley–Lieb category over `R`.

See more: rozansky-infinite-torus-braid p.4
Convention: the source has the ring of Laurent polynomials inside its field of fractions; here the subring and the loop value are any. -/
noncomputable def integralHom (R : Subring k) (m n : ℕ) :
    Submodule R (TLCat.obj k δ m ⟶ TLCat.obj k δ n) :=
  Submodule.span R (Set.range (homBasis k δ m n))

end Published2.TemperleyLieb

/-
The R-symbols of a braided linear monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# R-symbols

In a braided linear monoidal category, the splitting space of an object `c` into objects `a`
and `b` is the space of morphisms `c ⟶ a ⊗ b`.  Composing a splitting vertex with the braiding
that exchanges its two legs gives a linear map from the splitting space of `c` into `a`, `b` to
the splitting space of `c` into `b`, `a`: the R-symbol `R_c^{ab}`.

`TensorCat.rSymbol k a b c` is this linear map.  In an anyon model the objects `a`, `b`, `c`
are particle types, that is, simple objects.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The R-symbol `R_c^{ab}` of three objects `a`, `b`, `c` of a braided `k`-linear monoidal
category: the linear map from the splitting space `V_c^{ab}` of morphisms `c ⟶ a ⊗ b` to the
splitting space `V_c^{ba}` of morphisms `c ⟶ b ⊗ a` that sends a splitting vertex `ψ` to its
composite with the braiding `R_{ab} : a ⊗ b ⟶ b ⊗ a`, the crossing that exchanges the two legs
`a` and `b` of `ψ`.

Convention: the objects are arbitrary, the particle types of an anyon model being its simple objects; the splitting space `V_c^{ab}` is the space of morphisms `c ⟶ a ⊗ b`, and the braiding element `R_{ab}` is the braiding `β_ a b` of Mathlib.

See more: kitaev-anyons p.80
See more: kitaev-anyons p.80 -/
def rSymbol (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (a b c : C) :
    (c ⟶ a ⊗ b) →ₗ[k] (c ⟶ b ⊗ a) :=
  Linear.rightComp k c (β_ a b).hom

end TensorCat

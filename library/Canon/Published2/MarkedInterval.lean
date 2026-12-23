/-
The factorization homology of a surface with a marked boundary interval, as a module category
with a distinguished object.
-/
import Canon.FactorizationHomology.MarkedSurface

/-!
# The pointed module category of a surface with a marked boundary interval

Let `(A, θ)` be a balanced braided monoidal category and `S` an oriented surface with an interval
marked in its boundary. The factorization homology `∫_S A` is a module category over `A`: discs are
attached along the interval. It has a distinguished object, the image of the unit under the
embedding of the empty surface in `S`. The moduli algebra of `S` is the algebra of internal
endomorphisms of this object.

## Main definitions

* `Published2.MarkedInterval.IsPointedModule c A θ M O`: the module category `M` over `A` is `∫_S A`
  and the object `O` is its distinguished object, for the interval with the collar `c`.
-/

universe w

open CategoryTheory MonoidalCategory FactorizationHomology

namespace Published2.MarkedInterval

/-- The right module category `M` over `A` with its object `O` *is the factorization homology*
`∫_S A` *of the surface `S` with a marked boundary interval*, with coefficients in the balanced
braided monoidal category `(A, θ)`: for one and the same factorization homology with these
coefficients, `M` is its value on `S`, on which `A` acts by the attachment of discs along the
interval, and `O` is the distinguished object `O_{A,S}`, the image of the unit under the embedding
of the empty surface in `S`.

See more: bzbj-integrating-quantum-groups p.34
Convention: the surface is given by its interior and the interval by a collar `c`, an embedding of the plane. The module category and the object are determined by the surface, the interval and `(A, θ)` only up to equivalence. -/
def IsPointedModule {k : Type w} [CommRing k] {S : Surface.{w + 1} false}
    (c : Surface.plane.{w + 1} false ⟶ S) (A : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (M : Pr.{w, w, w+1} k)
    [MonoidalRightAction A.carrier M.carrier] (O : M.carrier) : Prop :=
  ∃ 𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrTensor.PrOp.{w} k,
    IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S M O

end Published2.MarkedInterval

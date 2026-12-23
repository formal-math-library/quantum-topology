/-
The moduli algebra of a surface with a marked interval.
-/
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.Published2.MarkedInterval

/-!
# The moduli algebra of a surface with a marked interval

The factorization homology of an oriented surface `S` with coefficients in a balanced braided
monoidal category `A` has a distinguished object, the image of the unit under the embedding of the
empty surface, and an interval marked in the boundary of `S` makes it a module category over `A`.
The algebra in `A` of the internal endomorphisms of the distinguished object is the moduli algebra
of `S`.

## Main definition

* `Published2.ModuliAlgebra.IsModuliAlgebraOf c A θ M O X`: the algebra `X` in `A` is the moduli
  algebra of the surface with the interval of the collar `c`.
-/

universe w

open CategoryTheory MonoidalCategory FactorizationHomology

namespace Published2.ModuliAlgebra

/-- The algebra `X` in the balanced braided monoidal category `(A, θ)` is the **moduli algebra** of
the surface `S` with an interval marked in its boundary: the algebra of the internal endomorphisms
of the distinguished object `O` of the factorization homology `M` of `S`, for the action of `A` on
`M` by attaching discs along the interval.

See more: bzbj-integrating-quantum-groups p.34
See more: bzbj-integrating-quantum-groups p.34
See more: cooke-excision-skein-categories p.34
Convention: an algebra is the moduli algebra when isomorphic to the chosen algebra of internal endomorphisms; the interval is given by a collar `c`, and `M` and `O` are given, as for `Published2.MarkedInterval.IsPointedModule`; oriented surfaces with balanced coefficients, without the framed case of the source. -/
def IsModuliAlgebraOf {k : Type w} [CommRing k] {S : Surface.{w + 1} false}
    (c : Surface.plane.{w + 1} false ⟶ S) (A : Pr.{w, w, w + 1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (M : Pr.{w, w, w + 1} k)
    [MonoidalRightAction A.carrier M.carrier] (O : M.carrier) (X : Mon A.carrier) : Prop :=
  MarkedInterval.IsPointedModule c A θ M O ∧
    ∃ _ : (MonoidalRightAction.actionLeft A.carrier O).IsLeftAdjoint,
      Nonempty (X ≅ MonoidalRightAction.internalEnd O)

end Published2.ModuliAlgebra

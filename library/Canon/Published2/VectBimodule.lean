import Canon.Lemmas.Links2.VectBimodule.Lineator
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor

/-!
# Linear functors between bimodule categories over vector spaces

A linear category is a bimodule category over the finite-dimensional vector spaces in an
essentially unique way. So a right exact linear functor between two such bimodule categories is a
bimodule functor in exactly one way: its structure isomorphisms are natural in the vector space,
and every vector space is a finite direct sum of copies of the one-dimensional one, where the unit
laws fix them.

## Main definition

* `Published2.VectBimodule.bimoduleFunctor`: the bimodule functor of a linear functor.
-/

noncomputable section

namespace Published2.VectBimodule

open CategoryTheory MonoidalCategory TensorCat TensorCat.FiniteModules

universe w

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]

/-- The right exact linear functor `F : M ⥤ N` between bimodule categories over the
finite-dimensional vector spaces, as a bimodule functor. The structure isomorphisms
`V ⊙ₗ F m ≅ F (V ⊙ₗ m)` and `F m ⊙ᵣ V ≅ F (m ⊙ᵣ V)` are the only ones that are natural in the
vector space `V` and that, for `V = k`, are the composites `k ⊙ₗ F m ≅ F m ≅ F (k ⊙ₗ m)` and
`F m ⊙ᵣ k ≅ F m ≅ F (m ⊙ᵣ k)` of unit isomorphisms.

For two bimodule structures on one linear category and the identity functor it is the isomorphism
between the two structures.

See more: dsps-dualizable-tensor-categories p.40 ; standard
Convention: the actions are right exact and linear in each variable, as module categories are in the source; the source states the case of the identity functor. -/
def bimoduleFunctor
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
    (F : M ⥤ N) (hF : IsRightExactLinear k F) :
    BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) M N :=
  letI : F.LeftLinear (FGModuleCat.{w} k) :=
    leftLinearOfLineator F (leftLineator hF hMl hNl)
      (leftLineator_naturality_left hF hMl hNl) (leftLineator_naturality_right hF hMl hNl)
      (leftLineator_associativity hF hMl hNl) fun m => by
        rw [leftLineator_unit, Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id,
          Category.comp_id]
  letI : F.RightLinear (FGModuleCat.{w} k) :=
    rightLinearOfLineator F (rightLineator hF hMr hNr)
      (rightLineator_naturality_right hF hMr hNr) (rightLineator_naturality_left hF hMr hNr)
      (rightLineator_associativity hF hMr hNr) fun m => by
        rw [rightLineator_unit, Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id,
          Category.comp_id]
  { toFunctor := F
    isRightExactLinear := hF
    middle := middle_of_lax F (leftLineator_rightLineator_middle hF hMl hMr hNl hNr) }

end Published2.VectBimodule

end

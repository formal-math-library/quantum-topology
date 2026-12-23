import Canon.HigherCat.Core
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Published2.HigherCat.ArrowEnds

/-!
# The space of pairings in a symmetric monoidal Segal space

A pairing in a symmetric monoidal `(∞, 1)`-category is a triple of two objects `x` and `y` and a
morphism `e : x ⊗ y ⟶ 𝟙`.  The pairings are the points of a space.

A symmetric monoidal Segal space `A` is a functor from Segal's category `Γ`: the points of `A⟨2⟩`
are the pairs of objects of `A⟨1⟩`, the fold `⟨2⟩ ⟶ ⟨1⟩` gives their tensor product, and `A⟨0⟩`
gives the unit.

## Main definitions

* `Published2.NondegeneratePairing.pairingSpace A`: the space of pairings `(x, y, e)` of `A`.
* `Published2.NondegeneratePairing.object A i`: the maps that take `(x, y, e)` to `x` and to `y`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace Published2.NondegeneratePairing

noncomputable section

/-- The **space of pairings** of a symmetric monoidal Segal space `A`, the space of the triples
`(x, y, e)` of two objects `x` and `y` of `A⟨1⟩` and an arrow `e : x ⊗ y ⟶ 𝟙`.  It is the homotopy
pullback of the map from the space of arrows of `A⟨1⟩` to the pairs of their ends along the map that
takes a point of `A⟨2⟩`, a pair of objects, to their tensor product and a point of `A⟨0⟩` to the
unit.

See more: harpaz-cobordism-hypothesis-dimension-1 p.5
Convention: all pairings; those with `e` nondegenerate are the part `nondegeneratePairings` of this space. A pair of objects is a point of `A⟨2⟩`, its tensor product the image under the fold `⟨2⟩ ⟶ ⟨1⟩`, and the unit an image of a point of `A⟨0⟩`, a contractible space; `A` is any functor from `Γ`. -/
def pairingSpace (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) : SSet.{u} :=
  hoPullback ((ArrowEnds.endpoints (A.obj (1 : ℕ))).app (op (zeroIndex 0)))
    ((A.map (SegalGamma.ofFun ![1, 1])).app (op (zeroIndex 1)) ≫
        (A.obj (1 : ℕ)).map (toZero _).op ⊗ₘ
      (A.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 1)) ≫
        (A.obj (1 : ℕ)).map (toZero _).op)

/-- The **first object** `x` (`i = 0`) and the **second object** `y` (`i = 1`) of a pairing
`(x, y, e)`, as maps from the space of pairings to the space of objects of `A⟨1⟩`: the images of the
pair of objects under the two Segal morphisms `⟨2⟩ ⟶ ⟨1⟩`.

See more: harpaz-cobordism-hypothesis-dimension-1 p.5
Convention: defined for all pairings, as the space of pairings is. -/
def object (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (i : Fin 2) :
    pairingSpace A ⟶ (A.obj (1 : ℕ)).core :=
  hoPullback.snd _ _ ≫ SemiCartesianMonoidalCategory.fst _ _ ≫
    (A.map (SegalGamma.segalMorphism 2 i)).app (op (zeroIndex 1))

end

end Published2.NondegeneratePairing

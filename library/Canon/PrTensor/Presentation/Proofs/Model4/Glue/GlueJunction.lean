import Canon.PrTensor.Presentation.Proofs.Model4.Glue.PlaneIconsSimplex
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.HomSpine

/-!
# Icons followed by identifications at a shared vertex

An icon restricted to two sides and followed there by identifications of morphisms gives icons
which agree at the shared vertex of the sides. This is what compares, at that vertex, an exactly
glued morphism of planes transported along an isomorphism with the two given ones.

## Main results

* `PlaneHom.heq_restrict_comp_eqToHom`: the agreement at the shared vertex.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P P₁ P₂ R Q : Type} [Preorder P] [Preorder P₁] [Preorder P₂]
  [Preorder R] [Preorder Q]

namespace PlaneHom

/-- An icon restricted to two sides and followed by identifications agrees with itself at a
vertex of both. -/
theorem heq_restrict_comp_eqToHom {A B : Plane k P Q} {F F' : PlaneHom A B} (η : F ⟶ F')
    {f : P₁ →o P} {f' : R →o P₁} {g : P₂ →o P} {g' : R →o P₂} (e : f.comp f' = g.comp g')
    {s : PlaneHom (A.restrict f OrderHom.id) (B.restrict f OrderHom.id)}
    (hs : F'.restrict f OrderHom.id = s)
    {t : PlaneHom (A.restrict g OrderHom.id) (B.restrict g OrderHom.id)}
    (ht : F'.restrict g OrderHom.id = t) :
    HEq ((restrictFunctor f' OrderHom.id).map ((restrictFunctor f OrderHom.id).map η ≫ eqToHom hs))
      ((restrictFunctor g' OrderHom.id).map
        ((restrictFunctor g OrderHom.id).map η ≫ eqToHom ht)) := by
  subst hs ht
  refine HEq.trans (heq_of_eq (congrArg _ (Category.comp_id _))) ?_
  refine HEq.trans ?_ (heq_of_eq (congrArg _ (Category.comp_id _).symm))
  exact heq_map_twice e η

end PlaneHom

end BraidedDualizability.BrTensModel

end

import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Weil sheaves on a quotient stack

Over a finite field, a Weil sheaf on a quotient stack is a sheaf over the algebraic closure with an
isomorphism with its inverse image under the Frobenius automorphism. This file has the category of
projective systems of sheaves with such an isomorphism.

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale.conj σ`: the conjugate under an automorphism `σ` of
  the schemes over a quotient stack.
* `WebsterWilliamson.frobeniusPullback S F R`: the inverse image under the Frobenius automorphism.
* `WebsterWilliamson.WeilSystem S F R`: the projective systems with a Frobenius isomorphism.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k]

namespace QuotientStack.LisseEtale

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]

/-- The conjugate of a scheme over a quotient stack under an automorphism `σ` of `F`: the same map
to the quotient stack, where `F` acts through `σ`. -/
def conj (σ : F ≃ₐ[k] F) : LisseEtale S F ⥤ LisseEtale S F where
  obj p := ⟨⟨p.ring, p.structureMap.comp σ.toAlgHom, p.point⟩,
    .comp p.finiteType (.of_surjective _ σ.surjective), p.isSmooth⟩
  map f := .mk f.algHom (congrArg (AlgHom.comp · σ.toAlgHom) f.comp_structureMap) f.translation
    f.translation_smul

theorem algHom_conj_map (σ : F ≃ₐ[k] F) {p q : LisseEtale S F} (f : p ⟶ q) :
    ((conj σ).map f).algHom = f.algHom := rfl

theorem translation_conj_map (σ : F ≃ₐ[k] F) {p q : LisseEtale S F} (f : p ⟶ q) :
    ((conj σ).map f).translation = f.translation := rfl

theorem conj_obj_conj_symm_obj (σ : F ≃ₐ[k] F) (p : LisseEtale S F) :
    (conj σ).obj ((conj σ.symm).obj p) = p :=
  Subtype.ext <| Sigma.ext rfl <| heq_of_eq <| Prod.ext
    (AlgHom.ext fun c ↦ congrArg p.structureMap (σ.symm_apply_apply c)) rfl

instance (σ : F ≃ₐ[k] F) : (conj (S := S) σ).Faithful where
  map_injective {_ _ f g} h := Hom.ext
    ((algHom_conj_map σ f).symm.trans ((congrArg Hom.algHom h).trans (algHom_conj_map σ g)))
    ((translation_conj_map σ f).symm.trans
      ((congrArg Hom.translation h).trans (translation_conj_map σ g)))

instance (σ : F ≃ₐ[k] F) : (conj (S := S) σ).Full where
  map_surjective {p q} f := by
    have hf : f.algHom.comp q.structureMap = p.structureMap := AlgHom.ext fun c ↦
      (congrArg (fun c ↦ f.algHom (q.structureMap c)) (σ.apply_symm_apply c).symm).trans
        ((DFunLike.congr_fun f.comp_structureMap (σ.symm c)).trans
          (congrArg p.structureMap (σ.apply_symm_apply c)))
    let g : p ⟶ q := .mk f.algHom hf f.translation f.translation_smul
    exact ⟨g, Hom.ext (algHom_conj_map σ g) (translation_conj_map σ g)⟩

instance (σ : F ≃ₐ[k] F) :
    (conj σ).IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology S F) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ _ fun {_ d} _ ↦
      ⟨_, eqToIso (conj_obj_conj_symm_obj σ d)⟩)
    { cover_preserve {p R} hR P := by
        obtain ⟨q, f, hf, hf', hP⟩ := hR P
        exact ⟨_, (conj σ).map f, ⟨q, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, hf', hP⟩ }

end QuotientStack.LisseEtale

open QuotientStack

variable [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The inverse image of projective systems of sheaves under the Frobenius automorphism. -/
def frobeniusPullback : (ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) ⥤
    ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  (Functor.whiskeringRight _ _ _).obj
    ((LisseEtale.conj
      (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).sheafPushforwardContinuous _ _ _)

instance : (frobeniusPullback S F R).Additive where

/-- The projective systems of sheaves with an isomorphism with their inverse image under the
Frobenius automorphism. They are equivalent to the sheaves on the charts, and to such systems on all
schemes that are smooth over the stack over `F`:
`QuotientStack.SchemeAction.exists_weilSheaf_equivalence`. -/
def WeilSystem : Type 1 :=
  ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra (frobeniusPullback S F R) ↦ IsIso V.str
  deriving Category, Preadditive

end WebsterWilliamson

import Canon.CobordismGeneral.Algebras.Proofs.Components
import Canon.CobordismGeneral.Algebras.Proofs.HomTransfer
import Canon.CobordismGeneral.Algebras.Proofs.NerveHomSpace
import Canon.StandardForms.AnySize.Algebras.Proofs.HomClauses
import Canon.StandardForms.AnySize.Algebras.Proofs.HomEquivalences
import Canon.StandardForms.AnySize.Algebras.Proofs.Necessity
import Canon.StandardForms.AnySize.Algebras.Proofs.OppositeDuals
import Canon.StandardForms.AnySize.Algebras.Proofs.SufficiencyObjects

/-!
# Algebras in a completion of the model

In a completion of the model of algebras, bimodules and maps of bimodules every object is that of
an algebra, the categories of morphisms are those of all bimodules, and the objects that are
fully dualizable are those of the algebras that are Morita equivalent to a finite-dimensional
separable one.

## Main definitions and results

* `StandardForms.AnySize.Algebras.completedPoint i A`: the object of an algebra.
* `StandardForms.AnySize.Algebras.exists_completedHomEquiv`: the categories of morphisms.
* `StandardForms.AnySize.Algebras.isEquivalentObj_completedPoint_iff`: equivalence of objects.
* `StandardForms.AnySize.Algebras.isFullyDualizable_completedPoint_iff`: full dualizability.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Morita

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral CobordismGeneral.Algebras

variable {k : Type u} [Field k] {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2}
  (i : moritaModel k ⟶ C)

/-- The object of an algebra in a target of the model. -/
abbrev completedPoint (A : Alg2.{u} k) : (C.obj (1 : ℕ)).Obj :=
  objMap (i.app (1 : ℕ)) (algPoint A)

variable {i} (hi : ∀ m, IsCompletion (i.app m))

include hi

/-- Every object of a completion of the model is equivalent to that of an algebra. -/
theorem exists_isEquivalentObj_completedPoint (x : (C.obj (1 : ℕ)).Obj) :
    ∃ A : Alg2.{u} k, IsEquivalentObj (C.obj (1 : ℕ)) x (completedPoint i A) := by
  have eqv := equivalence_isEquivalentObj (hi (1 : ℕ)).2.1.1
  obtain ⟨y, hy⟩ := (hi (1 : ℕ)).2.2.1 x
  obtain ⟨A, hA⟩ := exists_isEquivalentObj_algPoint y
  exact ⟨A, eqv.trans (eqv.symm hy) (isEquivalentObj_objMap (i.app (1 : ℕ)) hA)⟩

/-- Between two morphisms of the objects of algebras the space of 2-morphisms is discrete. -/
theorem isHomotopicallyDiscrete_completedHomSpace (A B : Alg2.{u} k)
    (f g : ((C.obj (1 : ℕ)).homSpace (completedPoint i A) (completedPoint i B)).Obj) :
    IsHomotopicallyDiscrete (((C.obj (1 : ℕ)).homSpace (completedPoint i A)
      (completedPoint i B)).homSpace f g).core :=
  have hL := liftsIsoPairs_familyFunctor (k := k) (m := (1 : ℕ))
  isHomotopicallyDiscrete_homSpace_of_isCompletion (hi (1 : ℕ))
    (isCompleteNFoldSegal_homSpace_doubleNerve hL _ _)
    (isHomotopicallyDiscrete_homSpace_homSpace_doubleNerve hL) f g

/-- The homotopy categories of morphisms between the objects of algebras are the categories of
bimodules, identities being regular bimodules and composites relative tensor products. -/
theorem exists_completedHomEquiv :
    ∃ Φ : ∀ A B : Alg2.{u} k,
        hoCat ((C.obj (1 : ℕ)).homSpace (completedPoint i A) (completedPoint i B)) ≌ (A ⟶ B),
      (∀ A a, IsIdentityArrow (C.obj (1 : ℕ)) a → Nonempty ((Φ A A).functor.obj a ≅ 𝟙 A)) ∧
      ∀ A B D a b c, IsCompositeArrow (C.obj (1 : ℕ)) a b c →
        Nonempty ((Φ A D).functor.obj c ≅
          (Φ A B).functor.obj a ≫ (Φ B D).functor.obj b) :=
  exists_homEquivalences (hi (1 : ℕ)) algPoint
    (fun _ _ => isEquivalence_hoCat_map_homSpaceMap (hi (1 : ℕ)) _ _) modelHomEquiv
    nonempty_modelHomEquiv_idHom_iso nonempty_modelHomEquiv_comp_iso

/-- The objects of two algebras are equivalent exactly when the algebras are Morita equivalent. -/
theorem isEquivalentObj_completedPoint_iff (A B : Alg2.{u} k) :
    IsEquivalentObj (C.obj (1 : ℕ)) (completedPoint i A) (completedPoint i B) ↔
      Nonempty (Bicategory.Equivalence A B) := by
  obtain ⟨Φ, hid, hcomp⟩ := exists_completedHomEquiv hi
  exact isEquivalentObj_iff_nonempty_equivalence (hi (1 : ℕ)).2.1 (completedPoint i) Φ hid hcomp A B

/-- The object of an algebra is fully dualizable exactly when the algebra is Morita equivalent to
a finite-dimensional separable one. -/
theorem isFullyDualizable_completedPoint_iff (hC : IsSymmetricMonoidal C) (A : Alg2.{u} k) :
    IsFullyDualizable C (completedPoint i A) ↔ ∃ B : Alg2.{u} k, Module.Finite k B.carrier ∧
      Frobenius.IsSeparableAlgebra k B.carrier ∧ Nonempty (Bicategory.Equivalence A B) := by
  have hG := isSegalCategories_familyFunctor k
  refine ⟨fun h => ?_, fun ⟨B, hB, hs, he⟩ => ?_⟩
  · obtain ⟨F, hF, hs, he⟩ := exists_finiteSeparable_of_isFullyDualizable i hi h
    have eqv := equivalence_isEquivalentObj (hG.isSymmetricMonoidal_gammaDoubleNerve.1 (1 : ℕ))
    exact ⟨F.objAlg, hF, hs, (isEquivalentObj_completedPoint_iff hi A F.objAlg).1
      (isEquivalentObj_objMap (i.app (1 : ℕ)) (eqv.trans (eqv.symm he)
        (isEquivalentObj_doubleNervePoint_of_iso _ F.isoObjFamily)))⟩
  · exact IsFullyDualizable.of_isEquivalentObj hC
      (isFullyDualizable_algPoint i hG
        ⟨admitsAdjoints_deloopingSpace_finiteSeparable, hasAdjoints_finiteSeparable k⟩ hB hs)
      ((equivalence_isEquivalentObj (hi (1 : ℕ)).2.1.1).symm
        ((isEquivalentObj_completedPoint_iff hi A B).2 he))

end StandardForms.AnySize.Algebras

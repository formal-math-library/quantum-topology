import Canon.CobordismGeneral.Algebras.Proofs.Components
import Canon.CobordismGeneral.Algebras.Proofs.Nerve
import Canon.StandardForms.AnySize.Algebras.Proofs.Subcategory

/-!
# Objects of the subobject with duals are fully dualizable

If the nerve of the full subobject cut out by a closed property of strings has duals, then in
every target of the nerve of the whole the objects whose constant string has the property are
fully dualizable.

## Main results

* `StandardForms.AnySize.Algebras.IsStringClosed.subProp_zero`
* `StandardForms.AnySize.Algebras.isFullyDualizable_of_string`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}
  {Q : ObjectProperty ((G.obj (1 : ℕ)).obj (op ⦋1⦌))}

/-- A vertex at `⟨1⟩` lies in the subobject when its constant string has the property. -/
theorem IsStringClosed.subProp_zero (hQ : IsStringClosed G Q) (x : (G.obj (1 : ℕ)).obj (op ⦋0⦌))
    (hx : Q (((G.obj (1 : ℕ)).map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.obj x)) :
    subProp G Q (1 : ℕ) (op ⦋0⦌) x := fun g e => by
  rw [show e = SimplexCategory.σ (0 : Fin 1) from Subsingleton.elim _ _, ← app_obj_map g]
  refine hQ.labels 1 _ (fun β => ?_) g
  have hβ : SegalGamma.segalMorphism 1 β = @CategoryStruct.id SegalGamma _ (1 : ℕ) :=
    SegalGamma.hom_ext (by decide +revert)
  rw [hβ, G.map_id]
  exact hx

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (i : gammaDoubleNerve G ⟶ C)
  (hD : IsSymmetricMonoidal (gammaDoubleNerve (fullSub G Q)))
  (hd : HasDuals (gammaDoubleNerve (fullSub G Q))) (hQ : IsStringClosed G Q)
  {x : (G.obj (1 : ℕ)).obj (op ⦋0⦌)}
  (hx : Q (((G.obj (1 : ℕ)).map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.obj x))

include hD hd hQ hx

/-- When the subobject has duals, a vertex whose constant string has the property gives a fully
dualizable object of every target of the whole. -/
theorem isFullyDualizable_of_string :
    IsFullyDualizable C (objMap (i.app (1 : ℕ)) (doubleNervePoint (G.obj (1 : ℕ)) x)) := by
  have h := isFullyDualizable_objMap (Functor.whiskerRight (fullSubι G Q) doubleNerveFunctor ≫ i)
    hD hd (doubleNervePoint ((fullSub G Q).obj (1 : ℕ)) ⟨x, hQ.subProp_zero x hx⟩)
  have e : ((doubleNerveFunctor.map ((fullSubι G Q).app (1 : ℕ))).app (op (zeroIndex 2))).app
      (op ⦋0⦌) (doubleNervePoint ((fullSub G Q).obj (1 : ℕ)) ⟨x, hQ.subProp_zero x hx⟩) =
      doubleNervePoint (G.obj (1 : ℕ)) x :=
    doubleNerveFunctor_map_doubleNervePoint _ _
  exact (congrArg (fun y => IsFullyDualizable C (objMap (i.app (1 : ℕ)) y)) e) ▸ h

end StandardForms.AnySize.Algebras

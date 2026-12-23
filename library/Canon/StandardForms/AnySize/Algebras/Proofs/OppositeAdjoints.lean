import Canon.StandardForms.AnySize.Algebras.Proofs.DualWord
import Canon.StandardForms.AnySize.Algebras.Proofs.Model

/-!
# Adjoints for the finite separable algebras in the bar construction

The finite separable strings satisfy the Segal hypotheses and lift along vertices.  When for
every finite separable algebra its word of four letters is an adjunction cell of the bar
construction, every object is the left member of an adjoint pair with its opposite and the right
member of one with its opposite, so the bar construction has adjoints for 1-morphisms.

## Main results

* `StandardForms.AnySize.Algebras.isSegalCategories_separableFunctor`
* `StandardForms.AnySize.Algebras.liftsAllVertices_separableFunctor`
* `StandardForms.AnySize.Algebras.admitsAdjoints_of_forall_dualWord`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1}}
  {Q : ObjectProperty ((G.obj (1 : ℕ)).obj (op ⦋1⦌))}

/-- A closed full subobject lifts along vertices when the whole object does. -/
theorem IsStringClosed.liftsVertices (hQ : IsStringClosed G Q) {m : SegalGamma} {p : ℕ}
    (h : LiftsVertices (G.obj m) p) : LiftsVertices ((fullSub G Q).obj m) p := by
  intro x b β
  obtain ⟨y, e, he, hmap⟩ := h x.obj (fun i => (b i).obj)
    fun i => (subProp G Q m (op ⦋0⦌)).ι.mapIso (β i)
  refine ⟨⟨y, hQ.subProp_of_iso e x.property⟩, ObjectProperty.isoMk _ e,
    fun i => ObjectProperty.FullSubcategory.ext (he i), fun i => ObjectProperty.hom_ext _ ?_⟩
  refine (hmap i).trans (congrArg ((β i).hom.hom ≫ ·) ?_)
  exact (eqToHom_hom_eq (ObjectProperty.FullSubcategory.ext (he i) :
    (⟨_, subProp_map _ y (hQ.subProp_of_iso e x.property)⟩ :
      (subProp G Q m (op ⦋0⦌)).FullSubcategory) = b i).symm).symm

variable (k : Type u) [Field k]

/-- The finite separable strings satisfy the Segal hypotheses. -/
theorem isSegalCategories_separableFunctor : IsSegalCategories (separableFunctor k) :=
  (isSegalCategories_familyFunctor (k := k)).fullSub isStringClosed_finiteSeparableString

/-- The finite separable strings lift along vertices at every set of labels. -/
theorem liftsAllVertices_separableFunctor : LiftsAllVertices (separableFunctor k) :=
  fun m p => isStringClosed_finiteSeparableString.liftsVertices
    (liftsVertices_familyFunctor k m p)

variable {k}

/-- The bar construction of the finite separable strings has adjoints for 1-morphisms when the
words of four letters are adjunction cells. -/
theorem admitsAdjoints_of_forall_dualWord
    (h : ∀ (A : Alg2.{u} k) [Module.Finite k A.carrier]
      (hA : Frobenius.IsSeparableAlgebra k A.carrier),
      AdmitsAdjoints.IsAdjunctionCell (barColumns (separableFunctor k))
        (isoNervePoint (dualWord hA))) :
    AdmitsAdjoints 1 (deloopingSpace (gammaDoubleNerve (separableFunctor k))) := by
  refine admitsAdjoints_of_forall_barColumns fun x => ?_
  have hfin : Module.Finite k (sepAlg x).carrier := (finite_separable_sepAlg x).1
  have hsep : Frobenius.IsSeparableAlgebra k (sepAlg x).carrier := (finite_separable_sepAlg x).2
  have hL := liftsAllVertices_separableFunctor k
  constructor
  · let A : Alg2.{u} k := oppositeAlg (sepAlg x)
    have : Module.Finite k A.carrier := inferInstanceAs (Module.Finite k (sepAlg x).carrierᵐᵒᵖ)
    have hA : Frobenius.IsSeparableAlgebra k A.carrier := isSeparableAlgebra_op hsep
    let W := dualWord hA
    have hlab : edgeLabels (SimplexCategory.mkOfLe (n := 4) 2 (2 ⊔ 3) le_sup_left) =
        Labels.single 2 :=
      Labels.ext fun i => (show ∀ i : Fin 5, cutIndex (SimplexCategory.mkOfLe (n := 4) 2
        (2 ⊔ 3) le_sup_left).toOrderHom i = (0 : Fin 1).succ ↔ i = (2 : Fin 4).succ by decide) i
    exact ⟨_, isAdjointPair_barColumns hL (h A hA) (Iso.refl _)
      (sepIso (a := x) (b := chainEdge (barObjects (separableFunctor k)) W 2 3)
        ((AlgEquiv.opOp k (sepAlg x).carrier).trans ((oddEquiv A 2 (by decide)).trans
          ((dualFamily A).labEquiv hlab.symm))))⟩
  · let W := dualWord hsep
    have hlab : edgeLabels (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 2) le_sup_left) =
        Labels.single 1 :=
      Labels.ext fun i => (show ∀ i : Fin 5, cutIndex (SimplexCategory.mkOfLe (n := 4) 1
        (1 ⊔ 2) le_sup_left).toOrderHom i = (0 : Fin 1).succ ↔ i = (1 : Fin 4).succ by decide) i
    exact ⟨_, isAdjointPair_barColumns hL (h (sepAlg x) hsep)
      (sepIso (a := x) (b := chainEdge (barObjects (separableFunctor k)) W 1 2)
        ((evenEquiv (sepAlg x) 1 (by decide)).trans
          ((dualFamily (sepAlg x)).labEquiv hlab.symm)))
      (Iso.refl _)⟩

end StandardForms.AnySize.Algebras

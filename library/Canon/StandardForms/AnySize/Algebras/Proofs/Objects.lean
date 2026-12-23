import Canon.StandardForms.AnySize.Algebras.Proofs.FamilyExtension
import Canon.StandardForms.AnySize.Algebras.Proofs.FamilySegalMap
import Canon.CobordismGeneral.Algebras.Proofs.Nerve
import Canon.StandardForms.AnySize.Algebras.Proofs.PointChain
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The objects of algebras

A family over `⟨1⟩` with no steps has one algebra, that of its chain at the single label, and is
determined by it up to isomorphism.  Every algebra gets such a family, whose algebra is isomorphic
to the given one.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Family.objAlg F`: the algebra of a family over `⟨1⟩` with no
  steps.
* `StandardForms.AnySize.Algebras.objFamily A`: the family of an algebra.
* `StandardForms.AnySize.Algebras.objFamilyEquiv`: its algebra is the given one.
* `StandardForms.AnySize.Algebras.Family.isoObjFamily`: every family is the one of its algebra.
* `StandardForms.AnySize.Algebras.algPoint A`: the object of the model given by an algebra; every
  object is equivalent to one of these (`exists_isEquivalentObj_algPoint`).
-/

universe u v

open CategoryTheory Simplicial Opposite Morita HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

open Labels

variable {k : Type u} [Field k]

namespace Family

/-- The algebra of a family over `⟨1⟩` with no steps: that of its chain at the single label. -/
abbrev objAlg (F : Family k 1 0) : Alg2.{u} k :=
  (F.chain (single (0 : Fin 1))).vertexAlg 0

/-- Families over `⟨1⟩` with no steps with isomorphic algebras are isomorphic. -/
def isoOfAlgEquiv {F G : Family k 1 0} (e : F.objAlg.carrier ≃ₐ[k] G.objAlg.carrier) : F ≅ G :=
  (evalAt k (single (0 : Fin 1))).preimageIso (pointIso e)

end Family

/-- The family over `⟨1⟩` with no steps of an algebra. -/
def objFamily (A : Alg2.{u} k) : Family k 1 0 :=
  familyOfChains fun _ : Fin 1 => constChain A 0

/-- The algebra of the family of an algebra is that algebra. -/
def objFamilyEquiv (A : Alg2.{u} k) : A.carrier ≃ₐ[k] (objFamily A).objAlg.carrier :=
  (constChainEquiv A 0).trans
    (Chain.Hom.vertexEquiv (familyOfChainsSingle (fun _ : Fin 1 => constChain A 0) 0).inv 0)

/-- Every family over `⟨1⟩` with no steps is isomorphic to the family of its algebra. -/
def Family.isoObjFamily (F : Family k 1 0) : F ≅ objFamily F.objAlg :=
  Family.isoOfAlgEquiv (objFamilyEquiv F.objAlg)

section Points

/-- An isomorphism of objects at `[0]` of a simplicial category joins the two objects of its
nerve by an edge, so these are equivalent. -/
theorem isEquivalentObj_doubleNervePoint_of_iso (G : SimplexCategoryᵒᵖ ⥤ Cat.{v, v})
    {a b : G.obj (op ⦋0⦌)} (e : a ≅ b) :
    IsEquivalentObj (doubleNerve G) (doubleNervePoint G a) (doubleNervePoint G b) :=
  isEquivalentObj_of_nonempty_edge _
    ⟨nerve.edgeMk (⟨ComposableArrows.isoMk₀ e⟩ :
      Core.mk (ComposableArrows.mk₀ a) ⟶ Core.mk (ComposableArrows.mk₀ b))⟩

/-- The object of the model given by an algebra. -/
def algPoint (A : Alg2.{u} k) : ((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).Obj :=
  doubleNervePoint _ (objFamily A)

/-- Every object of the model is equivalent to that of an algebra. -/
theorem exists_isEquivalentObj_algPoint
    (x : ((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).Obj) :
    ∃ A : Alg2.{u} k,
      IsEquivalentObj ((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)) x (algPoint A) := by
  obtain ⟨F, rfl⟩ := (bijective_doubleNervePoint ((familyFunctor k).obj (1 : ℕ))).2 x
  exact ⟨F.objAlg, isEquivalentObj_doubleNervePoint_of_iso _ (Family.isoObjFamily F)⟩

end Points

end StandardForms.AnySize.Algebras

/-
The morphisms of families and the isomorphisms between them that a right action of a monoidal
category on a locally presentable linear category gives.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Canon.PrTensor.AlgebraCells

/-!
# The cells of a module category in `PrOp k`

Let `A` and `M` be locally presentable `k`-linear categories, `A` with a monoidal structure
and `M` with a right action of `A`, both cocontinuous and linear in each variable.  In the
(2,1)-category `PrTensor.PrOp.Fam k` of finite families of such categories, the structure of
the module category `M` is carried by the following morphisms of families and isomorphisms
between them.

* `PrOp.Fam.actionHom A M hM : (M, A) ⟶ (M)`, the action `(m, a) ↦ m ⊙ᵣ a`.
* `PrOp.Fam.actionLeftHom A M hM`, `PrOp.Fam.actionTensorHom A M hA : (M, A, A) ⟶ (M, A)`,
  the action of the first of two objects and the tensor product of the two objects;
  `PrOp.Fam.actionUnitHom A M : (M) ⟶ (M, A)`, the unit object added.
* `PrOp.Fam.actionAssocCell A M hA hM`, `PrOp.Fam.actionUnitCell A M hM`: the associator and
  the unitor of the action, as isomorphisms between composites of these morphisms.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

open MonoidalRightAction

section Naturality

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalRightAction C D]

theorem actionAssocIso_naturality_whisker {m m' : D} {x x' y y' : C} (f : m ⟶ m')
    (a : x ⟶ x') (b : y ⟶ y') :
    (f ⊵ᵣ (x ⊗ y) ≫ m' ⊴ᵣ (a ▷ y ≫ x' ◁ b)) ≫ (αᵣ m' x' y').hom =
      (αᵣ m x y).hom ≫ ((f ⊵ᵣ x ≫ m' ⊴ᵣ a) ⊵ᵣ y ≫ (m' ⊙ᵣ x') ⊴ᵣ b) := by
  have h := actionAssocIso_hom_naturality f a b
  simp only [actionHom_def, tensorHom_def] at h
  exact h

theorem actionUnitIso_naturality_whisker {m m' : D} (f : m ⟶ m') :
    (f ⊵ᵣ 𝟙_ C ≫ m' ⊴ᵣ 𝟙 (𝟙_ C)) ≫ (ρᵣ m').hom = (ρᵣ m).hom ≫ f := by
  rw [actionHomRight_id, Category.comp_id, ← actionUnitIso_hom_naturality]

end Naturality

variable (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))

/-- The right action of `A` on `M`, as a morphism from the family `(M, A)` to the family
`(M)`: the functor of two variables `(m, a) ↦ m ⊙ᵣ a`. -/
def actionHom : pair M A ⟶ single M :=
  Hom.ofMulti (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip) hM

/-- The action of the first of two objects: the morphism from `(M, A, A)` to `(M, A)` with
functor `(m, a, b) ↦ (m ⊙ᵣ a, b)`. -/
def actionLeftHom : triple M A A ⟶ pair M A :=
  Hom.pairOfLeft (MonoidalRightAction.curriedAction A.carrier M.carrier).flip hM

/-- The tensor product of two objects next to an object of the module: the morphism from
`(M, A, A)` to `(M, A)` with functor `(m, a, b) ↦ (m, a ⊗ b)`. -/
def actionTensorHom : triple M A A ⟶ pair M A :=
  Hom.pairOfRight (curriedTensor A.carrier) hA

/-- The unit object added next to an object of the module: the morphism from `(M)` to
`(M, A)` with functor `m ↦ (m, 𝟙)`. -/
def actionUnitHom : single M ⟶ pair M A :=
  Hom.pairInl (𝟙_ A.carrier)

/-- The associator of the action of `A` on `M`, as an isomorphism of morphisms from
`(M, A, A)` to `(M)`: from `(m, a, b) ↦ m ⊙ᵣ (a ⊗ b)` to `(m, a, b) ↦ (m ⊙ᵣ a) ⊙ᵣ b`, with
components `αᵣ m a b`. -/
def actionAssocCell :
    actionTensorHom A M hA ≫ actionHom A M hM ⟶ actionLeftHom A M hM ≫ actionHom A M hM :=
  Hom.homOfMultiIso
    (funext fun o => by
      rcases o with _ | i
      · rfl
      · fin_cases i <;> rfl)
    (NatIso.ofComponents
      (fun x => αᵣ ((tripleFst M A A).obj x) ((tripleSnd M A A).obj x) ((tripleThd M A A).obj x))
      fun f => actionAssocIso_naturality_whisker ((tripleFst M A A).map f)
        ((tripleSnd M A A).map f) ((tripleThd M A A).map f))

/-- The unitor of the action of `A` on `M`, as an isomorphism of morphisms from `(M)` to
`(M)`: from `m ↦ m ⊙ᵣ 𝟙` to the identity, with components `ρᵣ m`. -/
def actionUnitCell : actionUnitHom A M ≫ actionHom A M hM ⟶ 𝟙 (single M) :=
  Hom.homOfMultiIso
    (funext fun o => by
      rcases o with _ | i
      · rfl
      · fin_cases i; rfl)
    (NatIso.ofComponents (fun x => ρᵣ ((singleVal M).obj x))
      fun f => actionUnitIso_naturality_whisker ((singleVal M).map f))

end PrOp.Fam

end PrTensor

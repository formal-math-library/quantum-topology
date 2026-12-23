/-
The morphisms of families and the isomorphisms between them that a monoidal, braided or
balanced structure on a locally presentable linear category gives.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.PrTensor.OperadPairs
import Canon.PrTensor.OperadTriangles

/-!
# The cells of a braided monoidal category in `PrOp k`

Let `A` be a locally presentable `k`-linear category with a monoidal structure whose tensor
product is cocontinuous and linear in each variable.  In the (2,1)-category
`PrTensor.PrOp.Fam k` of finite families of such categories, the structure of `A` is carried
by the following morphisms of families and isomorphisms between them.

* `PrOp.Fam.tensorHom A hA : (A, A) ⟶ (A)`, the tensor product, and
  `PrOp.Fam.unitHom A : () ⟶ (A)`, the unit object.
* `PrOp.Fam.tensorLeftHom A hA`, `PrOp.Fam.tensorRightHom A hA : (A, A, A) ⟶ (A, A)`, the
  tensor product of the first two and of the last two of three variables;
  `PrOp.Fam.unitLeftHom A`, `PrOp.Fam.unitRightHom A : (A) ⟶ (A, A)`, the unit object added on
  the left and on the right.
* `PrOp.Fam.associatorCell A hA`, `PrOp.Fam.leftUnitorCell A hA`,
  `PrOp.Fam.rightUnitorCell A hA`: the associator and the unitors, as isomorphisms between
  composites of these morphisms.
* `PrOp.Fam.braidingCell A hA`: the braiding, from the tensor product to the exchange
  followed by the tensor product.
* `PrOp.Fam.twistCell A θ`: an automorphism `θ` of the identity functor of `A`, as an
  automorphism of the identity morphism of `(A)`.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

section Naturality

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem associator_naturality_whisker {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂)
    (c : X₃ ⟶ Y₃) :
    ((a ▷ X₂ ≫ Y₁ ◁ b) ▷ X₃ ≫ (Y₁ ⊗ Y₂) ◁ c) ≫ (α_ Y₁ Y₂ Y₃).hom =
      (α_ X₁ X₂ X₃).hom ≫ (a ▷ (X₂ ⊗ X₃) ≫ Y₁ ◁ (b ▷ X₃ ≫ Y₂ ◁ c)) := by
  simp

theorem leftUnitor_naturality_whisker {X Y : C} (f : X ⟶ Y) :
    (𝟙 (𝟙_ C) ▷ X ≫ 𝟙_ C ◁ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  simp

theorem rightUnitor_naturality_whisker {X Y : C} (f : X ⟶ Y) :
    (f ▷ 𝟙_ C ≫ Y ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  simp

theorem braiding_naturality_whisker [BraidedCategory C] {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁)
    (b : X₂ ⟶ Y₂) :
    (a ▷ X₂ ≫ Y₁ ◁ b) ≫ (β_ Y₁ Y₂).hom = (β_ X₁ X₂).hom ≫ (b ▷ X₁ ≫ Y₂ ◁ a) := by
  simp [whisker_exchange]

end Naturality

variable (A : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))

/-- The tensor product of `A`, as a morphism from the family `(A, A)` to the family `(A)`:
the functor of two variables `(x, y) ↦ x ⊗ y`. -/
def tensorHom : pair A A ⟶ single A :=
  Hom.ofMulti (uncurry₂ (curriedTensor A.carrier)) hA

/-- The unit object of `A`, as a morphism from the empty family to the family `(A)`. -/
def unitHom : empty k ⟶ single A :=
  Hom.ofObj (𝟙_ A.carrier)

/-- The tensor product of the first two of three variables: the morphism from `(A, A, A)` to
`(A, A)` with functor `(x, y, z) ↦ (x ⊗ y, z)`. -/
def tensorLeftHom : triple A A A ⟶ pair A A :=
  Hom.pairOfLeft (curriedTensor A.carrier) hA

/-- The tensor product of the last two of three variables: the morphism from `(A, A, A)` to
`(A, A)` with functor `(x, y, z) ↦ (x, y ⊗ z)`. -/
def tensorRightHom : triple A A A ⟶ pair A A :=
  Hom.pairOfRight (curriedTensor A.carrier) hA

/-- The unit object added on the left: the morphism from `(A)` to `(A, A)` with functor
`x ↦ (𝟙, x)`. -/
def unitLeftHom : single A ⟶ pair A A :=
  Hom.pairInr (𝟙_ A.carrier)

/-- The unit object added on the right: the morphism from `(A)` to `(A, A)` with functor
`x ↦ (x, 𝟙)`. -/
def unitRightHom : single A ⟶ pair A A :=
  Hom.pairInl (𝟙_ A.carrier)

/-- The associator of `A`, as an isomorphism of morphisms from `(A, A, A)` to `(A)`: from
`(x, y, z) ↦ (x ⊗ y) ⊗ z` to `(x, y, z) ↦ x ⊗ (y ⊗ z)`, with components `α_ x y z`. -/
def associatorCell :
    tensorLeftHom A hA ≫ tensorHom A hA ⟶ tensorRightHom A hA ≫ tensorHom A hA :=
  Hom.homOfMultiIso
    (funext fun o => by
      rcases o with _ | i
      · rfl
      · fin_cases i <;> rfl)
    (NatIso.ofComponents
      (fun x => α_ ((tripleFst A A A).obj x) ((tripleSnd A A A).obj x) ((tripleThd A A A).obj x))
      fun f => associator_naturality_whisker ((tripleFst A A A).map f) ((tripleSnd A A A).map f)
        ((tripleThd A A A).map f))

/-- The left unitor of `A`, as an isomorphism of morphisms from `(A)` to `(A)`: from
`x ↦ 𝟙 ⊗ x` to the identity, with components `λ_ x`. -/
def leftUnitorCell : unitLeftHom A ≫ tensorHom A hA ⟶ 𝟙 (single A) :=
  Hom.homOfMultiIso
    (funext fun o => by
      rcases o with _ | i
      · rfl
      · fin_cases i; rfl)
    (NatIso.ofComponents (fun x => λ_ ((singleVal A).obj x))
      fun f => leftUnitor_naturality_whisker ((singleVal A).map f))

/-- The right unitor of `A`, as an isomorphism of morphisms from `(A)` to `(A)`: from
`x ↦ x ⊗ 𝟙` to the identity, with components `ρ_ x`. -/
def rightUnitorCell : unitRightHom A ≫ tensorHom A hA ⟶ 𝟙 (single A) :=
  Hom.homOfMultiIso
    (funext fun o => by
      rcases o with _ | i
      · rfl
      · fin_cases i; rfl)
    (NatIso.ofComponents (fun x => ρ_ ((singleVal A).obj x))
      fun f => rightUnitor_naturality_whisker ((singleVal A).map f))

/-- The braiding of `A`, as an isomorphism of morphisms from `(A, A)` to `(A)`: from the
tensor product `(x, y) ↦ x ⊗ y` to the exchange followed by the tensor product,
`(x, y) ↦ y ⊗ x`, with components `β_ x y`. -/
def braidingCell [BraidedCategory A.carrier] :
    tensorHom A hA ⟶ Hom.swap A A ≫ tensorHom A hA :=
  Hom.homOfMultiIso
    (funext fun o => by
      rcases o with _ | i
      · rfl
      · fin_cases i <;> rfl)
    (NatIso.ofComponents (fun x => β_ ((pairFst A A).obj x) ((pairSnd A A).obj x))
      fun f => braiding_naturality_whisker ((pairFst A A).map f) ((pairSnd A A).map f))

/-- An automorphism `θ` of the identity functor of `A`, as an automorphism of the identity
morphism of the family `(A)`, with components `θ_x`. -/
def twistCell (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) : 𝟙 (single A) ⟶ 𝟙 (single A) :=
  Hom.homOfMultiIso rfl
    (NatIso.ofComponents (fun x => θ.app ((singleVal A).obj x))
      fun f => θ.hom.naturality ((singleVal A).map f))

end PrOp.Fam

end PrTensor

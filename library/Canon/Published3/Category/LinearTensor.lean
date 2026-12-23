/-
The universal property of the linear product of two linear categories.
-/
import Canon.CategoryTheory.Linear.LinearTensor
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Bilinear functors and the linear product of two linear categories

The linear product `C ⊗ D` of two `k`-linear categories has the pairs `(X, Y)` as objects and the
tensor products `Hom(X, X') ⊗ Hom(Y, Y')` as spaces of morphisms.  The functor `(X, Y) ↦ (X, Y)`,
`(f, g) ↦ f ⊗ g` is linear in each variable, and it is universal with this property: the functors
of two variables on `C` and `D` that are linear in each of them are its composites with the linear
functors on `C ⊗ D`, and their natural transformations are those of the linear functors.

## Main definitions

* `Published3.LinearTensor.pair`: the functor `(f, g) ↦ f ⊗ g` of two variables.
* `Published3.LinearTensor.natTrans`: the natural transformation of functors on `C ⊗ D` given by a
  family that is natural for the morphisms `f ⊗ g`.
* `Published3.LinearTensor.lift`: the linear functor on `C ⊗ D` given by a bilinear functor.
-/

noncomputable section

namespace Published3.LinearTensor

open CategoryTheory
open scoped TensorProduct

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- The canonical functor of two variables from the `k`-linear categories `C` and `D` to their
linear product.  It sends the objects `X` and `Y` to the pair `(X, Y)` and the morphisms `f` and `g`
to `f ⊗ g`.

See more: rouquier-2-kac-moody p.6
See more: standard notion (Kelly, Basic Concepts of Enriched Category Theory, §1.4: tensor product of categories) -/
def pair : C ⥤ D ⥤ LinearTensor k C D :=
  Functor.curry.obj
    { obj := fun X => ⟨X.1, X.2⟩
      map := fun f => f.1 ⊗ₜ[k] f.2
      map_id := fun _ => rfl
      map_comp := fun {X Y Z} f g => by
        change _ = LinearTensor.compₗ ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩ ⟨Z.1, Z.2⟩ _ _
        simp [LinearTensor.compₗ] }

variable {k C D} {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- The natural transformation between two additive functors on the linear product of `C` and `D`
given by a family of morphisms that is natural for the morphisms `f ⊗ g`: as these generate the
morphisms of the linear product under sums, the family is natural for all of them.

See more: standard notion (Kelly, Basic Concepts of Enriched Category Theory, §1.4: tensor product of categories) -/
def natTrans {F G : LinearTensor k C D ⥤ E} [F.Additive] [G.Additive]
    (α : ∀ X, F.obj X ⟶ G.obj X)
    (h : ∀ {X Y : LinearTensor k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd),
      F.map (f ⊗ₜ[k] g : X ⟶ Y) ≫ α Y = α X ≫ G.map (f ⊗ₜ[k] g : X ⟶ Y)) : F ⟶ G where
  app := α
  naturality X Y t := by
    refine TensorProduct.induction_on t ?_ (fun f g => h f g) fun t t' ht ht' => ?_
    · change F.map (0 : X ⟶ Y) ≫ α Y = α X ≫ G.map (0 : X ⟶ Y)
      simp
    · rw [F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, ht, ht']

variable [Linear k E] (F : C ⥤ D ⥤ E) [∀ X, (F.obj X).Additive] [∀ X, (F.obj X).Linear k]
  [∀ Y, (F.flip.obj Y).Additive] [∀ Y, (F.flip.obj Y).Linear k]

/-- The action of a bilinear functor `F` on the morphisms of the linear product: the linear map that
sends `f ⊗ g`, for `f : X ⟶ X'` and `g : Y ⟶ Y'`, to `F(f, g)`, the composite of `F(f, Y)` and
`F(X', g)`. -/
def liftHom (X Y : LinearTensor k C D) :
    (X ⟶ Y) →ₗ[k] ((F.obj X.fst).obj X.snd ⟶ (F.obj Y.fst).obj Y.snd) :=
  TensorProduct.lift ((Linear.comp _ _ _).compl₁₂ ((F.flip.obj X.snd).mapLinearMap k)
    ((F.obj Y.fst).mapLinearMap k))

/-- The value of a bilinear functor on `f ⊗ g`. -/
theorem liftHom_tmul {X Y : LinearTensor k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    liftHom F X Y (f ⊗ₜ[k] g) = (F.map f).app X.snd ≫ (F.obj Y.fst).map g :=
  rfl

/-- The linear functor on the linear product of `C` and `D` given by a functor `F` of two variables
that is `k`-linear in each variable.  It sends the pair `(X, Y)` to `F(X, Y)` and `f ⊗ g` to
`F(f, g)`.

See more: rouquier-2-kac-moody p.6
See more: standard notion (Kelly, Basic Concepts of Enriched Category Theory, §1.4: tensor product of categories)
Convention: the first source takes the additive closure of the category of pairs afterwards; into an additive category both have the same linear functors. -/
def lift : LinearTensor k C D ⥤ E where
  obj X := (F.obj X.fst).obj X.snd
  map {X Y} t := liftHom F X Y t
  map_id X := by
    change (F.map (𝟙 X.fst)).app X.snd ≫ (F.obj X.fst).map (𝟙 X.snd) = 𝟙 _
    simp
  map_comp {X Y Z} s t := by
    change liftHom F X Z (LinearTensor.compₗ X Y Z s t) = _
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp [hs, hs']
    | tmul f g =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp [ht, ht']
      | tmul f' g' =>
        have : LinearTensor.compₗ X Y Z (f ⊗ₜ g) (f' ⊗ₜ g') = (f ≫ f') ⊗ₜ[k] (g ≫ g') := by
          simp [LinearTensor.compₗ]
        rw [this, liftHom_tmul, liftHom_tmul, liftHom_tmul]
        simp

/-- The functor given by a bilinear functor is additive. -/
instance additiveLift : (lift (k := k) F).Additive where
  map_add {X Y} := map_add (liftHom F X Y) _ _

/-- The functor given by a bilinear functor is linear. -/
instance linearLift : (lift (k := k) F).Linear k where
  map_smul {X Y} t r := map_smul (liftHom F X Y) r t

end Published3.LinearTensor

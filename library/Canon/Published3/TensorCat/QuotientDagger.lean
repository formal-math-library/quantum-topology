/-
The dagger of the quotient of a monoidal category by a tensor ideal.
-/
import Canon.TensorCat.QuotientMonoidal
import Canon.TensorCat.Unitary

/-!
# The dagger of a quotient

The unitary structure of the fusion category of a quantum group comes from the adjoints of
homomorphisms of representations with forms.  These adjoints pass to the quotient by the negligible
homomorphisms, which is the fusion category.

## Main definition

* `Published3.quotientDagger J hJ`: the dagger of the quotient by a tensor ideal.
-/

universe v u

namespace Published3

open CategoryTheory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C]

/-- The **dagger of the quotient** of a complex linear monoidal category with a dagger by a tensor
ideal `J` that contains the adjoints of its members, for example by the ideal of the negligible
morphisms: the adjoint of the class of `f` is the class of `f†`.  If the dagger of the category
respects the tensor product and the structural isomorphisms, so does that of the quotient.

See more: standard notion (Wenzl, C* tensor categories from quantum groups) -/
@[instance_reducible]
noncomputable def quotientDagger (J : TensorIdeal ℂ C)
    (hJ : ∀ {X Y : C} {f : X ⟶ Y}, f ∈ J.hom X Y → DaggerCategory.dagger f ∈ J.hom Y X) :
    DaggerCategory J.Quotient where
  dagger {X Y} :=
    { toFun := Quot.lift (fun f => J.quotientFunctor.map (DaggerCategory.dagger f)) fun f g h =>
        (J.quotientFunctor_map_eq_iff _ _).2
          (map_sub DaggerCategory.dagger f g ▸ hJ ((HomRel.compClosure_iff_self _ _ _).1 h))
      map_add' := by
        rintro ⟨f⟩ ⟨g⟩
        exact (congrArg J.quotientFunctor.map (map_add DaggerCategory.dagger f g)).trans
          J.quotientFunctor.map_add
      map_smul' := by
        rintro c ⟨f⟩
        exact (congrArg J.quotientFunctor.map (map_smulₛₗ DaggerCategory.dagger c f)).trans
          (J.quotientFunctor.map_smul _ _) }
  dagger_comp := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨f⟩ ⟨g⟩
    exact (congrArg J.quotientFunctor.map (DaggerCategory.dagger_comp f g)).trans
      (J.quotientFunctor.map_comp _ _)
  dagger_dagger := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    exact congrArg J.quotientFunctor.map (DaggerCategory.dagger_dagger f)

end Published3

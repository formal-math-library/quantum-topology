/-
Tests for the Maslov extension of the bordism category.
-/
import Canon.Published2.Bordism.CentralExtension.Sanity
import Canon.Published2.ExtendedSurface.MaslovExtension
import Canon.Published2.ExtendedSurface.Monoidal.Sanity

/-!
# Tests for the Maslov extension of the bordism category

* An integer acts on a morphism by adding to its weight, so the lifts of a bordism between two
  extended surfaces are the integers, by their weights.
* The automorphisms of an extended surface over the identity are the cylinders with a weight, and
  they commute with all endomorphisms: this is the central extension of the mapping class group.
* **The weight zero is no section**: between three lines of the torus, the lifts of weight zero of
  the identity do not compose to the lift of weight zero.
* The lifts of the closed bordism `S³` are the 3-spheres with a weight.
-/

noncomputable section

namespace Published2.ExtendedSurface.MaslovExtensionSanity

open BordismB CategoryTheory MonoidalCategory Manifold.FlatTorus
open CategorySanity MonoidalSanity Published2.Bordism.CentralExtensionSanity

attribute [local instance] category monoidalCategory symmetricCategory

variable {S T : ExtendedSurface}

/-- The objects of the Maslov extension are the extended surfaces, and its forgetful functor drops
the Lagrangian subspaces and the weights. -/
theorem forget_maslovExtension :
    maslovExtension.Obj = ExtendedSurface ∧ maslovExtension.forget = forget ∧
      maslovExtension.scalar = weightEnd :=
  ⟨rfl, rfl, rfl⟩

/-- The integer `n` acts on a morphism by adding `n` to its weight. -/
theorem act_maslovExtension (n : ℤ) (f : S ⟶ T) :
    act maslovExtension (X := S) (Y := T) n f = ⟨Hom.bordism f, n + Hom.weight f⟩ :=
  (Iso.inv_comp_eq (λ_ S)).2 (weightEnd_tensorHom_comp n f)

/-- **The lifts of a bordism are the integers**, by their weights. -/
def liftsEquiv (f : S.surface ⟶ T.surface) : {g : S ⟶ T // forget.map g = f} ≃ ℤ where
  toFun g := Hom.weight g.1
  invFun n := ⟨⟨f, n⟩, rfl⟩
  left_inv g := Subtype.ext (Hom.ext g.2.symm rfl)
  right_inv _ := rfl

/-- The action of an integer on the lifts of a bordism is the addition of integers. -/
theorem liftsEquiv_act (f : S.surface ⟶ T.surface) (n : ℤ)
    (g : {g : S ⟶ T // forget.map g = f}) :
    liftsEquiv f ⟨act maslovExtension (X := S) (Y := T) n g.1,
      (forget_map_act maslovExtension n g.1).trans g.2⟩ = n + liftsEquiv f g :=
  congrArg Hom.weight (act_maslovExtension n g.1)

/-- **The central extension of the mapping class group.**  The automorphisms of an extended surface
over the identity are the cylinders with a weight, and they commute with all endomorphisms. -/
theorem endomorphisms_over_id (S : ExtendedSurface) :
    (∀ f : S ⟶ S, forget.map f = 𝟙 _ ↔ ∃ n : ℤ, f = ⟨BordismB.Hom.id S.surface, n⟩) ∧
      ∀ (n : ℤ) (f : S ⟶ S),
        (show S ⟶ S from ⟨BordismB.Hom.id S.surface, n⟩) ≫ f =
          f ≫ (show S ⟶ S from ⟨BordismB.Hom.id S.surface, n⟩) := by
  refine ⟨fun f => ⟨fun h => ⟨Hom.weight f, Hom.ext h rfl⟩, ?_⟩, fun n f => ?_⟩
  · rintro ⟨n, rfl⟩
    rfl
  · have h : (⟨BordismB.Hom.id S.surface, n⟩ : S ⟶ S) =
        act maslovExtension (X := S) (Y := S) n (𝟙 S) := by
      refine Eq.trans ?_ (act_maslovExtension n (𝟙 S)).symm
      exact Hom.ext rfl (add_zero n).symm
    rw [h]
    exact (endomorphisms maslovExtension S).2 n f

/-- **The weight zero is no section.**  Between three lines of the torus the lifts of weight zero of
the identity do not compose to the lift of weight zero. -/
theorem exists_lift_zero_comp_ne :
    ∃ (S T U : ExtendedSurface) (f : S.surface ⟶ T.surface) (g : T.surface ⟶ U.surface),
      (show S ⟶ T from ⟨f, 0⟩) ≫ (show T ⟶ U from ⟨g, 0⟩) ≠ ⟨f ≫ g, 0⟩ :=
  ⟨extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ),
    extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ),
    extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
      windingClassOne_add_windingClassTwo_ne_zero, 𝟙 flatTorus, 𝟙 flatTorus, fun h =>
      one_ne_zero (weight_comp_cylinderHom.symm.trans (congrArg Hom.weight h))⟩

/-- The lifts of the 3-sphere to endomorphisms of the unit are the 3-spheres with a weight. -/
theorem exists_eq_of_extendedSphere_iff (f : 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) :
    forget.map f = BordismB.Hom.mk (BordismB.sphere 2) ↔ ∃ n, f = Hom.of (extendedSphere n) := by
  refine ⟨fun h => ⟨Hom.weight f, Hom.ext h rfl⟩, ?_⟩
  rintro ⟨n, rfl⟩
  rfl

end Published2.ExtendedSurface.MaslovExtensionSanity

end

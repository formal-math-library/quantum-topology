import Canon.AlgebraicGeometry.IndCoh.ShriekPullback
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Comma.Arrow

universe u

open CategoryTheory Limits

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.ShriekPullback

section Sierpinski

variable (C : Type u) [Category.{0} C] [HasZeroMorphisms C] [HasZeroObject C]

open ZeroObject

/-- `j_! B = (0 → B)`, extension by zero from the open point of the Sierpiński space. -/
@[simps]
noncomputable def extZero : C ⥤ Arrow C where
  obj B := Arrow.mk (0 : (0 : C) ⟶ B)
  map {B B'} φ := Arrow.homMk (0 : (0 : C) ⟶ 0) φ (by simp)

/-- `j_* B = (B = B)`, the direct image from the open point. -/
@[simps]
def extId : C ⥤ Arrow C where
  obj B := Arrow.mk (𝟙 B)
  map {B B'} φ := Arrow.homMk φ φ (by simp)

/-- `j_! ⊣ j^*`. -/
noncomputable def adjExtZero : extZero C ⊣ Arrow.rightFunc where
  unit :=
    { app B := 𝟙 B
      naturality _ _ f := (Category.comp_id f).trans (Category.id_comp f).symm }
  counit :=
    { app F := Arrow.homMk 0 (𝟙 F.right) (HasZeroObject.from_zero_ext _ _)
      naturality _ _ φ := Arrow.hom_ext _ _ (HasZeroObject.from_zero_ext _ _)
        ((Category.comp_id φ.right).trans (Category.id_comp φ.right).symm) }
  left_triangle_components B :=
    Arrow.hom_ext _ _ (HasZeroObject.from_zero_ext _ _) (Category.id_comp (𝟙 B))
  right_triangle_components F := Category.id_comp (𝟙 F.right)

/-- `j^* ⊣ j_*`. -/
def adjExtId : (Arrow.rightFunc : Arrow C ⥤ C) ⊣ extId C where
  unit :=
    { app F := Arrow.homMk F.hom (𝟙 F.right) rfl
      naturality _ _ φ := Arrow.hom_ext _ _ (Arrow.w φ)
        ((Category.comp_id φ.right).trans (Category.id_comp φ.right).symm) }
  counit :=
    { app B := 𝟙 B
      naturality _ _ f := (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components F := Category.id_comp (𝟙 F.right)
  right_triangle_components B :=
    Arrow.hom_ext _ _ (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 B))

instance : IsIso (adjExtZero C).unit := by
  have (B : C) : IsIso ((adjExtZero C).unit.app B) := inferInstanceAs (IsIso (𝟙 B))
  exact NatIso.isIso_of_isIso_app _

instance : IsIso (adjExtId C).counit := by
  have (B : C) : IsIso ((adjExtId C).counit.app B) := inferInstanceAs (IsIso (𝟙 B))
  exact NatIso.isIso_of_isIso_app _

/-- Sheaves with values in `C` on the Sierpiński space `Z = U ∪ {z}` (`U` the open point): a sheaf
is `F(Z) → F(U)`, `j^*` restricts to `U`, `j_! B = (0 → B)`, `j_* B = (B = B)`, and `F_z = F(Z)` is
the stalk at the closed stratum. -/
noncomputable def sierpinskiStratum : OpenStratumData (Arrow C) C C where
  restrict := Arrow.rightFunc
  extShriek := extZero C
  extStar := extId C
  adjShriek := adjExtZero C
  adjStar := adjExtId C
  stalk := Arrow.leftFunc

/-- Sheaves of abelian groups on the Sierpiński space, stratified by its open point `U` and its
closed point `z`: `j^*`, `j_! ⊣ j^* ⊣ j_*` and the stalk `F_z` at the closed stratum.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
noncomputable def sierpinskiAb :
    OpenStratumData (Arrow (ModuleCat.{0} ℤ)) (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) :=
  sierpinskiStratum (ModuleCat.{0} ℤ)

end Sierpinski

end RT.Witnesses.AlgebraicGeometry.IndCoh.ShriekPullback

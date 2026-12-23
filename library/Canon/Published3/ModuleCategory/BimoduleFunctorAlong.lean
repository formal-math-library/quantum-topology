import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Bimodule functors along monoidal functors

A functor between bimodule categories over different pairs of monoidal categories can commute
with the actions when the acting categories are related by monoidal functors `Φ : C ⥤ C'` and
`Ψ : D ⥤ D'`: it comes with isomorphisms `F (c ⊙ m) ≅ Φ c ⊙ F m` and `F (m ⊙ d) ≅ F m ⊙ Ψ d`.

## Main definitions

* `Published3.BimoduleFunctorAlong Φ Ψ M N`: bimodule functors from `M` to `N` along `Φ` and `Ψ`;
* `Published3.BimoduleFunctorAlong.comp`: their composition.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace Published3

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat.BimoduleCategory

variable {C D : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D]
  [MonoidalCategory D]
  {C' D' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C'] [Category.{v₂} D']
  [MonoidalCategory D']
  {C'' D'' : Type u₃} [Category.{v₃} C''] [MonoidalCategory C''] [Category.{v₃} D'']
  [MonoidalCategory D'']

/-- A **bimodule functor along monoidal functors** `Φ : C ⥤ C'` and `Ψ : D ⥤ D'`, from a
`C`–`D`-bimodule category `M` to a `C'`–`D'`-bimodule category `N`: a functor `F` with natural
isomorphisms `F (c ⊙ m) ≅ Φ c ⊙ F m` and `F (m ⊙ d) ≅ F m ⊙ Ψ d` that respect the associators and
unitors of the two actions and the middle associators.

See more: standard notion (a bimodule functor to the bimodule category on `N` with the actions restricted along two monoidal functors) -/
structure BimoduleFunctorAlong (Φ : C ⥤ C') [Φ.Monoidal] (Ψ : D ⥤ D') [Ψ.Monoidal]
    (M : Type u₁) [Category.{v₁} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [TensorCat.BimoduleCategory C D M]
    (N : Type u₂) [Category.{v₂} N] [MonoidalLeftAction C' N] [MonoidalRightAction D' N]
    [TensorCat.BimoduleCategory C' D' N] where
  /-- The underlying functor. -/
  functor : M ⥤ N
  /-- The isomorphism `F (c ⊙ m) ≅ Φ c ⊙ F m`. -/
  leftIso (c : C) (m : M) : functor.obj (c ⊙ₗ m) ≅ Φ.obj c ⊙ₗ functor.obj m
  /-- The isomorphism `F (m ⊙ d) ≅ F m ⊙ Ψ d`. -/
  rightIso (m : M) (d : D) : functor.obj (m ⊙ᵣ d) ≅ functor.obj m ⊙ᵣ Ψ.obj d
  /-- The first isomorphism is natural. -/
  left_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    functor.map (f ⊙ₗₘ g) ≫ (leftIso c' m').hom =
      (leftIso c m).hom ≫ (Φ.map f ⊙ₗₘ functor.map g)
  /-- The second isomorphism is natural. -/
  right_naturality {m m' : M} {d d' : D} (g : m ⟶ m') (h : d ⟶ d') :
    functor.map (g ⊙ᵣₘ h) ≫ (rightIso m' d').hom =
      (rightIso m d).hom ≫ (functor.map g ⊙ᵣₘ Ψ.map h)
  /-- The two ways from `F ((c ⊗ c') ⊙ m)` to `Φ c ⊙ Φ c' ⊙ F m` agree. -/
  left_assoc (c c' : C) (m : M) :
    functor.map (αₗ c c' m).hom ≫ (leftIso c (c' ⊙ₗ m)).hom ≫ (Φ.obj c ⊴ₗ (leftIso c' m).hom) =
      (leftIso (c ⊗ c') m).hom ≫ (δ Φ c c' ⊵ₗ functor.obj m) ≫ (αₗ _ _ _).hom
  /-- The two ways from `F (m ⊙ (d ⊗ d'))` to `(F m ⊙ Ψ d) ⊙ Ψ d'` agree. -/
  right_assoc (m : M) (d d' : D) :
    functor.map (αᵣ m d d').hom ≫ (rightIso (m ⊙ᵣ d) d').hom ≫ ((rightIso m d).hom ⊵ᵣ Ψ.obj d') =
      (rightIso m (d ⊗ d')).hom ≫ (functor.obj m ⊴ᵣ δ Ψ d d') ≫ (αᵣ _ _ _).hom
  /-- The unitors of the left actions correspond. -/
  left_unit (m : M) :
    (leftIso (𝟙_ C) m).hom ≫ (η Φ ⊵ₗ functor.obj m) ≫ (λₗ (functor.obj m)).hom =
      functor.map (λₗ m).hom
  /-- The unitors of the right actions correspond. -/
  right_unit (m : M) :
    (rightIso m (𝟙_ D)).hom ≫ (functor.obj m ⊴ᵣ η Ψ) ≫ (ρᵣ (functor.obj m)).hom =
      functor.map (ρᵣ m).hom
  /-- The two ways from `F ((c ⊙ m) ⊙ d)` to `Φ c ⊙ (F m ⊙ Ψ d)` agree. -/
  middle (c : C) (m : M) (d : D) :
    functor.map (middleAssocIso c m d).hom ≫ (leftIso c (m ⊙ᵣ d)).hom ≫
        (Φ.obj c ⊴ₗ (rightIso m d).hom) =
      (rightIso (c ⊙ₗ m) d).hom ≫ ((leftIso c m).hom ⊵ᵣ Ψ.obj d) ≫
        (middleAssocIso (Φ.obj c) (functor.obj m) (Ψ.obj d)).hom

namespace BimoduleFunctorAlong

variable {Φ : C ⥤ C'} [Φ.Monoidal] {Ψ : D ⥤ D'} [Ψ.Monoidal]
  {Φ' : C' ⥤ C''} [Φ'.Monoidal] {Ψ' : D' ⥤ D''} [Ψ'.Monoidal]
  {M : Type u₁} [Category.{v₁} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C' N] [MonoidalRightAction D' N]
  [TensorCat.BimoduleCategory C' D' N]
  {P : Type u₃} [Category.{v₃} P] [MonoidalLeftAction C'' P] [MonoidalRightAction D'' P]
  [TensorCat.BimoduleCategory C'' D'' P]

@[reassoc]
theorem leftIso_naturality_left (F : BimoduleFunctorAlong Φ Ψ M N) {c c' : C} (f : c ⟶ c')
    (m : M) : F.functor.map (f ⊵ₗ m) ≫ (F.leftIso c' m).hom =
      (F.leftIso c m).hom ≫ (Φ.map f ⊵ₗ F.functor.obj m) := by
  simpa using F.left_naturality f (𝟙 m)

@[reassoc]
theorem leftIso_naturality_right (F : BimoduleFunctorAlong Φ Ψ M N) (c : C) {m m' : M}
    (g : m ⟶ m') : F.functor.map (c ⊴ₗ g) ≫ (F.leftIso c m').hom =
      (F.leftIso c m).hom ≫ (Φ.obj c ⊴ₗ F.functor.map g) := by
  simpa using F.left_naturality (𝟙 c) g

@[reassoc]
theorem rightIso_naturality_left (F : BimoduleFunctorAlong Φ Ψ M N) {m m' : M} (g : m ⟶ m')
    (d : D) : F.functor.map (g ⊵ᵣ d) ≫ (F.rightIso m' d).hom =
      (F.rightIso m d).hom ≫ (F.functor.map g ⊵ᵣ Ψ.obj d) := by
  simpa using F.right_naturality g (𝟙 d)

@[reassoc]
theorem rightIso_naturality_right (F : BimoduleFunctorAlong Φ Ψ M N) (m : M) {d d' : D}
    (h : d ⟶ d') : F.functor.map (m ⊴ᵣ h) ≫ (F.rightIso m d').hom =
      (F.rightIso m d).hom ≫ (F.functor.obj m ⊴ᵣ Ψ.map h) := by
  simpa using F.right_naturality (𝟙 m) h

/-- The **composite of bimodule functors along monoidal functors** `Φ`, `Ψ` and `Φ'`, `Ψ'`: the
composite functor, with the isomorphisms `G (F (c ⊙ m)) ≅ G (Φ c ⊙ F m) ≅ Φ' (Φ c) ⊙ G (F m)` and
`G (F (m ⊙ d)) ≅ G (F m ⊙ Ψ d) ≅ G (F m) ⊙ Ψ' (Ψ d)`.

See more: standard notion (composition of bimodule functors) -/
def comp (F : BimoduleFunctorAlong Φ Ψ M N) (G : BimoduleFunctorAlong Φ' Ψ' N P) :
    BimoduleFunctorAlong (Φ ⋙ Φ') (Ψ ⋙ Ψ') M P where
  functor := F.functor ⋙ G.functor
  leftIso c m := G.functor.mapIso (F.leftIso c m) ≪≫ G.leftIso (Φ.obj c) (F.functor.obj m)
  rightIso m d := G.functor.mapIso (F.rightIso m d) ≪≫ G.rightIso (F.functor.obj m) (Ψ.obj d)
  left_naturality f g := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← G.functor.map_comp_assoc, F.left_naturality, G.functor.map_comp_assoc, G.left_naturality]
  right_naturality g h := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← G.functor.map_comp_assoc, F.right_naturality, G.functor.map_comp_assoc,
      G.right_naturality]
  left_assoc c c' m := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, MonoidalLeftAction.actionHomRight_comp, comp_δ,
      MonoidalLeftAction.comp_actionHomLeft]
    rw [← G.leftIso_naturality_right_assoc, ← G.functor.map_comp_assoc,
      ← G.functor.map_comp_assoc, Category.assoc, F.left_assoc, G.functor.map_comp_assoc,
      G.functor.map_comp_assoc, G.left_assoc, G.leftIso_naturality_left_assoc]
  right_assoc m d d' := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, MonoidalRightAction.actionHomRight_comp, comp_δ,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← G.rightIso_naturality_left_assoc, ← G.functor.map_comp_assoc,
      ← G.functor.map_comp_assoc, Category.assoc, F.right_assoc, G.functor.map_comp_assoc,
      G.functor.map_comp_assoc, G.right_assoc, G.rightIso_naturality_right_assoc]
  left_unit m := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_η, MonoidalLeftAction.comp_actionHomLeft]
    rw [← G.leftIso_naturality_left_assoc, G.left_unit, ← G.functor.map_comp,
      ← G.functor.map_comp, F.left_unit]
  right_unit m := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_η, MonoidalRightAction.actionHomRight_comp]
    rw [← G.rightIso_naturality_right_assoc, G.right_unit, ← G.functor.map_comp,
      ← G.functor.map_comp, F.right_unit]
  middle c m d := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← G.leftIso_naturality_right_assoc, ← G.functor.map_comp_assoc,
      ← G.functor.map_comp_assoc, Category.assoc, F.middle, G.functor.map_comp_assoc,
      G.functor.map_comp_assoc, G.middle, G.rightIso_naturality_left_assoc]

end BimoduleFunctorAlong

end Published3

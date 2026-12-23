import Canon.HigherCat.LoopGamma
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Diagram

/-!
# Families of maps that are given by a map

A natural family of maps between diagrams of simplicial sets of one universe may be given by a map
of diagrams. Then so are the families that it induces on spaces of arrows.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.UTrans.IsMap`
* `BraidedDualizability.BrTensModel.Small.UTrans.IsMap.homSpace`
-/

universe a v u

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed HigherCat
  HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.BrTensModel.Small

namespace UHom

/-- A family that is given by a map acts on path spaces as the map does. -/
theorem paths_eq_map {X Y : SSet.{a}} {S : UHom X Y} {φ : X ⟶ Y}
    (h : ∀ m x, S.app m x = φ.app m x) (m : SimplexCategoryᵒᵖ) (p : (pathSpace X).obj m) :
    S.paths.app m p = ((ihom Δ[1]).map φ).app m p := by
  obtain ⟨m⟩ := m
  obtain ⟨R, rfl⟩ := SSet.yonedaEquiv.surjective p
  rw [paths_app_yonedaEquiv, ← SSet.yonedaEquiv_comp]
  congr 1
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_right]
  ext k x
  exact h _ _

/-- Families that are given by maps act on homotopy fibre products as the maps do. -/
theorem fibreProduct_eq_map {X Y Z X' Y' Z' : SSet.{a}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} {S : UHom X X'} {T : UHom Y Y'} {U : UHom Z Z'} {α : X ⟶ X'} {β : Y ⟶ Y'}
    {γ : Z ⟶ Z'} (hα : ∀ m x, S.app m x = α.app m x) (hβ : ∀ m x, T.app m x = β.app m x)
    (hγ : ∀ m x, U.app m x = γ.app m x) (hf : S.Commutes U f f') (hg : T.Commutes U g g')
    (e : f ≫ γ = α ≫ f') (d : g ≫ γ = β ≫ g') (m : SimplexCategoryᵒᵖ) (p : (hoPullback f g).obj m) :
    (fibreProduct hf hg).app m p = (hoPullback.map α β γ e d).app m p := by
  refine Bridge.hoPullback_simplex_ext f' g' ?_ ?_ ?_
  · exact (commutes_fst hf hg m p).symm.trans ((hα _ _).trans
      (ConcreteCategory.congr_hom (congr_app (hoPullback.map_fst α β γ e d) m) p).symm)
  · exact (commutes_snd hf hg m p).symm.trans ((hβ _ _).trans
      (ConcreteCategory.congr_hom (congr_app (hoPullback.map_snd α β γ e d) m) p).symm)
  · exact (commutes_path hf hg m p).symm.trans ((paths_eq_map hγ _ _).trans
      (ConcreteCategory.congr_hom (congr_app (hoPullback.map_path α β γ e d) m) p).symm)

end UHom

namespace UTrans

/-- A family is given by a map of diagrams of the same universe. -/
def IsMap {J : Type u} [Category.{v} J] {F G : J ⥤ SSet.{a}} (S : UTrans F G) (φ : F ⟶ G) : Prop :=
  ∀ j m x, (S.app j).app m x = (φ.app j).app m x

/-- A family that is given by a map acts on objects as the map does. -/
theorem IsMap.obj_eq {n : ℕ} {X Y : NUpleSimplicialSpace.{a} n} {T : UTrans X Y} {φ : X ⟶ Y}
    (h : T.IsMap φ) (x : X.Obj) : T.obj x = objMap φ x :=
  h _ _ _

/-- Families that are given by maps act on homotopy fibre products as the maps do. -/
theorem IsMap.fibreProduct {J : Type u} [Category.{v} J] {F G H F' G' H' : J ⥤ SSet.{a}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} {S : UTrans F F'} {T : UTrans G G'}
    {U : UTrans H H'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} (hα : S.IsMap α) (hβ : T.IsMap β)
    (hγ : U.IsMap γ) (hf : S.Commutes U f f') (hg : T.Commutes U g g') (e : f ≫ γ = α ≫ f')
    (d : g ≫ γ = β ≫ g') :
    (UTrans.fibreProduct hf hg).IsMap (hoPullbackFunctor.map α β γ e d) :=
  fun j => UHom.fibreProduct_eq_map (hα j) (hβ j) (hγ j) (hf j) (hg j) (congr_app e j)
    (congr_app d j)

/-- A family that is given by a map is so on spaces of arrows. -/
theorem IsMap.homSpace {n : ℕ} {X Y : NUpleSimplicialSpace.{a} (n + 1)} {T : UTrans X Y} {φ : X ⟶ Y}
    (h : T.IsMap φ) {x y : X.Obj} {x₁ y₁ : Y.Obj} (hx : T.obj x = x₁) (hy : T.obj y = y₁)
    (hx' : objMap φ x = x₁) (hy' : objMap φ y = y₁) :
    (T.homSpace hx hy).IsMap (homSpaceMapOfEq φ hx' hy') :=
  IsMap.fibreProduct (S := T.curry (op ⦋1⦌)) (T := point)
    (U := (T.curry (op ⦋0⦌)).tensor (T.curry (op ⦋0⦌))) (α := (curryMap φ).app (op ⦋1⦌)) (β := 𝟙 _)
    (γ := (curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) (fun _ => h _) (fun _ _ _ => rfl)
    (fun _ _ _ => Prod.ext (h _ _ _) (h _ _ _)) _ _ _ _

end UTrans

end BraidedDualizability.BrTensModel.Small

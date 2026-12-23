import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositeCrossings
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.Pairing

/-!
# The pairing of a composite of central algebras

A composite of central algebras, on codes, is a pairing of their centred collages on a point.

## Main definitions

* `BraidedDualizability.BrTensModel.compositePairing`: the pairing.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

section Incl

variable {X : Type*} [Category X] [MonoidalCategory X] {P : Type*} [Category P]
  [MonoidalCategory P] {P' : Type*} [Category P'] [MonoidalCategory P'] {R : Type*} [Category R]
  [MonoidalCategory R] (F : P × P' ⥤ R) [F.Monoidal]

/-- The tensor constraint of a functor included as first factor before one of pairs. -/
theorem μ_inclLeft_comp (J : X ⥤ P) [J.Monoidal] (a a' : X) :
    μ (J ⋙ Canon.inclLeft P P' ⋙ F) a a' =
      μ F (J.obj a, 𝟙_ P') (J.obj a', 𝟙_ P') ≫
        bimap (Functor.curry.obj F) (μ J a a') (λ_ (𝟙_ P')).hom := by
  rw [bimap_curry]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (F.map_comp _ _).symm.trans
    (congrArg F.map (Prod.ext (inclLeft_μ_fst _) (inclLeft_μ_snd _)))

/-- The unit constraint of a functor included as first factor before one of pairs. -/
theorem ε_inclLeft_comp (J : X ⥤ P) [J.Monoidal] :
    ε (J ⋙ Canon.inclLeft P P' ⋙ F) =
      ε F ≫ bimap (Functor.curry.obj F) (ε J) (𝟙 (𝟙_ P')) := by
  rw [bimap_curry]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
  rw [Canon.incl_ε.1]
  exact Prod.ext (Category.id_comp _) (Category.id_comp _)

/-- The tensor constraint of a functor included as second factor before one of pairs. -/
theorem μ_inclRight_comp (J : X ⥤ P') [J.Monoidal] (a a' : X) :
    μ (J ⋙ Canon.inclRight P P' ⋙ F) a a' =
      μ F (𝟙_ P, J.obj a) (𝟙_ P, J.obj a') ≫
        bimap (Functor.curry.obj F) (λ_ (𝟙_ P)).hom (μ J a a') := by
  rw [bimap_curry]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (F.map_comp _ _).symm.trans
    (congrArg F.map (Prod.ext (inclRight_μ_fst _) (inclRight_μ_snd _)))

/-- The unit constraint of a functor included as second factor before one of pairs. -/
theorem ε_inclRight_comp (J : X ⥤ P') [J.Monoidal] :
    ε (J ⋙ Canon.inclRight P P' ⋙ F) =
      ε F ≫ bimap (Functor.curry.obj F) (𝟙 (𝟙_ P)) (ε J) := by
  rw [bimap_curry]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
  rw [Canon.incl_ε.2]
  exact Prod.ext (Category.id_comp _) (Category.id_comp _)

omit [MonoidalCategory P] [MonoidalCategory P'] [MonoidalCategory R] [F.Monoidal] in
/-- A morphism of pairs is the curried functor on its two components. -/
theorem map_prod_eq_bimap {x x' : P} (f : x ⟶ x') {y y' : P'} (g : y ⟶ y') :
    F.map (f ×ₘ g) = bimap (Functor.curry.obj F) f g :=
  (bimap_curry F f g).symm

/-- The tensor constraint of a functor to a Drinfeld centre, in the category. -/
theorem μ_comp_forget {Y : Type*} [Category Y] [MonoidalCategory Y] {Z : Type*} [Category Z]
    [MonoidalCategory Z] (G : Y ⥤ Center Z) [G.Monoidal] (a a' : Y) :
    μ (G ⋙ Center.forget Z) a a' = (μ G a a').f :=
  Category.id_comp _

/-- The unit constraint of a functor to a Drinfeld centre, in the category. -/
theorem ε_comp_forget {Y : Type*} [Category Y] [MonoidalCategory Y] {Z : Type*} [Category Z]
    [MonoidalCategory Z] (G : Y ⥤ Center Z) [G.Monoidal] :
    ε (G ⋙ Center.forget Z) = (ε G).f :=
  Category.id_comp _

end Incl

variable {k : Type u} [Field k] {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (c : PrTensor.CentralAlg.Composite C D T)

/-- The pairing of centred collages of a composite of central algebras. -/
def compositePairing : CentredPairing (centralCollage C) (centralCollage D) (centralCollage T) where
  prod := compositeProduct c
  left _ a := (compositeCodeLeft c).app a
  left_naturality _ _ _ f :=
    ((compositeCodeLeft c).hom.naturality f).trans
      (congrArg (_ ≫ ·) (map_prod_eq_bimap (compositeCode c) _ _))
  left_tensor _ a a' := by
    have h := NatTrans.IsMonoidal.tensor (τ := (compositeCodeLeft c).hom) a a'
    rw [μ_inclLeft_comp, μ_comp_forget, μ_comp_forget, tensorHom_def] at h
    exact h.symm
  left_unit _ := by
    have h := NatTrans.IsMonoidal.unit (τ := (compositeCodeLeft c).hom)
    rw [ε_inclLeft_comp, ε_comp_forget, ε_comp_forget] at h
    exact h
  left_cross _ a m n :=
    ((compositeCodeLeft_crossing c a m n).trans (congrArg (fun t ↦ _ ≫ _ ≫ t ≫ _)
      (map_prod_eq_bimap (compositeCode c) _ _))).symm
  right _ e := (compositeCodeRight c).app e
  right_naturality _ _ _ f :=
    ((compositeCodeRight c).hom.naturality f).trans
      (congrArg (_ ≫ ·) (map_prod_eq_bimap (compositeCode c) _ _))
  right_tensor _ e e' := by
    have h := NatTrans.IsMonoidal.tensor (τ := (compositeCodeRight c).hom) e e'
    rw [μ_inclRight_comp, μ_comp_forget, μ_comp_forget, tensorHom_def] at h
    exact h.symm
  right_unit _ := by
    have h := NatTrans.IsMonoidal.unit (τ := (compositeCodeRight c).hom)
    rw [ε_inclRight_comp, ε_comp_forget, ε_comp_forget] at h
    exact h
  right_cross _ e m n :=
    ((compositeCodeRight_crossing c e m n).trans (congrArg (fun t ↦ _ ≫ _ ≫ t ≫ _)
      (map_prod_eq_bimap (compositeCode c) _ _))).symm
  middle _ b := (compositeCodeMiddle c).app b
  middle_naturality _ _ _ f := by
    have h := (compositeCodeMiddle c).hom.naturality f
    simp only [Functor.comp_map] at h
    change (compositeCode c).map (_ ×ₘ _) ≫ _ = _ ≫ (compositeCode c).map (_ ×ₘ _) at h
    rw [map_prod_eq_bimap, map_prod_eq_bimap] at h
    exact h
  middle_tensor _ b b' := by
    have h := NatTrans.IsMonoidal.tensor (τ := (compositeCodeMiddle c).hom) b b'
    rw [μ_inclLeft_comp, μ_inclRight_comp, μ_comp_forget, μ_comp_forget, tensorHom_def] at h
    exact ((Category.assoc _ _ _).symm.trans h).symm
  middle_unit _ := by
    have h := NatTrans.IsMonoidal.unit (τ := (compositeCodeMiddle c).hom)
    rw [ε_inclLeft_comp, ε_inclRight_comp, ε_comp_forget, ε_comp_forget] at h
    exact (cancel_epi (ε (compositeCode c))).1 ((Category.assoc _ _ _).symm.trans h)
  middle_cross _ b m n := by
    have h := compositeCodeMiddle_crossing c b m n
    rw [map_prod_eq_bimap, map_prod_eq_bimap] at h
    exact h.symm

end BraidedDualizability.BrTensModel

end

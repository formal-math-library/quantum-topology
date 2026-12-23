import Canon.Lemmas.CategoryTheory.CenterLift
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The Drinfeld centre along a monoidal equivalence

Along a monoidal functor `D` that is fully faithful and a monoidal functor `E` in the other
direction with `E ⋙ D` monoidally isomorphic to the identity, an object with a half-braiding goes
to its image under `E` with a half-braiding, and this gives a braided functor of Drinfeld centres.

## Main definitions

* `BraidedDualizability.BrTensModel.centerPush`: the functor of Drinfeld centres.
* `BraidedDualizability.BrTensModel.centerPushBraided`: it is braided.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ u₁ u₂

variable {T : Type u₁} [Category.{v₁} T] [MonoidalCategory T]
  {T' : Type u₂} [Category.{v₂} T'] [MonoidalCategory T']
  (D : T' ⥤ T) [D.Monoidal] [D.Full] [D.Faithful] (E : T ⥤ T') [E.Monoidal]
  (η : E ⋙ D ≅ 𝟭 T) [NatTrans.IsMonoidal η.hom]

/-- The comparison at one object. -/
abbrev pushApp (a : T) : D.obj (E.obj a) ≅ a := η.app a

omit [D.Full] [D.Faithful] in
/-- The comparison carries the tensorators of the composite to the tensor product. -/
@[reassoc]
theorem pushIso_tensor (a b : T) :
    μ D (E.obj a) (E.obj b) ≫ D.map (μ E a b) ≫ (pushApp D E η (a ⊗ b)).hom =
      ((pushApp D E η a).hom ⊗ₘ (pushApp D E η b).hom) :=
  (Category.assoc _ _ _).symm.trans
    ((NatTrans.IsMonoidal.tensor (τ := η.hom) a b).trans (Category.comp_id _))

omit [D.Full] [D.Faithful] in
/-- The comparison carries the unit maps of the composite to the identity. -/
@[reassoc]
theorem pushIso_unit : ε D ≫ D.map (ε E) ≫ (pushApp D E η (𝟙_ T)).hom = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.unit (τ := η.hom))

omit [D.Full] [D.Faithful] [NatTrans.IsMonoidal η.hom] in
/-- The comparison is natural. -/
@[reassoc]
theorem pushIso_naturality {a b : T} (f : a ⟶ b) :
    D.map (E.map f) ≫ (pushApp D E η b).hom = (pushApp D E η a).hom ≫ f :=
  η.hom.naturality f

/-- The crossing of the image of an object with a half-braiding past an object. -/
def pushCrossing (a : T) (b : ∀ u, a ⊗ u ≅ u ⊗ a) (m : T') : E.obj a ⊗ m ≅ m ⊗ E.obj a :=
  D.preimageIso ((Functor.Monoidal.μIso D _ _).symm ≪≫
    whiskerRightIso (pushApp D E η a) (D.obj m) ≪≫
    b (D.obj m) ≪≫ whiskerLeftIso (D.obj m) (pushApp D E η a).symm ≪≫
    Functor.Monoidal.μIso D _ _)

omit [NatTrans.IsMonoidal η.hom] in
/-- The crossing, after applying the fully faithful functor. -/
@[reassoc]
theorem map_pushCrossing (a : T) (b : ∀ u, a ⊗ u ≅ u ⊗ a) (m : T') :
    D.map (pushCrossing D E η a b m).hom =
      δ D (E.obj a) m ≫ (pushApp D E η a).hom ▷ D.obj m ≫ (b (D.obj m)).hom ≫
        D.obj m ◁ (pushApp D E η a).inv ≫ μ D m (E.obj a) := by
  simp [pushCrossing]

/-- The half-braiding of the image of an object with a half-braiding. -/
def pushHalfBraiding (z : Center T) : HalfBraiding (E.obj z.1) where
  β := pushCrossing D E η z.1 z.2.β
  naturality {m m'} f := by
    apply D.map_injective
    simp only [D.map_comp, map_pushCrossing, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [whisker_exchange_assoc, z.2.naturality_assoc, ← whisker_exchange_assoc]
  monoidal m m' := by
    apply D.map_injective
    simp only [D.map_comp, map_pushCrossing, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    have h := z.2.monoidal (D.obj m) (D.obj m')
    have n : z.1 ◁ μ D m m' ≫ (z.2.β (D.obj (m ⊗ m'))).hom =
        (z.2.β (D.obj m ⊗ D.obj m')).hom ≫ μ D m m' ▷ z.1 := z.2.naturality (μ D m m')
    rw [← cancel_epi (μ D (E.obj z.1) (m ⊗ m')), Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.μ_δ_assoc, ← cancel_epi (D.obj (E.obj z.1) ◁ μ D m m'),
      whisker_exchange_assoc, reassoc_of% n, h]
    simp only [Category.assoc]
    simp [← whisker_exchange_assoc]

/-- Morphisms that commute with half-braidings go to morphisms that do. -/
theorem pushHalfBraiding_map {z w : Center T} (f : z ⟶ w) (U : T') :
    (Center.forget T ⋙ E).map f ▷ U ≫ ((pushHalfBraiding D E η w).β U).hom =
      ((pushHalfBraiding D E η z).β U).hom ≫ U ◁ (Center.forget T ⋙ E).map f := by
  apply D.map_injective
  change D.map (E.map f.f ▷ U ≫ (pushCrossing D E η w.1 w.2.β U).hom) =
    D.map ((pushCrossing D E η z.1 z.2.β U).hom ≫ U ◁ E.map f.f)
  simp only [D.map_comp, map_pushCrossing, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← comp_whiskerRight_assoc, pushIso_naturality, comp_whiskerRight_assoc,
    reassoc_of% (f.comm (D.obj U))]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 5
  rw [← cancel_mono ((pushApp D E η w.1).hom), Category.assoc, Category.assoc, pushIso_naturality]
  simp

/-- The unit map commutes with the half-braidings. -/
theorem pushHalfBraiding_unit (U : T') :
    ε (Center.forget T ⋙ E) ▷ U ≫ ((pushHalfBraiding D E η (𝟙_ (Center T))).β U).hom =
      ((𝟙_ (Center T')).2.β U).hom ≫ U ◁ ε (Center.forget T ⋙ E) := by
  apply D.map_injective
  change D.map ((ε E ≫ E.map (𝟙 (𝟙_ T))) ▷ U ≫
    (pushCrossing D E η (𝟙_ T) (fun u ↦ λ_ u ≪≫ (ρ_ u).symm) U).hom) =
    D.map (((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ (ε E ≫ E.map (𝟙 (𝟙_ T))))
  have he : D.map (ε E) ≫ (pushApp D E η (𝟙_ T)).hom = Functor.OplaxMonoidal.η D := by
    rw [← cancel_epi (ε D), pushIso_unit, Functor.Monoidal.ε_η]
  have hi : D.map (ε E) = Functor.OplaxMonoidal.η D ≫ (pushApp D E η (𝟙_ T)).inv := by
    rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, D.map_comp, map_pushCrossing,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor_inv]
  rw [hi]
  simp

omit [D.Monoidal] [D.Full] [D.Faithful] in
/-- Crossings past an object in turn, moved along comparisons of both of the crossing objects. -/
theorem crossing_exchange {a c X Y V R : T} (f : X ⟶ a) (g : Y ⟶ c) (g' : c ⟶ Y)
    (hg : g' ≫ g = 𝟙 c) (bw : c ⊗ V ⟶ V ⊗ c) (bz : a ⊗ V ⟶ V ⊗ a) (r : V ⊗ a ⊗ c ⟶ R) :
    f ▷ Y ▷ V ≫ (α_ a Y V).hom ≫ a ◁ g ▷ V ≫ a ◁ bw ≫ (α_ a V c).inv ≫ bz ▷ c ≫
        (α_ V a c).hom ≫ r =
      (α_ X Y V).hom ≫ X ◁ g ▷ V ≫ X ◁ bw ≫ X ◁ V ◁ g' ≫ (α_ X V Y).inv ≫ f ▷ V ▷ Y ≫
        bz ▷ Y ≫ (α_ V a Y).hom ≫ V ◁ a ◁ g ≫ r := by
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, ← associator_naturality_left_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc V,
    ← MonoidalCategory.whiskerLeft_comp a, hg]
  simp

/-- The tensorators commute with the half-braidings. -/
theorem pushHalfBraiding_tensor (z w : Center T) (U : T') :
    μ (Center.forget T ⋙ E) z w ▷ U ≫ ((pushHalfBraiding D E η (z ⊗ w)).β U).hom =
      ((α_ (E.obj z.1) (E.obj w.1) U).hom ≫
        E.obj z.1 ◁ ((pushHalfBraiding D E η w).β U).hom ≫
        (α_ (E.obj z.1) U (E.obj w.1)).inv ≫
        ((pushHalfBraiding D E η z).β U).hom ▷ E.obj w.1 ≫
          (α_ U (E.obj z.1) (E.obj w.1)).hom) ≫ U ◁ μ (Center.forget T ⋙ E) z w := by
  apply D.map_injective
  change D.map ((μ E z.1 w.1 ≫ E.map (𝟙 (z.1 ⊗ w.1))) ▷ U ≫
      (pushCrossing D E η (z.1 ⊗ w.1) (fun u ↦ α_ _ _ _ ≪≫ whiskerLeftIso z.1 (w.2.β u) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (z.2.β u) w.1 ≪≫ α_ _ _ _) U).hom) =
    D.map (((α_ (E.obj z.1) (E.obj w.1) U).hom ≫
        E.obj z.1 ◁ (pushCrossing D E η w.1 w.2.β U).hom ≫
        (α_ (E.obj z.1) U (E.obj w.1)).inv ≫
        (pushCrossing D E η z.1 z.2.β U).hom ▷ E.obj w.1 ≫
          (α_ U (E.obj z.1) (E.obj w.1)).hom) ≫ U ◁ (μ E z.1 w.1 ≫ E.map (𝟙 (z.1 ⊗ w.1))))
  have hm : D.map (μ E z.1 w.1) =
      δ D (E.obj z.1) (E.obj w.1) ≫ ((pushApp D E η z.1).hom ⊗ₘ (pushApp D E η w.1).hom) ≫
        (pushApp D E η (z.1 ⊗ w.1)).inv := by
    rw [← pushIso_tensor_assoc D E η, Functor.Monoidal.δ_μ_assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, D.map_comp, map_pushCrossing,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, hm]
  simp [tensorHom_def]
  rw [← Functor.OplaxMonoidal.associativity_assoc]
  congr 2
  exact crossing_exchange (pushApp D E η z.1).hom (pushApp D E η w.1).hom
    (pushApp D E η w.1).inv (pushApp D E η w.1).inv_hom_id (w.2.β (D.obj U)).hom
    (z.2.β (D.obj U)).hom _

/-- The functor of Drinfeld centres along a monoidal equivalence. -/
def centerPush : Center T ⥤ Center T' :=
  Center.liftFunctor (Center.forget T ⋙ E) (pushHalfBraiding D E η) (pushHalfBraiding_map D E η)

/-- The functor of Drinfeld centres is braided. -/
instance centerPushBraided : (centerPush D E η).Braided :=
  Center.liftFunctorBraided (Center.forget T ⋙ E) (pushHalfBraiding D E η)
    (pushHalfBraiding_map D E η) (pushHalfBraiding_unit D E η) (pushHalfBraiding_tensor D E η)
    fun z w ↦ by
      change (μ E z.1 w.1 ≫ E.map (𝟙 (z.1 ⊗ w.1))) ≫ E.map (z.2.β w.1).hom =
        (pushCrossing D E η z.1 z.2.β (E.obj w.1)).hom ≫ μ E w.1 z.1 ≫ E.map (𝟙 (w.1 ⊗ z.1))
      apply D.map_injective
      simp only [CategoryTheory.Functor.map_id, Category.comp_id, D.map_comp, map_pushCrossing,
        Category.assoc]
      rw [← cancel_mono ((pushApp D E η (w.1 ⊗ z.1)).hom),
        ← cancel_epi (μ D (E.obj z.1) (E.obj w.1))]
      simp only [Category.assoc, pushIso_naturality, Functor.Monoidal.μ_δ_assoc,
        pushIso_tensor, pushIso_tensor_assoc]
      rw [tensorHom_def, tensorHom_def']
      simp

end BraidedDualizability.BrTensModel

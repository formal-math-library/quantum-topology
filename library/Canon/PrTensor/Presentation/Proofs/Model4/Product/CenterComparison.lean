import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CenterTransport
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Products.Basic

/-!
# Comparisons of pairs of functors to Drinfeld centres

Let `F` multiply two monoidal categories and let `T` multiply two monoidal categories with
functors to their Drinfeld centres. A comparison of centres takes the image of `T (a, a')` to `F`
of the images of `a` and `a'`, respecting the constraints and the half-braidings. Comparisons move
along monoidal functors into the sources, and along monoidal equivalences of the targets.

## Main definitions

* `BraidedDualizability.BrTensModel.CenterComparison`: comparisons of centres;
* `BraidedDualizability.BrTensModel.CenterComparison.precomp`: along functors into the sources;
* `BraidedDualizability.BrTensModel.CenterComparison.push`: along equivalences of the targets.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

section Image

variable {T : Type*} [Category T] [MonoidalCategory T] {T' : Type*} [Category T']
  [MonoidalCategory T'] (D : T' ⥤ T) [D.Monoidal] [D.Full] [D.Faithful] (E : T ⥤ T') [E.Monoidal]
  (η : E ⋙ D ≅ 𝟭 T) [NatTrans.IsMonoidal η.hom]

omit [D.Full] [D.Faithful] in
/-- The inverse of the comparison carries tensor products to the tensorators of the composite. -/
@[reassoc]
theorem pushIso_inv_tensor (a b : T) :
    ((pushApp D E η a).inv ⊗ₘ (pushApp D E η b).inv) ≫ μ D (E.obj a) (E.obj b) ≫
        D.map (μ E a b) =
      (pushApp D E η (a ⊗ b)).inv := by
  rw [← cancel_mono (pushApp D E η (a ⊗ b)).hom]
  simp only [Category.assoc, pushIso_tensor, Iso.inv_hom_id, tensorHom_comp_tensorHom,
    id_tensorHom_id]

/-- Past an image the pushed half-braiding is the image of the half-braiding. -/
theorem pushHalfBraiding_image (z : Center T) (u : T) :
    μ E z.1 u ≫ E.map (z.2.β u).hom =
      ((pushHalfBraiding D E η z).β (E.obj u)).hom ≫ μ E u z.1 := by
  apply D.map_injective
  change D.map (μ E z.1 u ≫ E.map (z.2.β u).hom) =
    D.map ((pushCrossing D E η z.1 z.2.β (E.obj u)).hom ≫ μ E u z.1)
  simp only [D.map_comp, map_pushCrossing, Category.assoc]
  rw [← cancel_mono ((pushApp D E η (u ⊗ z.1)).hom), ← cancel_epi (μ D (E.obj z.1) (E.obj u))]
  simp only [Category.assoc, pushIso_naturality, Functor.Monoidal.μ_δ_assoc, pushIso_tensor,
    pushIso_tensor_assoc]
  rw [tensorHom_def, tensorHom_def']
  simp

end Image

/-- The underlying morphisms of a functor to a Drinfeld centre compose. -/
@[reassoc]
theorem map_f_comp_map_f {C X : Type*} [Category C] [Category X] [MonoidalCategory X]
    (G : C ⥤ Center X) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (G.map f).f ≫ (G.map g).f = (G.map (f ≫ g)).f := by
  rw [G.map_comp, Center.comp_f]

variable {X X' XX : Type*} [Category X] [MonoidalCategory X] [Category X'] [MonoidalCategory X']
  [Category XX] [MonoidalCategory XX]
  {A A' AA : Type*} [Category A] [MonoidalCategory A] [Category A'] [MonoidalCategory A']
  [Category AA] [MonoidalCategory AA]

/-- A comparison of functors to Drinfeld centres along monoidal functors of pairs. -/
structure CenterComparison (F : X × X' ⥤ XX) [F.Monoidal] (T : A × A' ⥤ AA) [T.Monoidal]
    (G : A ⥤ Center X) [G.Monoidal] (G' : A' ⥤ Center X') [G'.Monoidal]
    (GG : AA ⥤ Center XX) [GG.Monoidal] where
  /-- The comparison at a pair. -/
  iso (a : A) (a' : A') : (GG.obj (T.obj (a, a'))).1 ≅ F.obj ((G.obj a).1, (G'.obj a').1)
  /-- The comparison is natural. -/
  naturality {a b : A} (f : a ⟶ b) {a' b' : A'} (f' : a' ⟶ b') :
    (GG.map (T.map (f ×ₘ f'))).f ≫ (iso b b').hom =
      (iso a a').hom ≫ F.map ((G.map f).f ×ₘ (G'.map f').f)
  /-- The comparison respects the tensor constraints. -/
  tensor (a b : A) (a' b' : A') :
    ((iso a a').hom ⊗ₘ (iso b b').hom) ≫
        μ F ((G.obj a).1, (G'.obj a').1) ((G.obj b).1, (G'.obj b').1) ≫
          F.map ((μ G a b).f ×ₘ (μ G' a' b').f) =
      (μ GG (T.obj (a, a')) (T.obj (b, b'))).f ≫ (GG.map (μ T (a, a') (b, b'))).f ≫
        (iso (a ⊗ b) (a' ⊗ b')).hom
  /-- The comparison respects the unit constraints. -/
  unit : (ε GG).f ≫ (GG.map (ε T)).f ≫ (iso (𝟙_ A) (𝟙_ A')).hom =
    ε F ≫ F.map ((ε G).f ×ₘ (ε G').f)
  /-- The half-braiding with a product is the pair of half-braidings. -/
  crossing (a : A) (a' : A') (x : X) (y : X') :
    (iso a a').hom ▷ F.obj (x, y) ≫ μ F ((G.obj a).1, (G'.obj a').1) (x, y) ≫
        F.map (((G.obj a).2.β x).hom ×ₘ ((G'.obj a').2.β y).hom) =
      ((GG.obj (T.obj (a, a'))).2.β (F.obj (x, y))).hom ≫ F.obj (x, y) ◁ (iso a a').hom ≫
        μ F (x, y) ((G.obj a).1, (G'.obj a').1)

namespace CenterComparison

variable {F : X × X' ⥤ XX} [F.Monoidal] {T : A × A' ⥤ AA} [T.Monoidal]
  {G : A ⥤ Center X} [G.Monoidal] {G' : A' ⥤ Center X'} [G'.Monoidal]
  {GG : AA ⥤ Center XX} [GG.Monoidal] (c : CenterComparison F T G G' GG)

section Precomp

variable {A₀ A₀' AA₀ : Type*} [Category A₀] [MonoidalCategory A₀] [Category A₀']
  [MonoidalCategory A₀'] [Category AA₀] [MonoidalCategory AA₀]
  (d : A₀ ⥤ A) [d.Monoidal] (d' : A₀' ⥤ A') [d'.Monoidal] (dd : AA₀ ⥤ AA) [dd.Monoidal]
  {T₀ : A₀ × A₀' ⥤ AA₀} [T₀.Monoidal] (θ : T₀ ⋙ dd ≅ d.prod d' ⋙ T) [NatTrans.IsMonoidal θ.hom]

-- Rewriting matches composites of monoidal functors only up to unfolding them.
set_option backward.isDefEq.respectTransparency false in
/-- A comparison after monoidal functors into the sources that commute with the products. -/
def precomp : CenterComparison F T₀ (d ⋙ G) (d' ⋙ G') (dd ⋙ GG) where
  iso a a' :=
    (Center.forget XX).mapIso (GG.mapIso (θ.app (a, a'))) ≪≫ c.iso (d.obj a) (d'.obj a')
  naturality {a b} f {a' b'} f' := by
    change (GG.map (dd.map (T₀.map (f ×ₘ f')))).f ≫
        (GG.map (θ.hom.app (b, b'))).f ≫ (c.iso (d.obj b) (d'.obj b')).hom =
      ((GG.map (θ.hom.app (a, a'))).f ≫ (c.iso (d.obj a) (d'.obj a')).hom) ≫
        F.map ((G.map (d.map f)).f ×ₘ (G'.map (d'.map f')).f)
    rw [Category.assoc, ← c.naturality, map_f_comp_map_f_assoc, map_f_comp_map_f_assoc]
    exact congrArg (fun m ↦ (GG.map m).f ≫ _) (θ.hom.naturality (f ×ₘ f'))
  tensor a b a' b' := by
    let i : dd.obj (T₀.obj (a, a')) ⟶ T.obj (d.obj a, d'.obj a') := θ.hom.app (a, a')
    let j : dd.obj (T₀.obj (b, b')) ⟶ T.obj (d.obj b, d'.obj b') := θ.hom.app (b, b')
    have hG : F.map ((μ (d ⋙ G) a b).f ×ₘ (μ (d' ⋙ G') a' b').f) =
        F.map ((μ G (d.obj a) (d.obj b)).f ×ₘ (μ G' (d'.obj a') (d'.obj b')).f) ≫
          F.map ((G.map (μ d a b)).f ×ₘ (G'.map (μ d' a' b')).f) := by
      rw [← Functor.map_comp]
      rfl
    change (((GG.map i).f ≫ (c.iso (d.obj a) (d'.obj a')).hom) ⊗ₘ
        ((GG.map j).f ≫ (c.iso (d.obj b) (d'.obj b')).hom)) ≫ μ F _ _ ≫
          F.map ((μ (d ⋙ G) a b).f ×ₘ (μ (d' ⋙ G') a' b').f) =
      (μ GG (dd.obj (T₀.obj (a, a'))) (dd.obj (T₀.obj (b, b'))) ≫ GG.map (μ dd _ _)).f ≫
        (GG.map (dd.map (μ T₀ (a, a') (b, b')))).f ≫
          (GG.map (θ.hom.app (a ⊗ b, a' ⊗ b'))).f ≫
            (c.iso (d.obj (a ⊗ b)) (d'.obj (a' ⊗ b'))).hom
    rw [hG, ← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% c.tensor, ← c.naturality]
    have h₁ : ((GG.map i).f ⊗ₘ (GG.map j).f) ≫ (μ GG _ _).f =
        (μ GG _ _).f ≫ (GG.map (i ⊗ₘ j)).f :=
      congrArg Center.Hom.f (μ_natural GG i j)
    rw [reassoc_of% h₁, Center.comp_f, Category.assoc]
    simp only [map_f_comp_map_f_assoc]
    exact congrArg (fun m ↦ (μ GG _ _).f ≫ (GG.map m).f ≫ _)
      ((Category.assoc _ _ _).symm.trans
        (NatTrans.IsMonoidal.tensor (τ := θ.hom) (a, a') (b, b'))).symm
  unit := by
    have hG : F.map ((ε (d ⋙ G)).f ×ₘ (ε (d' ⋙ G')).f) =
        F.map ((ε G).f ×ₘ (ε G').f) ≫ F.map ((G.map (ε d)).f ×ₘ (G'.map (ε d')).f) := by
      rw [← Functor.map_comp]
      rfl
    change (ε GG ≫ GG.map (ε dd)).f ≫ (GG.map (dd.map (ε T₀))).f ≫
        (GG.map (θ.hom.app (𝟙_ A₀, 𝟙_ A₀'))).f ≫ (c.iso (d.obj (𝟙_ A₀)) (d'.obj (𝟙_ A₀'))).hom =
      ε F ≫ F.map ((ε (d ⋙ G)).f ×ₘ (ε (d' ⋙ G')).f)
    rw [hG, ← reassoc_of% c.unit, ← c.naturality, Center.comp_f, Category.assoc]
    simp only [map_f_comp_map_f_assoc]
    exact congrArg (fun m ↦ (ε GG).f ≫ (GG.map m).f ≫ _)
      ((Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.unit (τ := θ.hom)))
  crossing a a' x y := by
    have h : (GG.map (θ.hom.app (a, a'))).f ▷ F.obj (x, y) ≫
        ((GG.obj (T.obj (d.obj a, d'.obj a'))).2.β (F.obj (x, y))).hom =
      ((GG.obj (dd.obj (T₀.obj (a, a')))).2.β (F.obj (x, y))).hom ≫
        F.obj (x, y) ◁ (GG.map (θ.hom.app (a, a'))).f :=
      (GG.map (θ.hom.app (a, a'))).comm (F.obj (x, y))
    change ((GG.map (θ.hom.app (a, a'))).f ≫ (c.iso (d.obj a) (d'.obj a')).hom) ▷ F.obj (x, y) ≫
      μ F _ _ ≫
        F.map (((G.obj (d.obj a)).2.β x).hom ×ₘ ((G'.obj (d'.obj a')).2.β y).hom) = _
    rw [comp_whiskerRight, Category.assoc, c.crossing, reassoc_of% h,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl

end Precomp

section Push

variable {X₀ X₀' XX₀ : Type*} [Category X₀] [MonoidalCategory X₀] [Category X₀']
  [MonoidalCategory X₀'] [Category XX₀] [MonoidalCategory XX₀]
  (D : X₀ ⥤ X) [D.Monoidal] [D.Full] [D.Faithful] (E : X ⥤ X₀) [E.Monoidal]
  (η : E ⋙ D ≅ 𝟭 X) [NatTrans.IsMonoidal η.hom]
  (D' : X₀' ⥤ X') [D'.Monoidal] [D'.Full] [D'.Faithful] (E' : X' ⥤ X₀') [E'.Monoidal]
  (η' : E' ⋙ D' ≅ 𝟭 X') [NatTrans.IsMonoidal η'.hom]
  (DD : XX₀ ⥤ XX) [DD.Monoidal] [DD.Full] [DD.Faithful] (EE : XX ⥤ XX₀) [EE.Monoidal]
  (ηη : EE ⋙ DD ≅ 𝟭 XX) [NatTrans.IsMonoidal ηη.hom]

-- Rewriting matches composites of monoidal functors only up to unfolding them.
set_option backward.isDefEq.respectTransparency false in
/-- A comparison of centres moved along monoidal equivalences of the targets. -/
def push : CenterComparison ((D.prod D' ⋙ F) ⋙ EE) T (G ⋙ centerPush D E η)
    (G' ⋙ centerPush D' E' η') (GG ⋙ centerPush DD EE ηη) where
  iso a a' := EE.mapIso (c.iso a a' ≪≫
    F.mapIso (Iso.prod (pushApp D E η (G.obj a).1).symm (pushApp D' E' η' (G'.obj a').1).symm))
  naturality {a b} f {a' b'} f' := by
    change EE.map (GG.map (T.map (f ×ₘ f'))).f ≫ EE.map ((c.iso b b').hom ≫
        F.map ((pushApp D E η (G.obj b).1).inv ×ₘ (pushApp D' E' η' (G'.obj b').1).inv)) =
      EE.map ((c.iso a a').hom ≫
          F.map ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv)) ≫
        EE.map (F.map (D.map (E.map (G.map f).f) ×ₘ D'.map (E'.map (G'.map f').f)))
    simp only [← Functor.map_comp, Category.assoc]
    rw [reassoc_of% c.naturality, ← Functor.map_comp, prod_comp]
    congr 4
    · exact η.inv.naturality (G.map f).f
    · exact η'.inv.naturality (G'.map f').f
  tensor a b a' b' := by
    change (EE.map ((c.iso a a').hom ≫
          F.map ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv)) ⊗ₘ
        EE.map ((c.iso b b').hom ≫
          F.map ((pushApp D E η (G.obj b).1).inv ×ₘ (pushApp D' E' η' (G'.obj b').1).inv))) ≫
      (μ EE _ _ ≫ EE.map (μ F (D.obj (E.obj (G.obj a).1), D'.obj (E'.obj (G'.obj a').1))
          (D.obj (E.obj (G.obj b).1), D'.obj (E'.obj (G'.obj b').1)) ≫
        F.map (μ D (E.obj (G.obj a).1) (E.obj (G.obj b).1) ×ₘ
          μ D' (E'.obj (G'.obj a').1) (E'.obj (G'.obj b').1)))) ≫
        EE.map (F.map (D.map ((μ E _ _ ≫ E.map (𝟙 _)) ≫ E.map (μ G a b).f) ×ₘ
          D'.map ((μ E' _ _ ≫ E'.map (𝟙 _)) ≫ E'.map (μ G' a' b').f))) =
      ((μ EE _ _ ≫ EE.map (𝟙 _)) ≫ EE.map (μ GG _ _).f) ≫
        EE.map (GG.map (μ T (a, a') (b, b'))).f ≫ EE.map ((c.iso (a ⊗ b) (a' ⊗ b')).hom ≫
          F.map ((pushApp D E η (G.obj (a ⊗ b)).1).inv ×ₘ
            (pushApp D' E' η' (G'.obj (a' ⊗ b')).1).inv))
    rw [← Category.assoc, ← Category.assoc (EE.map _ ⊗ₘ EE.map _), μ_natural]
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
      ← Functor.map_comp]
    congr 2
    rw [← reassoc_of% c.tensor, ← tensorHom_comp_tensorHom, Category.assoc,
      μ_natural_assoc F]
    simp only [← Functor.map_comp]
    congr 3
    refine Prod.ext ?_ ?_
    · change ((pushApp D E η _).inv ⊗ₘ (pushApp D E η _).inv) ≫ μ D _ _ ≫
        D.map (μ E _ _ ≫ E.map (μ G a b).f) = (μ G a b).f ≫ (pushApp D E η _).inv
      rw [D.map_comp, pushIso_inv_tensor_assoc]
      exact (η.inv.naturality (μ G a b).f).symm
    · change ((pushApp D' E' η' _).inv ⊗ₘ (pushApp D' E' η' _).inv) ≫ μ D' _ _ ≫
        D'.map (μ E' _ _ ≫ E'.map (μ G' a' b').f) = (μ G' a' b').f ≫ (pushApp D' E' η' _).inv
      rw [D'.map_comp, pushIso_inv_tensor_assoc]
      exact (η'.inv.naturality (μ G' a' b').f).symm
  unit := by
    change ((ε EE ≫ EE.map (𝟙 _)) ≫ EE.map (ε GG).f) ≫ EE.map (GG.map (ε T)).f ≫
        EE.map ((c.iso (𝟙_ A) (𝟙_ A')).hom ≫ F.map ((pushApp D E η (G.obj (𝟙_ A)).1).inv ×ₘ
          (pushApp D' E' η' (G'.obj (𝟙_ A')).1).inv)) =
      (ε EE ≫ EE.map (ε F ≫ F.map (ε D ×ₘ ε D'))) ≫
        EE.map (F.map (D.map ((ε E ≫ E.map (𝟙 _)) ≫ E.map (ε G).f) ×ₘ
          D'.map ((ε E' ≫ E'.map (𝟙 _)) ≫ E'.map (ε G').f)))
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
      ← Functor.map_comp]
    rw [reassoc_of% c.unit, ← Functor.map_comp]
    congr 4
    refine Prod.ext ?_ ?_
    · change (ε G).f ≫ (pushApp D E η _).inv = ε D ≫ D.map (ε E ≫ E.map (ε G).f)
      rw [← cancel_mono (pushApp D E η _).hom]
      simp only [D.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, pushIso_naturality,
        pushIso_unit_assoc]
    · change (ε G').f ≫ (pushApp D' E' η' _).inv = ε D' ≫ D'.map (ε E' ≫ E'.map (ε G').f)
      rw [← cancel_mono (pushApp D' E' η' _).hom]
      simp only [D'.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        pushIso_naturality, pushIso_unit_assoc]
  crossing a a' x y := by
    change EE.map ((c.iso a a').hom ≫
        F.map ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv)) ▷
          EE.obj (F.obj (D.obj x, D'.obj y)) ≫
        (μ EE _ _ ≫ EE.map (μ F (D.obj (E.obj (G.obj a).1), D'.obj (E'.obj (G'.obj a').1))
          (D.obj x, D'.obj y) ≫ F.map (μ D _ x ×ₘ μ D' _ y))) ≫
          EE.map (F.map (D.map (pushCrossing D E η _ (G.obj a).2.β x).hom ×ₘ
            D'.map (pushCrossing D' E' η' _ (G'.obj a').2.β y).hom)) =
      ((pushHalfBraiding DD EE ηη (GG.obj (T.obj (a, a')))).β
          (EE.obj (F.obj (D.obj x, D'.obj y)))).hom ≫
        EE.obj (F.obj (D.obj x, D'.obj y)) ◁ EE.map ((c.iso a a').hom ≫
            F.map ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv)) ≫
          μ EE _ _ ≫ EE.map (μ F (D.obj x, D'.obj y)
            (D.obj (E.obj (G.obj a).1), D'.obj (E'.obj (G'.obj a').1)) ≫
              F.map (μ D x _ ×ₘ μ D' y _))
    rw [← Category.assoc, ← Category.assoc (EE.map _ ▷ _), μ_natural_left,
      μ_natural_right_assoc, ← reassoc_of% (pushHalfBraiding_image DD EE ηη _ _)]
    simp only [Category.assoc, ← Functor.map_comp]
    congr 2
    have e₁ : (F.map ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv)) ▷
          F.obj (D.obj x, D'.obj y) ≫ μ F _ _ =
        μ F _ _ ≫ F.map ((pushApp D E η (G.obj a).1).inv ▷ D.obj x ×ₘ
          (pushApp D' E' η' (G'.obj a').1).inv ▷ D'.obj y) :=
      μ_natural_left F ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv)
        (D.obj x, D'.obj y)
    have e₂ : F.obj (D.obj x, D'.obj y) ◁
          F.map ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv) ≫
            μ F _ _ =
        μ F _ _ ≫ F.map (D.obj x ◁ (pushApp D E η (G.obj a).1).inv ×ₘ
          D'.obj y ◁ (pushApp D' E' η' (G'.obj a').1).inv) :=
      μ_natural_right F (D.obj x, D'.obj y)
        ((pushApp D E η (G.obj a).1).inv ×ₘ (pushApp D' E' η' (G'.obj a').1).inv)
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      reassoc_of% e₁, reassoc_of% e₂, ← reassoc_of% c.crossing]
    simp only [← Functor.map_comp]
    congr 3
    refine Prod.ext ?_ ?_
    · change (pushApp D E η _).inv ▷ D.obj x ≫ μ D _ x ≫ D.map (pushCrossing D E η _ _ x).hom =
        ((G.obj a).2.β (D.obj x)).hom ≫ D.obj x ◁ (pushApp D E η _).inv ≫ μ D x _
      rw [map_pushCrossing, Functor.Monoidal.μ_δ_assoc, inv_hom_whiskerRight_assoc]
    · change (pushApp D' E' η' _).inv ▷ D'.obj y ≫ μ D' _ y ≫
          D'.map (pushCrossing D' E' η' _ _ y).hom =
        ((G'.obj a').2.β (D'.obj y)).hom ≫ D'.obj y ◁ (pushApp D' E' η' _).inv ≫ μ D' y _
      rw [map_pushCrossing, Functor.Monoidal.μ_δ_assoc, inv_hom_whiskerRight_assoc]

end Push

end CenterComparison

end BraidedDualizability.BrTensModel

end

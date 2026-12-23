import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.BaseChange
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelMoves

/-!
# Charts of points of restrictions of level diagrams

A place of a restriction of a level diagram is a place of the level diagram itself, with the same
chart of points, 1-cells and 2-cells.

## Main results

* `BraidedDualizability.TensModel.isBaseChange_levelCharts`: the charts of points are compatible
  with restrictions.
-/

universe w u

open CategoryTheory Bicategory PrTensor

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation (IsBaseChange valueAt valueMap valueComp)
open ComparisonTheorems.TCPresentation.Points (Place)

variable {k : Type w} [Field k] {m a m' a' : ℕ} {L M O : LevelData k m (Fin (a + 1))}

namespace LevelPoint

variable {n n' n'' r r' r'' : ℕ} {ψ : Canon.ColourMap n m'} {g : Fin (r + 1) →o Fin (a' + 1)}
  {φ : Canon.ColourMap n' n} {f : Fin (r' + 1) →o Fin (r + 1)} {φ' : Canon.ColourMap n'' n'}
  {f' : Fin (r'' + 1) →o Fin (r' + 1)} {φ₁ : Canon.ColourMap n' m'}
  {f₁ : Fin (r' + 1) →o Fin (a' + 1)} {φ₂ : Canon.ColourMap n'' m'}
  {f₂ : Fin (r'' + 1) →o Fin (a' + 1)} (φ₀ : Canon.ColourMap m' m)
  (f₀ : Fin (a' + 1) →o Fin (a + 1))

/-- The images of points of a restriction under two morphisms and two restrictions. -/
theorem moveComp_base (F : LevelHom L M) (G : LevelHom M O) (h₁ : φ.comp ψ = φ₁)
    (h₂ : g.comp f = f₁) (h₃ : φ'.comp φ₁ = φ₂) (h₄ : f₁.comp f' = f₂)
    (h₅ : (φ'.comp φ).comp ψ = φ₂) (h₆ : g.comp (f.comp f') = f₂) :
    moveComp (F.pullback (levelColour φ₀) f₀) (G.pullback (levelColour φ₀) f₀) h₁ h₂ h₃ h₄ h₅ h₆ ≍
      moveComp F G (φ₀ := ψ.comp φ₀) (f₀ := f₀.comp g) (congrArg (fun φ => φ.comp φ₀) h₁)
        (congrArg (fun f => f₀.comp f) h₂) (congrArg (fun φ => φ.comp φ₀) h₃)
        (congrArg (fun f => f₀.comp f) h₄) (congrArg (fun φ => φ.comp φ₀) h₅)
        (congrArg (fun f => f₀.comp f) h₆) := by
  subst h₁ h₂ h₃ h₄
  rfl

end LevelPoint

/-- Equal transformations give equal 2-cells of charts. -/
theorem isoMk_heq {X Y Z X' Y' Z' : PrOp2.Chart k} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {F : X ⟶ Y} {G : Y ⟶ Z} {H : X ⟶ Z} {F' : X' ⟶ Y'} {G' : Y' ⟶ Z'} {H' : X' ⟶ Z'}
    (hF : F ≍ F') (hG : G ≍ G') (hH : H ≍ H') {e : F.functor ⋙ G.functor ≅ H.functor}
    {e' : F'.functor ⋙ G'.functor ≅ H'.functor} (he : e ≍ e') (h : F.index ≫ G.index = H.index)
    (h' : F'.index ≫ G'.index = H'.index) :
    PrOp2.Chart.isoMk (F := F ≫ G) e h ≍ PrOp2.Chart.isoMk (F := F' ≫ G') e' h' := by
  subst hX hY hZ hF hG hH he
  rfl

/-- Composites of equal 2-cells are equal. -/
theorem trans_heq {B : Type*} [Bicategory B] {X Y Z X' Y' Z' : B} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') {F : X ⟶ Y} {G : Y ⟶ Z} {H I : X ⟶ Z} {F' : X' ⟶ Y'} {G' : Y' ⟶ Z'}
    {H' I' : X' ⟶ Z'} (hF : F ≍ F') (hG : G ≍ G') (hH : H ≍ H') (hI : I ≍ I') {e : F ≫ G ≅ H}
    {e' : F' ≫ G' ≅ H'} (he : e ≍ e') {c : H ≅ I} {c' : H' ≅ I'} (hc : c ≍ c') :
    e ≪≫ c ≍ e' ≪≫ c' := by
  subst hX hY hZ hF hG hH hI he hc
  rfl

variable (L M) in
/-- The 1-cells of the charts of points of level diagrams at places. -/
theorem valueMap_levelCharts {p q : Place.{u} m a} (u : p ⟶ q) :
    valueMap (levelCharts k m a) L M u = placeArrows L M u :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.comp_id _)

/-- The 2-cells of composites in both variables. -/
theorem valueComp_levelCharts {F : L ⟶ M} {G : M ⟶ O} {H : L ⟶ O} (c : F ≫ G ≅ H)
    {p q s : Place.{u} m a} (u : p ⟶ q) (v : q ⟶ s) :
    valueComp (levelCharts k m a) c (rfl : u ≫ v = _) =
      placeComp F G u v ≪≫ (placeArrows L O (u ≫ v)).mapIso c :=
  Iso.ext (congrArg (_ ≫ ·) (Category.comp_id _))

section

variable (φ₀ : Canon.ColourMap m' m) (f₀ : Fin (a' + 1) →o Fin (a + 1)) {p q s : Place.{u} m' a'}
  {u : p ⟶ q} {u' : (Place.base φ₀ f₀).obj p ⟶ (Place.base φ₀ f₀).obj q}

variable (L) in
/-- The charts of restrictions. -/
theorem placeChart_base (p : Place.{u} m' a') :
    placeChart (L.pullback (levelColour φ₀) f₀) p = placeChart L ((Place.base φ₀ f₀).obj p) :=
  rfl

variable (L M) in
/-- The 1-cells of restrictions. -/
theorem placeArrows_base (h : (Place.base φ₀ f₀).map u = u') :
    LevelHom.pullbackFunctor (levelColour φ₀) f₀ ⋙
        placeArrows (L.pullback (levelColour φ₀) f₀) (M.pullback (levelColour φ₀) f₀) u ≍
      placeArrows L M u' := by
  subst h
  induction u using Place.Hom.ind with
  | _ φ f e α hα => apply HEq.refl

/-- The 1-cells of restrictions. -/
theorem placeArrows_obj_base (F : L ⟶ M) (h : (Place.base φ₀ f₀).map u = u') :
    (placeArrows _ _ u).obj (F.pullback (levelColour φ₀) f₀) ≍ (placeArrows _ _ u').obj F := by
  subst h
  induction u using Place.Hom.ind with
  | _ φ f e α hα => apply HEq.refl

/-- The 2-cells of restrictions. -/
theorem placeArrows_mapIso_base {F G : L ⟶ M} (c : F ≅ G) (h : (Place.base φ₀ f₀).map u = u') :
    (placeArrows _ _ u).mapIso ((LevelHom.pullbackFunctor (levelColour φ₀) f₀).mapIso c) ≍
      (placeArrows _ _ u').mapIso c := by
  have key {X Y X' Y' : PrOp2.Chart k} (hX : X = X') (hY : Y = Y') {A : (L ⟶ M) ⥤ (X ⟶ Y)}
      {A' : (L ⟶ M) ⥤ (X' ⟶ Y')} (h : A ≍ A') : A.mapIso c ≍ A'.mapIso c := by
    subst hX hY h
    rfl
  exact key (placeChart_base L φ₀ f₀ p) (placeChart_base M φ₀ f₀ q) (placeArrows_base L M φ₀ f₀ h)

/-- The 2-cells of composites are compatible with restrictions. -/
theorem placeComp_base (F : L ⟶ M) (G : M ⟶ O) (u : p ⟶ q) (v : q ⟶ s) :
    placeComp (F.pullback (levelColour φ₀) f₀) (G.pullback (levelColour φ₀) f₀) u v ≍
      placeComp F G ((Place.base φ₀ f₀).map u) ((Place.base φ₀ f₀).map v) := by
  have h := (Place.base φ₀ f₀).map_comp u v
  exact isoMk_heq (placeChart_base L φ₀ f₀ p) (placeChart_base M φ₀ f₀ q)
    (placeChart_base O φ₀ f₀ s) (placeArrows_obj_base φ₀ f₀ F rfl)
    (placeArrows_obj_base φ₀ f₀ G rfl) (placeArrows_obj_base φ₀ f₀ (F ≫ G) h)
    (LevelPoint.moveComp_base φ₀ f₀ F G _ _ _ _ _ _) _ _

/-- The 2-cells of values are compatible with restrictions. -/
theorem valueComp_base {F : L ⟶ M} {G : M ⟶ O} {H : L ⟶ O} (c : F ≫ G ≅ H) (u : p ⟶ q)
    (v : q ⟶ s) : valueComp (levelCharts k m' a')
        (f := F.pullback (levelColour φ₀) f₀) (g := G.pullback (levelColour φ₀) f₀)
        (h := H.pullback (levelColour φ₀) f₀)
        ((LevelHom.pullbackFunctor (levelColour φ₀) f₀).mapIso c) (rfl : u ≫ v = _) ≍
      valueComp (levelCharts k m a) c
        (rfl : (Place.base φ₀ f₀).map u ≫ (Place.base φ₀ f₀).map v = _) := by
  have h := (Place.base φ₀ f₀).map_comp u v
  refine (heq_of_eq (valueComp_levelCharts _ u v)).trans (HEq.trans ?_
    (heq_of_eq (valueComp_levelCharts c _ _)).symm)
  exact trans_heq (placeChart_base L φ₀ f₀ p) (placeChart_base M φ₀ f₀ q)
    (placeChart_base O φ₀ f₀ s) (placeArrows_obj_base φ₀ f₀ F rfl)
    (placeArrows_obj_base φ₀ f₀ G rfl) (placeArrows_obj_base φ₀ f₀ (F ≫ G) h)
    (placeArrows_obj_base φ₀ f₀ H h) (placeComp_base φ₀ f₀ F G u v)
    (placeArrows_mapIso_base φ₀ f₀ c h)

end

/-- The charts of points of level diagrams at places are compatible with restrictions. -/
theorem isBaseChange_levelCharts (φ₀ : Canon.ColourMap m' m)
    (f₀ : Fin (a' + 1) →o Fin (a + 1)) :
    IsBaseChange (levelCharts.{w, u} k m a) (levelCharts k m' a')
      (LevelData.restriction (levelColour φ₀) f₀) (Place.base φ₀ f₀) where
  obj_eq _ _ := rfl
  map_heq L M _ _ u := by
    rw [valueMap_levelCharts, valueMap_levelCharts]
    exact placeArrows_base L M φ₀ f₀ rfl
  comp_heq {L M O F G H} c {p q s u v w} e e' := by
    subst e
    have hc : ((LevelData.restriction (levelColour φ₀) f₀).mapComp F G).symm ≪≫
        (LevelData.restriction (levelColour φ₀) f₀).map₂Iso c =
          (LevelHom.pullbackFunctor (levelColour φ₀) f₀).mapIso c := Iso.ext (Category.id_comp _)
    rw [hc]
    exact valueComp_base φ₀ f₀ c u v

end BraidedDualizability.TensModel

import Canon.TangleGeneral.Slices.Proofs.Setting
import Canon.TangleGeneral.Slices.Proofs.StraightenLevel
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Straightening maps into the tangles without critical points

Let a map of a diagram into the tangles without critical points have values whose middles are
kept, where there are points, by all selections of intervals.  Then straightening to the middle
level, by values at the vertices of the interval, is a homotopy to it from the straight products.

## Main definitions

* `TangleGeneral.Slices.KeepsMiddles σ`: selections keep the middles.
* `TangleGeneral.Slices.straighten σ h`: the homotopy.
* `TangleGeneral.Slices.straightenEnd σ h`: the straight map.

## Main results

* `TangleGeneral.Slices.val_app_map`, `val_map_app`: the families of the values are natural.
* `TangleGeneral.Slices.straightenEnd_app`: the straight map is the last stage.
* `TangleGeneral.Slices.ι₁_straighten`: the homotopy ends at the map.
* `TangleGeneral.Slices.whiskerRight_straighten`: straightening commutes with restriction.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {r e n : ℕ} {X : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (σ : X ⟶ (regularSub r e n).toDiagram)

/-- **Selections of intervals keep the middles** of the values which have points. -/
def KeepsMiddles : Prop :=
  ∀ {K K' : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} (a : K ⟶ K')
    (z : (X.obj K).obj L), ((σ.app K).app L z).1.M.Nonempty → ∀ s,
      spanMiddle ((((σ.app K).app L z).1.I (lastBox (e + n))).reindex
          (a.unop (lastBox (e + n))).toOrderHom) s =
        spanMiddle (((σ.app K).app L z).1.I (lastBox (e + n))) s

/-- Stages of equal families are equal. -/
theorem straightLevel_congr {K : Fin (e + (n + 1)) → ℕ} {l : ℕ}
    {τ τ' : TangSimplex r e (n + 1) K l} (h : τ = τ') (hτ : IsRegular τ.toPBordSimplex)
    (hτ' : IsRegular τ'.toPBordSimplex) (c : Fin (l + 1) → ℝ) :
    straightLevel τ hτ c = straightLevel τ' hτ' c := by
  subst h
  rfl

/-- Values follow maps of parameters by their families. -/
theorem val_app_map {K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (a : L ⟶ L') (z : (X.obj K).obj L) :
    ((σ.app K).app L' ((X.obj K).map a z)).1 =
      ((σ.app K).app L z).1.spatial a.unop.toOrderHom :=
  congrArg Subtype.val (NatTrans.naturality_apply (σ.app K) a z)

/-- Values follow selections of intervals by their families. -/
theorem val_map_app {K K' : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (a : K ⟶ K') (z : (X.obj K).obj L) :
    ((σ.app K').app L ((X.map a).app L z)).1 =
      ((σ.app K).app L z).1.reindex fun i ↦ (a.unop i).toOrderHom :=
  congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (σ.naturality a) L) z)

/-- The stage of straightening at the vertices of a simplex of the interval: all at the start. -/
def vertexValues {L : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj L)
    (j : Fin (L.unop.len + 1)) : ℝ :=
  1 - (((SSet.stdSimplex.objEquiv t).toOrderHom j : ℕ) : ℝ)

/-- A stage of the straightening of a value. -/
def stage {K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (X.obj K).obj L) (c : Fin (L.unop.len + 1) → ℝ) :
    ((regularSub r e n).toDiagram.obj K).obj L :=
  ⟨straightLevel ((σ.app K).app L z).1 ((σ.app K).app L z).2 c, isRegular_straightLevel _ _ _⟩

/-- The stages commute with maps of parameters. -/
theorem stage_map {K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (a : L ⟶ L') (z : (X.obj K).obj L) (c : Fin (L.unop.len + 1) → ℝ) :
    stage σ ((X.obj K).map a z) (c ∘ a.unop.toOrderHom) =
      ((regularSub r e n).toDiagram.obj K).map a (stage σ z c) := by
  refine Subtype.ext (Eq.trans ?_ (straightLevel_spatial _ _ c a.unop.toOrderHom).symm)
  exact straightLevel_congr (val_app_map σ a z) _ _ _

/-- The stages commute with selections of intervals. -/
theorem stage_app (h : KeepsMiddles σ) {K K' : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (a : K ⟶ K') (z : (X.obj K).obj L)
    (c : Fin (L.unop.len + 1) → ℝ) :
    stage σ ((X.map a).app L z) c =
      ((regularSub r e n).toDiagram.map a).app L (stage σ z c) := by
  refine Subtype.ext (Eq.trans ?_ (straightLevel_reindex _ _ c _ fun hM s ↦ h a z hM s).symm)
  exact straightLevel_congr (val_map_app σ a z) _ _ _

/-- **The straightening of a map into the tangles without critical points**, by the values of the
interval at the vertices. -/
def straighten (h : KeepsMiddles σ) :
    X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ (regularSub r e n).toDiagram where
  app K :=
    { app := fun _ ↦ ↾fun p ↦ stage σ p.1 (vertexValues p.2)
      naturality := fun _ _ a ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        stage_map σ a p.1 (vertexValues p.2) }
  naturality K K' a := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    stage_app σ h a p.1 (vertexValues p.2))

/-- **The straight map.** -/
def straightenEnd (h : KeepsMiddles σ) : X ⟶ (regularSub r e n).toDiagram where
  app K := SSet.ι₀ ≫ (straighten σ h).app K
  naturality K K' a := by
    rw [← SSet.ι₀_comp_assoc, Category.assoc, ← (straighten σ h).naturality a]
    rfl

variable {K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **Its values are the last stages.** -/
theorem straightenEnd_app (h : KeepsMiddles σ) (z : (X.obj K).obj L) :
    (((straightenEnd σ h).app K).app L z).1 =
      straightLevel ((σ.app K).app L z).1 ((σ.app K).app L z).2 fun _ ↦ 1 :=
  congrArg (straightLevel _ ((σ.app K).app L z).2)
    (funext fun _ ↦ (congrArg (1 - ·) Nat.cast_zero).trans (sub_zero 1) :
      _ = fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ))

variable (K) in
/-- **The straightening ends at the map.** -/
theorem ι₁_straighten (h : KeepsMiddles σ) : SSet.ι₁ ≫ (straighten σ h).app K = σ.app K :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <|
    (congrArg (straightLevel _ ((σ.app K).app L z).2)
      (funext fun _ ↦ (congrArg (1 - ·) Nat.cast_one).trans (sub_self 1) :
        _ = fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ))).trans (straightLevel_zero _ _)

/-- **Straightening commutes with restriction.** -/
theorem whiskerRight_straighten {Y : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {τ : Y ⟶ (regularSub r e n).toDiagram} (g : Y ⟶ X) (hg : g ≫ σ = τ) (h : KeepsMiddles σ)
    (h' : KeepsMiddles τ) :
    Functor.whiskerRight g (tensorRight (Δ[1] : SSet.{0})) ≫ straighten σ h = straighten τ h' := by
  subst hg
  rfl

end TangleGeneral.Slices

import Canon.Other.Proofs.StableHomotopy.HomotopyPullback

/-!
# The class of a positive part

For a span whose leg to the bulk is a weak equivalence, a class of maps out of the positive object
extends to a class in the homotopy pullback: the span receives an equivalence from the span with
the boundary in place of the bulk, and that one maps to the constant span on its positive object.

## Main definitions

* `Canon.StableHomotopy.HomotopyPullbackClasses.ofPositive`: the class with a given positive part.
-/

noncomputable section

universe v v' u u'

open CategoryTheory

namespace Canon.StableHomotopy

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace PositivitySpan

/-- The constant spans, as a functor. -/
def constantFunctor (F : D ⥤ C) : D ⥤ PositivitySpan F where
  obj := constant F
  map g := { bulk := F.map g, boundary := F.map g, positive := g,
             incl_comm := by simp [constant], proj_comm := by simp [constant] }
  map_id _ := hom_ext (F.map_id _) (F.map_id _) rfl
  map_comp _ _ := hom_ext (F.map_comp _ _) (F.map_comp _ _) rfl

/-- The span with the bulk replaced by the boundary. -/
def boundarySpan (F : D ⥤ C) : PositivitySpan F ⥤ PositivitySpan F where
  obj Y := { Y with bulk := Y.boundary, incl := 𝟙 _ }
  map f := { bulk := f.boundary, boundary := f.boundary, positive := f.positive,
             incl_comm := by simp, proj_comm := f.proj_comm }
  map_id _ := hom_ext rfl rfl rfl
  map_comp _ _ := hom_ext rfl rfl rfl

/-- The comparison with the span itself. -/
def boundarySpanTo (F : D ⥤ C) : boundarySpan F ⟶ 𝟭 _ where
  app Y := { bulk := Y.incl, boundary := 𝟙 _, positive := 𝟙 _,
             incl_comm := by simp [boundarySpan], proj_comm := by simp [boundarySpan] }
  naturality _ _ f := hom_ext f.incl_comm.symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison with the constant span on the positive object. -/
def boundarySpanToConstant (F : D ⥤ C) :
    boundarySpan F ⟶ positiveFunctor F ⋙ constantFunctor F where
  app Y := { bulk := Y.proj, boundary := Y.proj, positive := 𝟙 _,
             incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm,
             proj_comm := congrArg (Y.proj ≫ ·) (F.map_id _) }
  naturality _ _ f := hom_ext f.proj_comm.symm f.proj_comm.symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end PositivitySpan

open PositivitySpan

variable {F : D ⥤ C} {WC : MorphismProperty C} {WD : MorphismProperty D}
  [WC.ContainsIdentities] [WD.ContainsIdentities]

/-- The class with positive part `u` on a span whose leg to the bulk is a weak equivalence: the
inverse of that leg, followed by the leg to the positive side and then by `u`. -/
def HomotopyPullbackClasses.ofPositive (hF : ∀ ⦃A B : D⦄ (g : A ⟶ B), WD g → WC (F.map g))
    {X : PositivitySpan F} (hX : WC X.incl) {T : D} (u : WD.Q.obj X.positive ⟶ WD.Q.obj T) :
    HomotopyPullbackClasses WC WD X T :=
  (Localization.Construction.wIso
      ((boundarySpanTo F).app X) ⟨hX, WC.id_mem _, WD.id_mem _⟩).inv ≫
    (weakEquivalences F WC WD).Q.map ((boundarySpanToConstant F).app X) ≫
    (Localization.Construction.lift (constantFunctor F ⋙ (weakEquivalences F WC WD).Q)
      fun _ _ g hg => (weakEquivalences F WC WD).Q_inverts _ ⟨hF g hg, hF g hg, hg⟩).map u

namespace HomotopyPullbackClasses

/-- The positive part of the class with positive part `u` is `u`. -/
theorem toPositive_ofPositive (hF : ∀ ⦃A B : D⦄ (g : A ⟶ B), WD g → WC (F.map g))
    {X : PositivitySpan F} (hX : WC X.incl) {T : D} (u : WD.Q.obj X.positive ⟶ WD.Q.obj T) :
    toPositive (ofPositive (WC := WC) hF hX u) = u := by
  let W := weakEquivalences F WC WD
  let K : WD.Localization ⥤ W.Localization :=
    Localization.Construction.lift (constantFunctor F ⋙ W.Q)
      fun _ _ g hg => W.Q_inverts _ ⟨hF g hg, hF g hg, hg⟩
  let P : W.Localization ⥤ WD.Localization := positiveLift
  let i := Localization.Construction.wIso (W := W) ((boundarySpanTo F).app X)
    ⟨hX, WC.id_mem _, WD.id_mem _⟩
  have hw : P.map i.hom = 𝟙 _ := (Category.id_comp _).trans (WD.Q.map_id _)
  have hc : P.map (W.Q.map ((boundarySpanToConstant F).app X)) = 𝟙 _ :=
    (Category.id_comp _).trans (WD.Q.map_id _)
  have hK : P.map (K.map u) = u := by
    have h := Functor.congr_hom (Localization.Construction.uniq (K ⋙ P) (𝟭 _) rfl) u
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  change P.map (i.inv ≫ W.Q.map ((boundarySpanToConstant F).app X) ≫ K.map u) = u
  have hinv : P.map i.inv = 𝟙 _ := by
    have h := (P.map_comp i.hom i.inv).symm.trans (by rw [i.hom_inv_id, P.map_id])
    rw [hw] at h
    exact (Category.id_comp _).symm.trans h
  refine (P.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hinv ((P.map_comp _ _).trans
    (congrArg₂ (· ≫ ·) hc hK))).trans ?_)
  exact (Category.id_comp _).trans (Category.id_comp _)

end HomotopyPullbackClasses

end Canon.StableHomotopy

end

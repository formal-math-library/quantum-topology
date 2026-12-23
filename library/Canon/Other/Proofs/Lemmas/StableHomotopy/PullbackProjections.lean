import Canon.Other.Proofs.Lemmas.StableHomotopy.BoundarySpan

/-!
# The two projections of a class in a homotopy pullback

The bulk and positive projections of a class agree on the boundary in the homotopy category, and
those of a restricted class are restrictions.
-/

noncomputable section

universe v v' u u'

open CategoryTheory

namespace Canon.StableHomotopy

open PositivitySpan

namespace HomotopyPullbackClasses

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : D ⥤ C}
  (WC : MorphismProperty C) (WD : MorphismProperty D)

/-- A functor out of a localisation agrees on the images of maps with the functor it extends. -/
theorem lift_map_Q {A B : Type*} [Category A] [Category B] {W : MorphismProperty A} (G : A ⥤ B)
    (h : W.IsInvertedBy G) {x y : A} (f : x ⟶ y) :
    (Localization.Construction.lift G h).map (W.Q.map f) = G.map f :=
  Category.id_comp _

/-- The boundary component of a map of spans, after localisation. -/
noncomputable def boundaryLift :
    (weakEquivalences F WC WD).Localization ⥤ WC.Localization :=
  Localization.Construction.lift (boundaryFunctor F ⋙ WC.Q)
    fun _ _ f hf => WC.Q_inverts f.boundary hf.2.1

/-- The legs to the positive side are natural in the homotopy category. -/
theorem proj_natural (FD : WD.Localization ⥤ WC.Localization)
    (e : WD.Q ⋙ FD = F ⋙ WC.Q) {X Y : PositivitySpan F} (f : X ⟶ Y) :
    WC.Q.map f.boundary ≫ WC.Q.map Y.proj ≫ eqToHom (Functor.congr_obj e Y.positive).symm =
      (WC.Q.map X.proj ≫ eqToHom (Functor.congr_obj e X.positive).symm) ≫
        FD.map (WD.Q.map f.positive) := by
  have h := Functor.congr_hom e f.positive
  simp only [Functor.comp_map] at h
  rw [h, ← Functor.map_comp_assoc, ← f.proj_comm]
  simp

/-- The two projections of any class agree on the boundary in the homotopy category, when `F`
induces the functor `FD` on homotopy categories. -/
theorem projections_compatible (FD : WD.Localization ⥤ WC.Localization)
    (e : WD.Q ⋙ FD = F ⋙ WC.Q) {X : PositivitySpan F} {T : D}
    (x : HomotopyPullbackClasses WC WD X T) :
    WC.Q.map X.incl ≫ toBulk x =
      WC.Q.map X.proj ≫ eqToHom (Functor.congr_obj e X.positive).symm ≫
        FD.map (toPositive x) ≫ eqToHom (Functor.congr_obj e T) := by
  let α : boundaryLift WC WD ⟶ bulkLift (F := F) (WC := WC) (WD := WD) :=
    Localization.Construction.natTransExtension
      { app := fun X => WC.Q.map X.incl
        naturality := fun X Y f => by
          simp only [boundaryLift, bulkLift, Functor.comp_map]
          erw [lift_map_Q, lift_map_Q]
          exact ((WC.Q.map_comp _ _).symm.trans (congrArg WC.Q.map f.incl_comm.symm)).trans
            (WC.Q.map_comp _ _) }
  let β : boundaryLift WC WD ⟶ positiveLift (F := F) (WC := WC) (WD := WD) ⋙ FD :=
    Localization.Construction.natTransExtension
      { app := fun X => WC.Q.map X.proj ≫ eqToHom (Functor.congr_obj e X.positive).symm
        naturality := fun X Y f => by
          simp only [boundaryLift, positiveLift, Functor.comp_map]
          erw [lift_map_Q, lift_map_Q]
          exact proj_natural WC WD FD e f }
  have bT : β.app ((weakEquivalences F WC WD).Q.obj (constant F T)) =
      WC.Q.map (𝟙 (F.obj T)) ≫ eqToHom (Functor.congr_obj e T).symm :=
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) (constant F T)
  have bX : β.app ((weakEquivalences F WC WD).Q.obj X) =
      WC.Q.map X.proj ≫ eqToHom (Functor.congr_obj e X.positive).symm :=
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) X
  have ha : (boundaryLift WC WD).map x ≫ WC.Q.map (𝟙 (F.obj T)) =
      WC.Q.map X.incl ≫ toBulk x := α.naturality x
  refine ha.symm.trans (Eq.trans ?_ ((congrArg (· ≫ eqToHom (Functor.congr_obj e T))
    ((congrArg ((boundaryLift WC WD).map x ≫ ·) bT.symm).trans
      ((β.naturality x).trans (congrArg (· ≫ _) bX)))).trans ?_))
  · exact (congrArg _ ((congrArg (WC.Q.map (𝟙 (F.obj T)) ≫ ·) (eqToHom_trans _ _)).trans
      ((congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)))).symm.trans
      (((congrArg _ (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

variable {WC WD}

/-- The bulk projection of a restricted class. -/
theorem toBulk_restrict {X Y : PositivitySpan F} {T : D} (r : Y ⟶ X)
    (x : HomotopyPullbackClasses WC WD X T) :
    toBulk (restrict r x) = WC.Q.map r.bulk ≫ toBulk x :=
  (bulkLift.map_comp _ _).trans (congrArg (· ≫ _) (lift_map_Q _ _ r))

/-- The positive projection of a restricted class. -/
theorem toPositive_restrict {X Y : PositivitySpan F} {T : D} (r : Y ⟶ X)
    (x : HomotopyPullbackClasses WC WD X T) :
    toPositive (restrict r x) = WD.Q.map r.positive ≫ toPositive x :=
  (positiveLift.map_comp _ _).trans (congrArg (· ≫ _) (lift_map_Q _ _ r))

end HomotopyPullbackClasses

end Canon.StableHomotopy

end

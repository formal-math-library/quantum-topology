import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneCells

/-!
# Restriction of the morphisms of strings of icons of morphisms of planes

The morphism of strings of length one of an icon restricts, in either direction of the grids, to
that of the restricted icon.

## Main results

* `BraidedDualizability.BrTensModel.restrP_planeIconHom`,
  `BraidedDualizability.BrTensModel.restrQ_planeIconHom`: restriction of icons.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

universe u

variable {k : Type u} [Field k] {p q p' q' : ℕ}

namespace GridCondition

variable {C : GridCondition k} {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q']

/-- Restrictions of morphisms of strings of icons are those of the restricted icons, up to the
given equalities. -/
theorem restrictStrings_homStringMap_heq {L L' : C.Obj m P Q} {F₁ F₂ : GridHom L.1 L'.1}
    (η : F₁ ⟶ F₂) (hη : GridHom.IsIsoDiag η) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    {M M' : C.Obj m' P' Q'} {G₁ G₂ : GridHom M.1 M'.1} (h₀ : L.pullback φ f e = M)
    (h₁ : L'.pullback φ f e = M') (hF₁ : HEq (F₁.pullback φ f e) G₁)
    (hF₂ : HEq (F₂.pullback φ f e) G₂) {θ : G₁ ⟶ G₂}
    (h : HEq ((GridHom.pullbackFunctor φ f e).map η) θ) (hθ : GridHom.IsIsoDiag θ) :
    HEq ((restrictStrings (C := C) φ f e OrderHom.id).map (homStringMap η hη))
      (homStringMap θ hθ) := by
  subst h₀ h₁
  cases eq_of_heq hF₁
  cases eq_of_heq hF₂
  cases eq_of_heq h
  have hW : (fun β : Fin 2 ↦ (((![L, L'] : Fin 2 → C.Obj m P Q) β).pullback φ f e).1) =
      fun β : Fin 2 ↦
        ((![L.pullback φ f e, L'.pullback φ f e] : Fin 2 → C.Obj m' P' Q') β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx : ∀ F₀ : GridHom L.1 L'.1,
      HEq ((GridString.ofHom (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P Q) β).1)
          F₀).pullback φ f e OrderHom.id)
        (GridString.ofHom (W := fun β : Fin 2 ↦
          ((![L.pullback φ f e, L'.pullback φ f e] : Fin 2 → C.Obj m' P' Q') β).1)
          (F₀.pullback φ f e)) := fun F₀ ↦
    (heq_of_eq (GridString.ofHom_pullback
      (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P Q) β).1) F₀ φ f e)).trans
      (GridString.heq_ofHom hW HEq.rfl)
  refine stringIncl_map_heq (funext fun β ↦ by fin_cases β <;> rfl) (hx F₁) (hx F₂) ?_
  refine GridString.heq_of_app hW (hx F₁) (hx F₂) fun {β γ} hb ↦ ?_
  have hid : ∀ L₀ : GridData k m P Q,
      HEq ((GridHom.pullbackFunctor φ f e).map (𝟙 (GridHom.id L₀)))
        (𝟙 (GridHom.id (L₀.pullback φ f e))) := fun L₀ ↦
    (heq_of_eq ((GridHom.pullbackFunctor φ f e).map_id (GridHom.id L₀))).trans
      (congr_arg_heq (fun X ↦ 𝟙 X) (GridHom.id_pullback L₀ φ f e))
  fin_cases β <;> fin_cases γ <;> (try exact absurd hb (by decide))
  · exact hid L.1
  · exact HEq.rfl
  · exact hid L'.1

section Diagram

variable {a q : ℕ} {L L' : C.Obj m (Fin (a + 1)) (Fin (q + 1))} {F₁ F₂ : GridHom L.1 L'.1}
  (η : F₁ ⟶ F₂) (hη : GridHom.IsIsoDiag η)

/-- Restriction of a morphism of strings of icons in the first direction. -/
theorem restrP_homStringMap_heq {a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    {M M' : C.Obj m (Fin (a' + 1)) (Fin (q + 1))} {G₁ G₂ : GridHom M.1 M'.1}
    (h₀ : L.pullback (ColourMap.id m) f.toOrderHom OrderHom.id = M)
    (h₁ : L'.pullback (ColourMap.id m) f.toOrderHom OrderHom.id = M')
    (hF₁ : HEq (F₁.pullback (ColourMap.id m) f.toOrderHom OrderHom.id) G₁)
    (hF₂ : HEq (F₂.pullback (ColourMap.id m) f.toOrderHom OrderHom.id) G₂) {θ : G₁ ⟶ G₂}
    (h : HEq ((GridHom.pullbackFunctor (ColourMap.id m) f.toOrderHom OrderHom.id).map η) θ)
    (hθ : GridHom.IsIsoDiag θ) :
    HEq ((C.stringDiagram.restrP m f q 1).map (homStringMap η hη)) (homStringMap θ hθ) :=
  restrictStrings_homStringMap_heq η hη _ _ _ h₀ h₁ hF₁ hF₂ h hθ

/-- Restriction of a morphism of strings of icons in the second direction. -/
theorem restrQ_homStringMap_heq {q' : ℕ} (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌)
    {M M' : C.Obj m (Fin (a + 1)) (Fin (q' + 1))} {G₁ G₂ : GridHom M.1 M'.1}
    (h₀ : L.pullback (ColourMap.id m) OrderHom.id f.toOrderHom = M)
    (h₁ : L'.pullback (ColourMap.id m) OrderHom.id f.toOrderHom = M')
    (hF₁ : HEq (F₁.pullback (ColourMap.id m) OrderHom.id f.toOrderHom) G₁)
    (hF₂ : HEq (F₂.pullback (ColourMap.id m) OrderHom.id f.toOrderHom) G₂) {θ : G₁ ⟶ G₂}
    (h : HEq ((GridHom.pullbackFunctor (ColourMap.id m) OrderHom.id f.toOrderHom).map η) θ)
    (hθ : GridHom.IsIsoDiag θ) :
    HEq ((C.stringDiagram.restrQ m a f 1).map (homStringMap η hη)) (homStringMap θ hθ) :=
  restrictStrings_homStringMap_heq η hη _ _ _ h₀ h₁ hF₁ hF₂ h hθ

end Diagram

end GridCondition

section Icons

variable {A B : Plane k (Fin (p + 1)) (Fin (q + 1))} {F F' : PlaneHom A B} (hA : A.IsMorita)
  (hB : B.IsMorita) (η : F ⟶ F') (hη : PlaneHom.IsIsoDiag η)

/-- The morphism of strings of an icon restricts in the first direction to that of the restricted
icon. -/
theorem restrP_planeIconHom (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) :
    HEq (((moritaGrids k).restrP 1 f q 1).map (planeIconHom hA hB η hη))
      (planeIconHom (hA.restrict f.toOrderHom OrderHom.id) (hB.restrict f.toOrderHom OrderHom.id)
        ((PlaneHom.restrictFunctor f.toOrderHom OrderHom.id).map η) (hη.restrict _ _)) :=
  GridCondition.restrP_homStringMap_heq (L := moritaGridCondition.ofPlane A hA)
    (L' := moritaGridCondition.ofPlane B hB) _ _ f
    (M := moritaGridCondition.ofPlane (A.restrict f.toOrderHom OrderHom.id) (hA.restrict _ _))
    (M' := moritaGridCondition.ofPlane (B.restrict f.toOrderHom OrderHom.id) (hB.restrict _ _))
    (moritaGridCondition.pullback_ofPlane A hA _ _)
    (moritaGridCondition.pullback_ofPlane B hB _ _) (GridHom.pullback_ofPlaneHom F _ _)
    (GridHom.pullback_ofPlaneHom F' _ _) (GridHom.pullback_ofPoint η _ _) _

/-- The morphism of strings of an icon restricts in the second direction to that of the restricted
icon. -/
theorem restrQ_planeIconHom (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) :
    HEq (((moritaGrids k).restrQ 1 p f 1).map (planeIconHom hA hB η hη))
      (planeIconHom (hA.restrict OrderHom.id f.toOrderHom) (hB.restrict OrderHom.id f.toOrderHom)
        ((PlaneHom.restrictFunctor OrderHom.id f.toOrderHom).map η) (hη.restrict _ _)) :=
  GridCondition.restrQ_homStringMap_heq (L := moritaGridCondition.ofPlane A hA)
    (L' := moritaGridCondition.ofPlane B hB) _ _ f
    (M := moritaGridCondition.ofPlane (A.restrict OrderHom.id f.toOrderHom) (hA.restrict _ _))
    (M' := moritaGridCondition.ofPlane (B.restrict OrderHom.id f.toOrderHom) (hB.restrict _ _))
    (moritaGridCondition.pullback_ofPlane A hA _ _)
    (moritaGridCondition.pullback_ofPlane B hB _ _) (GridHom.pullback_ofPlaneHom F _ _)
    (GridHom.pullback_ofPlaneHom F' _ _) (GridHom.pullback_ofPoint η _ _) _

end Icons

end BraidedDualizability.BrTensModel

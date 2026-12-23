import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.ConstStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEdge
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells

/-!
# Strings of length one of morphisms of grids

A morphism between two grids gives a string of length one with constant ends, compatible with
restriction and constant for an identity. An icon with invertible diagonal components gives a
morphism of these strings, and every morphism between two of them is of this form.

## Main definitions

* `BraidedDualizability.BrTensModel.GridCondition.homString`: the string of length one of a
  morphism.
* `BraidedDualizability.BrTensModel.GridCondition.homStringMap`: the morphism of strings of an
  icon.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q']

namespace GridString

variable {W : Fin 2 → GridData k m P Q}

/-- The map of strings of an identity icon is the identity. -/
theorem ofHomMap_id (F : GridHom (W 0) (W 1)) :
    ofHomMap (𝟙 F) (GridHom.isIsoDiag_id F) = 𝟙 (ofHom F) :=
  hom_ext_edge rfl

/-- The map of strings of a composite icon is the composite of the maps. -/
theorem ofHomMap_comp {F G H : GridHom (W 0) (W 1)} (η : F ⟶ G) (θ : G ⟶ H)
    (hη : GridHom.IsIsoDiag η) (hθ : GridHom.IsIsoDiag θ) :
    ofHomMap (η ≫ θ) (hη.comp hθ) = ofHomMap η hη ≫ ofHomMap θ hθ :=
  hom_ext_edge rfl

end GridString

namespace GridCondition

variable {C : GridCondition k}

/-- The string of length one of a morphism of grids. -/
def homString (L L' : C.Obj m P Q) (F : GridHom L.1 L'.1) : C.StringCat m P Q (Fin 2) :=
  (C.stringIncl ![L, L']).obj
    (GridString.ofHom (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P Q) β).1) F)

/-- The morphism of strings of an icon with invertible diagonal components. -/
def homStringMap {L L' : C.Obj m P Q} {F G : GridHom L.1 L'.1} (η : F ⟶ G)
    (hη : GridHom.IsIsoDiag η) : homString L L' F ⟶ homString L L' G :=
  (C.stringIncl ![L, L']).map
    (GridString.ofHomMap (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P Q) β).1) η hη)

/-- The inclusion carries the map of strings of an identity icon to the identity. -/
theorem stringIncl_ofHomMap_id (V : Fin 2 → C.Obj m P Q) (F : GridHom (V 0).1 (V 1).1) :
    (C.stringIncl V).map
        (GridString.ofHomMap (W := fun β ↦ (V β).1) (𝟙 F) (GridHom.isIsoDiag_id F)) =
      𝟙 ((C.stringIncl V).obj (GridString.ofHom (W := fun β ↦ (V β).1) F)) :=
  (congrArg (C.stringIncl V).map (GridString.ofHomMap_id (W := fun β ↦ (V β).1) F)).trans
    ((C.stringIncl V).map_id _)

/-- The inclusion carries the map of strings of a composite icon to the composite. -/
theorem stringIncl_ofHomMap_comp (V : Fin 2 → C.Obj m P Q) {F G H : GridHom (V 0).1 (V 1).1}
    (η : F ⟶ G) (θ : G ⟶ H) (hη : GridHom.IsIsoDiag η) (hθ : GridHom.IsIsoDiag θ) :
    (C.stringIncl V).map (GridString.ofHomMap (W := fun β ↦ (V β).1) (η ≫ θ) (hη.comp hθ)) =
      (C.stringIncl V).map (GridString.ofHomMap (W := fun β ↦ (V β).1) η hη) ≫
        (C.stringIncl V).map (GridString.ofHomMap (W := fun β ↦ (V β).1) θ hθ) :=
  (congrArg (C.stringIncl V).map
    (GridString.ofHomMap_comp (W := fun β ↦ (V β).1) η θ hη hθ)).trans
    ((C.stringIncl V).map_comp _ _)

/-- The morphism of strings of an identity icon is the identity. -/
theorem homStringMap_id {L L' : C.Obj m P Q} (F : GridHom L.1 L'.1) :
    homStringMap (𝟙 F) (GridHom.isIsoDiag_id F) = 𝟙 (homString L L' F) :=
  stringIncl_ofHomMap_id ![L, L'] F

/-- The morphism of strings of a composite icon is the composite. -/
theorem homStringMap_comp {L L' : C.Obj m P Q} {F G H : GridHom L.1 L'.1} (η : F ⟶ G) (θ : G ⟶ H)
    (hη : GridHom.IsIsoDiag η) (hθ : GridHom.IsIsoDiag θ) :
    homStringMap (η ≫ θ) (hη.comp hθ) = homStringMap η hη ≫ homStringMap θ hθ :=
  stringIncl_ofHomMap_comp ![L, L'] η θ hη hθ

/-- Morphisms of strings of morphisms are those of one icon each. -/
theorem exists_homStringMap_eq {L L' : C.Obj m P Q} {F G : GridHom L.1 L'.1}
    (v : homString L L' F ⟶ homString L L' G) :
    ∃! η : {η : F ⟶ G // GridHom.IsIsoDiag η}, v = homStringMap η.1 η.2 := by
  rcases v with ⟨v⟩
  refine ⟨⟨v.app (Fin.zero_le (1 : Fin 2)), v.isIso_diag _⟩,
    congrArg (C.stringIncl ![L, L']).map (GridString.hom_ext_edge rfl), ?_⟩
  rintro ⟨η, hη⟩ e
  refine Subtype.ext ?_
  exact (congrArg (fun t ↦ t.app (Fin.zero_le (1 : Fin 2))) ((C.stringIncl ![L, L']).map_injective
    (e : (C.stringIncl ![L, L']).map v = homStringMap η hη))).symm

/-- A string of length one starts at the constant string of its first vertex. -/
theorem stringIncl_ofHom_source (V : Fin 2 → C.Obj m P Q) (F : GridHom (V 0).1 (V 1).1) :
    (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj
        ((C.stringIncl V).obj (GridString.ofHom (W := fun β ↦ (V β).1) F)) =
      constString (R := Fin 1) (V 0) :=
  (congrArg (fun r ↦ (restrictVertices (C := C) r).obj
      ((C.stringIncl V).obj (GridString.ofHom (W := fun β ↦ (V β).1) F)))
    (OrderHom.ext _ (OrderHom.const (Fin 1) (0 : Fin 2))
      (funext (Fin.cases rfl fun i ↦ i.elim0)))).trans
    (stringCat_ext (funext (Fin.cases rfl fun i ↦ i.elim0))
      ((heq_of_eq (GridString.cons_vertices_head
        (GridString.isExtension_homIso (W := fun β ↦ (V β).1) F))).trans
        (heq_of_eq (GridString.const_eq_single (V 0).1).symm)))

/-- The string of a morphism starts at the constant string of its source. -/
theorem homString_source {L L' : C.Obj m P Q} (F : GridHom L.1 L'.1) :
    (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj (homString L L' F) =
      constString (R := Fin 1) L :=
  stringIncl_ofHom_source ![L, L'] F

/-- A string of length one ends at the constant string of its last vertex. -/
theorem stringIncl_ofHom_target (V : Fin 2 → C.Obj m P Q) (F : GridHom (V 0).1 (V 1).1) :
    (restrictVertices (C := C) (SimplexCategory.δ 0).toOrderHom).obj
        ((C.stringIncl V).obj (GridString.ofHom (W := fun β ↦ (V β).1) F)) =
      constString (R := Fin 1) (V 1) :=
  (congrArg (fun r ↦ (restrictVertices (C := C) r).obj
      ((C.stringIncl V).obj (GridString.ofHom (W := fun β ↦ (V β).1) F)))
    (OrderHom.ext _ (Fin.succOrderEmb 1).toOrderHom
      (funext (Fin.cases rfl fun i ↦ i.elim0)))).trans
    (stringCat_ext (funext (Fin.cases rfl fun i ↦ i.elim0))
      ((heq_of_eq (GridString.cons_pullback_succ _
        (GridString.isExtension_homIso (W := fun β ↦ (V β).1) F))).trans
        ((congr_arg_heq (fun W ↦ GridString.single (V := W))
          (funext (Fin.cases rfl fun i ↦ i.elim0) :
            (fun β : Fin 1 ↦ (V β.succ).1) = fun _ ↦ (V 1).1)).trans
          (heq_of_eq (GridString.const_eq_single (V 1).1).symm))))

/-- The string of a morphism ends at the constant string of its target. -/
theorem homString_target {L L' : C.Obj m P Q} (F : GridHom L.1 L'.1) :
    (restrictVertices (C := C) (SimplexCategory.δ 0).toOrderHom).obj (homString L L' F) =
      constString (R := Fin 1) L' :=
  stringIncl_ofHom_target ![L, L'] F

/-- The string of an identity is constant. -/
theorem homString_id (L : C.Obj m P Q) :
    homString L L (GridHom.id L.1) = constString (R := Fin 2) L := by
  refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  exact (GridString.heq_ofHom (W' := fun _ ↦ L.1) (funext fun β ↦ by fin_cases β <;> rfl)
    HEq.rfl).trans (heq_of_eq (GridString.const_eq_ofHom L.1).symm)

/-- Strings of equal morphisms between equal grids are equal. -/
theorem homString_congr {L₀ L₁ L₀' L₁' : C.Obj m P Q} (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {F : GridHom L₀.1 L₁.1} {F' : GridHom L₀'.1 L₁'.1} (h : HEq F F') :
    homString L₀ L₁ F = homString L₀' L₁' F' := by
  subst h₀ h₁
  rw [eq_of_heq h]

/-- Restrictions of strings of morphisms are strings of morphisms. -/
theorem restrictStrings_homString {L L' : C.Obj m P Q} (F : GridHom L.1 L'.1)
    (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    (restrictStrings (C := C) φ f e OrderHom.id).obj (homString L L' F) =
      homString (L.pullback φ f e) (L'.pullback φ f e) (F.pullback φ f e) := by
  refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl) ((heq_of_eq
    (GridString.ofHom_pullback
      (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P Q) β).1) F φ f e)).trans
      (GridString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

section Diagram

variable {a q : ℕ} {L L' : C.Obj m (Fin (a + 1)) (Fin (q + 1))}

/-- Strings of morphisms restrict in the first direction to strings of morphisms. -/
theorem restrP_homString {a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (F : GridHom L.1 L'.1) :
    (C.stringDiagram.restrP m f q 1).obj (homString L L' F) =
      homString (L.pullback (ColourMap.id m) f.toOrderHom OrderHom.id)
        (L'.pullback (ColourMap.id m) f.toOrderHom OrderHom.id)
        (F.pullback (ColourMap.id m) f.toOrderHom OrderHom.id) :=
  restrictStrings_homString F _ _ _

/-- Strings of morphisms restrict in the second direction to strings of morphisms. -/
theorem restrQ_homString {q' : ℕ} (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) (F : GridHom L.1 L'.1) :
    (C.stringDiagram.restrQ m a f 1).obj (homString L L' F) =
      homString (L.pullback (ColourMap.id m) OrderHom.id f.toOrderHom)
        (L'.pullback (ColourMap.id m) OrderHom.id f.toOrderHom)
        (F.pullback (ColourMap.id m) OrderHom.id f.toOrderHom) :=
  restrictStrings_homString F _ _ _

/-- A restriction of a string of a morphism known to equal a string of a morphism. -/
theorem restrP_homString_eq {a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (F : GridHom L.1 L'.1)
    {M M' : C.Obj m (Fin (a' + 1)) (Fin (q + 1))} {G : GridHom M.1 M'.1}
    (h₀ : L.pullback (ColourMap.id m) f.toOrderHom OrderHom.id = M)
    (h₁ : L'.pullback (ColourMap.id m) f.toOrderHom OrderHom.id = M')
    (hF : HEq (F.pullback (ColourMap.id m) f.toOrderHom OrderHom.id) G) :
    (C.stringDiagram.restrP m f q 1).obj (homString L L' F) = homString M M' G :=
  (restrP_homString f F).trans (homString_congr h₀ h₁ hF)

/-- A restriction of a string of a morphism known to equal a string of a morphism. -/
theorem restrQ_homString_eq {q' : ℕ} (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) (F : GridHom L.1 L'.1)
    {M M' : C.Obj m (Fin (a + 1)) (Fin (q' + 1))} {G : GridHom M.1 M'.1}
    (h₀ : L.pullback (ColourMap.id m) OrderHom.id f.toOrderHom = M)
    (h₁ : L'.pullback (ColourMap.id m) OrderHom.id f.toOrderHom = M')
    (hF : HEq (F.pullback (ColourMap.id m) OrderHom.id f.toOrderHom) G) :
    (C.stringDiagram.restrQ m a f 1).obj (homString L L' F) = homString M M' G :=
  (restrQ_homString f F).trans (homString_congr h₀ h₁ hF)

/-- The string of a morphism begins at the constant string of its source, in the diagram. -/
theorem restrS_homString_source (F : GridHom L.1 L'.1) :
    (C.stringDiagram.restrS m a q (SimplexCategory.δ 1)).obj (homString L L' F) =
      constString (R := Fin 1) L :=
  (congrArg (fun r : C.StringCat m (Fin (a + 1)) (Fin (q + 1)) (Fin 2) ⥤
      C.StringCat m (Fin (a + 1)) (Fin (q + 1)) (Fin 1) ↦ r.obj (homString L L' F))
    (restrictStrings_id_eq (C := C) (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom)).trans
    (homString_source F)

/-- The string of a morphism ends at the constant string of its target, in the diagram. -/
theorem restrS_homString_target (F : GridHom L.1 L'.1) :
    (C.stringDiagram.restrS m a q (SimplexCategory.δ 0)).obj (homString L L' F) =
      constString (R := Fin 1) L' :=
  (congrArg (fun r : C.StringCat m (Fin (a + 1)) (Fin (q + 1)) (Fin 2) ⥤
      C.StringCat m (Fin (a + 1)) (Fin (q + 1)) (Fin 1) ↦ r.obj (homString L L' F))
    (restrictStrings_id_eq (C := C) (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom)).trans
    (homString_target F)

end Diagram

end GridCondition

end BraidedDualizability.BrTensModel

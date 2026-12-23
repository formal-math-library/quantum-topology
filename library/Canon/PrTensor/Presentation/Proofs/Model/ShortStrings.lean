import Canon.PrTensor.Presentation.Proofs.Model.HomString

/-!
# Short strings of morphisms of level diagrams

A pair of morphisms of level diagrams with a chosen composite is a string of length two with the
expected faces. Three compatible icons, the outer two with invertible diagonal components, give a
morphism of these strings.
-/

universe u

noncomputable section

open CategoryTheory Simplicial
open Canon

namespace BraidedDualizability.TensModel.LevelCondition

open BrTensModel.Universe

variable {k : Type u} [Field k] {C : LevelCondition k} {m m' : ℕ} {P Q : Type} [Preorder P]
  [Preorder Q] {L₀ L₁ L₂ : C.Obj m P} {F : LevelHom L₀.1 L₁.1} {G : LevelHom L₁.1 L₂.1}
  {H : LevelHom L₀.1 L₂.1}

/-- The string of length `2` of a pair of morphisms with a composite. -/
def triangleString (τ : F.comp G ≅ H) : C.StringCat m P (Fin 3) :=
  ⟨![L₀, L₁, L₂],
    LevelString.ofTriangle (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ⟩

/-- Restriction in the first two variables commutes with strings of length `2`. -/
theorem restrictStrings_triangleString (τ : F.comp G ≅ H) (φ : ColourMap m' m) (f : Q →o P)
    {τ' : (F.pullback φ f).comp (G.pullback φ f) ≅ H.pullback φ f}
    (hτ : HEq ((LevelHom.pullbackFunctor φ f).mapIso τ) τ') :
    (restrictStrings φ f OrderHom.id).obj (triangleString τ) =
      triangleString (L₀ := L₀.pullback φ f) (L₁ := L₁.pullback φ f) (L₂ := L₂.pullback φ f)
        τ' := by
  refine Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  refine (heq_of_eq (LevelString.ofTriangle_pullback
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ φ f hτ)).trans ?_
  apply LevelString.heq_ofTriangle
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals exact HEq.rfl

/-- A triangle of identities with identity comparison is the constant string. -/
theorem triangleString_eq_constString {L : C.Obj m P} (h₀ : L₀ = L) (h₁ : L₁ = L) (h₂ : L₂ = L)
    (hF : HEq F (LevelHom.id L.1)) (hG : HEq G (LevelHom.id L.1)) (hH : HEq H (LevelHom.id L.1))
    (τ : F.comp G ≅ H)
    (w : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L₀.1.collage S).Cell i j h),
      HEq (LevelHom.Icon.cellApp τ.hom S h X) (𝟙 ((((F.comp G).hom S).app i j h).obj X))) :
    triangleString τ = constString (R := Fin 3) L := by
  subst h₀ h₁ h₂
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  obtain rfl : τ = LevelHom.idCompIso (LevelHom.id _) :=
    Iso.ext (LevelHom.hom_ext_cell fun S i j h X ↦ eq_of_heq ((w S h X).trans HEq.rfl))
  refine Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  change HEq _ (LevelString.const (R := Fin 3) L₂.1)
  rw [LevelString.const_eq_ofTriangle]
  apply LevelString.heq_ofTriangle
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals exact HEq.rfl

/-- A triangle whose restriction has identities as edges and comparison restricts to the constant
string. -/
theorem restrictStrings_triangleString_eq_constString (φ : ColourMap m' m) (f : Q →o P)
    {L : C.Obj m' Q} (h₀ : L₀.pullback φ f = L) (h₁ : L₁.pullback φ f = L)
    (h₂ : L₂.pullback φ f = L) (hF : HEq (F.pullback φ f) (LevelHom.id L.1))
    (hG : HEq (G.pullback φ f) (LevelHom.id L.1)) (hH : HEq (H.pullback φ f) (LevelHom.id L.1))
    (τ : F.comp G ≅ H)
    (w : ∀ (S : Fin m' → Bool) {i j : Q} (h : i ≤ j)
      (X : (L₀.1.collage (φ.toFun S)).Cell (f i) (f j) (f.monotone h)),
      HEq (LevelHom.Icon.cellApp τ.hom (φ.toFun S) (f.monotone h) X)
        (𝟙 ((((F.comp G).hom (φ.toFun S)).app (f i) (f j) (f.monotone h)).obj X))) :
    (restrictStrings φ f OrderHom.id).obj (triangleString τ) = constString (R := Fin 3) L :=
  (restrictStrings_triangleString τ φ f
    (τ' := (LevelHom.pullbackFunctor φ f).mapIso τ) HEq.rfl).trans
    (triangleString_eq_constString h₀ h₁ h₂ hF hG hH _ fun S _ _ h X ↦ w S h X)

/-- Restriction along identities keeps a level diagram with its condition. -/
private theorem obj_pullback_id (L : C.Obj m P) :
    L.pullback (ColourMap.id m) (OrderHom.id : P →o P) = L :=
  rfl

private theorem δ_two_eq :
    ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3) =
      LevelString.succMap (OrderHom.const (Fin 1) (0 : Fin 2)) :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_one_eq :
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3) =
      LevelString.succMap (Fin.succOrderEmb 1).toOrderHom :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_zero_eq (n : ℕ) :
    ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom : Fin (n + 1) →o Fin (n + 2)) =
      (Fin.succOrderEmb (n + 1)).toOrderHom :=
  OrderHom.ext _ _ (funext fun β ↦ congrFun Fin.succAbove_zero β)

/-- The face of a string of length `2` opposite to its last vertex. -/
theorem triangleString_face_two (τ : F.comp G ≅ H) :
    (restrictStrings (ColourMap.id m) OrderHom.id
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj (triangleString τ) =
        homString L₀ L₁ F := by
  rw [δ_two_eq]
  exact Sigma.ext
    ((funext fun β ↦ obj_pullback_id _).trans (funext fun β ↦ by fin_cases β <;> rfl))
    ((LevelString.ofTriangle_pullback_front
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
        (LevelString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

/-- The face of a string of length `2` opposite to its middle vertex. -/
theorem triangleString_face_one (τ : F.comp G ≅ H) :
    (restrictStrings (ColourMap.id m) OrderHom.id
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj (triangleString τ) =
        homString L₀ L₂ H := by
  rw [δ_one_eq]
  exact Sigma.ext
    ((funext fun β ↦ obj_pullback_id _).trans (funext fun β ↦ by fin_cases β <;> rfl))
    ((LevelString.ofTriangle_pullback_middle
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
        (LevelString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

/-- The face of a string of length `2` opposite to its first vertex. -/
theorem triangleString_face_zero (τ : F.comp G ≅ H) :
    (restrictStrings (ColourMap.id m) OrderHom.id
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj (triangleString τ) =
        homString L₁ L₂ G := by
  rw [δ_zero_eq 1]
  exact Sigma.ext
    ((funext fun β ↦ obj_pullback_id _).trans (funext fun β ↦ by fin_cases β <;> rfl))
    ((LevelString.ofTriangle_pullback_succ
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
        (LevelString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

variable {F' : LevelHom L₀.1 L₁.1} {G' : LevelHom L₁.1 L₂.1} {H' : LevelHom L₀.1 L₂.1}
  {τ : F.comp G ≅ H} {τ' : F'.comp G' ≅ H'} (η : F ⟶ F') (θ : G ⟶ G') (ζ : H ⟶ H')
  (w : τ.hom ≫ ζ = LevelHom.hcomp η θ ≫ τ'.hom) (hη : LevelHom.IsIsoDiag η)
  (hθ : LevelHom.IsIsoDiag θ)

/-- The morphism of strings of length `2` of three compatible icons. -/
def triangleStringMap : triangleString τ ⟶ triangleString τ' :=
  (C.stringIncl _).map
    (LevelString.ofTriangleMap (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) η θ ζ w
      hη hθ)

/-- The face opposite to the last vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_two :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w hη hθ)) (homStringMap (L := L₀) (L' := L₁) η hη) := by
  rw [δ_two_eq]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P)
      (LevelString.succMap (OrderHom.const (Fin 1) (0 : Fin 2)) β)).1) =
      fun β ↦ ((![L₀, L₁] : Fin 2 → C.Obj m P) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := (LevelString.ofTriangle_pullback_front
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  have hy := (LevelString.ofTriangle_pullback_front
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ').trans
      (LevelString.heq_ofHom hW HEq.rfl)
  refine heq_stringIncl_map_congr
    ((funext fun β ↦ obj_pullback_id _).trans (funext fun β ↦ by fin_cases β <;> rfl)) hx hy ?_
  refine LevelString.heq_of_app ((funext fun β ↦ LevelData.pullback_self _).trans hW) hx hy
    fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;>
    exact LevelHom.map_pullback_self _

/-- The face opposite to the first vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_zero :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w hη hθ)) (homStringMap (L := L₁) (L' := L₂) θ hθ) := by
  rw [δ_zero_eq 1]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) ((Fin.succOrderEmb 2).toOrderHom β)).1) =
      fun β ↦ ((![L₁, L₂] : Fin 2 → C.Obj m P) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := (LevelString.ofTriangle_pullback_succ
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  have hy := (LevelString.ofTriangle_pullback_succ
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ').trans
      (LevelString.heq_ofHom hW HEq.rfl)
  refine heq_stringIncl_map_congr
    ((funext fun β ↦ obj_pullback_id _).trans (funext fun β ↦ by fin_cases β <;> rfl)) hx hy ?_
  refine LevelString.heq_of_app ((funext fun β ↦ LevelData.pullback_self _).trans hW) hx hy
    fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;>
    exact LevelHom.map_pullback_self _

/-- The face opposite to the middle vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_one (hζ : LevelHom.IsIsoDiag ζ) :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w hη hθ)) (homStringMap (L := L₀) (L' := L₂) ζ hζ) := by
  rw [δ_one_eq]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P)
      (LevelString.succMap (Fin.succOrderEmb 1).toOrderHom β)).1) =
      fun β ↦ ((![L₀, L₂] : Fin 2 → C.Obj m P) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := (LevelString.ofTriangle_pullback_middle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  have hy := (LevelString.ofTriangle_pullback_middle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ').trans
      (LevelString.heq_ofHom hW HEq.rfl)
  refine heq_stringIncl_map_congr
    ((funext fun β ↦ obj_pullback_id _).trans (funext fun β ↦ by fin_cases β <;> rfl)) hx hy ?_
  refine LevelString.heq_of_app ((funext fun β ↦ LevelData.pullback_self _).trans hW) hx hy
    fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;>
    exact LevelHom.map_pullback_self _

end BraidedDualizability.TensModel.LevelCondition

end

import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPointIso

/-!
# Strings of grids of a pair of morphisms with a composite

A pair of morphisms of grids with a chosen composite is a string of length two with the expected
faces. Three compatible icons, the outer two with invertible diagonal components, give a morphism
of these strings, and it restricts to an identity where the three icons do.

## Main definitions

* `BraidedDualizability.BrTensModel.GridCondition.triangleString`: the string.
* `BraidedDualizability.BrTensModel.GridCondition.triangleStringMap`: morphisms of these strings.

## Main results

* `GridCondition.triangleString_face_two`, `GridCondition.triangleString_face_one`,
  `GridCondition.triangleString_face_zero`: the faces.
* `GridCondition.restrictStrings_triangleString_eq_constString`: when a restriction is constant.
* `GridCondition.restrictStrings_triangleStringMap_heq_id`: when it is an identity.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace GridCondition

variable {k : Type u} [Field k] {C : GridCondition k} {m m' : ℕ} {P Q P' Q' R : Type} [Preorder P]
  [Preorder Q] [Preorder P'] [Preorder Q'] [Preorder R] {L₀ L₁ L₂ : C.Obj m P Q}
  {F : GridHom L₀.1 L₁.1} {G : GridHom L₁.1 L₂.1} {H : GridHom L₀.1 L₂.1}

/-- The string of length `2` of a pair of morphisms with a composite. -/
def triangleString (τ : F.comp G ≅ H) : C.StringCat m P Q (Fin 3) :=
  ⟨![L₀, L₁, L₂],
    GridString.ofTriangle (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ⟩

/-- Restriction in the variables of grids commutes with strings of length `2`. -/
theorem restrictStrings_triangleString (τ : F.comp G ≅ H) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) {τ' : (F.pullback φ f e).comp (G.pullback φ f e) ≅ H.pullback φ f e}
    (hτ : HEq ((GridHom.pullbackFunctor φ f e).mapIso τ) τ') :
    (restrictStrings (C := C) φ f e OrderHom.id).obj (triangleString τ) =
      triangleString (L₀ := L₀.pullback φ f e) (L₁ := L₁.pullback φ f e)
        (L₂ := L₂.pullback φ f e) τ' := by
  refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  refine (heq_of_eq (GridString.ofTriangle_pullback
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ φ f e hτ)).trans ?_
  apply GridString.heq_ofTriangle
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals exact HEq.rfl

omit C in
/-- A comparison of a composite restricts to one of the composite of the restrictions, with the
same components. -/
theorem exists_restrict_comparison {M₀ M₁ M₂ : GridData k m P Q} {A : GridHom M₀ M₁}
    {B : GridHom M₁ M₂} {D : GridHom M₀ M₂} (τ : A.comp B ≅ D) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) :
    ∃ τ' : (A.pullback φ f e).comp (B.pullback φ f e) ≅ D.pullback φ f e,
      HEq ((GridHom.pullbackFunctor φ f e).mapIso τ) τ' ∧
        ∀ (S : Fin m' → Bool) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
          (X : (M₀.plane (φ.toFun S)).Cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)),
          HEq (GridHom.Icon.cellApp τ'.hom S g h X)
            (GridHom.Icon.cellApp τ.hom (φ.toFun S) (e.monotone g) (f.monotone h) X) :=
by
  have key : ∀ (Z : GridHom (M₀.pullback φ f e) (M₂.pullback φ f e)),
      Z = (A.comp B).pullback φ f e → ∃ τ' : Z ≅ D.pullback φ f e,
        HEq ((GridHom.pullbackFunctor φ f e).mapIso τ) τ' ∧
          ∀ (S : Fin m' → Bool) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
            (X : (M₀.plane (φ.toFun S)).Cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)),
            HEq (GridHom.Icon.cellApp τ'.hom S g h X)
              (GridHom.Icon.cellApp τ.hom (φ.toFun S) (e.monotone g) (f.monotone h) X) := by
    rintro _ rfl
    exact ⟨(GridHom.pullbackFunctor φ f e).mapIso τ, HEq.rfl, fun _ _ _ _ _ _ _ _ ↦ HEq.rfl⟩
  exact key _ (GridHom.comp_pullback A B φ f e).symm

/-- A triangle of identities with identity comparison is the constant string. -/
theorem triangleString_eq_constString {L : C.Obj m P Q} (h₀ : L₀ = L) (h₁ : L₁ = L) (h₂ : L₂ = L)
    (hF : HEq F (GridHom.id L.1)) (hG : HEq G (GridHom.id L.1)) (hH : HEq H (GridHom.id L.1))
    (τ : F.comp G ≅ H)
    (w : ∀ (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
      (X : (L₀.1.plane S).Cell i j h p q g),
      HEq (GridHom.Icon.cellApp τ.hom S g h X) (𝟙 (((F.comp G).box S g h).obj X))) :
    triangleString τ = constString (R := Fin 3) L := by
  subst h₀ h₁ h₂
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  obtain rfl : τ = GridHom.idCompIso (GridHom.id _) :=
    Iso.ext (GridHom.hom_ext_cell fun S p q g i j h X ↦ eq_of_heq ((w S g h X).trans HEq.rfl))
  refine stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  change HEq _ (GridString.const (R := Fin 3) L₂.1)
  rw [GridString.const_eq_ofTriangle]
  apply GridString.heq_ofTriangle
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals exact HEq.rfl

/-- A triangle whose restriction has identities as edges and comparison restricts to the constant
string. -/
theorem restrictStrings_triangleString_eq_constString (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) {L : C.Obj m' P' Q'} (h₀ : L₀.pullback φ f e = L)
    (h₁ : L₁.pullback φ f e = L) (h₂ : L₂.pullback φ f e = L)
    (hF : HEq (F.pullback φ f e) (GridHom.id L.1)) (hG : HEq (G.pullback φ f e) (GridHom.id L.1))
    (hH : HEq (H.pullback φ f e) (GridHom.id L.1)) (τ : F.comp G ≅ H)
    (w : ∀ (S : Fin m' → Bool) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
      (X : (L₀.1.plane (φ.toFun S)).Cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)),
      HEq (GridHom.Icon.cellApp τ.hom (φ.toFun S) (e.monotone g) (f.monotone h) X)
        (𝟙 (((F.comp G).box (φ.toFun S) (e.monotone g) (f.monotone h)).obj X))) :
    (restrictStrings (C := C) φ f e OrderHom.id).obj (triangleString τ) =
      constString (R := Fin 3) L := by
  obtain ⟨τ', hτ, hc⟩ := exists_restrict_comparison τ φ f e
  exact (restrictStrings_triangleString τ φ f e hτ).trans
    (triangleString_eq_constString h₀ h₁ h₂ hF hG hH _
      fun S _ _ g _ _ h X ↦ (hc S g h X).trans (w S g h X))

private theorem δ_two_eq :
    ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3) =
      GridString.succMap (OrderHom.const (Fin 1) (0 : Fin 2)) :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_one_eq :
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3) =
      GridString.succMap (Fin.succOrderEmb 1).toOrderHom :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_zero_eq :
    ((SimplexCategory.δ (0 : Fin 3)).toOrderHom : Fin 2 →o Fin 3) =
      (Fin.succOrderEmb 2).toOrderHom :=
  OrderHom.ext _ _ (funext fun β ↦ congrFun Fin.succAbove_zero β)

/-- The face of a string of length `2` opposite to its last vertex. -/
theorem triangleString_face_two (τ : F.comp G ≅ H) :
    (restrictVertices (C := C) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj
      (triangleString τ) = (C.stringIncl ![L₀, L₁]).obj
        (GridString.ofHom (W := fun β ↦ ((![L₀, L₁] : Fin 2 → C.Obj m P Q) β).1) F) := by
  rw [δ_two_eq]
  exact stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl)
    ((GridString.ofTriangle_pullback_front
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ).trans
        (GridString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

/-- The face of a string of length `2` opposite to its middle vertex. -/
theorem triangleString_face_one (τ : F.comp G ≅ H) :
    (restrictVertices (C := C) ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj
      (triangleString τ) = (C.stringIncl ![L₀, L₂]).obj
        (GridString.ofHom (W := fun β ↦ ((![L₀, L₂] : Fin 2 → C.Obj m P Q) β).1) H) := by
  rw [δ_one_eq]
  exact stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl)
    ((GridString.ofTriangle_pullback_middle
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ).trans
        (GridString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

/-- The face of a string of length `2` opposite to its first vertex. -/
theorem triangleString_face_zero (τ : F.comp G ≅ H) :
    (restrictVertices (C := C) ((SimplexCategory.δ (0 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj
      (triangleString τ) = (C.stringIncl ![L₁, L₂]).obj
        (GridString.ofHom (W := fun β ↦ ((![L₁, L₂] : Fin 2 → C.Obj m P Q) β).1) G) := by
  rw [δ_zero_eq]
  exact stringCat_ext (funext fun β ↦ by fin_cases β <;> rfl)
    ((heq_of_eq (GridString.ofTriangle_pullback_succ
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ)).trans
        (GridString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

variable {F' : GridHom L₀.1 L₁.1} {G' : GridHom L₁.1 L₂.1} {H' : GridHom L₀.1 L₂.1}
  {τ : F.comp G ≅ H} {τ' : F'.comp G' ≅ H'} (η : F ⟶ F') (θ : G ⟶ G') (ζ : H ⟶ H')
  (w : τ.hom ≫ ζ = GridHom.hcomp η θ ≫ τ'.hom) (hη : GridHom.IsIsoDiag η)
  (hθ : GridHom.IsIsoDiag θ)

/-- The morphism of strings of length `2` of three compatible icons. -/
def triangleStringMap : triangleString τ ⟶ triangleString τ' :=
  (C.stringIncl _).map
    (GridString.ofTriangleMap (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) η θ ζ w
      hη hθ)

/-- The face opposite to the last vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_two :
    HEq ((restrictVertices (C := C)
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w hη hθ))
      ((C.stringIncl ![L₀, L₁]).map (GridString.ofHomMap
        (W := fun β ↦ ((![L₀, L₁] : Fin 2 → C.Obj m P Q) β).1) η hη)) := by
  rw [δ_two_eq]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q)
      (GridString.succMap (OrderHom.const (Fin 1) (0 : Fin 2)) β)).1) =
      fun β ↦ ((![L₀, L₁] : Fin 2 → C.Obj m P Q) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := ((GridString.ofTriangle_pullback_front
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ)).trans
      (GridString.heq_ofHom hW HEq.rfl)
  have hy := ((GridString.ofTriangle_pullback_front
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ')).trans
      (GridString.heq_ofHom hW HEq.rfl)
  refine stringIncl_map_heq (funext fun β ↦ by fin_cases β <;> rfl) hx hy ?_
  refine GridString.heq_of_app hW hx hy fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- The face opposite to the first vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_zero :
    HEq ((restrictVertices (C := C)
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w hη hθ))
      ((C.stringIncl ![L₁, L₂]).map (GridString.ofHomMap
        (W := fun β ↦ ((![L₁, L₂] : Fin 2 → C.Obj m P Q) β).1) θ hθ)) := by
  rw [δ_zero_eq]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q)
      ((Fin.succOrderEmb 2).toOrderHom β)).1) =
      fun β ↦ ((![L₁, L₂] : Fin 2 → C.Obj m P Q) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := (heq_of_eq (GridString.ofTriangle_pullback_succ
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ)).trans
      (GridString.heq_ofHom hW HEq.rfl)
  have hy := (heq_of_eq (GridString.ofTriangle_pullback_succ
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ')).trans
      (GridString.heq_ofHom hW HEq.rfl)
  refine stringIncl_map_heq (funext fun β ↦ by fin_cases β <;> rfl) hx hy ?_
  refine GridString.heq_of_app hW hx hy fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- The face opposite to the middle vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_one (hζ : GridHom.IsIsoDiag ζ) :
    HEq ((restrictVertices (C := C)
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w hη hθ))
      ((C.stringIncl ![L₀, L₂]).map (GridString.ofHomMap
        (W := fun β ↦ ((![L₀, L₂] : Fin 2 → C.Obj m P Q) β).1) ζ hζ)) := by
  rw [δ_one_eq]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q)
      (GridString.succMap (Fin.succOrderEmb 1).toOrderHom β)).1) =
      fun β ↦ ((![L₀, L₂] : Fin 2 → C.Obj m P Q) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := ((GridString.ofTriangle_pullback_middle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ)).trans
      (GridString.heq_ofHom hW HEq.rfl)
  have hy := ((GridString.ofTriangle_pullback_middle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P Q) β).1) τ')).trans
      (GridString.heq_ofHom hW HEq.rfl)
  refine stringIncl_map_heq (funext fun β ↦ by fin_cases β <;> rfl) hx hy ?_
  refine GridString.heq_of_app hW hx hy fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- A morphism of equal strings whose components at all cells are identities is an identity. -/
theorem heq_id_of_cellApp {V : R → C.Obj m P Q} {s t : C.StringsWith V} (v : s ⟶ t)
    (e : (⟨V, s⟩ : C.StringCat m P Q R) = ⟨V, t⟩)
    (w : ∀ {β γ : R} (hb : β ≤ γ) (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P}
      (h : i ≤ j) (X : ((V β).1.plane S).Cell i j h p q g),
      HEq (GridHom.Icon.cellApp (v.app hb) S g h X) (𝟙 (((s.map hb).box S g h).obj X))) :
    HEq ((C.stringIncl V).map v) (𝟙 (⟨V, s⟩ : C.StringCat m P Q R)) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : v = 𝟙 s := GridString.hom_ext fun hb ↦
    GridHom.hom_ext_cell fun S p q g i j h X ↦ eq_of_heq (w hb S g h X)
  exact heq_of_eq ((C.stringIncl V).map_id s)

/-- A morphism of strings of length `2` restricts to an identity where the two strings agree and
its three icons have identity components. -/
theorem restrictStrings_triangleStringMap_heq_id (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (hobj : (restrictStrings (C := C) φ f e OrderHom.id).obj (triangleString τ) =
      (restrictStrings (C := C) φ f e OrderHom.id).obj (triangleString τ'))
    (wη : ∀ (S : Fin m' → Bool) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
      (X : (L₀.1.plane (φ.toFun S)).Cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)),
      HEq (GridHom.Icon.cellApp η (φ.toFun S) (e.monotone g) (f.monotone h) X)
        (𝟙 ((F.box (φ.toFun S) (e.monotone g) (f.monotone h)).obj X)))
    (wθ : ∀ (S : Fin m' → Bool) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
      (X : (L₁.1.plane (φ.toFun S)).Cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)),
      HEq (GridHom.Icon.cellApp θ (φ.toFun S) (e.monotone g) (f.monotone h) X)
        (𝟙 ((G.box (φ.toFun S) (e.monotone g) (f.monotone h)).obj X)))
    (wζ : ∀ (S : Fin m' → Bool) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
      (X : (L₀.1.plane (φ.toFun S)).Cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)),
      HEq (GridHom.Icon.cellApp ζ (φ.toFun S) (e.monotone g) (f.monotone h) X)
        (𝟙 ((H.box (φ.toFun S) (e.monotone g) (f.monotone h)).obj X))) :
    HEq ((restrictStrings (C := C) φ f e OrderHom.id).map (triangleStringMap η θ ζ w hη hθ))
      (𝟙 ((restrictStrings (C := C) φ f e OrderHom.id).obj (triangleString τ))) := by
  refine heq_id_of_cellApp _ hobj fun {β γ} hb S p q g i j h X ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd hb (by decide))
  exacts [HEq.rfl, wη S g h X, wζ S g h X, HEq.rfl, wθ S g h X, HEq.rfl]

end GridCondition

end BraidedDualizability.BrTensModel

end

import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneCells
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.TriangleStrings

/-!
# Composites of morphisms of planes as strings of length two in the diagram of Morita grids

Two composable morphisms of Morita planes with a composite give a string of length two whose faces
are their strings. Where they restrict to identities with an identity comparison it is constant,
and compatible icons give morphisms of these strings, constant where the icons are identities.

## Main definitions

* `BraidedDualizability.BrTensModel.planeCompObj`: the string of a composite.
* `BraidedDualizability.BrTensModel.planeCompMap`: morphisms of these strings.

## Main results

* `restrS_planeCompObj_two`, `restrS_planeCompObj_zero`, `restrS_planeCompObj_one`: the faces.
* `restrP_planeCompObj_eq`, `restrQ_planeCompObj_eq`: when a side is constant.
* `restrictStrings_planeCompMap_heq_id`: when a restriction is an identity.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

universe u

variable {k : Type u} [Field k]

namespace GridHom

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- An icon of equal morphisms of grids of planes that is an identity at the point is one at every
cell. -/
theorem heq_cellApp_id_of_atPoint {A B : Plane k P Q} {L L' : GridData k 1 P Q}
    (hL : L = GridData.ofPlane A) (hL' : L' = GridData.ofPlane B) {F G : GridHom L L'} (e : F = G)
    (v : F ⟶ G)
    (w : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
      (X : (L.plane (fullColour 1)).Cell i j h p q g),
      HEq (Icon.cellApp v (fullColour 1) g h X) (𝟙 ((F.box (fullColour 1) g h).obj X)))
    (S : Fin 1 → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (L.plane S).Cell i j h p q g) :
    HEq (Icon.cellApp v S g h X) (𝟙 ((F.box S g h).obj X)) := by
  subst hL hL' e
  obtain rfl : v = 𝟙 F :=
    ext_atPoint (PlaneHom.hom_ext_cell fun g i j h X ↦ eq_of_heq (w g h X))
  exact HEq.rfl

end GridHom

/-- A triangle of identities of a Morita plane with identity comparison at the point is constant. -/
theorem triangleString_eq_planeObj {p q : ℕ}
    {L₀ L₁ L₂ : (moritaGridCondition k).Obj 1 (Fin (p + 1)) (Fin (q + 1))}
    {D : Plane k (Fin (p + 1)) (Fin (q + 1))} (hD : D.IsMorita)
    (h₀ : L₀ = moritaGridCondition.ofPlane D hD) (h₁ : L₁ = moritaGridCondition.ofPlane D hD)
    (h₂ : L₂ = moritaGridCondition.ofPlane D hD) {F : GridHom L₀.1 L₁.1} {G : GridHom L₁.1 L₂.1}
    {H : GridHom L₀.1 L₂.1} (hF : HEq F (GridHom.ofPlaneHom (PlaneHom.id D)))
    (hG : HEq G (GridHom.ofPlaneHom (PlaneHom.id D)))
    (hH : HEq H (GridHom.ofPlaneHom (PlaneHom.id D))) (τ : F.comp G ≅ H)
    (w : ∀ {s t : Fin (q + 1)} (g : s ≤ t) {i j : Fin (p + 1)} (h : i ≤ j)
      (X : (L₀.1.plane (fullColour 1)).Cell i j h s t g),
      HEq (GridHom.Icon.cellApp τ.hom (fullColour 1) g h X)
        (𝟙 (((F.comp G).box (fullColour 1) g h).obj X))) :
    triangleString τ = planeObj D hD 2 := by
  subst h₀ h₁ h₂
  rw [GridHom.ofPlaneHom_id] at hF hG hH
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  obtain rfl : τ = GridHom.idCompIso (GridHom.id _) :=
    GridHom.iso_ext_atPoint (PlaneHom.hom_ext_cell fun g i j h X ↦
      eq_of_heq ((w g h X).trans HEq.rfl))
  exact triangleString_eq_constString rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl _
    fun _ _ _ _ _ _ _ _ ↦ HEq.rfl

variable {p q p' q' : ℕ} {A B C : Plane k (Fin (p + 1)) (Fin (q + 1))} {F : PlaneHom A B}
  {G : PlaneHom B C} {H : PlaneHom A C} (hA : A.IsMorita) (hB : B.IsMorita) (hC : C.IsMorita)

/-- The string of length two of two morphisms of Morita planes with a composite. -/
def planeCompObj (τ : F.comp G ≅ H) : (moritaGrids k).cat 1 p q 2 :=
  triangleString (L₀ := moritaGridCondition.ofPlane A hA)
    (L₁ := moritaGridCondition.ofPlane B hB) (L₂ := moritaGridCondition.ofPlane C hC)
    (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom G) (H := GridHom.ofPlaneHom H)
    (GridHom.ofPointIso τ)

variable (τ : F.comp G ≅ H)

/-- The face opposite to the last vertex is the string of the first morphism. -/
theorem restrS_planeCompObj_two :
    ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 2)).obj (planeCompObj hA hB hC τ) =
      planeHomObj F hA hB :=
  (Functor.congr_obj ((moritaGridCondition k).map_lengths (SegalGamma.mk 1) (op ⦋p⦌) (op ⦋q⦌)
    (SimplexCategory.δ 2)) _).trans
    (triangleString_face_two (C := moritaGridCondition k) _)

/-- The face opposite to the first vertex is the string of the second morphism. -/
theorem restrS_planeCompObj_zero :
    ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 0)).obj (planeCompObj hA hB hC τ) =
      planeHomObj G hB hC :=
  (Functor.congr_obj ((moritaGridCondition k).map_lengths (SegalGamma.mk 1) (op ⦋p⦌) (op ⦋q⦌)
    (SimplexCategory.δ 0)) _).trans
    (triangleString_face_zero (C := moritaGridCondition k) _)

/-- The face opposite to the middle vertex is the string of the composite. -/
theorem restrS_planeCompObj_one :
    ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 1)).obj (planeCompObj hA hB hC τ) =
      planeHomObj H hA hC :=
  (Functor.congr_obj ((moritaGridCondition k).map_lengths (SegalGamma.mk 1) (op ⦋p⦌) (op ⦋q⦌)
    (SimplexCategory.δ 1)) _).trans
    (triangleString_face_one (C := moritaGridCondition k) _)

omit hA hB hC in
/-- A morphism of planes restricting to an identity gives such a morphism of grids. -/
theorem heq_pullback_ofPlaneHom_id {A B : Plane k (Fin (p + 1)) (Fin (q + 1))} (F : PlaneHom A B)
    {D : Plane k (Fin (p' + 1)) (Fin (q' + 1))} (f : Fin (p' + 1) →o Fin (p + 1))
    (e : Fin (q' + 1) →o Fin (q + 1)) (hAD : A.restrict f e = D) (hBD : B.restrict f e = D)
    (h : HEq (F.restrict f e) (PlaneHom.id D)) :
    HEq ((GridHom.ofPlaneHom F).pullback (ColourMap.id 1) f e)
      (GridHom.ofPlaneHom (PlaneHom.id D)) := by
  refine (GridHom.pullback_ofPlaneHom F f e).trans ?_
  subst hAD
  revert h
  generalize F.restrict f e = F'
  revert F'
  rw [hBD]
  intro F' h
  rw [eq_of_heq h]

/-- A triangle with identity sides and comparison restricts to a constant string. -/
theorem restrictStrings_planeCompObj_eq {D : Plane k (Fin (p' + 1)) (Fin (q' + 1))}
    (hD : D.IsMorita) (f : Fin (p' + 1) →o Fin (p + 1)) (e : Fin (q' + 1) →o Fin (q + 1))
    (eA : A.restrict f e = D) (eB : B.restrict f e = D) (eC : C.restrict f e = D)
    (eF : HEq (F.restrict f e) (PlaneHom.id D)) (eG : HEq (G.restrict f e) (PlaneHom.id D))
    (eH : HEq (H.restrict f e) (PlaneHom.id D))
    (w : ∀ {s t : Fin (q' + 1)} (g : s ≤ t) {i j : Fin (p' + 1)} (h : i ≤ j)
      (X : A.Cell (f i) (f j) (f.monotone h) (e s) (e t) (e.monotone g)),
      HEq (PlaneHom.Icon.cellApp τ.hom (e.monotone g) (f.monotone h) X)
        (𝟙 (((F.comp G).box (e.monotone g) (f.monotone h)).obj X))) :
    (restrictStrings (C := moritaGridCondition k) (ColourMap.id 1) f e OrderHom.id).obj
      (planeCompObj hA hB hC τ) = planeObj D hD 2 := by
  obtain ⟨τ', hτ, hc⟩ := exists_restrict_comparison
    (GridHom.ofPointIso (F := (GridHom.ofPlaneHom F).comp (GridHom.ofPlaneHom G))
      (G := GridHom.ofPlaneHom H) τ) (ColourMap.id 1) f e
  refine (restrictStrings_triangleString (C := moritaGridCondition k) _ _ f e hτ).trans
    (triangleString_eq_planeObj hD (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)
      (heq_pullback_ofPlaneHom_id F f e eA eB eF) (heq_pullback_ofPlaneHom_id G f e eB eC eG)
      (heq_pullback_ofPlaneHom_id H f e eA eC eH) _ fun {s t} g {i j} h X ↦ ?_)
  · exact (GridData.pullback_id_ofPlane A f e).trans (congrArg GridData.ofPlane eA)
  · exact (GridData.pullback_id_ofPlane B f e).trans (congrArg GridData.ofPlane eB)
  · exact (GridData.pullback_id_ofPlane C f e).trans (congrArg GridData.ofPlane eC)
  · refine (hc (fullColour 1) g h X).trans (HEq.trans (heq_of_eq ?_) (w g h X))
    exact congrArg (fun v ↦ PlaneHom.Icon.cellApp v (e.monotone g) (f.monotone h) X)
      (GridHom.ofPointIso_app (F := (GridHom.ofPlaneHom F).comp (GridHom.ofPlaneHom G))
        (G := GridHom.ofPlaneHom H) τ)

/-- The first side is constant where the triangle restricts to identities. -/
theorem restrP_planeCompObj_eq (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌)
    {D : Plane k (Fin (p' + 1)) (Fin (q + 1))} (hD : D.IsMorita)
    (eA : A.restrict f.toOrderHom OrderHom.id = D) (eB : B.restrict f.toOrderHom OrderHom.id = D)
    (eC : C.restrict f.toOrderHom OrderHom.id = D)
    (eF : HEq (F.restrict f.toOrderHom OrderHom.id) (PlaneHom.id D))
    (eG : HEq (G.restrict f.toOrderHom OrderHom.id) (PlaneHom.id D))
    (eH : HEq (H.restrict f.toOrderHom OrderHom.id) (PlaneHom.id D))
    (w : ∀ {s t : Fin (q + 1)} (g : s ≤ t) {i j : Fin (p' + 1)} (h : i ≤ j)
      (X : A.Cell (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom.monotone h) s t g),
      HEq (PlaneHom.Icon.cellApp τ.hom g (f.toOrderHom.monotone h) X)
        (𝟙 (((F.comp G).box g (f.toOrderHom.monotone h)).obj X))) :
    ((moritaGrids k).restrP 1 f q 2).obj (planeCompObj hA hB hC τ) = planeObj D hD 2 :=
  restrictStrings_planeCompObj_eq hA hB hC τ hD f.toOrderHom OrderHom.id eA eB eC eF eG eH w

/-- The second side is constant where the triangle restricts to identities. -/
theorem restrQ_planeCompObj_eq (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌)
    {D : Plane k (Fin (p + 1)) (Fin (q' + 1))} (hD : D.IsMorita)
    (eA : A.restrict OrderHom.id f.toOrderHom = D) (eB : B.restrict OrderHom.id f.toOrderHom = D)
    (eC : C.restrict OrderHom.id f.toOrderHom = D)
    (eF : HEq (F.restrict OrderHom.id f.toOrderHom) (PlaneHom.id D))
    (eG : HEq (G.restrict OrderHom.id f.toOrderHom) (PlaneHom.id D))
    (eH : HEq (H.restrict OrderHom.id f.toOrderHom) (PlaneHom.id D))
    (w : ∀ {s t : Fin (q' + 1)} (g : s ≤ t) {i j : Fin (p + 1)} (h : i ≤ j)
      (X : A.Cell i j h (f.toOrderHom s) (f.toOrderHom t) (f.toOrderHom.monotone g)),
      HEq (PlaneHom.Icon.cellApp τ.hom (f.toOrderHom.monotone g) h X)
        (𝟙 (((F.comp G).box (f.toOrderHom.monotone g) h).obj X))) :
    ((moritaGrids k).restrQ 1 p f 2).obj (planeCompObj hA hB hC τ) = planeObj D hD 2 :=
  restrictStrings_planeCompObj_eq hA hB hC τ hD OrderHom.id f.toOrderHom eA eB eC eF eG eH w

variable {τ} {F' : PlaneHom A B} {G' : PlaneHom B C} {H' : PlaneHom A C} {τ' : F'.comp G' ≅ H'}
  (η : F ⟶ F') (θ : G ⟶ G') (ζ : H ⟶ H') (w : τ.hom ≫ ζ = PlaneHom.hcomp η θ ≫ τ'.hom)
  (hη : PlaneHom.IsIsoDiag η) (hθ : PlaneHom.IsIsoDiag θ)

include w in
/-- Compatible icons of planes are compatible icons of grids. -/
theorem ofPointIso_naturality :
    (GridHom.ofPointIso (F := (GridHom.ofPlaneHom F).comp (GridHom.ofPlaneHom G))
        (G := GridHom.ofPlaneHom H) τ).hom ≫
          GridHom.ofPoint (F := GridHom.ofPlaneHom H) (G := GridHom.ofPlaneHom H') ζ =
      GridHom.hcomp (GridHom.ofPoint (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F') η)
          (GridHom.ofPoint (F := GridHom.ofPlaneHom G) (G := GridHom.ofPlaneHom G') θ) ≫
        (GridHom.ofPointIso (F := (GridHom.ofPlaneHom F').comp (GridHom.ofPlaneHom G'))
          (G := GridHom.ofPlaneHom H') τ').hom := by
  refine GridHom.ext_atPoint ?_
  change _ ≫ _ = PlaneHom.hcomp _ _ ≫ _
  erw [GridHom.ofPointIso_app, GridHom.ofPointIso_app, GridHom.ofPoint_app, GridHom.ofPoint_app,
    GridHom.ofPoint_app]
  exact w

/-- The morphism of strings of length two of compatible icons of planes. -/
def planeCompMap : planeCompObj hA hB hC τ ⟶ planeCompObj hA hB hC τ' :=
  triangleStringMap (C := moritaGridCondition k) _ _ _ (ofPointIso_naturality η θ ζ w)
    (GridHom.isIsoDiag_of_atPoint hA ((GridHom.ofPoint_app (F := GridHom.ofPlaneHom F)
      (G := GridHom.ofPlaneHom F') η).symm ▸ hη))
    (GridHom.isIsoDiag_of_atPoint hB ((GridHom.ofPoint_app (F := GridHom.ofPlaneHom G)
      (G := GridHom.ofPlaneHom G') θ).symm ▸ hθ))

/-- The face opposite to the last vertex of the morphism of compatible icons. -/
theorem restrS_planeCompMap_two :
    HEq (((moritaGrids k).restrS 1 p q (SimplexCategory.δ 2)).map
        (planeCompMap hA hB hC η θ ζ w hη hθ)) (planeIconHom hA hB η hη) :=
  (congr_arg_heq (fun T ↦ T.map (planeCompMap hA hB hC η θ ζ w hη hθ))
    ((moritaGridCondition k).map_lengths (SegalGamma.mk 1) (op ⦋p⦌) (op ⦋q⦌)
      (SimplexCategory.δ 2))).trans
    (triangleStringMap_face_two (C := moritaGridCondition k) _ _ _ _ _ _)

/-- The face opposite to the first vertex of the morphism of compatible icons. -/
theorem restrS_planeCompMap_zero :
    HEq (((moritaGrids k).restrS 1 p q (SimplexCategory.δ 0)).map
        (planeCompMap hA hB hC η θ ζ w hη hθ)) (planeIconHom hB hC θ hθ) :=
  (congr_arg_heq (fun T ↦ T.map (planeCompMap hA hB hC η θ ζ w hη hθ))
    ((moritaGridCondition k).map_lengths (SegalGamma.mk 1) (op ⦋p⦌) (op ⦋q⦌)
      (SimplexCategory.δ 0))).trans
    (triangleStringMap_face_zero (C := moritaGridCondition k) _ _ _ _ _ _)

/-- The face opposite to the middle vertex of the morphism of compatible icons. -/
theorem restrS_planeCompMap_one (hζ : PlaneHom.IsIsoDiag ζ) :
    HEq (((moritaGrids k).restrS 1 p q (SimplexCategory.δ 1)).map
        (planeCompMap hA hB hC η θ ζ w hη hθ)) (planeIconHom hA hC ζ hζ) :=
  (congr_arg_heq (fun T ↦ T.map (planeCompMap hA hB hC η θ ζ w hη hθ))
    ((moritaGridCondition k).map_lengths (SegalGamma.mk 1) (op ⦋p⦌) (op ⦋q⦌)
      (SimplexCategory.δ 1))).trans
    (triangleStringMap_face_one (C := moritaGridCondition k) _ _ _ _ _ _ _)

/-- A morphism of triangles restricts to an identity where the two triangles have identity sides
and the three icons are identities. -/
theorem restrictStrings_planeCompMap_heq_id {D : Plane k (Fin (p' + 1)) (Fin (q' + 1))}
    (f : Fin (p' + 1) →o Fin (p + 1)) (e : Fin (q' + 1) →o Fin (q + 1))
    (hobj : (restrictStrings (C := moritaGridCondition k) (ColourMap.id 1) f e OrderHom.id).obj
        (planeCompObj hA hB hC τ) =
      (restrictStrings (C := moritaGridCondition k) (ColourMap.id 1) f e OrderHom.id).obj
        (planeCompObj hA hB hC τ'))
    (eA : A.restrict f e = D) (eB : B.restrict f e = D) (eC : C.restrict f e = D)
    (eF : HEq (F.restrict f e) (PlaneHom.id D)) (eF' : HEq (F'.restrict f e) (PlaneHom.id D))
    (eG : HEq (G.restrict f e) (PlaneHom.id D)) (eG' : HEq (G'.restrict f e) (PlaneHom.id D))
    (eH : HEq (H.restrict f e) (PlaneHom.id D)) (eH' : HEq (H'.restrict f e) (PlaneHom.id D))
    (wη : ∀ {s t : Fin (q' + 1)} (g : s ≤ t) {i j : Fin (p' + 1)} (h : i ≤ j)
      (X : A.Cell (f i) (f j) (f.monotone h) (e s) (e t) (e.monotone g)),
      HEq (PlaneHom.Icon.cellApp η (e.monotone g) (f.monotone h) X)
        (𝟙 ((F.box (e.monotone g) (f.monotone h)).obj X)))
    (wθ : ∀ {s t : Fin (q' + 1)} (g : s ≤ t) {i j : Fin (p' + 1)} (h : i ≤ j)
      (X : B.Cell (f i) (f j) (f.monotone h) (e s) (e t) (e.monotone g)),
      HEq (PlaneHom.Icon.cellApp θ (e.monotone g) (f.monotone h) X)
        (𝟙 ((G.box (e.monotone g) (f.monotone h)).obj X)))
    (wζ : ∀ {s t : Fin (q' + 1)} (g : s ≤ t) {i j : Fin (p' + 1)} (h : i ≤ j)
      (X : A.Cell (f i) (f j) (f.monotone h) (e s) (e t) (e.monotone g)),
      HEq (PlaneHom.Icon.cellApp ζ (e.monotone g) (f.monotone h) X)
        (𝟙 ((H.box (e.monotone g) (f.monotone h)).obj X))) :
    HEq ((restrictStrings (C := moritaGridCondition k) (ColourMap.id 1) f e OrderHom.id).map
        (planeCompMap hA hB hC η θ ζ w hη hθ))
      (𝟙 ((restrictStrings (C := moritaGridCondition k) (ColourMap.id 1) f e OrderHom.id).obj
        (planeCompObj hA hB hC τ))) := by
  have key : ∀ {A B : Plane k (Fin (p + 1)) (Fin (q + 1))} {F F' : PlaneHom A B} (η : F ⟶ F'),
      A.restrict f e = D → B.restrict f e = D →
      HEq (F.restrict f e) (PlaneHom.id D) → HEq (F'.restrict f e) (PlaneHom.id D) →
      (∀ {s t : Fin (q' + 1)} (g : s ≤ t) {i j : Fin (p' + 1)} (h : i ≤ j)
        (X : A.Cell (f i) (f j) (f.monotone h) (e s) (e t) (e.monotone g)),
        HEq (PlaneHom.Icon.cellApp η (e.monotone g) (f.monotone h) X)
          (𝟙 ((F.box (e.monotone g) (f.monotone h)).obj X))) →
      ∀ (S : Fin 1 → Bool) {s t : Fin (q' + 1)} (g : s ≤ t) {i j : Fin (p' + 1)} (h : i ≤ j) X,
        HEq (GridHom.Icon.cellApp
            (GridHom.ofPoint (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F') η) S
            (e.monotone g) (f.monotone h) X)
          (𝟙 (((GridHom.ofPlaneHom F).box S (e.monotone g) (f.monotone h)).obj X)) := by
    intro A B F F' η hAD hBD hF hF' wη
    refine fun S {s t} g {i j} h X ↦ GridHom.heq_cellApp_id_of_atPoint
      (GridData.pullback_id_ofPlane A f e) (GridData.pullback_id_ofPlane B f e) ?_
      ((GridHom.pullbackFunctor (ColourMap.id 1) f e).map
        (GridHom.ofPoint (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F') η))
      (fun {s t} g {i j} h X ↦ ?_) S g h X
    · exact eq_of_heq ((heq_pullback_ofPlaneHom_id F f e hAD hBD hF).trans
        (heq_pullback_ofPlaneHom_id F' f e hAD hBD hF').symm)
    · exact (heq_of_eq (congrArg
        (fun v ↦ PlaneHom.Icon.cellApp v (e.monotone g) (f.monotone h) X)
        (GridHom.ofPoint_app (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F') η))).trans
        (wη g h X)
  exact restrictStrings_triangleStringMap_heq_id (C := moritaGridCondition k) _ _ _ _ _ _
    (ColourMap.id 1) f e hobj (fun S _ _ g _ _ h X ↦ key η eA eB eF eF' wη S g h X)
    (fun S _ _ g _ _ h X ↦ key θ eB eC eG eG' wθ S g h X)
    fun S _ _ g _ _ h X ↦ key ζ eA eC eH eH' wζ S g h X

end BraidedDualizability.BrTensModel

end

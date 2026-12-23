import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneIconRestrict
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PairHom

/-!
# Icons of products of morphisms of planes as morphisms of strings

Compatible icons that are invertible on degenerate boxes give a morphism of the strings of two
products of morphisms. At one colour it is the morphism of the icon of that colour, and where the
three icons restrict to identities it restricts to an identity.

## Main definitions

* `BraidedDualizability.BrTensModel.productHomStringMap`: the morphism of strings.

## Main results

* `BraidedDualizability.BrTensModel.restrictStrings_productHomStringMap_eq_id`: restrictions to
  identities;
* `BraidedDualizability.BrTensModel.restrictStrings_productHomStringMap_colour`: one colour.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect

universe u

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] {A B C A' B' C' : Plane k P Q} {Φ : PlaneProduct A B C}
  {Ψ : PlaneProduct A' B' C'} {F F' : PlaneHom A A'} {G G' : PlaneHom B B'}
  {H H' : PlaneHom C C'} {e : PlaneProductHom Φ Ψ F G H} {e' : PlaneProductHom Φ Ψ F' G' H'}
  {η : F ⟶ F'} {η' : G ⟶ G'} {ζ : H ⟶ H'}
  (he : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
    (Y : B.Cell i j h p q g),
    ((e.row p q g).iso h X Y).hom ≫ PlaneHom.Icon.cellApp ζ g h (Φ.obj g h X Y) =
      Ψ.map g h (PlaneHom.Icon.cellApp η g h X) (PlaneHom.Icon.cellApp η' g h Y) ≫
        ((e'.row p q g).iso h X Y).hom)

omit he in
/-- Restriction of morphisms along the identities changes nothing, across planes. -/
theorem PlaneHom.restrict_id_heq (K : PlaneHom A A') :
    HEq (K.restrict OrderHom.id OrderHom.id) K :=
  PlaneHom.heq_of_heq (Plane.restrict_id _) (Plane.restrict_id _) (fun _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ _ _ _ _ _ hX hY ↦ by cases eq_of_heq hX; cases eq_of_heq hY; rfl)
    (by intros; exact HEq.rfl)

omit he in
/-- Restriction of icons along the identities changes nothing. -/
theorem PlaneHom.restrictFunctor_id_map_heq {K K' : PlaneHom A A'} (θ : K ⟶ K') :
    HEq ((PlaneHom.restrictFunctor OrderHom.id OrderHom.id).map θ) θ :=
  PlaneHom.icon_heq_of_heq (Plane.restrict_id _) (Plane.restrict_id _)
    (PlaneHom.restrict_id_heq K) (PlaneHom.restrict_id_heq K')
    fun _ _ _ ↦ HEq.rfl

/-- The icon of compatible icons is invertible on degenerate boxes when they are. -/
theorem GridHom.isIsoDiag_ofProductIcon (hη : PlaneHom.IsIsoDiag η)
    (hη' : PlaneHom.IsIsoDiag η') (hζ : PlaneHom.IsIsoDiag ζ) :
    GridHom.IsIsoDiag (GridHom.ofProductIcon e e' he) := fun S ↦ by
  change PlaneHom.IsIsoDiag (twoPlaneIcon η η' ζ (twoColour S))
  obtain _ | _ | _ | _ := twoColour S
  exacts [PlaneHom.isIsoDiag_of_isIso (𝟙 _), hη, hη', hζ]

/-- On one colour the icon of compatible icons is the icon of that colour. -/
theorem GridHom.pullback_ofProductIcon (φ : ColourMap 1 2) (c : TwoPart)
    (hc : twoColour (φ.toFun (fullColour 1)) = some c) :
    HEq ((GridHom.pullbackFunctor φ OrderHom.id OrderHom.id).map (GridHom.ofProductIcon e e' he))
      (GridHom.ofPoint (F := GridHom.ofPlaneHom (twoPlaneHom F G H (some c)))
        (G := GridHom.ofPlaneHom (twoPlaneHom F' G' H' (some c)))
        (twoPlaneIcon η η' ζ (some c))) := by
  refine GridHom.heq_of_atPoint (GridData.pullback_colour_ofProduct φ c Φ hc)
    (GridData.pullback_colour_ofProduct φ c Ψ hc) (GridHom.pullback_ofProductHom e φ c hc)
    (GridHom.pullback_ofProductHom e' φ c hc) ?_
  refine HEq.trans ?_ (heq_of_eq (GridHom.ofPoint_app _).symm)
  change HEq ((PlaneHom.restrictFunctor OrderHom.id OrderHom.id).map
    (twoPlaneIcon η η' ζ (twoColour (φ.toFun (fullColour 1))))) (twoPlaneIcon η η' ζ (some c))
  rw [hc]
  exact PlaneHom.restrictFunctor_id_map_heq _

omit he in
/-- The identity icons of equal morphisms are equal. -/
theorem GridHom.icon_id_heq {m : ℕ} {L L' M M' : GridData k m P Q} (hL : L = M) (hL' : L' = M')
    {K : GridHom L L'} {K' : GridHom M M'} (h : HEq K K') : HEq (𝟙 K) (𝟙 K') := by
  subst hL hL'
  cases eq_of_heq h
  rfl

/-- Restrictions of the icon of compatible icons that restrict to identities are identities. -/
theorem GridHom.heq_pullback_ofProductIcon_id (f : P' →o P) (d : Q' →o Q)
    (hF : F'.restrict f d = F.restrict f d) (hG : G'.restrict f d = G.restrict f d)
    (hH : H'.restrict f d = H.restrict f d)
    (hη : HEq ((PlaneHom.restrictFunctor f d).map η) (𝟙 (F.restrict f d)))
    (hη' : HEq ((PlaneHom.restrictFunctor f d).map η') (𝟙 (G.restrict f d)))
    (hζ : HEq ((PlaneHom.restrictFunctor f d).map ζ) (𝟙 (H.restrict f d))) :
    HEq ((GridHom.pullbackFunctor (ColourMap.id 2) f d).map (GridHom.ofProductIcon e e' he))
      (𝟙 ((GridHom.ofProductHom e).pullback (ColourMap.id 2) f d)) := by
  refine (?_ : HEq _ (GridHom.ofProductIcon (e.restrict f d) (e'.restrict f d)
    (η := (PlaneHom.restrictFunctor f d).map η) (η' := (PlaneHom.restrictFunctor f d).map η')
    (ζ := (PlaneHom.restrictFunctor f d).map ζ)
    fun g _ _ h X Y ↦ he (d.monotone g) (f.monotone h) X Y)).trans
    ((GridHom.heq_ofProductIcon_id _ hF hG hH hη hη' hζ).trans ?_)
  · refine GridHom.icon_heq (GridData.pullback_id_ofProduct Φ f d)
      (GridData.pullback_id_ofProduct Ψ f d) (GridHom.pullback_id_ofProductHom e f d)
      (GridHom.pullback_id_ofProductHom e' f d) fun S p q g i j h X X' hX ↦ ?_
    change HEq
      (PlaneHom.Icon.cellApp (twoPlaneIcon η η' ζ (twoColour S)) (d.monotone g) (f.monotone h) X)
      (PlaneHom.Icon.cellApp (twoPlaneIcon ((PlaneHom.restrictFunctor f d).map η)
        ((PlaneHom.restrictFunctor f d).map η') ((PlaneHom.restrictFunctor f d).map ζ)
        (twoColour S)) g h X')
    revert X X' hX
    change ∀ (X : (twoPlane A B C (twoColour S)).Cell (f i) (f j) (f.monotone h) (d p) (d q)
        (d.monotone g))
      (X' : (twoPlane (A.restrict f d) (B.restrict f d) (C.restrict f d) (twoColour S)).Cell i j h
        p q g), HEq X X' → _
    generalize twoColour S = c
    intro X X' hX
    obtain _ | _ | _ | _ := c <;> cases eq_of_heq hX <;> rfl
  · exact icon_id_heq (GridData.pullback_id_ofProduct Φ f d).symm
      (GridData.pullback_id_ofProduct Ψ f d).symm (GridHom.pullback_id_ofProductHom e f d).symm

omit he in
/-- Equal products of morphisms give equal morphisms of grids. -/
theorem heq_ofProductHom {P Q : Type} [Preorder P] [Preorder Q] {A B C A' B' C' : Plane k P Q}
    {Φ : PlaneProduct A B C} {Ψ : PlaneProduct A' B' C'} {F F' : PlaneHom A A'}
    {G G' : PlaneHom B B'} {H H' : PlaneHom C C'} (hF : F' = F) (hG : G' = G) (hH : H' = H)
    {e : PlaneProductHom Φ Ψ F G H} {e' : PlaneProductHom Φ Ψ F' G' H'} (h : HEq e' e) :
    HEq (GridHom.ofProductHom e') (GridHom.ofProductHom e) := by
  subst hF hG hH
  cases eq_of_heq h
  rfl

variable (hΦ : (moritaGridCondition k).holds (GridData.ofProduct Φ))
  (hΨ : (moritaGridCondition k).holds (GridData.ofProduct Ψ)) (hη : PlaneHom.IsIsoDiag η)
  (hη' : PlaneHom.IsIsoDiag η') (hζ : PlaneHom.IsIsoDiag ζ)

/-- The morphism of strings of compatible icons. -/
def productHomStringMap : productHomString e hΦ hΨ ⟶ productHomString e' hΦ hΨ :=
  GridCondition.homStringMap (C := moritaGridCondition k) (GridHom.ofProductIcon e e' he)
    (GridHom.isIsoDiag_ofProductIcon he hη hη' hζ)

/-- At one colour the morphism of strings is that of the icon of that colour. -/
theorem restrictStrings_productHomStringMap_colour (φ : ColourMap 1 2) (c : TwoPart)
    (hc : twoColour (φ.toFun (fullColour 1)) = some c)
    (hA : (twoPlane A B C (some c)).IsMorita) (hA' : (twoPlane A' B' C' (some c)).IsMorita)
    (hd : GridHom.IsIsoDiag (GridHom.ofPoint
      (F := GridHom.ofPlaneHom (twoPlaneHom F G H (some c)))
      (G := GridHom.ofPlaneHom (twoPlaneHom F' G' H' (some c))) (twoPlaneIcon η η' ζ (some c)))) :
    HEq ((GridCondition.restrictStrings (C := moritaGridCondition k) φ OrderHom.id OrderHom.id
        OrderHom.id).map (productHomStringMap he hΦ hΨ hη hη' hζ))
      (GridCondition.homStringMap (C := moritaGridCondition k)
        (L := moritaGridCondition.ofPlane _ hA) (L' := moritaGridCondition.ofPlane _ hA')
        _ hd) :=
  GridCondition.restrictStrings_homStringMap_heq (C := moritaGridCondition k)
    (L := ⟨GridData.ofProduct Φ, hΦ⟩) (L' := ⟨GridData.ofProduct Ψ, hΨ⟩)
    (M := moritaGridCondition.ofPlane _ hA) (M' := moritaGridCondition.ofPlane _ hA') _ _ φ _ _
    (Subtype.ext (GridData.pullback_colour_ofProduct φ c Φ hc))
    (Subtype.ext (GridData.pullback_colour_ofProduct φ c Ψ hc))
    (GridHom.pullback_ofProductHom e φ c hc) (GridHom.pullback_ofProductHom e' φ c hc)
    (GridHom.pullback_ofProductIcon he φ c hc) hd

/-- Where the three icons restrict to identities the morphism of strings is an identity. -/
theorem restrictStrings_productHomStringMap_eq_id (f : P' →o P) (d : Q' →o Q)
    (hF : F'.restrict f d = F.restrict f d) (hG : G'.restrict f d = G.restrict f d)
    (hH : H'.restrict f d = H.restrict f d)
    (hη₁ : HEq ((PlaneHom.restrictFunctor f d).map η) (𝟙 (F.restrict f d)))
    (hη₂ : HEq ((PlaneHom.restrictFunctor f d).map η') (𝟙 (G.restrict f d)))
    (hζ₁ : HEq ((PlaneHom.restrictFunctor f d).map ζ) (𝟙 (H.restrict f d))) :
    HEq ((GridCondition.restrictStrings (C := moritaGridCondition k) (ColourMap.id 2) f d
        OrderHom.id).map (productHomStringMap he hΦ hΨ hη hη' hζ))
      (𝟙 ((GridCondition.restrictStrings (C := moritaGridCondition k) (ColourMap.id 2) f d
        OrderHom.id).obj (productHomString e hΦ hΨ))) := by
  have hi := GridHom.heq_pullback_ofProductIcon_id he f d hF hG hH hη₁ hη₂ hζ₁
  have hF' := (GridHom.pullback_id_ofProductHom e' f d).trans
    ((heq_ofProductHom hF hG hH (GridHom.heq_planeProductHom_of_icon
        (e := e.restrict f d) (e' := e'.restrict f d)
        (η := (PlaneHom.restrictFunctor f d).map η) (η' := (PlaneHom.restrictFunctor f d).map η')
        (ζ := (PlaneHom.restrictFunctor f d).map ζ)
        (fun g _ _ h X Y ↦ he (d.monotone g) (f.monotone h) X Y) hF hG hH hη₁ hη₂ hζ₁)).trans
      (GridHom.pullback_id_ofProductHom e f d).symm)
  refine ((GridCondition.restrictStrings_homStringMap_heq (C := moritaGridCondition k) _ _
    (ColourMap.id 2) f d rfl rfl HEq.rfl hF' hi (GridHom.isIsoDiag_id _)).trans
      (heq_of_eq (GridCondition.homStringMap_id _))).trans ?_
  change HEq (𝟙 _) (𝟙 ((GridCondition.restrictStrings (C := moritaGridCondition k)
    (ColourMap.id 2) f d OrderHom.id).obj (GridCondition.homString (C := moritaGridCondition k)
      ⟨GridData.ofProduct Φ, hΦ⟩ ⟨GridData.ofProduct Ψ, hΨ⟩ (GridHom.ofProductHom e))))
  rw [GridCondition.restrictStrings_homString (C := moritaGridCondition k)
    (L := ⟨GridData.ofProduct Φ, hΦ⟩) (L' := ⟨GridData.ofProduct Ψ, hΨ⟩)
    (GridHom.ofProductHom e) (ColourMap.id 2) f d]

end BraidedDualizability.BrTensModel

end

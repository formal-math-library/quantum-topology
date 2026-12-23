import Canon.PrTensor.Presentation.Proofs.Model4.Product.GridTwoHom

/-!
# Products of identities as morphisms of grids on two points

A product of identities of planes compared by identities gives the identity of the grid on two
points, and the icon of identity icons is an identity. Hence, wherever a product of morphisms
restricts to identities, so do the morphism of grids and the icons.

## Main results

* `BraidedDualizability.BrTensModel.GridHom.heq_ofProductHom_id`: products of identities;
* `BraidedDualizability.BrTensModel.GridHom.heq_ofProductIcon_id`: icons of identities.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]
  {A B C : Plane k P Q} {Φ : PlaneProduct A B C}

namespace GridHom

/-- A product of identities, compared by identities, is the identity. -/
theorem ofProductHom_eq_id
    {e : PlaneProductHom Φ Φ (PlaneHom.id A) (PlaneHom.id B) (PlaneHom.id C)}
    (he : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
      (Y : B.Cell i j h p q g), (e.row p q g).iso h X Y = Iso.refl _) :
    ofProductHom e = GridHom.id (GridData.ofProduct Φ) := by
  refine ext_of_comparisons (funext fun S ↦ ?_) (fun {T U W} s p q g i j h X Y ↦ ?_)
    fun {S} hS p q g i j h ↦ ?_
  · change twoPlaneHom (PlaneHom.id A) (PlaneHom.id B) (PlaneHom.id C) (twoColour S) =
      PlaneHom.id (twoPlane A B C (twoColour S))
    generalize twoColour S = c
    obtain _ | _ | _ | _ := c <;> rfl
  · change HEq (twoPlaneν e (.ofSum s) g h X Y) (Iso.refl ((twoPlaneProd Φ (.ofSum s)).obj g h X Y))
    generalize TwoSplit.ofSum s = c
    revert c X Y
    change ∀ (X : (twoPlane A B C (twoColour T)).Cell i j h p q g)
      (Y : (twoPlane A B C (twoColour U)).Cell i j h p q g)
      (c : TwoSplit (twoColour T) (twoColour U) (twoColour W)), _
    generalize twoColour T = t, twoColour U = u, twoColour W = w
    intro X Y c
    cases c with
    | left =>
      obtain _ | _ | _ | _ := u
      · exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := trivialCollage k P) (.left false) h)) X) Y)
      · exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := A.row p q g) (.left true) h)) X) Y)
      · exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := B.row p q g) (.left true) h)) X) Y)
      · exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := C.row p q g) (.left true) h)) X) Y)
    | right c =>
      cases c
      · exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := A.row p q g) .right h)) X) Y)
      · exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := B.row p q g) .right h)) X) Y)
      · exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := C.row p q g) .right h)) X) Y)
    | pair => exact heq_of_eq (he g h X Y)
    | swap => exact heq_of_eq (he g h Y X)
  · change HEq (twoPlaneOneIso (PlaneHom.id A) (PlaneHom.id B) (PlaneHom.id C)
      (twoColour_eq_none hS) g h) (Iso.refl ((twoPlaneOne A B C (twoColour_eq_none hS)).cell i j h
        p q g))
    generalize twoColour_eq_none hS = hc
    revert hc
    generalize twoColour S = c
    rintro rfl
    rfl

variable {A₁ B₁ C₁ A₂ B₂ C₂ : Plane k P Q} {Φ₁ : PlaneProduct A₁ B₁ C₁}
  {Φ₂ : PlaneProduct A₂ B₂ C₂} {F : PlaneHom A₁ A₂} {G : PlaneHom B₁ B₂} {H : PlaneHom C₁ C₂}

/-- A product of morphisms that are identities, compared by identities, is an identity. -/
theorem heq_ofProductHom_id (e : PlaneProductHom Φ₁ Φ₂ F G H) (hA₁ : A₁ = A) (hB₁ : B₁ = B)
    (hC₁ : C₁ = C) (hA₂ : A₂ = A) (hB₂ : B₂ = B) (hC₂ : C₂ = C) (hΦ₁ : HEq Φ₁ Φ)
    (hΦ₂ : HEq Φ₂ Φ) (hF : HEq F (PlaneHom.id A)) (hG : HEq G (PlaneHom.id B))
    (hH : HEq H (PlaneHom.id C))
    (he : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A₁.Cell i j h p q g)
      (Y : B₁.Cell i j h p q g), HEq ((e.row p q g).iso h X Y) (Iso.refl (Φ₁.obj g h X Y))) :
    HEq (ofProductHom e) (GridHom.id (GridData.ofProduct Φ)) := by
  subst hA₁ hB₁ hC₁ hA₂ hB₂ hC₂
  cases eq_of_heq hΦ₁
  cases eq_of_heq hΦ₂
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  exact heq_of_eq (ofProductHom_eq_id fun g _ _ h X Y ↦ eq_of_heq (he g h X Y))

variable {e : PlaneProductHom Φ₁ Φ₂ F G H} {F' : PlaneHom A₁ A₂} {G' : PlaneHom B₁ B₂}
  {H' : PlaneHom C₁ C₂} {e' : PlaneProductHom Φ₁ Φ₂ F' G' H'} {η : F ⟶ F'} {η' : G ⟶ G'}
  {ζ : H ⟶ H'}

/-- Two products of morphisms compatible with identity icons are the same. -/
theorem heq_planeProductHom_of_icon
    (he : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A₁.Cell i j h p q g)
      (Y : B₁.Cell i j h p q g),
      ((e.row p q g).iso h X Y).hom ≫ PlaneHom.Icon.cellApp ζ g h (Φ₁.obj g h X Y) =
        Φ₂.map g h (PlaneHom.Icon.cellApp η g h X) (PlaneHom.Icon.cellApp η' g h Y) ≫
          ((e'.row p q g).iso h X Y).hom)
    (hF : F' = F) (hG : G' = G) (hH : H' = H) (hη : HEq η (𝟙 F)) (hη' : HEq η' (𝟙 G))
    (hζ : HEq ζ (𝟙 H)) : HEq e' e := by
  subst hF hG hH
  cases eq_of_heq hη
  cases eq_of_heq hη'
  cases eq_of_heq hζ
  have hiso : ∀ p q g {i j : P} (h : i ≤ j) X Y,
      (e'.row p q g).iso h X Y = (e.row p q g).iso h X Y := fun p q g i j h X Y ↦ by
    refine Iso.ext ?_
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (CollageProduct.map_id _ h _ _).symm).trans
        ((he g h X Y).symm.trans (Category.comp_id _)))
  refine heq_of_eq ?_
  obtain ⟨row, _, _⟩ := e
  obtain ⟨row', _, _⟩ := e'
  obtain rfl : row' = row := funext fun p ↦ funext fun q ↦ funext fun g ↦ by
    have d : ∀ {i j : P} (h : i ≤ j) X Y, (row' p q g).iso h X Y = (row p q g).iso h X Y :=
      hiso p q g
    revert d
    generalize row' p q g = r, row p q g = r'
    intro d
    obtain ⟨ι, _, _, _⟩ := r
    obtain ⟨ι', _, _, _⟩ := r'
    obtain rfl : @ι = @ι' := by
      funext i j h X Y
      exact d h X Y
    rfl
  rfl

/-- The icon of icons that are identities is an identity. -/
theorem heq_ofProductIcon_id
    (he : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A₁.Cell i j h p q g)
      (Y : B₁.Cell i j h p q g),
      ((e.row p q g).iso h X Y).hom ≫ PlaneHom.Icon.cellApp ζ g h (Φ₁.obj g h X Y) =
        Φ₂.map g h (PlaneHom.Icon.cellApp η g h X) (PlaneHom.Icon.cellApp η' g h Y) ≫
          ((e'.row p q g).iso h X Y).hom)
    (hF : F' = F) (hG : G' = G) (hH : H' = H) (hη : HEq η (𝟙 F)) (hη' : HEq η' (𝟙 G))
    (hζ : HEq ζ (𝟙 H)) : HEq (ofProductIcon e e' he) (𝟙 (ofProductHom e)) := by
  subst hF hG hH
  cases eq_of_heq hη
  cases eq_of_heq hη'
  cases eq_of_heq hζ
  cases eq_of_heq (heq_planeProductHom_of_icon he rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl)
  exact heq_of_eq (GridHom.hom_ext fun S ↦ by
    change twoPlaneIcon (𝟙 F') (𝟙 G') (𝟙 H') (twoColour S) = 𝟙 _
    generalize twoColour S = c
    obtain _ | _ | _ | _ := c <;> rfl)

end GridHom

end BraidedDualizability.BrTensModel

end

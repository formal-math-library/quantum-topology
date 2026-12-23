import Canon.PrTensor.Presentation.Proofs.Model4.Product.GridTwoHomIdentity
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PairGrid
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.HomStrings

/-!
# Products of morphisms of planes as strings of Morita grids on two points

Along two products of planes with Morita grids a product of morphisms is a string of length one
between the constant strings of the two grids. It restricts to that of the restricted product, to
a constant string where the product restricts to identities, and at one colour to the string of
the morphism of that colour.

## Main definitions

* `BraidedDualizability.BrTensModel.productHomString`: the string.

## Main results

* `BraidedDualizability.BrTensModel.restrictStrings_productHomString_eq_const`: restrictions to
  identities;
* `BraidedDualizability.BrTensModel.restrictStrings_productHomString_colour`: one colour.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect

universe u

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] {A B C A' B' C' : Plane k P Q} {Φ : PlaneProduct A B C}
  {Ψ : PlaneProduct A' B' C'} {F : PlaneHom A A'} {G : PlaneHom B B'} {H : PlaneHom C C'}
  (e : PlaneProductHom Φ Ψ F G H)
  (hΦ : (moritaGridCondition k).holds (GridData.ofProduct Φ))
  (hΨ : (moritaGridCondition k).holds (GridData.ofProduct Ψ))

/-- The string of length one of a product of morphisms of planes. -/
def productHomString : (moritaGridCondition k).StringCat 2 P Q (Fin 2) :=
  GridCondition.homString (C := moritaGridCondition k) ⟨GridData.ofProduct Φ, hΦ⟩
    ⟨GridData.ofProduct Ψ, hΨ⟩ (GridHom.ofProductHom e)

/-- Where the product of morphisms restricts to identities the string is constant. -/
theorem restrictStrings_productHomString_eq_const {A₀ B₀ C₀ : Plane k P' Q'}
    (Ξ : PlaneProduct A₀ B₀ C₀) (hΞ : (moritaGridCondition k).holds (GridData.ofProduct Ξ))
    (f : P' →o P) (d : Q' →o Q) (hA : A.restrict f d = A₀) (hB : B.restrict f d = B₀)
    (hC : C.restrict f d = C₀) (hA' : A'.restrict f d = A₀) (hB' : B'.restrict f d = B₀)
    (hC' : C'.restrict f d = C₀) (hΦΞ : HEq (Φ.restrict f d) Ξ) (hΨΞ : HEq (Ψ.restrict f d) Ξ)
    (hF : HEq (F.restrict f d) (PlaneHom.id A₀)) (hG : HEq (G.restrict f d) (PlaneHom.id B₀))
    (hH : HEq (H.restrict f d) (PlaneHom.id C₀))
    (he : ∀ {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
      (X : A.Cell (f i) (f j) (f.monotone h) (d p) (d q) (d.monotone g))
      (Y : B.Cell (f i) (f j) (f.monotone h) (d p) (d q) (d.monotone g)),
      HEq ((e.row (d p) (d q) (d.monotone g)).iso (f.monotone h) X Y)
        (Iso.refl (Φ.obj (d.monotone g) (f.monotone h) X Y))) :
    (GridCondition.restrictStrings (C := moritaGridCondition k) (ColourMap.id 2) f d
        OrderHom.id).obj (productHomString e hΦ hΨ) =
      GridCondition.constString (R := Fin 2) ⟨GridData.ofProduct Ξ, hΞ⟩ := by
  have hP : ∀ {A₁ B₁ C₁ : Plane k P Q} (Φ₁ : PlaneProduct A₁ B₁ C₁), A₁.restrict f d = A₀ →
      B₁.restrict f d = B₀ → C₁.restrict f d = C₀ → HEq (Φ₁.restrict f d) Ξ →
      (GridData.ofProduct Φ₁).pullback (ColourMap.id 2) f d = GridData.ofProduct Ξ := by
    intro A₁ B₁ C₁ Φ₁ h₁ h₂ h₃ h₄
    rw [GridData.pullback_id_ofProduct]
    subst h₁ h₂ h₃
    cases eq_of_heq h₄
    rfl
  refine (GridCondition.restrictStrings_homString (C := moritaGridCondition k) _ _ f d).trans
    ((GridCondition.homString_congr (C := moritaGridCondition k)
      (L₀' := ⟨GridData.ofProduct Ξ, hΞ⟩) (L₁' := ⟨GridData.ofProduct Ξ, hΞ⟩)
      (Subtype.ext (hP Φ hA hB hC hΦΞ)) (Subtype.ext (hP Ψ hA' hB' hC' hΨΞ)) ?_).trans
      (GridCondition.homString_id (C := moritaGridCondition k) ⟨GridData.ofProduct Ξ, hΞ⟩))
  exact (GridHom.pullback_id_ofProductHom e f d).trans
    (GridHom.heq_ofProductHom_id (e.restrict f d) hA hB hC hA' hB' hC' hΦΞ hΨΞ hF hG hH
      fun g _ _ h X Y ↦ he g h X Y)

/-- At one colour the string is that of the morphism of that colour. -/
theorem restrictStrings_productHomString_colour (φ : ColourMap 1 2) (c : TwoPart)
    (hc : twoColour (φ.toFun (fullColour 1)) = some c)
    (hA : (twoPlane A B C (some c)).IsMorita) (hA' : (twoPlane A' B' C' (some c)).IsMorita) :
    (GridCondition.restrictStrings (C := moritaGridCondition k) φ OrderHom.id OrderHom.id
        OrderHom.id).obj (productHomString e hΦ hΨ) =
      GridCondition.homString (C := moritaGridCondition k) (moritaGridCondition.ofPlane _ hA)
        (moritaGridCondition.ofPlane _ hA')
        (GridHom.ofPlaneHom (twoPlaneHom F G H (some c))) :=
  (GridCondition.restrictStrings_homString (C := moritaGridCondition k) _ φ _ _).trans
    (GridCondition.homString_congr (C := moritaGridCondition k)
      (Subtype.ext (GridData.pullback_colour_ofProduct φ c Φ hc))
      (Subtype.ext (GridData.pullback_colour_ofProduct φ c Ψ hc))
      (GridHom.pullback_ofProductHom e φ c hc))

end BraidedDualizability.BrTensModel

end

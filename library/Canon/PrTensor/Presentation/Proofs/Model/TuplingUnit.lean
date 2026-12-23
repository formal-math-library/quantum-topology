/-
Pairings with an empty colour.
-/
import Canon.PrTensor.Presentation.Proofs.Model.CopowerExchange
import Canon.PrTensor.Presentation.Proofs.Model.TuplePairing

/-!
# Copower pairings

A span pairs with the span of an empty colour, on either side, by copowers; these pairings give
tuplings their canonical units.

* `BraidedDualizability.TensModel.CollageSpan.emptyLeftPairing`.
* `BraidedDualizability.TensModel.CollageSpan.emptyRightPairing`.
-/

noncomputable section

open Canon CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel.CollageSpan

universe u

open UnitVect UnitVect.Copower

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}
  {E S : Fin m → Bool} (hE : IsColourEmpty E) (X : CollageSpan B S)
  (c : ∀ (i j : P) (h : i ≤ j), Copower k (X.collage.Cell i j h))

/-- Copowers pair the span of the empty colour with a span. -/
def emptyLeftPairing (d : IsColourSum E S S) : Pairing d (trivial B hE) X X where
  prod := leftProduct X.collage c
  isDeligneProduct i j h := (c i j h).isDeligneKellyProduct
  ν {i j} h x := (c i j h).unitIso ((X.pure i j h).obj x)
  ν_naturality {i j} h x y f := unitIso_naturality (c i j h) ((X.pure i j h).map f)
  ν_comp {i j l} h h' x y := by
    change (copowerInterchange X.collage c h h' (𝟙_ (code k).Obj) ((X.pure i j h).obj x)
        (𝟙_ (code k).Obj) ((X.pure j l h').obj y)).hom ≫
      bimap (c i l (h.trans h')).act (λ_ (𝟙_ (code k).Obj)).hom (X.μ h h' x y).hom ≫
        ((c i l (h.trans h')).unitIso _).hom = _
    have e : bimap (c i l (h.trans h')).act (λ_ (𝟙_ (code k).Obj)).hom (X.μ h h' x y).hom =
        bimap (c i l (h.trans h')).act (λ_ (𝟙_ (code k).Obj)).hom (𝟙 _) ≫
          bimap (c i l (h.trans h')).act (𝟙 (𝟙_ (code k).Obj)) (X.μ h h' x y).hom := by
      rw [bimap_comp, Category.comp_id, Category.id_comp]
    rw [e, Category.assoc, unitIso_naturality (c i l (h.trans h')) (X.μ h h' x y).hom]
    exact (reassoc_of% unitIso_comp X.collage c h h' ((X.pure i j h).obj x)
      ((X.pure j l h').obj y)) _
  ν_unit i := by
    change ((c i i le_rfl).unitIso _).inv ≫
      bimap (c i i le_rfl).act (𝟙 (𝟙_ (code k).Obj)) (X.ε i).hom ≫
        ((c i i le_rfl).unitIso _).hom = (X.ε i).hom
    rw [unitIso_naturality (c i i le_rfl) (X.ε i).hom, Iso.inv_hom_id_assoc]

/-- Copowers pair a span with the span of the empty colour. -/
def emptyRightPairing (d : IsColourSum S E S) : Pairing d X (trivial B hE) X where
  prod := rightProduct X.collage c
  isDeligneProduct i j h := isDeligneKellyProduct_iff.1
    (isDeligneKellyProduct_flip (isDeligneKellyProduct_iff.2 (c i j h).isDeligneKellyProduct))
  ν {i j} h x := (c i j h).unitIso ((X.pure i j h).obj x)
  ν_naturality {i j} h x y f :=
    (congrArg (· ≫ _) (bimap_flip (c i j h).act _ _)).trans
      (unitIso_naturality (c i j h) ((X.pure i j h).map f))
  ν_comp {i j l} h h' x y := by
    change (copowerInterchange X.collage c h h' (𝟙_ (code k).Obj) ((X.pure i j h).obj x)
        (𝟙_ (code k).Obj) ((X.pure j l h').obj y)).hom ≫
      bimap (c i l (h.trans h')).act.flip (X.μ h h' x y).hom (λ_ (𝟙_ (code k).Obj)).hom ≫
        ((c i l (h.trans h')).unitIso _).hom = _
    rw [bimap_flip]
    exact ((emptyLeftPairing hE X c d.symm).ν_comp h h' x y)
  ν_unit i := by
    change ((c i i le_rfl).unitIso _).inv ≫
      bimap (c i i le_rfl).act.flip (X.ε i).hom (𝟙 (𝟙_ (code k).Obj)) ≫
        ((c i i le_rfl).unitIso _).hom = (X.ε i).hom
    rw [bimap_flip]
    exact (emptyLeftPairing hE X c d.symm).ν_unit i

end BraidedDualizability.TensModel.CollageSpan

end

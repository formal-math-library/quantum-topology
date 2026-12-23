import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Size
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Choices of the sizes of paraboloids

Let the simplices of a simplicial set carry framed small bowls, naturally in the simplex.  The
sizes of the paraboloids over these bowls are natural, open, convex and exist, so they are margins,
and the simplices with a smooth size map to the simplicial set by a weak equivalence.

## Main definitions

* `TangleGeneral.Higher.sizeMargins`: the sizes as margins.
-/

open CategoryTheory Opposite HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {n d : ℕ} {K : Fin (d + 1) → ℕ} {X : SSet.{0}}
  {σ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → PBordSimplex 0 n (d + 1) K L.unop.len}
  {c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → ExtSimplex L.unop.len → Fin (d + 1) → ℝ}
  {e : ∀ ⦃L : SimplexCategoryᵒᵖ⦄,
    X.obj L → ExtSimplex L.unop.len → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)}

/-- **The sizes of natural families of framed small bowls, as margins.** -/
def sizeMargins (h : ∀ ⦃L⦄ (x : X.obj L), IsFramedBowl (σ x) (c x) (e x))
    (hσ : ∀ ⦃L L'⦄ (f : L ⟶ L') (x : X.obj L),
      σ (X.map f x) = (σ x).spatial f.unop.toOrderHom)
    (hc : ∀ ⦃L L'⦄ (f : L ⟶ L') (x : X.obj L),
      c (X.map f x) = fun s ↦ c x (ExtSimplex.map f.unop.toOrderHom s))
    (he : ∀ ⦃L L'⦄ (f : L ⟶ L') (x : X.obj L),
      e (X.map f x) = fun s ↦ e x (ExtSimplex.map f.unop.toOrderHom s)) :
    SmoothMargins X ℝ where
  Allows _ x s a := IsBowlSize (σ x) (c x) (e x) s a
  map_iff _ _ f x s a := by
    rw [hσ f x, hc f x, he f x]
    exact isBowlSize_spatial _ s a
  isOpen _ x := (h x).isOpen_isBowlSize
  convex _ _ _ := IsBowlSize.convex
  exists_allows _ x := (h x).exists_isBowlSize

end TangleGeneral.Higher

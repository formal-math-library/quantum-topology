import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane
import Canon.PrTensor.Presentation.Proofs.Model.CollageMorita

/-!
# Lemmas on planes

Equality of planes from equality of their data and the interchange on pairs of morphisms.

## Main results

* `BraidedDualizability.BrTensModel.Plane.ext_of_heq`: planes with the same data are equal.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- Planes with the same rows, products, points, associators and unitors are equal. -/
theorem ext_of_heq {A B : Plane k P Q} (row : ∀ p q g, A.row p q g = B.row p q g)
    (vprod : ∀ {p q r} (g : p ≤ q) (g' : q ≤ r), HEq (A.vprod g g') (B.vprod g g'))
    (vpoint : ∀ p, HEq (A.vpoint p) (B.vpoint p))
    (vassoc : ∀ {p q r s} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j),
      HEq (A.vassoc g g' g'' h) (B.vassoc g g' g'' h))
    (vleftUnitor : ∀ {p q} (g : p ≤ q) {i j : P} (h : i ≤ j),
      HEq (A.vleftUnitor g h) (B.vleftUnitor g h))
    (vrightUnitor : ∀ {p q} (g : p ≤ q) {i j : P} (h : i ≤ j),
      HEq (A.vrightUnitor g h) (B.vrightUnitor g h)) :
    A = B := by
  obtain ⟨R, V, U, a, _, _, _, l, r, _, _, _, _, _, _, _, _⟩ := A
  obtain ⟨R', V', U', a', _, _, _, l', r', _, _, _, _, _, _, _, _⟩ := B
  obtain rfl : R = R' := funext fun p ↦ funext fun q ↦ funext fun g ↦ row p q g
  obtain rfl : @V = @V' := by
    funext p q r g g'
    exact eq_of_heq (vprod g g')
  obtain rfl : U = U' := funext fun p ↦ eq_of_heq (vpoint p)
  obtain rfl : @a = @a' := by
    funext p q r s g g' g'' i j h
    exact eq_of_heq (vassoc g g' g'' h)
  obtain rfl : @l = @l' := by
    funext p q g i j h
    exact eq_of_heq (vleftUnitor g h)
  obtain rfl : @r = @r' := by
    funext p q g i j h
    exact eq_of_heq (vrightUnitor g h)
  rfl

variable (A : Plane k P Q)

end Plane

end BraidedDualizability.BrTensModel

end

import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Decorated
import Canon.TangleGeneral.Higher.Proofs.MeetPairs

/-!
# Twists given on decorated simplices

Let functions be allowed over two parts above a smaller one, zero being allowed over the smaller
part, and let the pairs of simplices and allowed functions over the first be carried bijectively
and naturally to those over the second, the pairs with zero over the smaller part staying fixed.
Then the first part twists onto the second under the smaller.

## Main results

* `TangleGeneral.Higher.AllowedDiagram.twistOver`: the twist.
-/

open CategoryTheory Simplicial Opposite HigherBord
open TangleGeneral.Local (Diagram Sub)

noncomputable section

namespace TangleGeneral.Higher.AllowedDiagram

variable {N : ℕ} {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {F : Diagram N} {p q A : Sub F}
  (D : AllowedDiagram q.toDiagram X V) (D' : AllowedDiagram A.toDiagram X V)

/-- **A twist from a bijection of the pairs** which fixes the pairs with zero over the smaller
part. -/
def twistOver (hpq : p ≤ q) (hpA : p ≤ A)
    (h₀ : ∀ K L (z : (p.toDiagram.obj K).obj L) s,
      (D.allowed K).Allows (((Sub.homOfLE hpq).app K).app L z) s 0)
    (f : ∀ ⦃K L⦄, (D.allowed K).decorated.obj L → (D'.allowed K).decorated.obj L)
    (hf : ∀ ⦃K L L'⦄ (φ : L ⟶ L') (z : (D.allowed K).decorated.obj L),
      f ((D.allowed K).decorated.map φ z) = (D'.allowed K).decorated.map φ (f z))
    (hfK : ∀ ⦃K K'⦄ (a : K ⟶ K') ⦃L⦄ (z : (D.decorated.obj K).obj L),
      f ((D.decorated.map a).app L z) = (D'.decorated.map a).app L (f z))
    (hbij : ∀ ⦃K L⦄, Function.Bijective (@f K L))
    (hfix : ∀ K L (z : (p.toDiagram.obj K).obj L),
      (f (((D.zeroLift (Sub.homOfLE hpq) h₀).app K).app L z)).1.1.1 = z.1) :
    TwistOver q hpA where
  pieces := q
  le_pieces := hpq
  pieces_le := fun _ _ _ h ↦ h
  isLocal_pieces := by
    rw [show Sub.homOfLE (fun _ _ _ h ↦ h : q ≤ q) = 𝟙 q.toDiagram from rfl]
    exact Local.isLocal_of_isIso _
  decorated := D.decorated
  bottom := D.zeroLift (Sub.homOfLE hpq) h₀
  forget := D.proj
  twist := D.pairMap D' f hf hfK ≫ D'.proj
  isLocal_forget := D.isLocal_proj
  isLocal_twist := D.isLocal_pairMap_proj D' f hf hfK hbij
  bottom_forget := D.zeroLift_proj _ _
  bottom_twist := by
    ext K L z
    exact Subtype.ext (hfix K L z)

end TangleGeneral.Higher.AllowedDiagram

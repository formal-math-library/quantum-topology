import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem

/-!
# Equality of centred collages

Two central systems on equal collages are equal if their functors, constraints and crossings are,
so two centred collages with equal collages are equal if these agree. The faces of the centred
collage of a composite are identified so with those of its three centred bimodule categories.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.heq_of_heq`: equality of central systems.
* `BraidedDualizability.BrTensModel.CentredCollage.ext_of_heq`: equality of centred collages.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A : Type (u + 1)} [Category.{u} A]
  [MonoidalCategory A] [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}

/-- Central systems on equal collages are equal if their functors, constraints and crossings
are. -/
theorem CentralSystem.heq_of_heq {B B' : Collage k Q} (h : B = B')
    {S : CentralSystem B A br} {S' : CentralSystem B' A br}
    (obj : ∀ q, HEq (S.obj q) (S'.obj q)) (hμ : ∀ q a a', HEq (S.μ q a a') (S'.μ q a a'))
    (hε : ∀ q, HEq (S.ε q) (S'.ε q))
    (cross : ∀ {p q : Q} (g : p ≤ q) (a : A) (X : B.Cell p q g) (X' : B'.Cell p q g),
      HEq X X' → HEq (S.cross g a X) (S'.cross g a X')) : HEq S S' := by
  subst h
  obtain ⟨o, _, m, e, _, _, _, _, _, c, _, _, _, _, _⟩ := S
  obtain ⟨o', _, m', e', _, _, _, _, _, c', _, _, _, _, _⟩ := S'
  obtain rfl : o = o' := funext fun q ↦ eq_of_heq (obj q)
  obtain rfl : m = m' := funext fun q ↦ funext fun a ↦ funext fun a' ↦ eq_of_heq (hμ q a a')
  obtain rfl : e = e' := funext fun q ↦ eq_of_heq (hε q)
  obtain rfl : @c = @c' := by
    funext p q g a X
    exact eq_of_heq (cross g a X X HEq.rfl)
  exact HEq.rfl

variable {A' : Type (u + 1)} [Category.{u} A'] [MonoidalCategory A'] [Preadditive A'] [Linear k A']
  [BraidedCategory A] [BraidedCategory A']

/-- Centred collages are equal if their collages and their two systems are. -/
theorem CentredCollage.ext_of_heq {M N : CentredCollage k Q A A'} (h : M.collage = N.collage)
    (left : HEq M.left N.left) (right : HEq M.right N.right) : M = N := by
  obtain ⟨B, S, T, _⟩ := M
  obtain ⟨B', S', T', _⟩ := N
  subst h
  cases left
  cases right
  rfl

end BraidedDualizability.BrTensModel

end

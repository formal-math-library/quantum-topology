import Canon.Other.Proofs.Lemmas.TQFT.Extended.WhiskerAlong
import Canon.Other.Proofs.TQFT.Extended.Corresponds

/-!
# Horizontal composites of corresponding 2-morphisms

Correspondence along relabellings is respected by horizontal composition: if the relabellings
match at the junction, composites of corresponding 2-morphisms correspond along the concatenated
relabellings.
-/

open Set CategoryTheory

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' Z Z' : BordismPoints ε}

namespace TwoCell.Corresponds

variable {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'} {A B : MooreBordism Y Z}
  {A' B' : MooreBordism Y' Z'} {φ : M.Relabelling M'} {ψ : N.Relabelling N'}
  {α : A.Relabelling A'} {β : B.Relabelling B'} {η : M ⟶ N} {θ : M' ⟶ N'} {x : A ⟶ B}
  {y : A' ⟶ B'}

/-- Composites with an identity on the right of corresponding 2-morphisms correspond. -/
theorem hcomp_id_right (h : Corresponds φ ψ η θ)
    (j : EqOn φ.target.toFun α.source.toFun Y.toSubmanifold.carrier)
    (j' : EqOn ψ.target.toFun α.source.toFun Y.toSubmanifold.carrier) :
    Corresponds (φ.hcomp α j) (ψ.hcomp α j') (TwoCell.hcomp η (𝟙 A))
      (TwoCell.hcomp θ (𝟙 A')) := by
  obtain ⟨S, T, rfl, rfl, hA⟩ := h
  obtain ⟨U, U', hU, hU', hUU⟩ := TwoBordism.exists_whiskerRight α hA j j'
  exact ⟨U, U', (TwoCell.hcomp_mk hU).symm, (TwoCell.hcomp_mk hU').symm, hUU⟩

/-- Composites with an identity on the left of corresponding 2-morphisms correspond. -/
theorem id_hcomp_left (h : Corresponds α β x y)
    (j : EqOn φ.target.toFun α.source.toFun Y.toSubmanifold.carrier)
    (j' : EqOn φ.target.toFun β.source.toFun Y.toSubmanifold.carrier) :
    Corresponds (φ.hcomp α j) (φ.hcomp β j') (TwoCell.hcomp (𝟙 M) x)
      (TwoCell.hcomp (𝟙 M') y) := by
  obtain ⟨S, T, rfl, rfl, hA⟩ := h
  obtain ⟨U, U', hU, hU', hUU⟩ := TwoBordism.exists_whiskerLeft φ hA j j'
  exact ⟨U, U', (TwoCell.hcomp_mk hU).symm, (TwoCell.hcomp_mk hU').symm, hUU⟩

/-- Horizontal composites of corresponding 2-morphisms correspond, if the relabellings of the
first two match those of the second two at the junction. -/
protected theorem hcomp (h : Corresponds φ ψ η θ) (h' : Corresponds α β x y)
    (j : EqOn φ.target.toFun α.source.toFun Y.toSubmanifold.carrier)
    (j' : EqOn ψ.target.toFun β.source.toFun Y.toSubmanifold.carrier)
    (j'' : EqOn ψ.target.toFun α.source.toFun Y.toSubmanifold.carrier) :
    Corresponds (φ.hcomp α j) (ψ.hcomp β j') (TwoCell.hcomp η x) (TwoCell.hcomp θ y) := by
  have e := ((h.hcomp_id_right (α := α) j j'').comp (h'.id_hcomp_left (φ := ψ) j'' j'))
  have key : ∀ {U V : BordismPoints ε} {W : BordismPoints ε} {P Q : MooreBordism U V}
      {P' Q' : MooreBordism V W} (a : P ⟶ Q) (b : P' ⟶ Q'),
      TwoCell.hcomp a b = (TwoCell.hcomp a (𝟙 P')).vcomp (TwoCell.hcomp (𝟙 Q) b) := fun a b => by
    rw [← TwoCell.hcomp_comp, Category.comp_id, Category.id_comp]
  rw [key η x, key θ y]
  exact e

end TwoCell.Corresponds

end Canon

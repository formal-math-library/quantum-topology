import Canon.QT.Bordism.Combinatorial

namespace Bordism.Combinatorial

open CategoryTheory

/-- A cobordism in normal form is connected: it has exactly one connected component in all.
Either no closed component, at least one boundary circle and all boundary circles on one
component (`rel x y` for all `x`, `y`); or no boundary circle and exactly one closed component.
See more: Kock, Frobenius algebras and 2D topological quantum field theories
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
def NormalForm.IsConnected {A B : Type} (F : NormalForm A B) : Prop :=
  (F.closed = 0 ∧ Nonempty (A ⊕ B) ∧ ∀ x y, F.part.rel x y = true) ∨
    (IsEmpty (A ⊕ B) ∧ ∃ g : ℕ, F.closed = {g})

/-- The family of connected bordisms of Kock's skeleton of `2Cob`: the morphisms with exactly one
component in all.
See more: Kock, notes, §1.3.5, p. 14 (quoted at `NormalForm.IsConnected`); §1.3.6, p. 14 (on the
connected bordisms).
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
def TwoCobSkel.IsConnectedBordism ⦃m n : TwoCobSkel⦄ (W : m ⟶ n) : Prop :=
  NormalForm.IsConnected (A := Fin m.circles) (B := Fin n.circles) W

/-- The family of connected bordisms of signed points with matchings: one arc and no circle, or
no arc and one circle (read on the thickening `OneCob.toNF`).
See more: no source is quoted for dimension 1.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
def OrientedPoints.IsConnectedBordism ⦃M N : OrientedPoints⦄ (f : M ⟶ N) : Prop :=
  NormalForm.IsConnected (OneCob.toNF f)

end Bordism.Combinatorial

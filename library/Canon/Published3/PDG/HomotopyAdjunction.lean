/-
The tensor-hom adjunction of a p-DG bimodule on homotopy categories.
-/
import Canon.Lemmas.CategoryTheory.QuotientAdjunction
import Canon.Published3.PDG.BimoduleHomotopy
import Canon.Published3.PDG.TensorHomAdjunction

/-!
# The tensor-hom adjunction on homotopy categories

The tensor functor and the hom functor of a p-DG `(A, B)`-bimodule are adjoint on the homotopy
categories of p-DG modules too.

## Main definitions

* `Published3.PDG.Bimodule.homotopyAdjunction X`: the adjunction.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG.Bimodule

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}

/-- The **tensor-hom adjunction on homotopy categories** of a p-DG `(A, B)`-bimodule `X`: the
homotopy classes of morphisms `X ⊗_B N → M` correspond to those of morphisms `N → HOM_A(X, M)`.

See more: qi-hopfological-algebra p.39
See more: khovanov-qi-approach-categorification-some p.21
Convention: the first source's module algebras over a Hopf algebra are here p-DG algebras. -/
def homotopyAdjunction (X : Bimodule A B) : X.homotopyTensor ⊣ X.homotopyHom :=
  X.adjunction.quotient (PDG.homotopic B) (PDG.homotopic A)
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (X.homotopic_tensorFunctor h))
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (X.homotopic_homFunctor h))

end Published3.PDG.Bimodule

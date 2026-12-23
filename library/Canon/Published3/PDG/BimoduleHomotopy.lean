/-
The functors of a p-DG bimodule on homotopy categories.
-/
import Canon.Lemmas.Links3.PDG.BimoduleHomotopy

/-!
# The functors of a p-DG bimodule on homotopy categories

The tensor functor and the hom functor of a p-DG `(A, B)`-bimodule `X` respect homotopies, so they
act on the homotopy categories of p-DG modules.

## Main definitions

* `Published3.PDG.Bimodule.homotopyTensor X`: the functor `X ⊗_B -` on homotopy categories.
* `Published3.PDG.Bimodule.homotopyHom X`: the functor `HOM_A(X, -)` on homotopy categories.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG.Bimodule

universe u

section Hom

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}

/-- The **hom functor on homotopy categories** of a p-DG `(A, B)`-bimodule `X`: it takes `M` to
`HOM_A(X, M)` and the homotopy class of a morphism `g` to that of the composition with `g`.

See more: qi-hopfological-algebra p.39
See more: khovanov-qi-approach-categorification-some p.21
See more: khovanov-qi-approach-categorification-some p.22
Convention: the first source's module algebras over a Hopf algebra are here p-DG algebras. -/
def homotopyHom (X : Bimodule A B) : PDG.HomotopyCategory A ⥤ PDG.HomotopyCategory B :=
  CategoryTheory.Quotient.lift _ (X.homFunctor ⋙ Quotient.functor (PDG.homotopic B))
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (X.homotopic_homFunctor h)

end Hom

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}

/-- The **tensor functor on homotopy categories** of a p-DG `(A, B)`-bimodule `X`: it takes `N` to
`X ⊗_B N` and the homotopy class of a morphism `g` to that of `x ⊗ n ↦ x ⊗ g n`.

See more: qi-hopfological-algebra p.39
See more: khovanov-qi-approach-categorification-some p.21
See more: khovanov-qi-approach-categorification-some p.22
Convention: the first source's module algebras over a Hopf algebra are here p-DG algebras. -/
def homotopyTensor (X : Bimodule A B) : PDG.HomotopyCategory B ⥤ PDG.HomotopyCategory A :=
  CategoryTheory.Quotient.lift _ (X.tensorFunctor ⋙ Quotient.functor (PDG.homotopic A))
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (X.homotopic_tensorFunctor h)

end Published3.PDG.Bimodule

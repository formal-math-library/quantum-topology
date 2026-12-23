import Canon.InfinityCat.FinPointed
import Canon.Lemmas.Links2.FundamentalGroupoid.Sigma
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Algebras over the operad of embeddings of discs

The operations of an algebra over an operad, for instance over the operad of embeddings of discs,
extend to the category of operators of the operad: a morphism from `m` to `n` gives a functor from
the `m`-th power of the algebra to its `n`-th power.

## Main definitions

* `Published2.EmbeddingCategory.value F m n`: the functors given by the morphisms from `m` to `n`.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace Published2.EmbeddingCategory

variable {X : (S : Type) → [TopologicalSpace S] → Type*}
  [∀ (S : Type) [TopologicalSpace S], TopologicalSpace (X S)]
  {A E : Type*} [Category* A] [Category* E]

/-- The component `j` of the functors given by the morphisms over one map `α` of pointed sets. -/
private def component (F : ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
      FundamentalGroupoid (X S) ⥤ (S → A) ⥤ E) {m n : FinPtd.{u}} (α : m ⟶ n) (j : Fin n.card) :
    FundamentalGroupoid (∀ j : Fin n.card, X {i : Fin m.card // α i = some j}) ⥤
      (Fin m.card → A) ⥤ E :=
  FundamentalGroupoid.map ⟨fun e => e j, continuous_apply j⟩ ⋙ F {i : Fin m.card // α i = some j} ⋙
    (Functor.whiskeringLeft _ _ _).obj (Pi.comap (fun _ => A) Subtype.val)

/-- The functors given by the morphisms over one map `α` of pointed sets. -/
private def valueOver (F : ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
      FundamentalGroupoid (X S) ⥤ (S → A) ⥤ E) {m n : FinPtd.{u}} (α : m ⟶ n) :
    FundamentalGroupoid (∀ j : Fin n.card, X {i : Fin m.card // α i = some j}) ⥤
      (Fin m.card → A) ⥤ (Fin n.card → E) where
  obj e := Functor.pi' fun j => (component F α j).obj e
  map γ := NatTrans.pi' fun j => (component F α j).map γ
  map_id e := by
    ext X j
    exact NatTrans.congr_app ((component F α j).map_id e) X
  map_comp γ δ := by
    ext X j
    exact NatTrans.congr_app ((component F α j).map_comp γ δ) X

/-- Let the functors `F S` be the operations of an algebra `A` over an operad, for instance over the
operad of embeddings of discs: for each finite set `S` a point of the space `X S` of operations with
one input for each element of `S` gives a functor from `Aˢ` to `A`, and a path of operations gives
an isomorphism of functors. A morphism from `{*, 1, …, m}` to `{*, 1, …, n}` in the category of
operators is a map `α` of pointed sets with, for every `j`, an operation whose inputs are the
elements that `α` sends to `j`. The extension of the operations `F S` sends it to the functor from
`Aᵐ` to `Aⁿ` whose component `j` is the value of the operation in `j` on the objects that are sent
to `j`.

See more: standard notion (May and Thomason, The uniqueness of infinite loop space machines: the functor on the category of operators that an algebra over an operad gives)
Convention: only the fundamental groupoids of the spaces of morphisms are used, as `A` is a category; the operations may have their values in another category `E`. -/
def value (F : ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
      FundamentalGroupoid (X S) ⥤ (S → A) ⥤ E) (m n : FinPtd.{u}) :
    FundamentalGroupoid (Σ α : m ⟶ n, ∀ j : Fin n.card, X {i : Fin m.card // α i = some j}) ⥤
      (Fin m.card → A) ⥤ (Fin n.card → E) :=
  FundamentalGroupoid.toSigma ⋙ Sigma.desc fun α => valueOver F α

end Published2.EmbeddingCategory

end

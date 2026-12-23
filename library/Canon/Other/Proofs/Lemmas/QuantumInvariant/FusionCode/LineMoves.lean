import Canon.Other.Proofs.Category.TensorList
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Words of moves on lines of objects

A move exchanges two neighbouring objects of a line and changes their labels; it is given by one
morphism for each pair of labels. A list of moves acts on the line, the first lowest. Crossings of
a braided category are moves that keep the labels; the crossings of an induced half-braiding
between given summands are moves that change the state of the strand on top.

## Main definitions

* `Canon.LineMove`: moves.
* `Canon.LineMove.top`, `Canon.LineMove.act`: the line above a list of moves and the morphism.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w}

/-- A move at two neighbouring places of a line. -/
structure LineMove (f : α → C) where
  /-- The first of the two places. -/
  pos : ℕ
  /-- The new label of the object that was at the first place. -/
  fromLeft : α → α
  /-- The new label of the object that was at the second place. -/
  fromRight : α → α
  /-- The morphism of the move. -/
  hom : ∀ a b, f a ⊗ f b ⟶ f (fromRight b) ⊗ f (fromLeft a)

namespace LineMove

variable {f : α → C}

/-- The line above an exchange that changes the labels. -/
def exchange (g h : α → α) : List α → ℕ → List α
  | a :: L, i + 1 => a :: exchange g h L i
  | a :: b :: L, 0 => h b :: g a :: L
  | L, _ => L

theorem exchange_split (g h : α → α) : ∀ (l r : List α) (a b : α),
    exchange g h (l ++ a :: b :: r) l.length = l ++ h b :: g a :: r
  | [], _, _, _ => rfl
  | x :: l, r, a, b => congrArg (x :: ·) (exchange_split g h l r a b)

/-- An exchange by morphisms given for each pair of labels, beside identities. -/
def exchangeHom (g h : α → α) (M : ∀ a b, f a ⊗ f b ⟶ f (h b) ⊗ f (g a)) :
    ∀ (L : List α) (i : ℕ), tensorList f L ⟶ tensorList f (exchange g h L i)
  | a :: L, i + 1 => f a ◁ exchangeHom g h M L i
  | a :: b :: L, 0 => (α_ (f a) (f b) (tensorList f L)).inv ≫ M a b ▷ tensorList f L ≫
      (α_ (f (h b)) (f (g a)) (tensorList f L)).hom
  | [], _ => 𝟙 _
  | [_], 0 => 𝟙 _

/-- The line above a list of moves. -/
def top : List α → List (LineMove f) → List α
  | L, [] => L
  | L, x :: v => top (exchange x.fromLeft x.fromRight L x.pos) v

/-- The action of a list of moves, the first lowest. -/
def act : ∀ (L : List α) (v : List (LineMove f)), tensorList f L ⟶ tensorList f (top L v)
  | _, [] => 𝟙 _
  | L, x :: v => exchangeHom x.fromLeft x.fromRight x.hom L x.pos ≫ act _ v

end LineMove

end Canon

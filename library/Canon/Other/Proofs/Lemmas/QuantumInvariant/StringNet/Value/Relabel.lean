import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Rotation

/-!
# Renaming half-edges

Renaming half-edges without changing their objects changes neither the padding of a morphism nor
the rotation of a vector.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {β : Type w'}
  {f : α → C} {f' : β → C} {g : α → β}

/-- The product of a renamed list. -/
theorem tensorList_relabel (h : ∀ a, f' (g a) = f a) :
    ∀ l : List α, tensorList f' (l.map g) = tensorList f l
  | [] => rfl
  | a :: l => congrArg₂ (· ⊗ ·) (h a) (tensorList_relabel h l)

/-- Rebracketing a renamed concatenation. -/
theorem tensorListAppendIso_relabel (h : ∀ a, f' (g a) = f a) :
    ∀ l m : List α, HEq (tensorListAppendIso f' (l.map g) (m.map g)).hom
      (tensorListAppendIso f l m).hom
  | [], m => by
    have : ∀ {X Y : C}, X = Y → HEq (λ_ X).inv (λ_ Y).inv := by rintro _ _ rfl; rfl
    exact this (tensorList_relabel h m)
  | a :: l, m => by
    have key : ∀ {A A' P P' Q Q' R R' : C} (_ : A = A') (_ : P = P') (_ : Q = Q') (_ : R = R')
        {p : P ⟶ Q ⊗ R} {p' : P' ⟶ Q' ⊗ R'}, HEq p p' →
        HEq (A ◁ p ≫ (α_ A Q R).inv) (A' ◁ p' ≫ (α_ A' Q' R').inv) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl _ _ h; rw [eq_of_heq h]
    exact key (h a) ((congrArg (tensorList f') List.map_append.symm).trans
      (tensorList_relabel h (l ++ m))) (tensorList_relabel h l) (tensorList_relabel h m)
      (tensorListAppendIso_relabel h l m)

/-- The inverse rebracketing of a renamed concatenation. -/
theorem tensorListAppendIso_inv_relabel (h : ∀ a, f' (g a) = f a) (l m : List α) :
    HEq (tensorListAppendIso f' (l.map g) (m.map g)).inv (tensorListAppendIso f l m).inv := by
  have key : ∀ {P P' Q Q' : C} (_ : P = P') (_ : Q = Q') {i : P ≅ Q} {i' : P' ≅ Q'},
      HEq i.hom i'.hom → HEq i.inv i'.inv := by
    rintro _ _ _ _ rfl rfl i i' h; rw [Iso.ext (eq_of_heq h)]
  exact key ((congrArg (tensorList f') List.map_append.symm).trans (tensorList_relabel h (l ++ m)))
    (congrArg₂ (· ⊗ ·) (tensorList_relabel h l) (tensorList_relabel h m))
    (tensorListAppendIso_relabel h l m)

end Canon

namespace Canon.StringNet

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {κ' : Type w'} {F : κ → C} {F' : κ' → C} {g : TangleEnd κ → TangleEnd κ'}

/-- The object of a renamed word. -/
theorem endsObject_relabel (h : ∀ a, endObject F' (g a) = endObject F a)
    (l : List (TangleEnd κ)) : endsObject F' (l.map g) = endsObject F l :=
  tensorList_relabel h l

/-- Padding a morphism between renamed words. -/
theorem padEnds_relabel (h : ∀ a, endObject F' (g a) = endObject F a)
    (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    {φ : endsObject F' (s.map g) ⟶ endsObject F' (t.map g)}
    {ψ : endsObject F s ⟶ endsObject F t} (hφ : HEq φ ψ) :
    HEq (padEnds F' (l.map g) (r.map g) φ) (padEnds F l r ψ) := by
  have key : ∀ {L L' P P' Q Q' R R' X X' Y Y' Z Z' W W' : C} (_ : L = L') (_ : P = P')
      (_ : Q = Q') (_ : R = R') (_ : X = X') (_ : Y = Y') (_ : Z = Z') (_ : W = W')
      {a : P ⟶ L ⊗ Q} {a' : P' ⟶ L' ⊗ Q'} {b : Q ⟶ X ⊗ R} {b' : Q' ⟶ X' ⊗ R'}
      {p : X ⟶ Y} {p' : X' ⟶ Y'} {c : Y ⊗ R ⟶ Z} {c' : Y' ⊗ R' ⟶ Z'}
      {d : L ⊗ Z ⟶ W} {d' : L' ⊗ Z' ⟶ W'},
      HEq a a' → HEq b b' → HEq p p' → HEq c c' → HEq d d' →
      HEq (a ≫ L ◁ (b ≫ p ▷ R ≫ c) ≫ d) (a' ≫ L' ◁ (b' ≫ p' ▷ R' ≫ c') ≫ d') := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
    rintro _ _ _ _ _ _ _ _ _ _ ha hb hp hc hd
    rw [eq_of_heq ha, eq_of_heq hb, eq_of_heq hp, eq_of_heq hc, eq_of_heq hd]
  refine key (tensorList_relabel h l) ?_ ?_ (tensorList_relabel h r) (tensorList_relabel h s)
    (tensorList_relabel h t) ?_ ?_ ?_ ?_ hφ ?_ ?_
  all_goals first
    | (rw [← List.map_append, ← List.map_append]; exact tensorList_relabel h _)
    | (rw [← List.map_append]; exact tensorList_relabel h _)
    | (rw [← List.map_append]; exact tensorListAppendIso_relabel h _ _)
    | (rw [← List.map_append]; exact tensorListAppendIso_inv_relabel h _ _)
    | exact tensorListAppendIso_relabel h _ _
    | exact tensorListAppendIso_inv_relabel h _ _

/-- A block with its half-edges renamed. -/
def Block.relabel (h : ∀ a, endObject F' (g a) = endObject F a) (B : Block F) : Block F' :=
  ⟨B.word.map g, B.vector ≫ eqToHom (endsObject_relabel h B.word).symm⟩

end Canon.StringNet

import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Category.TensorList
import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron

/-!
# The map of a prism in the Turaev–Viro state sum

In the product cell decomposition of a cylinder `Σ × [0, 1]` every 3-cell is a prism over a
polygon. Read as a map from the states of the bottom to the states of the top, the prism moves a
strand around the coupon of the polygon: the strand carries the colours of the vertical edges and
crosses the colour of each side through a state of the rectangle over that side. An embedded disc
coloured by an object of the Drinfeld centre adds one more strand, which is crossed by the
half-braiding.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.TuraevViro

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The identity between members of a family with equal labels, and zero between members with
different labels. -/
def labelHom {ι : Type*} [DecidableEq ι] (J : ι → C) (i j : ι) : J i ⟶ J j :=
  if h : i = j then eqToHom (congrArg J h) else 0

/-- A state `a ⊗ X' ⟶ X ⊗ b` of a rectangle turned around, so that the strand crosses the side
from the other end: the sides are bent down by `η` and `ε`. -/
def turnCrossing {a b X X' : C} (ψ : a ⊗ X' ⟶ X ⊗ b) :
    (Xᘁ : C) ⊗ a ⟶ b ⊗ (X'ᘁ : C) :=
  (Xᘁ : C) ◁ ((ρ_ a).inv ≫ a ◁ η_ X' (X'ᘁ : C) ≫ (α_ a X' (X'ᘁ : C)).inv ≫
    ψ ▷ (X'ᘁ : C) ≫ (α_ X b (X'ᘁ : C)).hom) ≫
    (α_ (Xᘁ : C) X (b ⊗ (X'ᘁ : C))).inv ≫ ε_ X (Xᘁ : C) ▷ (b ⊗ (X'ᘁ : C)) ≫ (λ_ _).hom

section Sides

variable {ι : Type*} [DecidableEq ι] (J : ι → C) {β : Type*} (init fin : β → ι)

/-- The label carried by the strand when it leaves a list of sides at its first end. -/
def headLabel (i : ι) : List β → ι
  | [] => i
  | d :: _ => init d

/-- The strand crossing a list of sides, from the last to the first, given its crossing of each
side; where two sides meet the labels must agree. -/
def crossSides (obj obj' : β → C) (g : ∀ d, obj d ⊗ J (fin d) ⟶ J (init d) ⊗ obj' d) (i : ι) :
    ∀ L : List β, tensorList obj L ⊗ J i ⟶ J (headLabel init i L) ⊗ tensorList obj' L
  | [] => (λ_ (J i)).hom ≫ (ρ_ (J i)).inv
  | d :: L => (α_ (obj d) (tensorList obj L) (J i)).hom ≫
      obj d ◁ (crossSides obj obj' g i L ≫
        labelHom J (headLabel init i L) (fin d) ▷ tensorList obj' L) ≫
      (α_ _ _ _).inv ≫ g d ▷ tensorList obj' L ≫ (α_ _ _ _).hom

end Sides

/-- An optional strand of the Drinfeld centre placed to the left of an object. -/
def withTube : Option (DrinfeldCenter C) → C → C
  | none, T => T
  | some Y, T => Y.1 ⊗ T

/-- A crossing extended past an optional strand of the Drinfeld centre by its half-braiding. -/
def crossTube : ∀ (o : Option (DrinfeldCenter C)) {T T' a b : C},
    (T ⊗ a ⟶ b ⊗ T') → (withTube o T ⊗ a ⟶ b ⊗ withTube o T')
  | none, _, _, _, _, g => g
  | some Y, _, T', a, b, g => (α_ Y.1 _ a).hom ≫ Y.1 ◁ g ≫ (α_ Y.1 b T').inv ≫
      (Y.2.β b).hom ▷ T' ≫ (α_ b Y.1 T').hom

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategory C]

/-- The loop closed around a vector: create a pair, let the strand cross and evaluate it. It sends
`φ : 𝟙 ⟶ T` to a morphism `𝟙 ⟶ T'`, linearly. -/
def closeLoop (a : C) {T T' : C} (g : T ⊗ a ⟶ a ⊗ T') : (𝟙_ C ⟶ T) →ₗ[k] (𝟙_ C ⟶ T') where
  toFun φ := η_ (aᘁ : C) (aᘁ)ᘁ ≫ (aᘁ : C) ◁ ((PivotalCategory.pivotalIso a).inv ≫
      (λ_ a).inv ≫ φ ▷ a ≫ g) ≫ (α_ (aᘁ : C) a T').inv ≫ ε_ a (aᘁ : C) ▷ T' ≫ (λ_ T').hom
  map_add' φ ψ := by
    simp [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r φ := by simp

end Canon.TuraevViro

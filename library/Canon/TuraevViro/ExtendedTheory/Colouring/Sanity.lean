import Canon.Lemmas.Supplements.TuraevViro.DiscreteCentre
import Canon.TuraevViro.Extended.DiscClosure.Sanity
import Canon.TuraevViro.Extended.Projector
import Canon.TuraevViro.ExtendedTheory.Colouring
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the colourings of extended surfaces

* By a group with only identities, a surface has as many colourings as the centre of the group
  has elements, to the power of the number of discs: each disc has a colour of its own, the
  triangles have none, and the colours are objects of the centre, not of the category.
* A surface without discs has one colouring.
* The two discs of the closed annulus have independent colours.
* In the state space a colouring colours the 2-cells that are discs.
-/

namespace TuraevViro.ColouringSanity

open CategoryTheory TensorCat DiscClosureSanity

universe v u

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n}

/-- By a finite group without further morphisms a surface with `m` discs has `|Z(G)| ^ m`
colourings, for the centre `Z(G)` of the group. -/
theorem card_colouring (S : DiscClosure K P v) [Finite ι] (G : Type u) [Group G] [Finite G] :
    Nat.card (colouring S (Discrete G)) = Nat.card (Subgroup.center G) ^ Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [Nat.card_pi, Finset.prod_const, Nat.card_congr (Supplements.drinfeldCenterDiscrete G),
    Finset.card_univ, Nat.card_eq_fintype_card (α := ι)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A surface without discs has exactly one colouring. -/
theorem existsUnique_colouring (S : DiscClosure K P v) [IsEmpty ι] :
    ∃! _Y : colouring S C, True :=
  ⟨isEmptyElim, trivial, fun _ _ => Subsingleton.elim _ _⟩

/-- The two discs that close the annulus take any two colours. -/
theorem exists_colouring_closedPrism (X Y : DrinfeldCenter C) :
    ∃ Z : colouring closedPrism C, Z 0 = X ∧ Z 1 = Y :=
  ⟨![X, Y], rfl, rfl⟩

/-- In the state space the disc of the closed triangle has its colour and the triangle none. -/
theorem colours_closedTriangle (Y : colouring closedTriangle C) :
    closedTriangle.colours (fun j => (Y j : Center C)) (Sum.inl face012) = none ∧
      closedTriangle.colours (fun j => (Y j : Center C)) (Sum.inr 0) = some (Y 0) :=
  ⟨rfl, rfl⟩

end TuraevViro.ColouringSanity

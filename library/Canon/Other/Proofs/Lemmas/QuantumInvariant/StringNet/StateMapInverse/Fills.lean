import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Rotation

/-!
# Collections that fill a block

A collection of blocks fills a block when it may stand in its place in every collection that has a
value. Contractions inside the collection, rotations and substitution preserve this.

## Main definitions

* `Canon.StringNet.Block.Fills`: the collection may replace the block.

## Main results

* `Canon.StringNet.Block.Fills.trans`: blocks of a filling collection may be filled in turn.
* `Canon.StringNet.Block.Fills.of_step`: a collection fills what it contracts to.
* `Canon.StringNet.Block.Evaluates.append`: values of two collections multiply.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

/-- Blocks added behind do not disturb a contraction. -/
theorem Step.append_right {S T : List (Block F)} (h : Step S T) (A : List (Block F)) :
    Step (S ++ A) (T ++ A) := by
  cases h with
  | close u a φ S => exact .close u a φ (S ++ A)
  | join u a w φ ψ S => exact .join u a w φ ψ (S ++ A)

/-- The values of two collections multiply. -/
theorem Evaluates.append {S T : List (Block F)} {z z' : End (𝟙_ C)} (h : Evaluates S z)
    (h' : Evaluates T z') : Evaluates (S ++ T) (z * z') := by
  induction h with
  | scalar zs =>
    induction h' with
    | scalar zs' =>
      have h := Evaluates.scalar (F := F) (zs ++ zs')
      erw [List.map_append, List.prod_append] at h
      exact h
    | step hs _ ih =>
      refine .similar (.of_perm List.perm_append_comm) (.step (hs.append_right _) ?_)
      exact .similar (.of_perm List.perm_append_comm) ih
    | similar hs _ ih => exact .similar (Similar.append (.refl _) hs) ih
  | step hs _ ih => exact .step (hs.append_right T) ih
  | similar hs _ ih => exact .similar (Similar.append hs (.refl T)) ih

/-- The collection `T` may stand in the place of the block `B` in every collection with a
value. -/
def Fills (T : List (Block F)) (B : Block F) : Prop :=
  ∀ A z, Evaluates (A ++ [B]) z → Evaluates (A ++ T) z

namespace Fills

variable {S S' T T' : List (Block F)} {B B' : Block F}

/-- A block fills itself. -/
theorem refl (B : Block F) : Fills [B] B := fun _ _ h => h

/-- Order and rotation inside a filling collection do not matter. -/
theorem of_similar (hs : Similar T T') (h : Fills T' B) : Fills T B := fun A z hz =>
  .similar (Similar.append (.refl A) hs) (h A z hz)

/-- A collection fills what a collection obtained from it by one contraction fills. -/
theorem of_step (hs : Step T T') (h : Fills T' B) : Fills T B := fun A z hz =>
  .similar (.of_perm List.perm_append_comm) (.step (hs.append_right A)
    (.similar (.of_perm List.perm_append_comm) (h A z hz)))

/-- The filled block may be rotated. -/
theorem rotate (hr : IsRotation B B') (h : Fills T B) : Fills T B' := fun A z hz =>
  h A z (.similar (Similar.append (.refl A) (Similar.of_isRotation hr [])) hz)

/-- A block of a filling collection may be replaced by a collection that fills it. -/
theorem trans (h : Fills T B) (h' : Fills (S ++ B :: S') B') : Fills (S ++ T ++ S') B' := by
  intro A z hz
  have hp : (A ++ (S ++ T ++ S')).Perm (A ++ S ++ S' ++ T) := by
    simp only [List.append_assoc]
    exact ((List.perm_append_comm (l₁ := T) (l₂ := S')).append_left S).append_left A
  refine .similar (.of_perm hp) (h (A ++ S ++ S') z (.similar (.of_perm ?_) (h' A z hz)))
  simp only [List.append_assoc]
  exact ((List.perm_middle (a := B) (l₁ := S') (l₂ := [])).trans (by simp)).append_left S
      |>.append_left A

end Fills

end Canon.StringNet.Block

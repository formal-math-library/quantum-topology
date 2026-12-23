import Canon.Other.Proofs.Lemmas.Category.Pivotal.RotationList
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.SlicedNet
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Blocks of half-edges and their contractions

A block is a cyclic word of half-edges with a vector in the morphisms from the unit to the product
of their objects. Two contractions are allowed: an edge between two blocks joins them, and an edge
between two neighbours of one block is closed. A collection of blocks evaluates to a scalar when
contractions lead from it to empty blocks with that product.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} (F : κ → C)

/-- A word of half-edges with a vector. -/
structure Block where
  /-- The half-edges, in anticlockwise order. -/
  word : List (TangleEnd κ)
  /-- The vector. -/
  vector : 𝟙_ C ⟶ endsObject F word

/-- The turn that closes a half-edge with the opposite one to its right. -/
def capEnd [PivotalCategory C] (a : TangleEnd κ) :
    endsObject F [a, a.flip] ⟶ 𝟙_ C :=
  match a with
  | (e, true) => SlicedNet.deathMap (F e, true)
  | (e, false) => SlicedNet.deathMap (F e, false)

namespace Block

variable {F}

/-- Blocks with equal words and vectors are equal. -/
theorem ext' {B B' : Block F} (hw : B.word = B'.word) (hv : HEq B.vector B'.vector) : B = B' := by
  cases B; cases B'; cases hw; cases hv; rfl

/-- The vector changed by a morphism on a segment of the word. -/
def apply (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))) (g : endsObject F s ⟶ endsObject F t) : Block F :=
  ⟨l ++ (t ++ r), φ ≫ padEnds F l r g⟩

variable [PivotalCategory C]

/-- An edge leaving for a block, bent through it: from the half-edge to the rest of that block. -/
def bend (a : TangleEnd κ) (w : List (TangleEnd κ))
    (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w)) : endsObject F [a] ⟶ endsObject F w :=
  padEnds F [a] [] (s := []) (t := a.flip :: w) ψ ≫
    eqToHom (congrArg (endsObject F)
        (by simp : [a] ++ (a.flip :: w ++ []) = [] ++ ([a, a.flip] ++ w))) ≫
      padEnds F [] w (s := [a, a.flip]) (t := []) (capEnd F a)

/-- An edge leaving for a block in which it is last, bent through it from the other side. -/
def bendLast (a : TangleEnd κ) (w : List (TangleEnd κ))
    (ψ : 𝟙_ C ⟶ endsObject F (w ++ [a])) : endsObject F [a.flip] ⟶ endsObject F w :=
  padEnds F [] [a.flip] (s := []) (t := w ++ [a]) ψ ≫
    eqToHom (congrArg (endsObject F)
      (by simp : [] ++ (w ++ [a] ++ [a.flip]) = w ++ ([a, a.flip] ++ []))) ≫
      padEnds F w [] (s := [a, a.flip]) (t := []) (capEnd F a) ≫
        eqToHom (congrArg (endsObject F) (by simp : w ++ ([] ++ []) = w))

/-- Two blocks give the same cyclic word and vector. -/
inductive IsRotation : Block F → Block F → Prop
  | rotate (l m : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F (l ++ m)) :
      IsRotation ⟨l ++ m, φ⟩ ⟨m ++ l, rotateBlock (endObject F) l m φ⟩

/-- Two collections of blocks agree up to order and rotation. -/
def Similar (S T : List (Block F)) : Prop :=
  ∃ U, List.Forall₂ IsRotation S U ∧ U.Perm T

/-- One contraction: a pair of neighbours is closed, or two blocks are joined along an edge. -/
inductive Step : List (Block F) → List (Block F) → Prop
  | close (u : List (TangleEnd κ)) (a : TangleEnd κ)
      (φ : 𝟙_ C ⟶ endsObject F (u ++ ([a, a.flip] ++ []))) (S : List (Block F)) :
      Step (⟨_, φ⟩ :: S) (apply u [] (t := []) φ (capEnd F a) :: S)
  | join (u : List (TangleEnd κ)) (a : TangleEnd κ) (w : List (TangleEnd κ))
      (φ : 𝟙_ C ⟶ endsObject F (u ++ ([a] ++ []))) (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w))
      (S : List (Block F)) :
      Step (⟨_, φ⟩ :: ⟨_, ψ⟩ :: S) (apply u [] φ (bend a w ψ) :: S)

/-- A collection of blocks contracts to a scalar. -/
inductive Evaluates : List (Block F) → End (𝟙_ C) → Prop
  | scalar (zs : List (End (𝟙_ C))) :
      Evaluates (zs.map fun z => ⟨[], z⟩) zs.prod
  | step {S T : List (Block F)} {z : End (𝟙_ C)} :
      Step S T → Evaluates T z → Evaluates S z
  | similar {S T : List (Block F)} {z : End (𝟙_ C)} :
      Similar S T → Evaluates T z → Evaluates S z

end Block

end Canon.StringNet

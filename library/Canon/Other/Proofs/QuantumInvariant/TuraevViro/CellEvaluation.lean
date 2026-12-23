import Canon.Other.Proofs.QuantumInvariant.StringNet.SlicedNet
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Invariants

/-!
# The value of a 3-cell of a Turaev–Viro state sum

The boundary of a 3-cell is a sphere glued from polygons. A flattening of it lays the dual graph
in the plane: the polygons are put into a word of free sides one by one, each starting at any of
its sides, and two neighbouring sides on one edge with opposite directions are glued, until no
side is free. Only spheres, or disjoint unions of them, can be flattened. States of the polygons
then give a number, the value of the dual graph coloured by them.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.TuraevViro

universe w v u t s

variable {κ : Type t} {O : Type s}

/-- A flattening to the plane of a graph on the sphere: a tangle diagram without crossings, cut
into slices, whose coupons have the ends `word o`, such as the dual graph of polygons with the sides
`word o`, with the free ends so far. It is empty, or a diagram into which a coupon is put with its
end number `n` first, or one in which two neighbouring free ends of one edge are joined.


-/
inductive SphereFlattening (word : O → List (TangleEnd κ)) : List (TangleEnd κ) → Type (max s t)
  /-- Nothing is laid down. -/
  | empty : SphereFlattening word []
  /-- A polygon is put between the free sides `l` and `r`. -/
  | polygon (l r : List (TangleEnd κ)) (N : SphereFlattening word (l ++ r)) (o : O) (n : ℕ) :
      SphereFlattening word (l ++ ((word o).rotate n ++ r))
  /-- Two neighbouring free sides on one edge are glued. -/
  | glue (l r : List (TangleEnd κ)) (a : TangleEnd κ)
      (N : SphereFlattening word (l ++ ([a, a.flip] ++ r))) : SphereFlattening word (l ++ r)

namespace SphereFlattening

variable {word : O → List (TangleEnd κ)}

/-- The polygons of a flattening, as often as they are used. -/
def polygons : ∀ {L : List (TangleEnd κ)}, SphereFlattening word L → List O
  | _, .empty => []
  | _, .polygon _ _ N o _ => o :: N.polygons
  | _, .glue _ _ _ N => N.polygons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] (F : κ → C)

/-- The value of a flattening at states of the polygons: the states turned to their first sides,
with one evaluation for each glued pair, read downwards with identities on both sides. -/
def value (x : ∀ o, 𝟙_ C ⟶ endsObject F (word o)) :
    ∀ {L : List (TangleEnd κ)}, SphereFlattening word L → (𝟙_ C ⟶ endsObject F L)
  | _, .empty => 𝟙 (𝟙_ C)
  | _, .polygon l r N o n =>
    N.value x ≫ padEnds F l r (s := []) (t := (word o).rotate n)
      (rotateStates F n (word o) (x o))
  | _, .glue l r a N =>
    N.value x ≫ padEnds F l r (s := [a, a.flip]) (t := [])
      (StringNet.SlicedNet.deathMap (F a.1, a.2))

variable [Preadditive C] (k : Type w) [Field k] [Linear k C] [HasScalarEnd_o k (𝟙_ C)]

/-- The number of a closed flattening at states of its polygons: the evaluation on the sphere of
the dual graph coloured by them.


-/
def number (x : ∀ o, 𝟙_ C ⟶ endsObject F (word o)) (N : SphereFlattening word []) : k :=
  endScalar k (X := 𝟙_ C) (N.value F x)

end SphereFlattening

end Canon.TuraevViro

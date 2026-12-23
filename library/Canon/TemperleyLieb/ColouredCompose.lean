/-
Stacking of Temperley–Lieb diagrams whose strings carry colours: the closed loops that appear
when two such diagrams are stacked carry colours too, and they are counted colour by colour.
-/
import Canon.TemperleyLieb.ShadedCompose

namespace TemperleyLiebB

variable {ι : Type*} {l m n p : ℕ}

/-- The colouring of the boundary points of a strip given by a colouring `col` of the places of
an edge: the point at the place `t` of either edge, counted from the left from `0`, has the
colour `col t`. -/
def boundaryColour (col : ℕ → ι) : Fin m ⊕ Fin n → ι :=
  Sum.elim (fun i => col i) (fun j => col j)

/-- A diagram respects a colouring of the places when each of its strings joins two points of
one colour. -/
def Diagram.IsColoured (col : ℕ → ι) (a : Diagram m n) : Prop :=
  ∀ x, boundaryColour col (a.1 x) = boundaryColour col x

instance Diagram.decidableIsColoured [DecidableEq ι] (col : ℕ → ι) (a : Diagram m n) :
    Decidable (a.IsColoured col) := by
  unfold Diagram.IsColoured
  infer_instance

/-- The number of those closed loops, among the loops that appear when the pairing `τ` is
stacked on top of the pairing `σ`, that close at a marked middle point. The middle points are
joined in turn from the left, as in `stack`; a loop appears when the last of its middle points
is joined, and it is counted when `κ` marks that point. -/
def markedLoops (κ : Fin m → Bool) (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m)
    (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) : ℕ :=
  (((List.finRange m).map fun j : Fin m =>
      ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)), κ j)).foldl shadedJoinStep
    (Sum.map σ τ, 0, 0)).2.1

/-- The number of closed loops of the colour `i` that appear when `b` is stacked on top of `a`.
When the two diagrams respect the colouring, all the middle points on a closed loop have one
colour, the colour of the loop; the loop is counted by the colour of the last of its middle
points to be joined. -/
def Diagram.colouredLoops [DecidableEq ι] (col : ℕ → ι) (i : ι) (a : Diagram l m)
    (b : Diagram m p) : ℕ :=
  markedLoops (fun j => decide (col j = i)) a.1 b.1

end TemperleyLiebB

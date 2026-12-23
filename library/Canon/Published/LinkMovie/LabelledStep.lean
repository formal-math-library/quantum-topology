/-
The elementary steps of a movie of oriented link diagrams with labelled components.
-/
import Canon.Published.LinkDiagram.Labelled

/-!
# Steps of a movie of labelled link diagrams

A link cobordism can be shown as a movie, a finite sequence of oriented link diagrams in which every
diagram arises from the one before by an elementary cobordism. When the components of the diagrams
carry labels, one can follow them through the movie: Reidemeister moves keep the labels, a circle is
born with a new label or dies with its label, and a saddle merges two components or splits one.

## Main definitions

* `Published.LinkMovie.StepKind ι`: the kinds of the steps, with the labels that they involve.
* `Published.LinkMovie.IsStep k X Y`: the labelled diagram `Y` arises from the labelled diagram `X`
  by a step of the kind `k`.
-/

namespace Published.LinkMovie

open Published.LinkDiagram Diagram

variable {ι : Type*}

/-- The **kinds of the steps** of a movie of link diagrams whose components carry labels from `ι`:
Reidemeister moves, the birth and the death of a circle, and a saddle, which merges two components
or splits one. The labels of the components that are born, die, merge or arise are part of the kind.

See more: rasmussen-slice-genus p.9
See more: rasmussen-slice-genus p.11
Original citation: Carter, Saito, Knotted Surfaces and Their Diagrams.
See more: standard notion (Jacobsson, An invariant of link cobordisms from Khovanov homology,
arXiv:math/0206303, §3.1, Definitions 7 and 8; Borodzik, Dai, Mallick and Stoffregen, Reidemeister
and movie moves for involutive links, arXiv:2604.26369, Definition 8.30)
Convention: the saddle of the source, an added 1-handle, is two kinds here, as it can merge or split; the source does not label the components. -/
inductive StepKind (ι : Type*)
  /-- Reidemeister moves. -/
  | moves
  /-- A circle with the label `i` is born. -/
  | birth (i : ι)
  /-- A circle with the label `i` dies. -/
  | death (i : ι)
  /-- The components `i` and `j` merge into one component with the label `i`. -/
  | merge (i j : ι)
  /-- The component `i` splits into two components with the labels `i` and `j`. -/
  | split (i j : ι)

/-- The labels of the components of a labelled diagram that have no crossings. -/
def circleLabels (X : Labelled ι) : Set ι :=
  Set.range fun l => X.label (X.code.loopComponent l)

/-- The labelled diagram `Y` is the labelled diagram `X` with other arcs and other labels. Up to a
relabelling of the code, `Y` has the crossings of `X`, passed in the same directions, and its arcs
are given by `edge`. A strand at a crossing with the label `l` in `X` has the label `f l` in `Y`, and
the components of `Y` without crossings have the labels in `S`. -/
def Redraws (X Y : Labelled ι) (edge : X.code.Dart → X.code.Dart) (f : ι → ι) (S : Set ι) : Prop :=
  circleLabels Y = S ∧ ∃ (e : X.code.Crossing ≃ Y.code.Crossing) (r : X.code.Crossing → ZMod 4),
    ∀ c i, Y.code.edge (e c, i + r c) = (e (edge (c, i)).1, (edge (c, i)).2 + r (edge (c, i)).1) ∧
      Y.code.isOver (e c, i + r c) = X.code.isOver (c, i) ∧
      Y.orientation.out (e c, i + r c) = X.orientation.out (c, i) ∧
      Y.label (Y.code.componentOf (e c, i + r c)) = f (X.label (X.code.componentOf (c, i)))

/-- The labelled diagram `Y` is the labelled diagram `X` with one more component, a circle without
crossings that has the new label `i`. -/
def IsBirth (i : ι) (X Y : Labelled ι) : Prop :=
  i ∉ Set.range X.label ∧ Redraws X Y X.code.edge id (insert i (circleLabels X))

open Classical in
/-- The labelled diagram `Y` is the labelled diagram `X` with the two components `i` and `j` merged
into one component with the label `i`. Either an arc of `i` and an arc of `j` are cut, and their ends
are joined crosswise (`Diagram.detach`); or one of the two components, `k`, is a circle without
crossings, which disappears in the other one. -/
def IsMerge (i j : ι) (X Y : Labelled ι) : Prop :=
  i ≠ j ∧ i ∈ Set.range X.label ∧ j ∈ Set.range X.label ∧
    ((∃ a b, X.label (X.code.componentOf a) = i ∧ X.label (X.code.componentOf b) = j ∧
        Redraws X Y (detach X.code.edge a b) (Function.update id j i) (circleLabels X)) ∨
      ∃ k ∈ circleLabels X, (k = i ∨ k = j) ∧ Redraws X Y X.code.edge (Function.update id j i)
        (Function.update id j i '' (circleLabels X \ {k})))

/-- The labelled oriented link diagram `Y` arises from the labelled oriented link diagram `X` by an
**elementary step** of the given kind: by a sequence of Reidemeister moves, by the birth or the death
of a circle, or by a saddle that merges two components or splits one.

See more: rasmussen-slice-genus p.9
See more: rasmussen-slice-genus p.10
See more: rasmussen-slice-genus p.11
Original citation: Carter, Saito, Knotted Surfaces and Their Diagrams.
See more: standard notion (Jacobsson, An invariant of link cobordisms from Khovanov homology,
arXiv:math/0206303, §3.1, Definitions 7 and 8; Borodzik, Dai, Mallick and Stoffregen, Reidemeister
and movie moves for involutive links, arXiv:2604.26369, Definition 8.30)
Convention: Reidemeister moves in a row form one step; components carry labels, which the source does not use; codes record neither the place of the separate pieces of a diagram nor, in effect, the direction of a component without crossings, so these may change in a step. -/
def IsStep : StepKind ι → Labelled ι → Labelled ι → Prop
  | .moves, X, Y => X.ReidemeisterEquivalent Y
  | .birth i, X, Y => IsBirth i X Y
  | .death i, X, Y => IsBirth i Y X
  | .merge i j, X, Y => IsMerge i j X Y
  | .split i j, X, Y => IsMerge i j Y X

end Published.LinkMovie

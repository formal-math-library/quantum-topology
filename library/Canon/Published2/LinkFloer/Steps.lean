/-
Steps between Heegaard diagrams of one link: Heegaard moves and stabilisations near a basepoint.
-/
import Canon.Published2.LinkFloer.Moves
import Canon.Published2.LinkFloer.Stabilisation

/-!
# Steps between diagrams of a link

A link has Heegaard diagrams with different numbers of basepoints.  Heegaard moves keep this number,
and a stabilisation near a basepoint raises it by one.  To compare the complexes of the diagrams one
also has to know which basepoints lie on which component of the link.  So in this file the
pairs of basepoints `w i`, `z i` carry labels, for example the components of the link.

## Main definitions

* `Published2.LinkFloer.LinkDiagram.IsBasepointStabilisationAt D D' i`: the diagram `D'` is the
  stabilisation of `D` near the basepoint `z i`.
* `Published2.LinkFloer.IsStep`: one move or stabilisation that respects the labels.
* `Published2.LinkFloer.LeadsTo`: a finite sequence of such steps.
* `Published2.LinkFloer.IsAdmissibleStep`: a step to an admissible diagram.
-/

namespace Published2.LinkFloer

/-- The diagram `D'` of a link is the *stabilisation of `D` near the basepoint* `z i`: up to a
diffeomorphism that keeps the numbers of the basepoints it is `D` with a small pair of circles that
splits this basepoint.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; zemke-link-cobordisms-functoriality p.20
Convention: the new pair of basepoints has the first number, and `z i` is replaced by the other new point. -/
def LinkDiagram.IsBasepointStabilisationAt (D D' : LinkDiagram) (i : Fin D.k) : Prop :=
  ∃ (P : FreeStabilisation.NewPair D.toPointedDiagram) (x y : D.Surface)
    (h : SplitsBasepoint D i P x y), h.diagram.AreDiffeomorphic D'

/-- *One step* between diagrams of a link with labelled pairs of basepoints, from `p` to `q`: a
Heegaard move that keeps the labels, or a stabilisation near a basepoint, whose new pair of
basepoints gets the label of the pair that it splits.  The label of the pair `w i`, `z i` names the
component of the link on which the two points lie.

See more: manolescu-ozsvath-sarkar-combinatorial p.10 ; manolescu-ozsvath-sarkar-combinatorial p.13
Convention: the pairs are numbered through and labelled by elements of any set, where the source writes the component into the index `(i, j)` of a basepoint. -/
def IsStep {κ : Type*} (p q : Σ D : LinkDiagram, Fin D.k → κ) : Prop :=
  (p.1.IsMove q.1 ∧ ∃ h : p.1.k = q.1.k, ∀ i, q.2 (Fin.cast h i) = p.2 i) ∨
    ∃ (i : Fin p.1.k) (h : p.1.k + 1 = q.1.k), p.1.IsBasepointStabilisationAt q.1 i ∧
      ∀ j, q.2 (Fin.cast h j) = Matrix.vecCons (p.2 i) p.2 j

/-- The labelled diagram `p` of a link *leads to* `q`: a finite sequence of Heegaard moves and of
stabilisations near basepoints leads from `p` to `q`, and keeps the labels.

See more: manolescu-ozsvath-sarkar-combinatorial p.10 ; manolescu-ozsvath-sarkar-combinatorial p.13
Convention: Heegaard moves can be undone, but the number of basepoints never becomes smaller. -/
def LeadsTo {κ : Type*} (p q : Σ D : LinkDiagram, Fin D.k → κ) : Prop :=
  Relation.ReflTransGen IsStep p q

/-- An *admissible step* between labelled diagrams of a link: a step to an admissible diagram.  In a
sequence of such steps that starts at an admissible diagram all diagrams are admissible.

See more: manolescu-ozsvath-sarkar-combinatorial p.14 -/
def IsAdmissibleStep {κ : Type*} (p q : Σ D : LinkDiagram, Fin D.k → κ) : Prop :=
  IsStep p q ∧ q.1.IsAdmissible

end Published2.LinkFloer

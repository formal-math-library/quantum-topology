import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Polynomials
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Marked tangle diagrams and the rows of their factorizations

A marked diagram has marks on its edges, at least one on each edge between crossings, and some on
its free circles; its boundary points count as marks. Each arc between consecutive marks gives a
row of a Koszul factorization and each crossing two, which depend on its resolution.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {b : ℕ} (D : VirtualTangleDiagram b)

/-- An edge leaves at this place: a slot out of which a strand runs or an inward boundary point. -/
def isSource : (Fin D.numCrossings × Fin 4) ⊕ Fin b → Bool :=
  Sum.elim (fun y => ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2) D.isInward

lemma isSource_edge (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    isSource D (D.edge x) = !isSource D x :=
  D.edge_outgoing x

/-- The edges of a diagram, each named by the place where it leaves. -/
abbrev DiagramEdge : Type := {x : (Fin D.numCrossings × Fin 4) ⊕ Fin b // isSource D x = true}

/-- A marking of a tangle diagram: a number of marks inside each edge and on each free circle,
positive on the edges that join two slots of crossings. The boundary points count as marks as
well. A free circle is bounded by no crossing and may be markless; it then contributes the factor
`A⟨1⟩` to the complex of the diagram.




-/
structure Marking where
  /-- The number of marks inside each edge. -/
  edgeMarks : DiagramEdge D → ℕ
  /-- The number of marks on each free circle. -/
  circleMarks : Fin D.numFreeCircles → ℕ
  edgeMarks_pos : ∀ (x : DiagramEdge D) (y z : Fin D.numCrossings × Fin 4),
    x.1 = Sum.inl y → D.edge x.1 = Sum.inl z → 0 < edgeMarks x

namespace Marking

variable {D} (μ : Marking D)

/-- The internal marks. -/
abbrev InternalMark : Type :=
  (Σ x, Fin (μ.edgeMarks x)) ⊕ Σ f, Fin (μ.circleMarks f)

/-- The ring `R` of polynomials in all marks, over the ring `R'` of polynomials in the boundary
points. -/
abbrev Ring : Type := MvPolynomial μ.InternalMark (MvPolynomial (Fin b) ℚ)

/-- The variable of a place, if it is a boundary point. -/
def endPoint : (Fin D.numCrossings × Fin 4) ⊕ Fin b → List μ.Ring :=
  Sum.elim (fun _ => []) fun i => [MvPolynomial.C (MvPolynomial.X i)]

/-- The variables of the marks along an edge, in the direction of the edge, its ends included when
they are boundary points. -/
def edgePoints (x : DiagramEdge D) : List μ.Ring :=
  μ.endPoint x.1 ++ List.ofFn (fun k => MvPolynomial.X (.inl ⟨x, k⟩)) ++ μ.endPoint (D.edge x.1)

lemma edgePoints_ne_nil (x : DiagramEdge D) : μ.edgePoints x ≠ [] := by
  intro h
  simp only [edgePoints, List.append_eq_nil_iff, List.ofFn_eq_nil_iff] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  cases hx : x.1 with
  | inr i => simp [endPoint, hx] at h₁
  | inl y =>
    cases hz : D.edge x.1 with
    | inr i => simp [endPoint, hz] at h₃
    | inl z => exact (μ.edgeMarks_pos x y z hx hz).ne' h₂

/-- The variable of the mark next to a crossing on the edge at one of its slots. -/
def slotVariable (y : Fin D.numCrossings × Fin 4) : μ.Ring :=
  if h : isSource D (.inl y) = true then
    (μ.edgePoints ⟨.inl y, h⟩).head (μ.edgePoints_ne_nil _)
  else (μ.edgePoints ⟨D.edge (.inl y), by rw [isSource_edge]; simpa using h⟩).getLast
    (μ.edgePoints_ne_nil _)

/-- The variable in position `x₁, x₂, x₃, x₄` (top left, top right, bottom right, bottom left) at
a crossing turned so that both strands point up. -/
def cornerVariable (c : Fin D.numCrossings) (k : Fin 4) : μ.Ring :=
  μ.slotVariable (c, (if D.isPositive c then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k)

/-- The arcs between consecutive marks of an edge, each as the pair of its head and its tail. -/
def edgeArcs (x : DiagramEdge D) : List (μ.Ring × μ.Ring) :=
  (μ.edgePoints x).tail.zip (μ.edgePoints x)

/-- The marks of a free circle, in cyclic order. -/
def circlePoints (f : Fin D.numFreeCircles) : List μ.Ring :=
  List.ofFn fun k => MvPolynomial.X (.inr ⟨f, k⟩)

/-- The arcs between consecutive marks of a free circle; one mark gives one loop. -/
def circleArcs (f : Fin D.numFreeCircles) : List (μ.Ring × μ.Ring) :=
  ((μ.circlePoints f).rotate 1).zip (μ.circlePoints f)

variable (D) in
/-- The edges listed in the order of their first places: the slots crossing by crossing, then the
boundary points. -/
def edgeList : List (DiagramEdge D) :=
  (((List.finRange D.numCrossings).flatMap fun c =>
      (List.finRange 4).map fun k => Sum.inl (c, k)) ++ (List.finRange b).map Sum.inr).filterMap
    fun x => if h : isSource D x = true then some ⟨x, h⟩ else none

/-- All arcs of the marked diagram away from the crossings. -/
def arcs : List (μ.Ring × μ.Ring) :=
  (edgeList D).flatMap μ.edgeArcs ++ (List.finRange D.numFreeCircles).flatMap μ.circleArcs

/-- The rows: two for each crossing, then one for each arc. -/
abbrev numRows : ℕ := D.numCrossings * 2 + μ.arcs.length

/-- The free circles without marks. -/
abbrev MarklessCircle : Type := {f : Fin D.numFreeCircles // μ.circleMarks f = 0}

variable (n : ℕ) (s : Finset (Fin D.numCrossings))

/-- The first column of the factorization of the resolution with wide edges at the crossings in
`s`: `π₁₄, π₂₃` or `u₁, u₂` at a crossing and `π` at an arc. -/
def first : Fin μ.numRows → μ.Ring :=
  Fin.append
    (fun r =>
      let c := (finProdFinEquiv.symm r).1
      let x := μ.cornerVariable c
      (if c ∈ s then ![wideEdgeFirst n (x 0) (x 1) (x 2) (x 3),
          wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)]
        else ![arcPolynomial n (x 0) (x 3), arcPolynomial n (x 1) (x 2)])
        (finProdFinEquiv.symm r).2)
    fun r => arcPolynomial n (μ.arcs.get r).1 (μ.arcs.get r).2

/-- The second column: `x₁ - x₄, x₂ - x₃` or `x₁ + x₂ - x₃ - x₄, x₁ x₂ - x₃ x₄` at a crossing and
the difference of the two ends at an arc. -/
def second : Fin μ.numRows → μ.Ring :=
  Fin.append
    (fun r =>
      let c := (finProdFinEquiv.symm r).1
      let x := μ.cornerVariable c
      (if c ∈ s then ![x 0 + x 1 - x 2 - x 3, x 0 * x 1 - x 2 * x 3]
        else ![x 0 - x 3, x 1 - x 2])
        (finProdFinEquiv.symm r).2)
    fun r => (μ.arcs.get r).1 - (μ.arcs.get r).2

/-- The degree that a row adds: `n + 1 - deg a`. -/
def rowDegree : Fin μ.numRows → ℤ :=
  Fin.append
    (fun r => if (finProdFinEquiv.symm r).1 ∈ s ∧ (finProdFinEquiv.symm r).2 = 1
      then 3 - (n : ℤ) else 1 - (n : ℤ))
    fun _ => 1 - (n : ℤ)

end Marking

/-- The potential `∑ ± xᵢ ^ (n + 1)` of the boundary points: `+` where the strand runs out of the
disc and `-` where it runs in.


-/
def boundaryPotential (n : ℕ) (isInward : Fin b → Bool) : MvPolynomial (Fin b) ℚ :=
  ∑ i, (if isInward i then -1 else 1) * MvPolynomial.X i ^ (n + 1)

end Canon.LinkHomology.KhovanovRozansky

import Canon.Braid.Perm
import Canon.StatementNotions.WebsterWilliamson.QuotientStack
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The quotient stack of a labelled diagram

A diagram of an oriented tangle has crossings and marked points on its strands, and the strands have
labels. Its edges join these vertices. A vertex has the general linear group whose rank is the sum
of the labels of its strands, and an edge has that of its label. The space of the diagram is the
product of the groups of the vertices. The product of the groups of the edges acts on it: an edge
acts from the left where it ends and from the right where it starts.

## Main definitions

* `WebsterWilliamson.LabelledDiagram`: the oriented graphs of labelled diagrams.
* `WebsterWilliamson.diagramStack D k`: the quotient stack of a labelled diagram.
* `WebsterWilliamson.closedBraid w i`: the closure of a braid word with labelled components.
* `WebsterWilliamson.uncolouredClosure w`: the closure with labels one.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

section Blocks

variable {i j m : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- The block diagonal matrix of two matrices. -/
def blockHom (e : Fin i ⊕ Fin j ≃ Fin m) :
    Matrix (Fin i) (Fin i) A × Matrix (Fin j) (Fin j) A →* Matrix (Fin m) (Fin m) A where
  toFun x := (fromBlocks x.1 0 0 x.2).submatrix e.symm e.symm
  map_one' := by simp
  map_mul' x y := by simp [fromBlocks_multiply, submatrix_mul_equiv]

/-- The block diagonal matrix of two invertible matrices, the first one in the upper left corner. -/
def blocks (h : i + j = m) : GL (Fin i) A × GL (Fin j) A →* GL (Fin m) A :=
  (Units.map (blockHom (finSumFinEquiv.trans (finCongr h)))).comp
    MulEquiv.prodUnits.symm.toMonoidHom

theorem map_blocks (h : i + j = m) (f : A →+* B) (x : GL (Fin i) A × GL (Fin j) A) :
    GeneralLinearGroup.map f (blocks h x) =
      blocks h (GeneralLinearGroup.map f x.1, GeneralLinearGroup.map f x.2) :=
  Units.ext (congrArg (submatrix · _ _) ((fromBlocks_map ..).trans
    (fromBlocks_inj.2 ⟨rfl, Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f), rfl⟩)))

end Blocks

/-- The oriented graph of a diagram of an oriented tangle with marked points and labelled strands.
One strand goes through a marked point, and two go through a crossing: `0` is the upper strand
before the crossing and the lower one after it, and `1` is the other one. A strand through a vertex
joins an edge that ends there to an edge with the same label that starts there.

See more: webster-williamson-geometric-construction-colored p.8
Convention: the graph need not be planar, and a component may have no vertex. -/
structure LabelledDiagram where
  /-- The edges. -/
  Edge : Type
  [finite : Finite Edge]
  /-- The label of an edge. -/
  label : Edge → ℕ
  /-- The marked points. -/
  Mark : Type
  /-- The crossings. -/
  Crossing : Type
  /-- The positive crossings, where the strand `0` is over the strand `1`. -/
  IsPositive : Crossing → Prop
  /-- The edges that end at the vertices. -/
  ending : Mark ⊕ Crossing × Fin 2 ↪ Edge
  /-- The edges that start at the vertices. -/
  starting : Mark ⊕ Crossing × Fin 2 ↪ Edge
  label_starting (s : Mark ⊕ Crossing × Fin 2) : label (starting s) = label (ending s)

namespace LabelledDiagram

variable (D : LabelledDiagram) {A B : Type} [CommRing A] [CommRing B]

/-- The product of the groups of the edges. -/
abbrev EdgeGroup (A : Type) [CommRing A] : Type := ∀ e, GL (Fin (D.label e)) A

/-- The rank of the group of a vertex. -/
def rank : D.Mark ⊕ D.Crossing → ℕ
  | .inl v => D.label (D.ending (.inl v))
  | .inr c => D.label (D.ending (.inr (c, 0))) + D.label (D.ending (.inr (c, 1)))

/-- The product of the groups of the vertices. -/
abbrev VertexSpace (A : Type) [CommRing A] : Type := ∀ v, GL (Fin (D.rank v)) A

theorem rank_starting (c : D.Crossing) : D.label (D.starting (.inr (c, 1))) +
    D.label (D.starting (.inr (c, 0))) = D.rank (.inr c) := by
  rw [D.label_starting, D.label_starting, Nat.add_comm, rank]

variable {D}

/-- The edges that end at a vertex, as a block diagonal matrix. -/
def inward : ∀ v, D.EdgeGroup A →* GL (Fin (D.rank v)) A
  | .inl v => Pi.evalMonoidHom _ (D.ending (.inl v))
  | .inr c => (blocks rfl).comp ((Pi.evalMonoidHom _ (D.ending (.inr (c, 0)))).prod
      (Pi.evalMonoidHom _ (D.ending (.inr (c, 1)))))

/-- The edges that start at a vertex, as a block diagonal matrix. -/
def outward : ∀ v, D.EdgeGroup A →* GL (Fin (D.rank v)) A
  | .inl v =>
    (Units.map (reindexRingEquiv A (finCongr (D.label_starting (.inl v)))).toMonoidHom).comp
      (Pi.evalMonoidHom _ (D.starting (.inl v)))
  | .inr c => (blocks (D.rank_starting c)).comp
      ((Pi.evalMonoidHom _ (D.starting (.inr (c, 1)))).prod
        (Pi.evalMonoidHom _ (D.starting (.inr (c, 0)))))

variable (D A) in
/-- An edge acts from the left on the vertex where it ends and from the right on the vertex where it
starts. -/
abbrev action : MulAction (D.EdgeGroup A) (D.VertexSpace A) where
  smul t x v := inward v t * x v * (outward v t)⁻¹
  one_smul x := funext fun v ↦ (by simp : inward v 1 * x v * (outward v 1)⁻¹ = _)
  mul_smul t u x := funext fun v ↦ (by rw [map_mul, map_mul]; group :
    inward v (t * u) * x v * (outward v (t * u))⁻¹ =
      inward v t * (inward v u * x v * (outward v u)⁻¹) * (outward v t)⁻¹)

variable (f : A →+* B) (t : D.EdgeGroup A)

theorem map_inward : ∀ v, GeneralLinearGroup.map f (inward v t) =
    inward v fun e ↦ GeneralLinearGroup.map f (t e)
  | .inl _ => rfl
  | .inr _ => map_blocks _ f _

theorem map_outward : ∀ v, GeneralLinearGroup.map f (outward v t) =
    outward v fun e ↦ GeneralLinearGroup.map f (t e)
  | .inl _ => rfl
  | .inr _ => map_blocks _ f _

end LabelledDiagram

open LabelledDiagram in
/-- The quotient stack of a labelled diagram: the product of the groups of the vertices, modulo the
product of the groups of the edges.

See more: webster-williamson-geometric-construction-colored p.8 -/
def diagramStack (D : LabelledDiagram) (k : Type) [CommRing k] : QuotientStack k :=
  .mk
    { obj A := .of (D.EdgeGroup A)
      map f := GrpCat.ofHom (MonoidHom.pi fun e ↦
        (GeneralLinearGroup.map f.hom.toRingHom).comp (Pi.evalMonoidHom _ e)) }
    { obj A := D.VertexSpace A
      map f := ↾fun x v ↦ GeneralLinearGroup.map f.hom.toRingHom (x v) }
    (fun A ↦ D.action A)
    (fun {A B} f (t : D.EdgeGroup A) (x : D.VertexSpace A) ↦ funext fun v ↦ by
      change GeneralLinearGroup.map f.hom.toRingHom (inward v t * x v * (outward v t)⁻¹) = _
      rw [map_mul, map_mul, map_inv, map_inward, map_outward]
      rfl)

section ClosedBraid

open Braid.BraidGroup

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The two edges that end at a letter of a braid word, the upper one first. An edge of the closure
is a pair: the letter beside which it ends, or the place where the braid is closed, and the place of
its strand, counted from above. -/
def letterEdge : Fin w.length × Fin 2 ↪ Fin (w.length + 1) × Fin n where
  toFun a := (a.1.castSucc, ⟨(w.get a.1).1 + a.2, by omega⟩)
  inj' := by
    rintro ⟨a, s⟩ ⟨a', s'⟩ h
    cases Fin.castSucc_injective _ congr(($h).1)
    exact congrArg _ (Fin.ext (Nat.add_left_cancel congr(($h).2.1)))

/-- The edge that follows an edge on a strand of the closure of a braid word. -/
def nextEdge : Equiv.Perm (Fin (w.length + 1) × Fin n) :=
  .prodShear (.addRight 1) (Fin.lastCases (.refl _) fun a ↦ adjSwap n (w.get a).1)

/-- The edges that end at the vertices of the closure of a braid word. The vertices are the letters,
and the marked points on the edges that end at no letter. -/
def vertexEdge : {e // e ∉ Set.range (letterEdge w)} ⊕ Fin w.length × Fin 2 ↪
    Fin (w.length + 1) × Fin n :=
  ⟨Sum.elim Subtype.val (letterEdge w), Subtype.val_injective.sumElim (letterEdge w).injective
    fun e a h ↦ e.2 ⟨a, h.symm⟩⟩

/-- The diagram of the closure of a braid word, with a label for each component, that is, for each
cycle of edges that follow each other. Its crossings are the letters. The other strands have a
marked point beside each crossing, and every strand has one where the braid is closed.

See more: webster-williamson-geometric-construction-colored p.18
See more: webster-williamson-geometric-construction-colored p.8
Convention: the braid goes from left to right with its strands numbered from above. The letter `(p, true)` is a positive crossing of the strands at the places `p` and `p + 1`, and `(p, false)` is its inverse. -/
def closedBraid (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ) :
    LabelledDiagram where
  Edge := Fin (w.length + 1) × Fin n
  label e := i (Quotient.mk _ e)
  Mark := {e // e ∉ Set.range (letterEdge w)}
  Crossing := Fin w.length
  IsPositive a := (w.get a).2
  ending := vertexEdge w
  starting := (vertexEdge w).trans (nextEdge w).toEmbedding
  label_starting _ := congrArg i (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)))

/-- The diagram of the closure of a braid word whose components all have the label one.

See more: webster-williamson-geometric-construction-colored p.7 -/
abbrev uncolouredClosure : LabelledDiagram := closedBraid w 1

end ClosedBraid

end WebsterWilliamson

import Canon.Lemmas.TuraevViro.Contraction
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# The Turaev–Viro invariant of a combinatorial 3-manifold

The vectors of the 3-cells of a combinatorial 3-manifold with labelled edges are multiplied and
the two factors of every interior 2-cell are contracted by their evaluation. The invariant is the
weighted sum of the results over the labellings by simple objects, a vector in the state space of
the boundary.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.labelledInvariant`: the vector of a labelled manifold.
* `TuraevViro.CombinatorialThreeManifold.boundarySpace`: the state space of the boundary.
* `TuraevViro.CombinatorialThreeManifold.stateSumInvariant`: the Turaev–Viro invariant.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct DirectSum

namespace CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- The free sides of the boundary spheres, which are the darts of the boundary surface. -/
abbrev FreeDart : Type :=
  {d : Σ p, M.Dart p // ¬ M.toCellGluing.IsInterior d}

/-- The edge of the boundary along which a free side runs. -/
def boundaryEdgeOf (d : M.FreeDart) : M.BoundaryEdge :=
  ⟨M.toCellGluing.edgeOf d.1, d.1, d.2, rfl⟩

/-- All sides of a free 2-cell are free. -/
theorem not_isInterior_of_mem_sides (b : M.FirstSides) (t : M.BoundaryFace) {d : Σ p, M.Dart p}
    (hd : d ∈ M.sides b t.1) : ¬ M.toCellGluing.IsInterior d := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  refine t.2 _ ?_
  simp [sides, M.faceOf_step_iterate, M.faceOf_firstSide]

/-- The sides of a free 2-cell, as darts of the boundary. -/
noncomputable def freeSides (b : M.FirstSides) (t : M.BoundaryFace) : List M.FreeDart :=
  (M.sides b t.1).attach.map fun d => ⟨d.1, M.not_isInterior_of_mem_sides b t d.2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The label seen along a free side, for classes of simple objects on the edges of the
boundary. -/
noncomputable def freeLabel [Limits.HasZeroMorphisms C] (o : M.EdgeOrientation)
    (l : M.BoundaryEdge → SimpleClass C) (d : M.FreeDart) : C :=
  signed (o.1 d.1) (l (M.boundaryEdgeOf d)).out

/-- The word of a free 2-cell depends only on the labels of the boundary edges. -/
theorem boundaryFaceWord_eq [Limits.HasZeroMorphisms C] (o : M.EdgeOrientation) (b : M.FirstSides)
    (l : M.toCellGluing.MEdge → SimpleClass C) (t : M.BoundaryFace) :
    boundaryWord (M.sphere t.1.1) (o.onCell t.1.1) (b.1 t.1.1).1
        (M.cellLabel (fun e => (l e).out) t.1.1) t.1.2 =
      listObj (M.freeLabel o fun e => l e.1) (M.freeSides b t) := by
  rw [M.word_eq]
  have h : (M.freeSides b t).map (fun d : M.FreeDart => d.1) = M.sides b t.1 := by
    simp [freeSides, Function.comp_def]
  rw [← h, listObj_map]
  rfl

end CombinatorialThreeManifold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C]

/-- The state space `H(∂M)` of the boundary of a combinatorial 3-manifold: the sum, over the
classes of simple labellings of the boundary edges, of the products over the free 2-cells of the
morphisms from the unit object to the products of the labels of their sides, with the orientation
that the boundary has from the 3-cells. -/
noncomputable def CombinatorialThreeManifold.boundarySpace (M : CombinatorialThreeManifold)
    (o : M.EdgeOrientation) (b : M.FirstSides) : ModuleCat.{max w v u} k :=
  ModuleCat.of k (⨁ l : M.BoundaryEdge → SimpleClass C,
    ⨂[k] t : M.BoundaryFace, (𝟙_ C ⟶ listObj (M.freeLabel o l) (M.freeSides b t)))

open Classical in
/-- The inclusion in the state space of the boundary of the summand of a labelling of all edges
of the manifold. -/
noncomputable def CombinatorialThreeManifold.boundaryIncl [PivotalCategoryB C]
    (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
    (l : M.toCellGluing.MEdge → SimpleClass C) :
    (⨂[k] t : M.BoundaryFace, M.faceColours o b (fun e => (l e).out) t.1) →ₗ[k]
      M.boundarySpace k (C := C) o b :=
  DirectSum.lof k (M.BoundaryEdge → SimpleClass C)
      (fun l' => ⨂[k] t : M.BoundaryFace,
        (𝟙_ C ⟶ listObj (M.freeLabel o l') (M.freeSides b t))) (fun e => l e.1) ∘ₗ
    PiTensorProduct.map fun t =>
      Linear.rightComp k (𝟙_ C) (eqToHom (M.boundaryFaceWord_eq o b l t))

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The vector `Z(M, l)` of a combinatorial 3-manifold `M` with objects `X` on its edges: the
product over the 3-cells of their local invariants, in which the two factors of every interior
2-cell, the dual spaces of one another, are contracted by their evaluation. It lies in the
product of the state spaces of the free 2-cells, the state space of the labelled boundary.

See more: kirillov-balsam-turaev-viro-extended-tqft p.17
Convention: labels are the objects on the positive directions of `o`; the result does not depend on the side from which a 2-cell is evaluated (`contractInterior_tprod`). -/
noncomputable def CombinatorialThreeManifold.labelledInvariant (M : CombinatorialThreeManifold)
    (o : M.EdgeOrientation) (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) :
    ⨂[k] t : M.BoundaryFace, M.faceColours o b X t.1 :=
  haveI := Fintype.ofFinite M.Cell
  haveI := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  M.contractInterior b k o X
    (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
      fun p => M.cellVector k o b X p)

open Classical in
/-- The weight of a labelled edge: the dimension of its label for an interior edge, the chosen
square root of that dimension for an edge on the boundary. -/
noncomputable def CombinatorialThreeManifold.edgeWeight (M : CombinatorialThreeManifold)
    (r : SimpleClass C → k) (l : M.toCellGluing.MEdge → SimpleClass C)
    (e : M.toCellGluing.MEdge) : k :=
  if M.toCellGluing.IsBoundaryEdge e then r (l e)
  else PivotalCategoryB.scalarDim k (l e).out

/-- The Turaev–Viro invariant `Z(M)` of a combinatorial 3-manifold `M`, possibly with boundary,
for a spherical fusion category `C` over an algebraically closed field `k` of characteristic zero,
square roots `r` of the dimensions of the simple objects, the same on dual classes, and a square
root `Dg` of the sum of the squares of these dimensions: the sum, over the classes `l` of
labellings of the edges by simple objects, of the vectors `Z(M, l)` times the dimension of the
label of every interior edge and its square root for every edge on the boundary, divided by
`Dg` to twice the vertex number, in which a vertex on the boundary counts one half. It is a
vector in the state space of the boundary.

See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: kirillov-balsam-turaev-viro-extended-tqft p.18
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
Convention: k is algebraically closed of characteristic zero, the source's standard setting (§1), where the global dimension is never zero; a labelling class is read by its chosen objects on the positive directions of `o`, cells from first sides `b`; both always exist, other choices use other representatives. -/
noncomputable def CombinatorialThreeManifold.stateSumInvariant (M : CombinatorialThreeManifold)
    (o : M.EdgeOrientation) (b : M.FirstSides)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    M.boundarySpace k (C := C) o b :=
  Dg.1⁻¹ ^ M.twiceVertexNumber • ∑ᶠ l : M.toCellGluing.MEdge → SimpleClass C,
    (∏ᶠ e, M.edgeWeight k r.1 l e) •
      M.boundaryIncl k o b l (M.labelledInvariant k o b fun e => (l e).out)

end TuraevViro

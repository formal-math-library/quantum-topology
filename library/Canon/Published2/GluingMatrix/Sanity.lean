/-
Tests for the matrix of the gluing equations.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Published2.GluingMatrix
import Canon.ThreeDIndex.Index

/-!
# Tests for the matrix of the gluing equations

The columns over the edges have sum two.  The combinatorial flattenings, the shapes of the gluing
variety and the rows of the Neumann–Zagier matrices are those of the matrix.  The matrix of the
figure-eight knot.
-/

namespace Published2.GluingMatrixSanity

open Finset GluingMatrix TuraevViro TuraevViro.GluedTetrahedra

variable {M ι : Type} [TopologicalSpace M]

/-- Property. Two edges of a tetrahedron have one parameter, so the entries of a column at the edges
add up to two. -/
theorem sum_gluingMatrix_edge (T : GluedTetrahedra M) (L : ι → T.CuspLoop) (x : T.Tet × Fin 3) :
    ∑ e, gluingMatrix T L (Sum.inl e) x = 2 := by
  classical
  have h : #{s : TetEdge | s.parameterIndex = x.2} = 2 := by
    generalize x.2 = j
    revert j
    decide +kernel
  rw [Finset.card_eq_sum_card_fiberwise (f := T.edge x.1) (t := univ) fun _ _ => mem_univ _] at h
  change ∑ e, (T.edgeCount e x.1 x.2 : ℤ) = 2
  rw [← Nat.cast_sum, ← Nat.cast_two, ← h]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  rw [edgeCount, Finset.filter_filter]
  exact congrArg _ (Finset.filter_congr fun s _ => And.comm)

/-- Property. The combinatorial flattenings are the integral solutions of the inhomogeneous
equations with `2` at the edges and `0` at the curve. -/
theorem isCombinatorialFlattening_iff (T : GluedTetrahedra M) (L : T.CuspLoop)
    (f : T.Tet → Fin 3 → ℤ) : T.IsCombinatorialFlattening L f ↔
      T.IsOrientedIdeal ∧ (∀ t, ∑ j, f t j = 1) ∧
        (gluingMatrix T fun _ : Unit => L).mulVec (fun x => f x.1 x.2) =
          Sum.elim (fun _ => 2) fun _ => 0 := by
  have h (r : T.Edge ⊕ Unit) : (gluingMatrix T fun _ : Unit => L).mulVec (fun x => f x.1 x.2) r =
      ∑ t, ∑ j, gluingMatrix T (fun _ : Unit => L) r (t, j) * f t j := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [funext_iff, Sum.forall]
  simp only [h]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩

/-- Property. The parameters of shapes in the gluing variety with trivial holonomy, to the powers in
a row of the matrix, have product one. -/
theorem prod_edgeParameters (T : GluedTetrahedra M) (L : ι → T.CuspLoop) (z : T.Tet → ℂ)
    (hz : T.IsCompleteShape z) (r : T.Edge ⊕ ι) :
    ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ gluingMatrix T L r (t, j) = 1 := by
  obtain e | i := r
  · refine Eq.trans (prod_congr rfl fun t _ => prod_congr rfl fun j _ => ?_) (hz.2.2.1 e)
    exact zpow_natCast _ _
  · exact hz.2.2.2 (L i)

/-- Property. The row of an edge for a quad choice is that of the matrix with the parameter of the
quads eliminated. -/
theorem edgeEquationRow_eq (T : GluedTetrahedra M) (L : ι → T.CuspLoop) (Q : T.Tet → Fin 3)
    (e : T.Edge) (t : T.Tet) : T.edgeEquationRow Q e t =
      (gluingMatrix T L (Sum.inl e) (t, Q t + 2) - gluingMatrix T L (Sum.inl e) (t, Q t),
        gluingMatrix T L (Sum.inl e) (t, Q t + 1) - gluingMatrix T L (Sum.inl e) (t, Q t)) :=
  rfl

/-- Example. The rows of the two edges of the complement of the figure-eight knot and of a
meridian. -/
theorem gluingMatrix_figureEight (t : Bool) (j : Fin 3) :
    gluingMatrix IdealExamples.figureEight (fun _ : Unit => FigureEightCusp.shortLoop)
        (Sum.inl (IdealExamples.figureEight.edge false ⟨{0, 1}, rfl⟩)) (t, j) =
      (if t then ![1, 0, 2] j else ![2, 1, 0] j) ∧
    gluingMatrix IdealExamples.figureEight (fun _ : Unit => FigureEightCusp.shortLoop)
        (Sum.inl (IdealExamples.figureEight.edge false ⟨{0, 2}, rfl⟩)) (t, j) =
      (if t then ![1, 2, 0] j else ![0, 1, 2] j) ∧
    gluingMatrix IdealExamples.figureEight (fun _ : Unit => FigureEightCusp.shortLoop) (Sum.inr ())
      (t, j) =
      if t then ![0, 1, 0] j else ![-1, 0, 0] j := by
  have h := FigureEightCusp.edgeCount_figureEight t j
  refine ⟨(congrArg Nat.cast h.1).trans ?_, (congrArg Nat.cast h.2).trans ?_,
    FigureEightCusp.cornerCount_shortLoop t j⟩ <;> cases t <;> fin_cases j <;> rfl

end Published2.GluingMatrixSanity

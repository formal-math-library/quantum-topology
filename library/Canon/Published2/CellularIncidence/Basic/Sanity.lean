/-
Tests for incidence numbers of a CW complex.
-/
import Canon.Lemmas.CWComplex.CircleSubdivision
import Canon.Lemmas.Links2.CellularIncidence.Boundary
import Canon.Published2.CellularIncidence.Basic

/-!
# Tests for incidence numbers
-/

namespace Published2.CellularIncidence.BasicSanity

open AlgebraicTopology Set Topology Topology.RelCWComplex

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D] {n : ℕ}

/-- The members of the basis are the classes of the cells. -/
theorem cellBasis_apply (e : cell C n) :
    cellBasis C n e = cellClass ℤ (id : X → X) C n (cellBallMap n e) :=
  Module.Basis.mk_apply _ _ e

/-- The boundary of a cell is the sum of the cells of one dimension less, each with its incidence
number. -/
theorem boundary_eq_sum [Fintype (cell C n)] (e : cell C (n + 1)) :
    (cellularChainComplexB ℤ (id : X → X) C).d (n + 1) n (cellBasis C (n + 1) e) =
      ∑ f, incidenceNumber e f • cellBasis C n f :=
  ((cellBasis C n).sum_repr _).symm.trans
    (Finset.sum_congr rfl fun _ _ => int_smul_eq_zsmul _ _ _)

/-- The boundary of a boundary vanishes. -/
theorem sum_incidenceNumber_mul_eq_zero [Fintype (cell C (n + 1))] (e : cell C (n + 2))
    (g : cell C n) : ∑ f : cell C (n + 1), incidenceNumber e f * incidenceNumber f g = 0 := by
  have h := congrArg (fun φ => (cellBasis C n).repr (φ.hom (cellBasis C (n + 2) e)) g)
    ((cellularChainComplexB ℤ (id : X → X) C).d_comp_d (n + 2) (n + 1) n)
  have h1 := congrArg (fun z => (cellBasis C n).repr
    ((cellularChainComplexB ℤ (id : X → X) C).d (n + 1) n z) g) (boundary_eq_sum e)
  simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply] at h1
  refine Eq.trans ?_ (h1.symm.trans (h.trans ?_))
  · exact Finset.sum_congr rfl fun f _ => by rw [Finsupp.smul_apply]; rfl
  · simp

/-- The incidence number vanishes when the boundary of the larger cell does not meet the smaller
cell. -/
theorem incidenceNumber_eq_zero [CWComplex (univ : Set X)] {e : cell (univ : Set X) (n + 1)}
    {f : cell (univ : Set X) n} (h : Disjoint (cellFrontier (n + 1) e) (openCell n f)) :
    incidenceNumber e f = 0 := by
  rw [incidenceNumber, cellBasis_apply]
  exact repr_d_cellClass_eq_zero _ cellBasis_apply h

/-- A cell that is a simplex with cells as faces: the incidence number counts how often a cell is a
face, with alternating signs. -/
theorem incidenceNumber_eq_sum_faces [DecidableEq (cell C n)] {e : cell C (n + 1)}
    {f : Fin (n + 2) → cell C n}
    (h : ∀ i x, map (n + 1) e (stdSimplex.toClosedBall (n + 1) (stdFace i x)) =
      map n (f i) (stdSimplex.toClosedBall n x)) (g : cell C n) :
    incidenceNumber e g = ∑ i : Fin (n + 2) with f i = g, (-1) ^ (i : ℕ) := by
  rw [incidenceNumber, cellBasis_apply]
  refine (congrArg (fun z => (cellBasis C n).repr z g) (d_cellClass_of_faces e f h)).trans ?_
  simp [← cellBasis_apply, Finsupp.single_apply, Finset.sum_filter]

/-- The incidence number of an edge and a vertex: it counts the vertex as the end point of the edge,
minus the vertex as the starting point. -/
theorem incidenceNumber_edge [DecidableEq (cell C 0)] {e : cell C 1} {v w : cell C 0}
    (hv : map 1 e (fun _ => 1) = map 0 v ![]) (hw : map 1 e (fun _ => -1) = map 0 w ![])
    (u : cell C 0) :
    incidenceNumber e u = (if v = u then 1 else 0) - (if w = u then 1 else 0) := by
  rw [incidenceNumber, cellBasis_apply]
  refine (congrArg (fun z => (cellBasis C 0).repr z u) (d_cellClass_one hv hw)).trans ?_
  simp [← cellBasis_apply, Finsupp.single_apply]

attribute [local instance] UnitAddCircle.subdividedCWComplex in
/-- Example: the circle with two vertices and two edges.  Each edge starts at one vertex and
ends at the other. -/
theorem incidenceNumber_subdividedEdge (b c : Bool) :
    incidenceNumber (UnitAddCircle.subdividedEdge b) (UnitAddCircle.subdividedVertex c) =
      if b = c then -1 else 1 := by
  let : DecidableEq (cell (univ : Set UnitAddCircle) 0) := inferInstanceAs (DecidableEq Bool)
  rw [incidenceNumber_edge (v := UnitAddCircle.subdividedVertex !b)
    (w := UnitAddCircle.subdividedVertex b)]
  · cases b <;> cases c <;> rfl
  · refine (UnitAddCircle.arcMap_apply _ _).trans ?_
    cases b
    · exact congrArg ((↑) : ℝ → UnitAddCircle) (by norm_num : ((1 : ℝ) + 1) * 4⁻¹ = 2⁻¹)
    · refine Eq.trans ?_ (AddCircle.coe_period (1 : ℝ))
      exact congrArg ((↑) : ℝ → UnitAddCircle) (by norm_num : ((1 : ℝ) + 3) * 4⁻¹ = 1)
  · refine (UnitAddCircle.arcMap_apply _ _).trans ?_
    cases b
    · exact congrArg ((↑) : ℝ → UnitAddCircle) (by norm_num : ((-1 : ℝ) + 1) * 4⁻¹ = 0)
    · exact congrArg ((↑) : ℝ → UnitAddCircle) (by norm_num : ((-1 : ℝ) + 3) * 4⁻¹ = 2⁻¹)

end Published2.CellularIncidence.BasicSanity

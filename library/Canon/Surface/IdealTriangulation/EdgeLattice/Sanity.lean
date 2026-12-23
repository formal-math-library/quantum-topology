/-
Tests for the lattice of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.EdgeLattice
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Skein.Muller.Cluster
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for the lattice of a triangulation

* The edges are elements of the lattice; an element is determined by its coefficients, every
  family of coefficients occurs, and an element is the integer combination of the edges with its
  coefficients: the lattice is the group of tuples of integers indexed by the edges.
* The edges are linearly independent over `ℤ` and generate the lattice, whose rank is the number
  of edges.
* The triangle has a lattice of rank `3` and the square cut by a diagonal one of rank `5`, which
  is neither the number `2` of its triangles nor the number `1` of its edges inside the square;
  coefficients of an element of the lattice of the square.
* For a triangulation of a marked surface the rank is the number of arcs.
-/

namespace Surface.IdealTriangulation.EdgeLatticeSanity

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The edge `e`, as an element of the lattice: the function with value `1` at `e` and `0`
elsewhere. -/
noncomputable def edge (e : E) : T.EdgeLattice :=
  (Finsupp.single e 1 : E →₀ ℤ)

/-- The coefficient of the edge `e` in an element of the lattice. -/
def coeff (α : T.EdgeLattice) (e : E) : ℤ :=
  (show E →₀ ℤ from α) e

/-! ### Coefficients -/

/-- The edge `e` has the coefficient `1` at `e` and `0` at every other edge. -/
theorem coeff_edge [DecidableEq E] (e e' : E) :
    coeff T (edge T e) e' = if e = e' then 1 else 0 :=
  Finsupp.single_apply

/-- Coefficients are additive: the group law of the lattice adds integer combinations of the
edges coefficient by coefficient. -/
theorem coeff_add (α β : T.EdgeLattice) (e : E) :
    coeff T (α + β) e = coeff T α e + coeff T β e :=
  rfl

/-- The zero of the lattice has all its coefficients zero. -/
theorem coeff_zero (e : E) : coeff T 0 e = 0 :=
  rfl

/-- An element of the lattice is determined by its coefficients. -/
theorem ext_coeff (α β : T.EdgeLattice) (h : ∀ e, coeff T α e = coeff T β e) : α = β :=
  Finsupp.ext h

/-- Every tuple of integers indexed by the edges is the family of coefficients of an element of
the lattice: with `ext_coeff`, the lattice is identified with the tuples of integers indexed by
the edges, of which a triangulation has finitely many. -/
theorem exists_coeff_eq (c : E → ℤ) : ∃ α : T.EdgeLattice, ∀ e, coeff T α e = c e :=
  haveI := T.finite_edges
  ⟨(Finsupp.equivFunOnFinite.symm c : E →₀ ℤ), fun _ => rfl⟩

/-- An element of the lattice is the integer combination of the edges with its coefficients. -/
theorem eq_sum_coeff_zsmul_edge [Fintype E] (α : T.EdgeLattice) :
    α = ∑ e, coeff T α e • edge T e := by
  classical
  refine ext_coeff T _ _ fun e' => ?_
  have h : ∀ (s : Finset E) (g : E → T.EdgeLattice),
      coeff T (∑ e ∈ s, g e) e' = ∑ e ∈ s, coeff T (g e) e' := by
    intro s g
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  have h' : ∀ (n : ℤ) (e : E), coeff T (n • edge T e) e' = if e = e' then n else 0 := by
    intro n e
    change (n • (Finsupp.single e 1 : E →₀ ℤ)) e' = _
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs <;> simp
  rw [h]
  simp [h']

/-! ### Basis and rank -/

/-- The edges are linearly independent over `ℤ`: no integer combination of the edges vanishes
but the trivial one. -/
theorem linearIndependent_edge : LinearIndependent ℤ (edge T) :=
  (Finsupp.basisSingleOne (R := ℤ) (ι := E)).linearIndependent

/-- The edges generate the lattice. -/
theorem span_range_edge : Submodule.span ℤ (Set.range (edge T)) = ⊤ :=
  (Finsupp.basisSingleOne (R := ℤ) (ι := E)).span_eq

/-- The rank of the lattice is the number of edges. -/
theorem finrank_edgeLattice [Fintype E] : Module.finrank ℤ T.EdgeLattice = Fintype.card E :=
  Module.finrank_finsupp_self ℤ

/-- A multiple of an edge by a non-zero integer is not zero: the lattice has no torsion on the
edges, unlike the combinations of the edges with coefficients modulo an integer. -/
theorem zsmul_edge_ne_zero (e : E) {n : ℤ} (hn : n ≠ 0) : n • edge T e ≠ 0 := by
  intro h
  have h' := congrArg (fun α : T.EdgeLattice => coeff T α e) h
  change (n • (Finsupp.single e 1 : E →₀ ℤ)) e = 0 at h'
  rw [Finsupp.smul_apply, Finsupp.single_eq_same] at h'
  exact hn (by simpa using h')

/-! ### The triangle and the square -/

/-- The lattice of the ideal triangle, triangulated by itself, has rank `3`: the triangle has
three arcs, its sides. -/
theorem finrank_triangle : Module.finrank ℤ triangle.EdgeLattice = 3 :=
  finrank_edgeLattice triangle

/-- The lattice of the square cut by a diagonal has rank `5`: the four sides and the diagonal. -/
theorem finrank_square : Module.finrank ℤ square.EdgeLattice = 5 :=
  finrank_edgeLattice square

/-- The lattice of the cut square is not generated by its two triangles: there is no isomorphism
with the group of pairs of integers. -/
theorem not_nonempty_square_linearEquiv_faces :
    ¬ Nonempty (square.EdgeLattice ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
  rintro ⟨φ⟩
  have h := φ.finrank_eq
  rw [finrank_square, Module.finrank_fin_fun] at h
  omega

/-- The lattice of the cut square is generated by all its arcs, the four boundary arcs
included, not by the diagonal alone: there is no isomorphism with the group of integers. -/
theorem not_nonempty_square_linearEquiv_int : ¬ Nonempty (square.EdgeLattice ≃ₗ[ℤ] ℤ) := by
  rintro ⟨φ⟩
  have h := φ.finrank_eq
  rw [finrank_square, Module.finrank_self] at h
  omega

/-- In the lattice of the cut square, the element `x₀ + 2 x₄ - x₁` has the coefficients
`(1, -1, 0, 0, 2)`. -/
theorem coeff_square_example :
    (fun e => coeff square (edge square 0 + (2 : ℤ) • edge square 4 - edge square 1) e) =
      ![1, -1, 0, 0, 2] := by
  have h : coeff square (edge square 0 + (2 : ℤ) • edge square 4 - edge square 1) =
      fun e => (Finsupp.single 0 1 + (2 : ℤ) • Finsupp.single 4 1 - Finsupp.single 1 1 :
        Fin 5 →₀ ℤ) e :=
    rfl
  rw [h]
  funext e
  fin_cases e <;> simp

/-! ### Triangulations of a marked surface -/

/-- For a triangulation of a marked surface, given as an ideal triangulation of the complement of
the marked points, the lattice has as rank the number of arcs of the triangulation. -/
theorem finrank_of_isTriangulation {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype E]
    (o : Manifold.Orientation (𝓡∂ 2) S) {U : TopologicalSpace.Opens S}
    (T : IdealTriangulation U F E) (_h : Skein.MullerSkein.IsTriangulation o T) :
    Module.finrank ℤ T.EdgeLattice = Fintype.card E :=
  finrank_edgeLattice T

end Surface.IdealTriangulation.EdgeLatticeSanity

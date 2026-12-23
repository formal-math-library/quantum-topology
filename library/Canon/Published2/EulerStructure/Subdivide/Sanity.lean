/-
Tests for the subdivision of Euler chains.
-/
import Canon.EulerStructure.Combinatorial.Sanity
import Canon.Published2.EulerStructure.Chain
import Canon.Published2.EulerStructure.Subdivide

/-!
# Tests for `Published2.EulerStructure.SubdivisionPaths` and `subdivide`

Example.  The circle with two vertices and two edges is a cellular subdivision of the circle with
one vertex and one edge, and an Euler chain of the latter is subdivided.

Properties.  There are systems of paths to any given points of the new cells.  The subdivided Euler
chain is the old one plus the signed paths, and its points are the ends of the paths.  Its Euler
structure corresponds to the old one under the canonical bijection of the Euler structures of a
complex and of its subdivision, so it does not depend on the paths.  For the trivial subdivision it
stays the same.  Subdivision commutes with adding a cycle.
-/

namespace Published2.EulerStructure

namespace SubdivideSanity

universe u

open Topology Topology.CWComplex AlgebraicTopology

section Properties

variable {X : Type u} [TopologicalSpace X] [T2Space X] {cw' cw : CWComplex (Set.univ : Set X)}
  {fin' : @CWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
  {fin : @CWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}

include fin' in
/-- There is a system of paths from a given Euler chain to given points of the cells of a
subdivision. -/
theorem exists_subdivisionPaths (h : IsSubdivision cw' cw) (ξ : @EulerChain X _ cw fin)
    (pt : (Σ n, cw'.cell n) → X) (hpt : ∀ c', pt c' ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1) :
    ∃ γ : SubdivisionPaths cw' ξ, ∀ c', γ.path c' (stdSimplex.vertex 1) = pt c' := by
  obtain ⟨γ, hγ, -⟩ := @IsSubdivision.exists_arcs X _ _ cw' cw fin' fin h
    (@EulerChain.point X _ cw fin ξ) (@EulerChain.point_mem X _ cw fin ξ) pt hpt
  have h1 (c') : γ c' (stdSimplex.vertex 1) = pt c' := (hγ c').choose_spec.2.2
  refine ⟨⟨γ, fun c' => ?_, fun c' => by rw [h1]; exact hpt c'⟩, h1⟩
  obtain ⟨c, hc, hc0, -⟩ := hγ c'
  exact ⟨c, hc, hc0⟩

variable (h : IsSubdivision cw' cw) (ξ : @EulerChain X _ cw fin) (γ : SubdivisionPaths cw' ξ)

/-- The point of the subdivided Euler chain in a new cell is the end of its path. -/
theorem point_subdivide (c' : Σ n, cw'.cell n) :
    @EulerChain.point X _ cw' fin' (subdivide (fin' := fin') h ξ γ) c' =
      γ.path c' (stdSimplex.vertex 1) :=
  rfl

/-- The subdivided Euler chain is the old one plus the alternating sum of the paths over the new
cells. -/
theorem chain_subdivide :
    @EulerChain.chain X _ cw' fin' (subdivide (fin' := fin') h ξ γ) =
      @EulerChain.chain X _ cw fin ξ +
        ∑ᶠ c' : Σ n, cw'.cell n, ((-1) ^ c'.1 : ℤ) • simplexChain (γ.path c') :=
  congrArg (_ + ·) (@signedCellSum_eq_finsum X _ cw' _ _ _)

/-- The Euler structure of the subdivided Euler chain corresponds to the Euler structure of the old
one under the canonical bijection. -/
theorem isSubdivisionImage_subdivide :
    EulerStructure.IsSubdivisionImage (@ofChain X _ cw fin ξ)
      (@ofChain X _ cw' fin' (subdivide (fin' := fin') h ξ γ)) := by
  refine ⟨h, ξ, subdivide (fin' := fin') h ξ γ, γ.path, rfl, rfl, fun c' => ?_, rfl⟩
  obtain ⟨c, hc⟩ := γ.exists_range_subset c'
  exact ⟨c, hc.1, hc.2, rfl⟩

/-- The Euler structure of the subdivided Euler chain does not depend on the paths. -/
theorem ofChain_subdivide_eq (δ : SubdivisionPaths cw' ξ) :
    @ofChain X _ cw' fin' (subdivide (fin' := fin') h ξ γ) =
      @ofChain X _ cw' fin' (subdivide (fin' := fin') h ξ δ) :=
  (isSubdivisionImage_subdivide (fin' := fin') h ξ γ).unique
    (isSubdivisionImage_subdivide (fin' := fin') h ξ δ)

/-- Two Euler chains define the same Euler structure exactly when the subdivided Euler chains do. -/
theorem ofChain_subdivide_eq_iff (η : @EulerChain X _ cw fin) (δ : SubdivisionPaths cw' η) :
    @ofChain X _ cw' fin' (subdivide (fin' := fin') h ξ γ) =
      @ofChain X _ cw' fin' (subdivide (fin' := fin') h η δ) ↔
        @ofChain X _ cw fin ξ = @ofChain X _ cw fin η := by
  have h1 := isSubdivisionImage_subdivide (fin' := fin') h ξ γ
  have h2 := isSubdivisionImage_subdivide (fin' := fin') h η δ
  constructor <;> intro he <;> rw [he] at h1
  exacts [h1.injective h2, h1.unique h2]

/-- For the trivial subdivision, of a CW complex by itself, the Euler structure stays the same,
whatever the paths. -/
theorem ofChain_subdivide_self (γ : SubdivisionPaths cw ξ) :
    @ofChain X _ cw fin (subdivide (fin' := fin) (isSubdivision_refl cw) ξ γ) =
      @ofChain X _ cw fin ξ :=
  (@EulerStructure.isSubdivisionImage_self_iff X _ cw fin _ _).1
    (isSubdivisionImage_subdivide (fin' := fin) (isSubdivision_refl cw) ξ γ)

/-- Subdividing an Euler chain `ξ + z`, where `z` is a cycle, is the same as subdividing `ξ` and
adding `z`. -/
theorem subdivide_addCycle (z : (singularChainComplexB ℤ X).cycles 1) :
    subdivide (fin' := fin') h (@addCycle X _ cw fin ξ z)
        ⟨γ.path, γ.exists_range_subset, γ.vertex_one_mem⟩ =
      @addCycle X _ cw' fin' (subdivide (fin' := fin') h ξ γ) z := by
  unfold subdivide addCycle EulerChain.addCycle
  congr 1
  exact add_right_comm _ _ _

end Properties

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- Example: the circle with one vertex and one edge has an Euler chain that runs along half of the
edge.  Paths lead from its two points `0` and `1 / 2` to the two vertices and to the midpoints of
the two edges of the circle with two vertices and two edges. -/
noncomputable def circlePaths : SubdivisionPaths subdividedCWComplex circleEulerChain where
  path := subdividedPath
  exists_range_subset c' := by
    have h0 : cwComplex.map 0 vertex '' Metric.ball 0 1 = {0} := openCell_vertex _
    have h1 : cwComplex.map 1 edge '' Metric.ball 0 1 = {0}ᶜ := openCell_edge _
    match c' with
    | ⟨0, false⟩ =>
      refine ⟨⟨0, vertex⟩, ?_, rfl⟩
      rw [h0]
      rintro _ ⟨s, rfl⟩
      rfl
    | ⟨0, true⟩ =>
      refine ⟨⟨1, edge⟩, ?_, rfl⟩
      rw [h1]
      rintro _ ⟨s, rfl⟩
      exact half_ne_zero
    | ⟨1, b⟩ =>
      refine ⟨⟨1, edge⟩, ?_, subdividedPath_one_vertex_zero b⟩
      rw [h1]
      rintro _ ⟨s, rfl⟩
      exact subdividedPath_one_ne_zero b s
    | ⟨_ + 2, i⟩ => exact (i : Empty).elim
  vertex_one_mem c' := by
    rw [subdividedPath_vertex_one]
    exact subdividedPoint_mem c'

/-- Example: with these paths the Euler chain of the circle with one vertex and one edge becomes an
Euler chain of the circle with two vertices and two edges. -/
theorem subdivide_circleEulerChain :
    subdivide (fin' := finite_subdividedCWComplex) isSubdivision_circle circleEulerChain
      circlePaths = subdividedCircleEulerChain := by
  unfold subdivide subdividedCircleEulerChain
  congr 1
  exact funext subdividedPath_vertex_one

end Circle

end SubdivideSanity

end Published2.EulerStructure

/-
The Euler chain of a cellular subdivision obtained from an Euler chain (Turaev).
-/
import Canon.Lemmas.Links2.EulerStructure.Subdivide

/-!
# Subdivision of Euler chains

Let `X` be a finite CW complex, and give it a second CW structure that is a cellular subdivision of
the first.  An Euler chain of `X` becomes an Euler chain of the subdivision when it is joined to the
new cells: for every new cell add a path, with the sign of the new cell, inside the old open cell
that contains it, from the point of the Euler chain to a point of the new cell.  On Euler structures
this gives the canonical bijection `Topology.CWComplex.EulerStructure.IsSubdivisionImage`.

## Main definitions

* `Published2.EulerStructure.SubdivisionPaths cw' ξ`: the systems of paths from the points of the
  Euler chain `ξ` to the cells of the subdivision `cw'`.
* `Published2.EulerStructure.subdivide h ξ γ`: the Euler chain of the subdivision.
-/

universe u

open Topology Topology.CWComplex AlgebraicTopology

namespace Published2.EulerStructure

variable {X : Type u} [TopologicalSpace X] {cw' cw : CWComplex (Set.univ : Set X)}
  {fin' : @CWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
  {fin : @CWComplex.Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}

variable (cw') in
/-- A **system of paths from an Euler chain to the cells of a subdivision**.  Here `ξ` is an Euler
chain of the finite CW structure `cw` on `X`, and `cw'` is a cellular subdivision of `cw`.  Every
cell `c'` of `cw'` has a path, which stays inside an open cell `c` of `cw` and leads from the point
of `ξ` in `c` to a point of the open cell `c'`.

See more: turaev-surgery-formula-torsions-sw p.14
Convention: the source names the canonical map on Euler structures without defining it, and these paths come from its construction in Turaev's paper on Euler structures and torsions of Reidemeister type; a path is a singular 1-simplex, running from its vertex `0` to its vertex `1`. -/
structure SubdivisionPaths (ξ : @EulerChain X _ cw fin) where
  /-- The path of each cell of the subdivision. -/
  path : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X)
  /-- Every path stays inside an open cell of the first structure and starts at the point of the
  Euler chain in this cell. -/
  exists_range_subset : ∀ c', ∃ c : Σ n, cw.cell n,
    Set.range (path c') ⊆ cw.map c.1 c.2 '' Metric.ball 0 1 ∧
    path c' (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin ξ c
  /-- Every path ends in its cell of the subdivision. -/
  vertex_one_mem : ∀ c' : Σ n, cw'.cell n,
    path c' (stdSimplex.vertex 1) ∈ cw'.map c'.1 c'.2 '' Metric.ball 0 1

/-- The **subdivided Euler chain**.  Let the finite CW structure `cw'` on `X` be a cellular
subdivision of the finite CW structure `cw`, let `ξ` be an Euler chain of `cw`, and let `γ c'` be a
system of paths from `ξ` to the cells `c'` of `cw'`.  Then `ξ + ∑ c', (-1) ^ dim c' • γ c'` is an
Euler chain of `cw'`, whose points are the ends of the paths.

See more: turaev-surgery-formula-torsions-sw p.14
Convention: the construction in Turaev's paper on Euler structures and torsions of Reidemeister type, for the canonical map that the source names without defining it; the chain depends on the paths, and its Euler structure does not. -/
noncomputable def subdivide [T2Space X] (h : IsSubdivision cw' cw) (ξ : @EulerChain X _ cw fin)
    (γ : SubdivisionPaths cw' ξ) : @EulerChain X _ cw' fin' :=
  @EulerChain.mk X _ cw' fin'
    (@EulerChain.chain X _ cw fin ξ +
      @signedCellSum X _ cw' _ _ fun c' => simplexChain (γ.path c'))
    (fun c' => γ.path c' (stdSimplex.vertex 1)) γ.vertex_one_mem
    (by
      rw [map_add, d_signedCellSum_path (fin' := fin') h ξ γ.path (fun c' => ?_) γ.vertex_one_mem,
        add_sub_cancel]
      obtain ⟨c, hc, hc0⟩ := γ.exists_range_subset c'
      exact ⟨c, hc ⟨_, rfl⟩, hc0⟩)

end Published2.EulerStructure

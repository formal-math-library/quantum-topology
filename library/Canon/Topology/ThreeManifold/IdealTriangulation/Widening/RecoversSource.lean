import Canon.Topology.ThreeManifold.IdealTriangulation.Sanity

open Set Topology Filter
open scoped Manifold
noncomputable section
namespace IdealTetrahedralDecomposition
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- For a three-manifold `M` with a point, an `IdealTetrahedralDecomposition M` has at least one
tetrahedron: its number `n` of tetrahedra is positive, since every point of `M` comes from a point
of some tetrahedron. The binder `[Nonempty M]` is not in the source; where it fails (`M` empty)
the Lean allows `n = 0` (the empty gluing, as the module's docstring records). The source's list
`T₁, …, Tⱼ` (the first index read as 1) names at least one tetrahedron, so on nonempty `M` this
theorem recovers that the list is nonempty.

See more: thurston-gt3m-notes, §4.2 (printed p. 48, pdf p. 59), unnumbered.

Catalogue: qt-con-ideal-triangulation-of-a-3-manifold. -/
theorem n_pos_of_nonempty [Nonempty M] (T : IdealTetrahedralDecomposition M) : 0 < T.n := by
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (T.homeo.symm m : T.gluing.space)
  exact Fin.pos t

end IdealTetrahedralDecomposition
end

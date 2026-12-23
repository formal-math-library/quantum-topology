import Canon.Topology.PiecewiseLinear.SimplicialManifold

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- The faces of `PreAbstractSimplicialComplex.faceLink` agree with the source. Barrett–Westbury,
Invariants of piecewise-linear 3-manifolds, p. 16: the star of `σ` is the union of the simplices
of `K` which contain `σ` (Definition 4.1), and the link of `σ` is made of the simplices of the
star of `σ` that are disjoint from `σ` (Definition 4.2). A simplex `t` lies in that star when it
is a face of some `τ ∈ K` with `σ ⊆ τ`; it does not meet `σ` when `Disjoint σ t`. The
definition asks instead `t ∈ K`, `Disjoint σ t` and `σ ∪ t ∈ K`. The two agree for every `σ`,
a face of `K` or not. -/
theorem mem_link_faces_iff_exists_face_superset [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ t : Finset ι) :
    t ∈ (K.faceLink σ).faces ↔ t ∈ K.faces ∧ Disjoint σ t ∧ ∃ τ ∈ K.faces, σ ⊆ τ ∧ t ⊆ τ := by
  constructor
  · rintro ⟨ht, hd, hu⟩
    exact ⟨ht, hd, σ ∪ t, hu, Finset.subset_union_left, Finset.subset_union_right⟩
  · rintro ⟨ht, hd, τ, hτ, hστ, htτ⟩
    exact ⟨ht, hd, (K.isRelLowerSet_faces hτ).2 (Finset.union_subset hστ htτ)
      ((K.isRelLowerSet_faces ht).1.mono Finset.subset_union_right)⟩

/-- The polyhedron of `PreAbstractSimplicialComplex.faceLink` agrees with the source.
Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 4.2: the link of `σ`
is the union of the simplices of the star of `σ` that are disjoint from `σ`. Here the polyhedron
of the link is the space of its standard realisation `Geometry.SimplicialComplex.onFinsupp` over
`ℝ` in `ι →₀ ℝ`, the realisation this module uses, and a simplex `t` is realised as the convex
hull of the basis vectors `Finsupp.single i 1`, `i ∈ t`. That space is the union of the realised
simplices `t` of the star of `σ` (faces of some `τ ∈ K` with `σ ⊆ τ`) with `Disjoint σ t`, for
every `σ`, a face of `K` or not. -/
theorem space_onFinsupp_link_eq_iUnion [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) (K.faceLink σ)).space =
      ⋃ t ∈ {t : Finset ι | t ∈ K.faces ∧ Disjoint σ t ∧ ∃ τ ∈ K.faces, σ ⊆ τ ∧ t ⊆ τ},
        convexHull ℝ ((fun i => Finsupp.single i (1 : ℝ)) '' (t : Set ι)) := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hx⟩
    rw [Finset.coe_image] at hx
    exact ⟨t, (mem_link_faces_iff_exists_face_superset K σ t).1 ht, hx⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨t.image fun i => Finsupp.single i (1 : ℝ),
      ⟨t, (mem_link_faces_iff_exists_face_superset K σ t).2 ht, rfl⟩, ?_⟩
    rwa [Finset.coe_image]

end PreAbstractSimplicialComplex

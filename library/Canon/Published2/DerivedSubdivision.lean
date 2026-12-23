/-
The derived subdivision of a simplicial complex at chosen points of its simplices.
-/
import Canon.Lemmas.Links2.SimplicialComplex.Centres

/-!
# Derived subdivisions

A derived subdivision of a simplicial complex has one vertex in the interior of each simplex. Its
simplices are spanned by the vertices that belong to a chain `s₀ ⊂ … ⊂ sₙ` of simplices. For the
barycentric subdivision these vertices are the barycentres.

## Main definitions

* `Published2.DerivedSubdivision.IsCentreMap K c`: the map `c` chooses a point in the interior of
  every simplex.
* `Published2.DerivedSubdivision.derivedSubdivision K c hc`: the derived subdivision of `K` at these
  points.
-/

namespace Published2.DerivedSubdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The map `c` chooses a *centre* of every simplex `s` of the simplicial complex `K`: a point `c s`
in the interior of `s`.  Such a choice determines a derived subdivision of `K`, whose vertices are
the centres.

See more: standard textbooks
Convention: a simplex is given by its set of vertices; the values of `c` at other finite sets play no part. -/
def IsCentreMap (K : Geometry.SimplicialComplex ℝ E) (c : Finset E → E) : Prop :=
  ∀ s ∈ K.faces, c s ∈ OpenStar.simplexInterior s

/-- The **derived subdivision** of the simplicial complex `K` at the centres `c s` of its simplices
`s`: the simplicial complex with the centres as vertices in which the centres of the simplices of
every chain `s₀ ⊂ … ⊂ sₙ` span a simplex.

See more: standard textbooks -/
def derivedSubdivision (K : Geometry.SimplicialComplex ℝ E) (c : Finset E → E)
    (hc : IsCentreMap K c) : Geometry.SimplicialComplex ℝ E where
  faces := {x | ∃ C : Finset (Finset E), C.Nonempty ∧ (C : Set (Finset E)) ⊆ K.faces ∧
    IsChain (· ⊆ ·) (C : Set (Finset E)) ∧ (x : Set E) = c '' C}
  isRelLowerSet_faces := by
    classical
    rintro x ⟨C, hne, hC, h, hx⟩
    refine ⟨Finset.coe_nonempty.1 (hx ▸ (Finset.coe_nonempty.2 hne).image c), fun y hy hyne => ?_⟩
    have hyC : (y : Set E) = c '' (C.filter (c · ∈ y) : Finset (Finset E)) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
      refine ⟨fun hz => ?_, fun ⟨s, hs, hz⟩ => hz ▸ hs.2⟩
      obtain ⟨s, hs, rfl⟩ : z ∈ c '' C := hx ▸ hy hz
      exact ⟨s, ⟨hs, hz⟩, rfl⟩
    have hyne' : (c '' (C.filter (c · ∈ y) : Finset (Finset E))).Nonempty :=
      hyC ▸ Finset.coe_nonempty.2 hyne
    exact ⟨_, Finset.coe_nonempty.1 (Set.image_nonempty.1 hyne'),
      fun s hs => hC (Finset.mem_filter.1 hs).1, h.mono fun s hs => (Finset.mem_filter.1 hs).1, hyC⟩
  indep := fun {x} ⟨_, hne, hC, h, hx⟩ => affineIndependent_of_chain hc hne hC h hx
  inter_subset_convexHull := fun {x y} ⟨_, hneC, hC, hCc, hx⟩ ⟨_, hneD, hD, hDc, hy⟩ =>
    convexHull_inter_subset_of_chain hc hneC hneD hC hD hCc hDc hx hy

end Published2.DerivedSubdivision

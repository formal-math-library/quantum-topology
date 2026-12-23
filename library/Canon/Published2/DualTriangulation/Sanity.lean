/-
Tests for triangulations that are dual to a spine.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Published2.DualSpine.Basic.Sanity
import Canon.Published2.DualTriangulation
import Canon.Published2.DualTriangulation.Witnesses.Double
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron.Sanity

/-!
# Tests for triangulations that are dual to a spine

The triangulation of the 3-sphere by two tetrahedra is dual to the suspended edge graph of a
tetrahedron.  Isomorphic triangulations are dual to the same spines, whose vertices correspond to
the tetrahedra.  A point and a torus are dual to no triangulation.
-/

namespace Published2.DualTriangulationSanity

open DualTriangulation DualSpine Topology

variable {τ τ' : Type*} {g : TetrahedralGluing τ} {X : Type*} [TopologicalSpace X]

/-- Example. Every triangulation is dual to its own dual spine. -/
theorem isDual_dualSpine (g : TetrahedralGluing τ) : IsDual g (dualSpine g) :=
  ⟨Homeomorph.refl _⟩

/-- Example. The triangulation of the 3-sphere by two tetrahedra is dual to the suspension of the
edge graph of a tetrahedron, a special polyhedron with two vertices. -/
theorem isDual_doubledTetrahedron :
    IsDual Canon.Models.DoubledTetrahedron.doubleGluing SuspendedTetrahedronGraph.space :=
  nonempty_homeomorph_double

/-- Property. Only the topology of the spine counts. -/
theorem isDual_iff_of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsDual g X ↔ IsDual g Y :=
  ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Property. Isomorphic triangulations are dual to the same spines. -/
theorem isDual_iff_of_isIso {g' : TetrahedralGluing τ'} (h : g.IsIso g') :
    IsDual g X ↔ IsDual g' X := by
  obtain ⟨e, π, h⟩ := h
  obtain ⟨φ, hφ, -⟩ := TetrahedralGluing.exists_homeomorph_of_relabel h
  have hmem (p : g.space) : p ∈ dualSpine g ↔ φ p ∈ dualSpine g' := by
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep p
    rw [hφ, mk_mem_dualSpine_iff, mk_mem_dualSpine_iff]
    constructor
    · rintro ⟨i, j, hij, he, hle⟩
      exact ⟨π t i, π t j, (π t).injective.ne hij, by simpa using he, fun k => by
        simpa using hle ((π t)⁻¹ k)⟩
    · rintro ⟨i, j, hij, he, hle⟩
      exact ⟨(π t)⁻¹ i, (π t)⁻¹ j, (π t)⁻¹.injective.ne hij, he, fun k => by
        simpa using hle (π t k)⟩
  exact ⟨fun ⟨f⟩ => ⟨f.trans (φ.subtype hmem)⟩, fun ⟨f⟩ => ⟨f.trans (φ.subtype hmem).symm⟩⟩

/-- Property. The tetrahedra of a triangulation correspond to different vertices of each spine to
which it is dual. -/
theorem nonempty_embedding_spineVertices (h : IsDual g X) : Nonempty (τ ↪ spineVertices X) := by
  obtain ⟨e⟩ := h
  have hv (t : τ) : e.symm ⟨_, centre_mem g t⟩ ∈ spineVertices X := by
    obtain ⟨N, hN, hc, f, hx, h0⟩ := isSpinePointOfKind_centre g t
    refine ⟨e ⁻¹' N, e.continuous.continuousAt.preimage_mem_nhds (by simpa using hN),
      hc.preimage e.continuous, (e.subtype fun _ => Iff.rfl).trans f, by simpa using hx, ?_⟩
    rw [← h0]
    exact congrArg (fun y => (f y : Fin 3 → ℝ)) (Subtype.ext (e.apply_symm_apply _))
  refine ⟨fun t => ⟨_, hv t⟩, fun s t hst => ?_⟩
  have h1 := congrArg Subtype.val (e.symm.injective (congrArg Subtype.val hst))
  have h2 := TetrahedralGluing.eq_of_mk_eq_of_interior (fun i => by
    change (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).val i ≠ 0
    simp [stdSimplex.barycenter]) h1
  exact congrArg Sigma.fst h2

/-- Property. A space to which a finite triangulation is dual is compact and Hausdorff. -/
theorem compactSpace_and_t2Space_of_isDual [Finite τ] (h : IsDual g X) :
    CompactSpace X ∧ T2Space X := by
  obtain ⟨e⟩ := h
  have := g.compactSpace_space
  have := g.t2Space_space
  have : CompactSpace (dualSpine g) := isCompact_iff_compactSpace.1
    (BasicSanity.isClosed_dualSpine g).isCompact
  exact ⟨e.symm.compactSpace, e.symm.t2Space⟩

/-- Non-example. A single point is dual to no triangulation that has a tetrahedron. -/
theorem not_isDual_point [Nonempty τ] : ¬IsDual g PUnit := fun h => by
  obtain ⟨f⟩ := nonempty_embedding_spineVertices h
  obtain ⟨N, -, -, e, -, -⟩ := (f (Classical.arbitrary τ)).2
  obtain ⟨y, hy, h0⟩ := SpecialPolyhedron.Sanity.exists_ne_zero.2.2
  have hz : (0 : Fin 3 → ℝ) ∈ SpineModel.vertexCone :=
    (mem_vertexCone_iff 0).2 ⟨0, 1, by decide, 0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
  exact h0 (congrArg Subtype.val (e.symm.injective (Subsingleton.elim (e.symm ⟨y, hy⟩)
    (e.symm ⟨0, hz⟩))))

/-- Non-example. The torus, a surface without singular points, is dual to no triangulation that has
a tetrahedron. -/
theorem not_isDual_torus [Nonempty τ] : ¬IsDual g (Circle × Circle) := fun h => by
  obtain ⟨f⟩ := nonempty_embedding_spineVertices h
  have h1 : (f (Classical.arbitrary τ)).1 ∈ spineSingularSet (Circle × Circle) :=
    .inr (f (Classical.arbitrary τ)).2
  rw [SpecialPolyhedron.Sanity.spineSingularSet_torus] at h1
  exact h1

end Published2.DualTriangulationSanity

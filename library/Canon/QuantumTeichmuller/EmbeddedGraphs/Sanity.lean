/-
Tests of the combinatorial types of the fat graphs of a surface and of its embedded marked
graphs: the rules, the triangle, the square, the hexagon, the sphere with three punctures and
the torus with one puncture.
-/
import Canon.QuantumTeichmuller.EmbeddedGraphs
import Canon.Lemmas.QuantumTeichmuller.EmbeddedGraphs
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding

/-!
# Tests of the combinatorial types and of the embedded marked graphs

The first section gives the rules.  Two ideal triangulations have the same combinatorial type
exactly when a mapping class carries one to the other up to the indices of the edges; the types
are finitely many; the markings of a type are the numberings of one of its graphs up to the
symmetries of the graph.  The set of embedded marked graphs is stable under the mapping classes
and its orbits are the types; the sets that arise from the choices of markings are described
without the choice, and two choices differ by a renumbering for each type.

The examples are the triangle, with one type, two markings and three embedded marked graphs;
the square, whose two triangulations have the same type; the hexagon, where a fan and an inner
triangle give two types; the sphere with three punctures, with two types at least, on which the
graph with two vertices and three edges between them has one marking; and the torus with one
puncture, where the elliptic involution fixes an embedded marked graph.
-/

namespace FareySet

namespace EmbeddedGraphsSanity

open IdealTriangulation Polygon

/-! ### Rules -/

section Rules

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

variable {T T' : IdealTriangulation G p cusp ι} {m : ∀ t : GraphType G p cusp ι, t.Marking}

/-- Property. Two ideal triangulations are dual to graphs of the same combinatorial type exactly
when a mapping class carries the first to the second with its edges indexed otherwise. -/
theorem graphType_eq_iff_exists_reindex (T T' : IdealTriangulation G p cusp ι) :
    T.graphType = T'.graphType ↔
      ∃ (φ : orderNormalizer G C) (π : Equiv.Perm ι), φ • T = T'.reindex π :=
  IdealTriangulation.graphType_eq_iff_exists_reindex

/-- Property. The combinatorial type is unchanged by the mapping classes and by the indexing of
the edges. -/
theorem graphType_smul_reindex (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (π : Equiv.Perm ι) : (φ • T.reindex π).graphType = T.graphType := by
  rw [graphType_smul, graphType_reindex]

/-- Property. A marked graph has an underlying graph: the combinatorial type is a function of
the object of the modular groupoid, and every type is reached. -/
theorem exists_surjective_graphType :
    ∃ f : modularGroupoid G p cusp ι → GraphType G p cusp ι, Function.Surjective f ∧
      ∀ T : IdealTriangulation G p cusp ι, f T.modularClass = T.graphType := by
  refine ⟨Quotient.lift (s := modularSetoid G p cusp ι) (fun T => T.graphType)
    (fun T T' h => graphType_eq_of_modularClass_eq (Quotient.sound h)), fun t => ?_, fun T => rfl⟩
  obtain ⟨T, rfl⟩ := exists_graphType_eq t
  exact ⟨T.modularClass, rfl⟩

/-- Property. A surface whose ideal triangulations have finitely many edges has finitely many
combinatorial types of three-valent fat graphs. -/
theorem finite_graphType [Finite ι] : Finite (GraphType G p cusp ι) :=
  FareySet.finite_graphType

/-- Property. The markings of the combinatorial type of a triangulation are the numberings of
its edges, up to the mapping classes: the classes in the modular groupoid of the triangulation
with its edges indexed in all ways. -/
theorem exists_marking_eq_iff (T : IdealTriangulation G p cusp ι)
    (a : modularGroupoid G p cusp ι) :
    (∃ b : T.graphType.Marking, b.1 = a) ↔
      ∃ π : Equiv.Perm ι, a = (T.reindex π).modularClass :=
  FareySet.exists_marking_eq_iff T a

/-- Property. Two numberings of the edges of a graph give the same marking exactly when a
symmetry of the graph, a mapping class that carries the triangulation to itself up to the
indices of the edges, moves the first numbering to the second. -/
theorem modularClass_reindex_eq_iff (T : IdealTriangulation G p cusp ι) (π ρ : Equiv.Perm ι) :
    (T.reindex π).modularClass = (T.reindex ρ).modularClass ↔
      ∃ φ : orderNormalizer G C, φ • T = T.reindex (ρ * π⁻¹) := by
  rw [modularClass_eq_iff]
  constructor
  · rintro ⟨φ, h⟩
    refine ⟨φ, ?_⟩
    rw [smul_reindex] at h
    have h1 := congrArg (fun U => U.reindex π⁻¹) h
    simp only [reindex_reindex, mul_inv_cancel, reindex_one] at h1
    exact h1
  · rintro ⟨φ, h⟩
    exact ⟨φ, by rw [smul_reindex, h, reindex_reindex, inv_mul_cancel_right]⟩

/-- Property. Every combinatorial type has a marking. -/
theorem nonempty_marking (t : GraphType G p cusp ι) : Nonempty t.Marking := by
  obtain ⟨T, rfl⟩ := exists_graphType_eq t
  exact ⟨⟨T.modularClass, T, rfl, rfl⟩⟩

/-- Property. The mapping classes act on the embedded marked graphs. -/
theorem smul_mem_embeddedGraphs_iff (φ : orderNormalizer G C) :
    φ • T ∈ embeddedGraphs m ↔ T ∈ embeddedGraphs m :=
  FareySet.smul_mem_embeddedGraphs_iff φ

/-- Property. The orbits of the mapping classes on the embedded marked graphs are the
combinatorial types: the combinatorial type gives a bijection of the set of the orbits onto the
set of the types. -/
theorem exists_orbitQuotient_equiv_graphType (m : ∀ t : GraphType G p cusp ι, t.Marking) :
    ∃ Γ : SubMulAction (orderNormalizer G C) (IdealTriangulation G p cusp ι),
      (Γ : Set (IdealTriangulation G p cusp ι)) = embeddedGraphs m ∧
      ∃ e : MulAction.orbitRel.Quotient (orderNormalizer G C) Γ ≃ GraphType G p cusp ι,
        ∀ T : Γ, e (Quotient.mk'' T) = (T : IdealTriangulation G p cusp ι).graphType :=
  FareySet.exists_orbitQuotient_equiv_graphType m

/-- Property. The sets of embedded marked graphs, for all the choices of markings, are the sets
of triangulations with indexed edges that are stable under the mapping classes, contain a
triangulation of every combinatorial type, and in which two triangulations of the same type
differ by a mapping class. -/
theorem exists_embeddedGraphs_eq_iff (Γ : Set (IdealTriangulation G p cusp ι)) :
    (∃ m : ∀ t : GraphType G p cusp ι, t.Marking, embeddedGraphs m = Γ) ↔
      (∀ φ : orderNormalizer G C, ∀ T ∈ Γ, φ • T ∈ Γ) ∧
      (∀ t : GraphType G p cusp ι, ∃ T ∈ Γ, T.graphType = t) ∧
      ∀ T ∈ Γ, ∀ T' ∈ Γ, T.graphType = T'.graphType →
        ∃ φ : orderNormalizer G C, φ • T = T' :=
  FareySet.exists_embeddedGraphs_eq_iff Γ

/-- Property. Every embedded graph carries its numbers in a way fixed up to the symmetries of
the graph: every triangulation has an indexing of its edges that makes it an embedded marked
graph, and another indexing does so exactly when a mapping class that preserves the
triangulation moves the indices in this way. -/
theorem reindex_mem_embeddedGraphs_iff (m : ∀ t : GraphType G p cusp ι, t.Marking)
    (T : IdealTriangulation G p cusp ι) :
    ∃ π : Equiv.Perm ι, T.reindex π ∈ embeddedGraphs m ∧ ∀ ρ : Equiv.Perm ι,
      (T.reindex π).reindex ρ ∈ embeddedGraphs m ↔
        ∃ φ : orderNormalizer G C, φ • T.reindex π = (T.reindex π).reindex ρ := by
  obtain ⟨π, hπ⟩ := exists_reindex_mem_embeddedGraphs m T
  exact ⟨π, hπ, fun ρ => FareySet.reindex_mem_embeddedGraphs_iff hπ ρ⟩

/-- Property. Every triangulation with indexed edges is an embedded marked graph for some choice
of the markings. -/
theorem exists_mem_embeddedGraphs (T : IdealTriangulation G p cusp ι) :
    ∃ m : ∀ t : GraphType G p cusp ι, t.Marking, T ∈ embeddedGraphs m :=
  FareySet.exists_mem_embeddedGraphs T

/-- Property. The choice of the markings is harmless: for two choices there is, for every
combinatorial type, a permutation of the indices such that re-indexing by it maps the embedded
marked graphs of this type for the first choice onto those for the second. -/
theorem exists_perm_forall_mem_embeddedGraphs_iff
    (m m' : ∀ t : GraphType G p cusp ι, t.Marking) :
    ∃ π : GraphType G p cusp ι → Equiv.Perm ι, ∀ T : IdealTriangulation G p cusp ι,
      T ∈ embeddedGraphs m ↔ T.reindex (π T.graphType) ∈ embeddedGraphs m' :=
  FareySet.exists_perm_forall_mem_embeddedGraphs_iff m m'

/-- Link with the marked embeddings.  The embedded marked graphs of type `t` are the images of the
marked embeddings of the marking chosen for `t`. -/
theorem mem_embeddedGraphs_iff_exists_image (m : ∀ t : GraphType G p cusp ι, t.Marking)
    (T : IdealTriangulation G p cusp ι) :
    T ∈ embeddedGraphs m ↔ ∃ e : MarkedEmbedding (m T.graphType).1, e.image = T :=
  ⟨MarkedEmbedding.exists_image_eq, fun ⟨e, he⟩ =>
    (congrArg IdealTriangulation.modularClass he).symm.trans e.modularClass_image⟩

end Rules

/-! ### Polygons -/

section Polygons

/-- Value. The triangle has exactly one combinatorial type, that of the graph with one vertex
dual to it: every ideal triangulation of the triangle has the type of the triangle. -/
theorem triangle_graphType
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 3)) :
    T.graphType = triangle.graphType :=
  graphType_eq_triangle T

/-- Non-example. With two indices, one less than the number of the sides, the triangle has no
ideal triangulation and so no combinatorial type: the indices must be as many as the edges. -/
theorem triangle_isEmpty_graphType :
    IsEmpty (GraphType (⊥ : Subgroup (Equiv.Perm (Fin 3)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 2))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 2)) (Fin 2)) :=
  ⟨fun t => by
    obtain ⟨T, -⟩ := exists_graphType_eq t
    exact not_triangulation_fin_two T⟩

/-- Value. The embedded marked graphs of the triangle, for any choice of the marking, are three
of its six numberings: the triangle with its sides indexed through the permutations of one
sign, which the three rotations permute. -/
theorem triangle_mem_embeddedGraphs (m : ∀ t : GraphType _ _ _ (Fin 3), t.Marking) :
    ∃ ε : ℤˣ, ∀ T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 3),
      T ∈ embeddedGraphs m ↔
        ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = ε ∧ T = triangle.reindex σ := by
  obtain ⟨π, hπ⟩ := exists_reindex_mem_embeddedGraphs m triangle
  refine ⟨Equiv.Perm.sign π, fun T => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_eq_triangle_reindex T
  rw [reindex_triangle_mem_embeddedGraphs_iff hπ]
  constructor
  · intro h
    exact ⟨σ, h, rfl⟩
  · rintro ⟨σ', h, h'⟩
    rw [(reindex_eq_reindex_iff triangle _ _).mp h']
    exact h

/-- Non-example. If the triangle with its sides indexed in the given way is an embedded marked
graph, the triangle with the indices of two sides exchanged is not: no rotation exchanges two
sides, so the two numberings are different markings. -/
theorem triangle_not_mem_embeddedGraphs (m : ∀ t : GraphType _ _ _ (Fin 3), t.Marking)
    (h : triangle ∈ embeddedGraphs m) :
    triangle.reindex (Equiv.swap (0 : Fin 3) 1) ∉ embeddedGraphs m := by
  rw [← reindex_one triangle] at h
  rw [reindex_triangle_mem_embeddedGraphs_iff h]
  decide

/-- Value. The combinatorial type of the triangle has exactly two markings: the numbering of
the sides in the order of the orientation, and the one in the opposite order.  A reflection
would exchange them, but the mapping classes preserve the orientation. -/
theorem triangle_marking :
    ∃ a b : triangle.graphType.Marking,
      a ≠ b ∧ ∀ c : triangle.graphType.Marking, c = a ∨ c = b := by
  have key : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
      (triangle.reindex σ).modularClass = triangle.modularClass := by
    intro σ hσ
    obtain ⟨φ, hφ⟩ := (exists_smul_triangle_eq_reindex_iff σ).mpr hσ
    rw [← hφ, modularClass_smul]
  have key' : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ ≠ 1 →
      (triangle.reindex σ).modularClass =
        (triangle.reindex (Equiv.swap (0 : Fin 3) 1)).modularClass := by
    intro σ hσ
    have h1 : Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 3) 1) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · exact absurd h hσ
      · rw [Equiv.Perm.sign_mul, h]
        decide
    obtain ⟨φ, hφ⟩ := (exists_smul_triangle_eq_reindex_iff _).mpr h1
    have h2 : φ • triangle.reindex (Equiv.swap (0 : Fin 3) 1) = triangle.reindex σ := by
      rw [smul_reindex, hφ, reindex_reindex, mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [← h2, modularClass_smul]
  refine ⟨⟨triangle.modularClass, triangle, rfl, rfl⟩,
    ⟨(triangle.reindex (Equiv.swap (0 : Fin 3) 1)).modularClass, _, graphType_reindex _ _, rfl⟩,
    fun hab => ?_, fun c => ?_⟩
  · have h1 : triangle.modularClass =
        (triangle.reindex (Equiv.swap (0 : Fin 3) 1)).modularClass := congrArg Subtype.val hab
    obtain ⟨φ, hφ⟩ := modularClass_eq_iff.mp h1
    have h2 := (exists_smul_triangle_eq_reindex_iff _).mp ⟨φ, hφ⟩
    revert h2
    decide
  · obtain ⟨σ, hσ⟩ := (FareySet.exists_marking_eq_iff triangle c.1).mp ⟨c, rfl⟩
    by_cases h : Equiv.Perm.sign σ = 1
    · exact Or.inl (Subtype.ext (hσ.trans (key σ h)))
    · exact Or.inr (Subtype.ext (hσ.trans (key' σ h)))

/-- Example. The two triangulations of the square are dual to graphs of the same combinatorial
type, although they do not have the same edges: the quarter-turn carries one diagonal to the
other. -/
theorem square_graphType :
    (square true).graphType = (square false).graphType ∧
      ¬ ∀ s : Sym2 (Fin 4), (square true).IsEdge s ↔ (square false).IsEdge s :=
  ⟨graphType_eq_iff.mpr ⟨squareRotation, squareRotation_smul_isEdge_iff true⟩,
    not_forall_square_isEdge_iff⟩

/-- Non-example. The hexagon cut by the three diagonals from one vertex and the hexagon cut by
an inner triangle are dual to graphs of different combinatorial types: in the first the four
faces form a chain, in the second one face meets the three others. -/
theorem hexagon_graphType_ne : (hexagon true).graphType ≠ (hexagon false).graphType :=
  fun h => not_exists_smul_hexagon_isEdge_iff (graphType_eq_iff.mp h)

/-- Example. Every set of embedded marked graphs of the hexagon contains a marked graph of the
type of the fan and one of the type of the inner triangle, and no mapping class carries the
first to the second. -/
theorem hexagon_exists_mem_embeddedGraphs (m : ∀ t : GraphType _ _ _ (Fin 9), t.Marking) :
    ∃ T ∈ embeddedGraphs m, ∃ T' ∈ embeddedGraphs m,
      T.graphType = (hexagon true).graphType ∧ T'.graphType = (hexagon false).graphType ∧
        ∀ φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6), φ • T ≠ T' := by
  obtain ⟨T, hT, ht⟩ := exists_mem_embeddedGraphs_graphType_eq m (hexagon true).graphType
  obtain ⟨T', hT', ht'⟩ := exists_mem_embeddedGraphs_graphType_eq m (hexagon false).graphType
  refine ⟨T, hT, T', hT', ht, ht', fun φ hφ => hexagon_graphType_ne ?_⟩
  rw [← ht, ← ht', ← hφ, graphType_smul]

end Polygons

/-! ### Punctured surfaces -/

section Punctured

open Modular

open scoped MatrixGroups

/-- Example. The sphere with three punctures has two combinatorial types at least: the flip of
the Farey triangulation in an edge is dual to a graph with two loops joined by an edge, the
Farey triangulation to a graph with two vertices joined by three edges. -/
theorem thricePuncturedSphere_graphType_ne :
    ∃ T' : ModelTriangulation sanov Cusp (Fin 3),
      thricePuncturedSphere.IsFlip T' 0 ∧ T'.graphType ≠ thricePuncturedSphere.graphType := by
  obtain ⟨T', h, -⟩ := exists_isFlip_thricePuncturedSphere
  exact ⟨T', h, fun he => not_exists_smul_eq_reindex_of_isFlip h
    (IdealTriangulation.graphType_eq_iff_exists_reindex.mp he)⟩

/-- Value. On the sphere with three punctures the combinatorial type of the graph with two
vertices joined by three edges has one marking only, since the mapping classes permute its edges
in all ways: for every choice of the markings, the Farey triangulation with its edges indexed in
any of the six ways is an embedded marked graph. -/
theorem thricePuncturedSphere_mem_embeddedGraphs (m : ∀ t : GraphType _ _ _ (Fin 3), t.Marking)
    (σ : Equiv.Perm (Fin 3)) :
    Subsingleton thricePuncturedSphere.graphType.Marking ∧
      thricePuncturedSphere.reindex σ ∈ embeddedGraphs m := by
  have key : ∀ a : thricePuncturedSphere.graphType.Marking,
      a.1 = thricePuncturedSphere.modularClass := by
    intro a
    obtain ⟨π, hπ⟩ := (FareySet.exists_marking_eq_iff thricePuncturedSphere a.1).mp ⟨a, rfl⟩
    rw [hπ, modularClass_thricePuncturedSphere_reindex_eq]
  refine ⟨⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩, ?_⟩
  rw [mem_embeddedGraphs_iff, modularClass_thricePuncturedSphere_reindex_eq, graphType_reindex,
    key]

/-- Value. The mapping classes do not act freely on the embedded marked graphs: on the torus
with one puncture, every set of embedded marked graphs contains a graph fixed by a mapping
class other than the identity, the elliptic involution. -/
theorem puncturedTorus_exists_smul_eq
    (m : ∀ t : GraphType torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3), t.Marking) :
    ∃ T ∈ embeddedGraphs m, ∃ φ : orderNormalizer torusGroup Cusp,
      (¬ ∃ g : torusGroup, ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x) ∧ φ • T = T := by
  obtain ⟨φ, hφ, hfix⟩ := exists_smul_puncturedTorus_eq
  obtain ⟨π, hπ⟩ := exists_reindex_mem_embeddedGraphs m puncturedTorus
  exact ⟨_, hπ, φ, hφ, by rw [smul_reindex, hfix]⟩

end Punctured

end EmbeddedGraphsSanity

end FareySet

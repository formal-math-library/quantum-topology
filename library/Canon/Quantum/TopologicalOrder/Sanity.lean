import Canon.Quantum.TopologicalOrder
import Canon.Quantum.HamiltonianSchema.Sanity
import Canon.Quantum.GroundSpace.Sanity
import Canon.Lemmas.Quantum.ConnectedBeyond
import Canon.Lemmas.Quantum.StarTermsTetrahedron
import Canon.Lemmas.Quantum.TopologicalOrder
import Canon.Lemmas.Quantum.ToricCodeStable
import Canon.Lemmas.Quantum.NeighbourSchema
import Canon.Lemmas.Quantum.VertexCode
import Canon.Lemmas.Topology.SpherePuncture
import Canon.Lemmas.Triangulation.SphereApex
import Canon.Lemmas.Triangulation.SphereFan
import Mathlib.Tactic

/-!
# Tests for stable Hamiltonian schemas

The two axioms on subspaces: the line of a state satisfies the error correction axiom on every
region, every subspace satisfies it on the empty region, and a subspace with two basis states
that differ on the region fails it; the four-qubit code, of dimension two, satisfies it on each
qubit and fails it on two qubits; the line of a basis state is homogeneous with every
subspace whose vectors look like that state on the region, and it is not homogeneous with the
whole space.

Regions: the part of a triangulated space within no edge of a vertex is the vertex; on a
triangulated sphere the part within `r` edges of a vertex lies in an open disk as soon as some
vertex is farther away, and a compact space does not. On a sphere with four vertices the part
within two edges of a vertex is the whole sphere.

Homogeneity at work: the neighbour schema, whose term at a vertex charges the qubits of its
neighbours, satisfies the error correction axiom on every region of every surface, its ground
states being the multiples of `|0…0⟩`, and it is not stable, for the terms near a vertex leave
its qubit free.

The toric code: the schema with the qubits on the edges is stable for all positive couplings,
the two axioms holding on every disk without a hole of every triangulated surface.

Schemas: below the scale zero nothing is asked of a Hamiltonian, and a smaller scale asks
less; the schema without terms on qubits fails the axioms on the sphere with four vertices at
the scale zero; the product-state schema is stable; so is the schema with weights read off the
closed stars, which is not gapped; a stable schema rescaled by a positive number is stable;
the schema without terms is not stable on qubits, and it is stable on qudits with one state.
With the qubits on the edges the schema without terms fails only from the radius one on, on
spheres with many vertices: the scale that grows with the number of vertices is at work.

The open disk at work: on the boundary of the tetrahedron the part within one edge of a vertex
is the whole sphere and lies in no open disk. The star terms of the toric code, a schema with a
degenerate ground space there, satisfy the two axioms at every scale, while their ground space
fails the error correction axiom on the region of radius one, all six edges.

A degenerate ground space on regions that are not empty: with a qubit on each vertex of the
boundary of the tetrahedron, the region of radius `0` about a vertex is the qubit of that
vertex, it lies in an open disk, and the two axioms are asked of it. The schema without terms
fails them there. The vertex code, whose ground states there are the states fixed by `XXXX` and
by `ZZZZ`, the four-qubit code that detects one error, satisfies them at every scale; its
ground space fails the error correction axiom on the four qubits together, so it is no line.

Disks without holes: on the boundary of the tetrahedron, and about a vertex next to one joined
to all, the vertices beyond any distance are joined to one another. On a sphere with seven
vertices the part within one edge of the vertex `0` separates the two vertices beyond it, a
hole, while the three vertices beyond one edge of the vertex `5` are joined. On a connected
complex the condition is that the vertices beyond the distance span a connected graph.

A surface with two components: only the component of the vertex counts. On two disjoint
spheres, each the boundary of a tetrahedron, the vertices of the component of a vertex beyond
any distance are joined to one another, while all the vertices other than that vertex are not;
each vertex lies in an open disk, and the two axioms are asked of the region of radius `0`
about it: with a qubit on each vertex the schema without terms fails them there.
-/

namespace Quantum

namespace HamiltonianSchema.IsStable.Test

open HamiltonianSchema.Test

/-! ### The two axioms on subspaces -/

section Subspaces

variable {X : Type} [Fintype X] [DecidableEq X] {L : X → Type} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The line of a state: the subspace of its multiples. -/
def line (ψ₀ : EuclideanSpace ℂ (∀ x, L x)) : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)) :=
  ℂ ∙ ψ₀

/-- The basis state of a configuration of the sites. -/
noncomputable def ket (x : ∀ x, L x) : EuclideanSpace ℂ (∀ x, L x) :=
  EuclideanSpace.single x 1

/-- The state `|x⟩ + |y⟩` of two configurations of the sites. -/
noncomputable def cat (x y : ∀ x, L x) : EuclideanSpace ℂ (∀ x, L x) :=
  ket x + ket y

/-- The four-qubit code: the plane of the states `|0000⟩ + |1111⟩` and `|0011⟩ + |1100⟩` of
four qubits. -/
noncomputable def fourQubitCode : Submodule ℂ (EuclideanSpace ℂ (Fin 4 → Fin 2)) :=
  line (cat (fun _ => 0) (fun _ => 1)) ⊔
    line (cat (fun j => if j < 2 then 0 else 1) (fun j => if j < 2 then 1 else 0))

/-- A line satisfies the error correction axiom on every region: a space of dimension one has
no two states to tell apart. -/
theorem isTQO1_line (X : Type) [Fintype X] [DecidableEq X] (L : X → Type)
    [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] (ψ₀ : EuclideanSpace ℂ (∀ x, L x))
    (A : Finset X) : IsTQO1 (line ψ₀) A :=
  Quantum.isTQO1_span_singleton X L ψ₀ A

/-- Every subspace satisfies the error correction axiom on the empty region: an operator on no
site is a multiple of the identity. -/
theorem isTQO1_empty (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) : IsTQO1 G ∅ :=
  Quantum.isTQO1_empty G

/-- The error correction axiom on a region gives it on every smaller region. -/
theorem isTQO1_mono {G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))} {A A' : Finset X}
    (hG : IsTQO1 G A') (h : A ⊆ A') : IsTQO1 G A :=
  Quantum.isTQO1_mono hG h

/-- The plane of the basis states of two configurations fails the error correction axiom on
every region with a site at which the configurations differ: the projector onto the value of
the first at that site tells the two states apart. -/
theorem not_isTQO1_line_sup (A : Finset X) (x₀ : X) (hx₀ : x₀ ∈ A) (x y : ∀ x, L x)
    (hxy : x x₀ ≠ y x₀) : ¬ IsTQO1 (line (ket x) ⊔ line (ket y)) A :=
  Quantum.not_isTQO1_of_single_mem _ A x₀ hx₀ x y hxy
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

/-- One qubit: the space of the two basis states fails the error correction axiom on the
site. -/
theorem not_isTQO1_qubit :
    ¬ IsTQO1 (line (ket fun _ : Unit => (0 : Fin 2)) ⊔ line (ket fun _ => 1)) Finset.univ :=
  not_isTQO1_line_sup Finset.univ () (Finset.mem_univ _) (fun _ => 0) (fun _ => 1) (by decide)

/-- An error detecting code. The four-qubit code, a space of dimension two, satisfies the error
correction axiom on each single qubit: no operator on one qubit tells two states of the code
apart. -/
theorem isTQO1_fourQubitCode (i : Fin 4) : IsTQO1 fourQubitCode {i} :=
  Quantum.isTQO1_span_pair_add {i} (fun _ => 0) (fun _ => 1) (fun j => if j < 2 then 0 else 1)
    (fun j => if j < 2 then 1 else 0) (by revert i; decide) (by revert i; decide)
    (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)
    (by revert i; decide)

/-- The two states that span the four-qubit code are orthogonal and not zero, so that the code
has dimension two. -/
theorem fourQubitCode_orthogonal :
    inner ℂ (cat (fun _ : Fin 4 => (0 : Fin 2)) (fun _ => 1))
        (cat (fun j : Fin 4 => if j < 2 then (0 : Fin 2) else 1)
          (fun j => if j < 2 then 1 else 0)) = 0 ∧
      cat (fun _ : Fin 4 => (0 : Fin 2)) (fun _ => 1) ≠ 0 ∧
      cat (fun j : Fin 4 => if j < 2 then (0 : Fin 2) else 1)
        (fun j => if j < 2 then 1 else 0) ≠ 0 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · simp only [cat, ket, inner_add_left, inner_add_right, inner_single_single]
    simp (config := {decide := true})
  · have h1 := congrArg (fun φ : EuclideanSpace ℂ (Fin 4 → Fin 2) => φ.ofLp fun _ => 0) h
    simp (config := {decide := true}) [cat, ket] at h1
  · have h1 := congrArg (fun φ : EuclideanSpace ℂ (Fin 4 → Fin 2) =>
      φ.ofLp fun j => if j < 2 then 0 else 1) h
    simp (config := {decide := true}) [cat, ket] at h1

/-- The four-qubit code detects errors on one qubit only: it fails the error correction axiom
on the first two qubits, where flipping both turns `|0000⟩ + |1111⟩` into `|0011⟩ + |1100⟩`. -/
theorem not_isTQO1_fourQubitCode_pair : ¬ IsTQO1 fourQubitCode {0, 1} := by
  intro h
  obtain ⟨z, hz⟩ := h (Matrix.of fun u v => if ∀ j, u j ≠ v j then 1 else 0)
  have h1 := hz (cat (fun j => if j < 2 then 0 else 1) (fun j => if j < 2 then 1 else 0))
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    (cat (fun _ => 0) (fun _ => 1))
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  simp only [cat, ket, map_add, inner_add_left, inner_add_right, inner_single_localOpOn_single,
    inner_single_single, Matrix.of_apply] at h1
  simp (config := {decide := true}) at h1

/-- A subspace is homogeneous with itself on every region. -/
theorem isTQO2_refl (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) (A : Finset X) :
    IsTQO2 G G A :=
  Quantum.isTQO2_refl G A

/-- Two non-zero subspaces are homogeneous on the empty region: an operator on no site is a
multiple of the identity, and it annihilates a non-zero subspace only when it is zero. -/
theorem isTQO2_empty {G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))} (hG : G ≠ ⊥)
    (hG' : G' ≠ ⊥) : IsTQO2 G G' ∅ := by
  intro M
  have u : ∀ i : (∅ : Finset X), L i := fun i => absurd i.2 (Finset.notMem_empty _)
  obtain ⟨ψ, hψ, hψ0⟩ := (Submodule.ne_bot_iff G).1 hG
  obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff G').1 hG'
  rw [localOpOn_empty M u]
  have key : ∀ χ : EuclideanSpace ℂ (∀ x, L x), χ ≠ 0 →
      (M u u • (1 : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))) χ = 0 →
        M u u = 0 := fun χ hχ h => by
    rw [smul_apply, one_apply_eq_self, smul_eq_zero] at h
    exact h.resolve_right hχ
  have key0 : M u u = 0 → ∀ χ : EuclideanSpace ℂ (∀ x, L x),
      (M u u • (1 : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))) χ = 0 :=
    fun h χ => by rw [smul_apply, one_apply_eq_self, h, zero_smul]
  exact ⟨fun h χ _ => key0 (key ψ hψ0 (h ψ hψ)) χ, fun h χ _ => key0 (key φ hφ0 (h φ hφ)) χ⟩

/-- Homogeneity for a product state. Let `G'` be a subspace that contains the basis state of a
configuration `x₀` and whose vectors have coordinates only at configurations that agree with
`x₀` on the region `A`. Then the line of the basis state and `G'` are homogeneous on `A`: on
`A` the vectors of `G'` look like the basis state. -/
theorem isTQO2_line (x₀ : ∀ x, L x) (G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)))
    (A : Finset X) (hG' : ∀ ψ ∈ G', ∀ w, (∃ i ∈ A, w i ≠ x₀ i) → ψ.ofLp w = 0)
    (h0' : ket x₀ ∈ G') : IsTQO2 (line (ket x₀)) G' A := by
  refine Quantum.isTQO2_of_single x₀ _ G' A (fun ψ hψ w hw => ?_)
    (Submodule.mem_span_singleton_self _) hG' h0'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hψ
  simp [ket, hw]

/-- Failure of homogeneity. On a region with a site `x₀`, the line of a basis state and the
whole space are not homogeneous when some configuration differs from that of the basis state at
`x₀`: the projector onto the other value at `x₀` annihilates the line and not the space. -/
theorem not_isTQO2_line_top (A : Finset X) (x₀ : X) (hx₀ : x₀ ∈ A) (x y : ∀ x, L x)
    (hxy : x x₀ ≠ y x₀) : ¬ IsTQO2 (line (ket x)) ⊤ A :=
  Quantum.not_isTQO2_single_top A x₀ hx₀ x y hxy

/-- One qubit: the line of the state `0` and the whole space are not homogeneous on the
site. -/
theorem not_isTQO2_qubit :
    ¬ IsTQO2 (line (ket fun _ : Unit => (0 : Fin 2))) ⊤ Finset.univ :=
  not_isTQO2_line_top Finset.univ () (Finset.mem_univ _) (fun _ => 0) (fun _ => 1) (by decide)

end Subspaces

/-! ### Regions -/

section Regions

variable {Y : Type} [TopologicalSpace Y]

/-- The closed face of a vertex is the vertex. -/
private theorem closedFace_vertex {n : ℕ} (v : Fin n) :
    AbstractSimplicialComplex.closedFace ({v} : Finset (Fin n)) = {Pi.single v 1} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 : ∀ i, i ≠ v → x i = 0 := fun i hi => by
      by_contra h
      exact hi (Finset.mem_singleton.1
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hx h))
    first
    | have hsum : ∑ i, x i = 1 := by
        first
        | exact hx.1.2
        | exact hx.2.1
        | exact hx.2.2
      rw [Finset.sum_eq_single v (fun i _ hi => h0 i hi) (by simp)] at hsum
      funext i
      by_cases hi : i = v
      · rw [hi, hsum, Pi.single_eq_same]
      · rw [h0 i hi, Pi.single_eq_of_ne hi]
    | simpa [AbstractSimplicialComplex.closedFace] using hx
  · rintro rfl
    first
    | exact ⟨single_mem_stdSimplex ℝ v,
        fun i hi => Pi.single_eq_of_ne (fun e => hi (Finset.mem_singleton.2 e)) 1⟩
    | (simp [AbstractSimplicialComplex.closedFace]; done)

/-- The simplex of a vertex of a triangulation is a point. -/
private theorem exists_simplex_vertex (T : TriangulationB Y) (w : Fin T.numVertices) :
    ∃ p, T.simplex {w} = {p} := by
  have hf : (Pi.single w 1 : Fin T.numVertices → ℝ) ∈
      AbstractSimplicialComplex.closedFace ({w} : Finset (Fin T.numVertices)) := by
    rw [closedFace_vertex]
    exact Set.mem_singleton _
  have hm : (Pi.single w 1 : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization :=
    Set.mem_iUnion₂.2 ⟨{w}, T.complex.singleton_mem w, hf⟩
  refine ⟨T.toHomeomorph ⟨_, hm⟩,
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨_, hm⟩, hf, rfl⟩, ?_⟩⟩
  rintro _ ⟨b, hb, rfl⟩
  have hb' : (b : Fin T.numVertices → ℝ) ∈
      AbstractSimplicialComplex.closedFace ({w} : Finset (Fin T.numVertices)) := hb
  rw [closedFace_vertex, Set.mem_singleton_iff] at hb'
  exact congrArg T.toHomeomorph (Subtype.ext hb')

/-- Distinct vertices of a triangulation are distinct points. -/
private theorem eq_of_simplex_vertex_eq (T : TriangulationB Y) {v w : Fin T.numVertices}
    (h : T.simplex {v} = T.simplex {w}) : v = w := by
  obtain ⟨p, hp⟩ := exists_simplex_vertex T v
  obtain ⟨a, ha, hap⟩ : p ∈ T.simplex {v} := by rw [hp]; rfl
  obtain ⟨b, hb, hbp⟩ : p ∈ T.simplex {w} := by rw [← h, hp]; rfl
  obtain rfl : a = b := T.toHomeomorph.injective (hap.trans hbp.symm)
  have ha' : (a : Fin T.numVertices → ℝ) ∈
      AbstractSimplicialComplex.closedFace ({v} : Finset (Fin T.numVertices)) := ha
  have hb' : (a : Fin T.numVertices → ℝ) ∈
      AbstractSimplicialComplex.closedFace ({w} : Finset (Fin T.numVertices)) := hb
  rw [closedFace_vertex, Set.mem_singleton_iff] at ha' hb'
  by_contra hvw
  have h1 := congrFun (ha'.symm.trans hb') v
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hvw] at h1
  exact one_ne_zero h1

/-- The part of a triangulated space within no edge of a vertex is the vertex itself. -/
theorem vertexBall_zero (Y : Type) [TopologicalSpace Y] (T : TriangulationB Y)
    (v : Fin T.numVertices) : vertexBall T v 0 = T.simplex {v} := by
  ext y
  simp only [vertexBall, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨hs, hdist⟩, hy⟩
    have hsv : s = {v} := by
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨T.nonempty_of_mem s hs, fun x hx => ?_⟩
      have h0 := hdist x hx
      rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at h0
      exact h0.symm
    rwa [hsv] at hy
  · intro hy
    refine ⟨{v}, ⟨T.complex.singleton_mem v, fun x hx => ?_⟩, hy⟩
    rw [Finset.mem_singleton.1 hx]
    simp

/-- The parts of a triangulated space about a vertex grow with the number of edges. -/
theorem vertexBall_mono (T : TriangulationB Y) (v : Fin T.numVertices) {k k' : ℕ}
    (h : k ≤ k') : vertexBall T v k ⊆ vertexBall T v k' :=
  Set.biUnion_subset_biUnion_left fun _ hs =>
    ⟨hs.1, fun x hx => (hs.2 x hx).trans (by exact_mod_cast h)⟩

/-- A subset of a set that lies in an open disk lies in an open disk. -/
theorem liesInOpenDisk_mono {U V : Set Y} (h : U ⊆ V) (hV : LiesInOpenDisk V) :
    LiesInOpenDisk U :=
  let ⟨D, hD, hVD, e⟩ := hV
  ⟨D, hD, h.trans hVD, e⟩

/-- A compact space does not lie in an open disk of itself: the plane is not compact. -/
theorem not_liesInOpenDisk_univ [CompactSpace Y] : ¬ LiesInOpenDisk (Set.univ : Set Y) := by
  rintro ⟨D, -, hD, ⟨e⟩⟩
  have hD' : D = Set.univ := Set.univ_subset_iff.1 hD
  subst hD'
  have : CompactSpace (EuclideanSpace ℝ (Fin 2)) :=
    ((Homeomorph.Set.univ Y).symm.trans e).compactSpace
  exact not_compactSpace_iff.2 inferInstance this

/-- On a triangulated sphere with at least two vertices, each vertex lies in an open disk: the
sphere without another vertex. -/
theorem liesInOpenDisk_vertexBall_zero
    (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h : 2 ≤ T.numVertices) (v : Fin T.numVertices) : LiesInOpenDisk (vertexBall T v 0) := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) v
  obtain ⟨p, hp⟩ := exists_simplex_vertex T w
  obtain ⟨q, hq⟩ := exists_simplex_vertex T v
  refine ⟨{p}ᶜ, isOpen_compl_singleton, ?_, nonempty_homeomorph_compl_singleton_sphere p⟩
  rw [vertexBall_zero _ T v, hq]
  intro y hy hyp
  rw [Set.mem_singleton_iff] at hy hyp
  refine hw (eq_of_simplex_vertex_eq T ?_)
  rw [hp, hq, ← hy, hyp]

/-- On a triangulated sphere the part within `r` edges of a vertex `v` lies in an open disk as
soon as some vertex `w` is farther than `r` edges from `v`: the sphere without `w`. -/
theorem liesInOpenDisk_vertexBall_of_lt
    (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {v w : Fin T.numVertices} {r : ℕ} (h : (r : ℕ∞) < (skeleton T.complex).edist v w) :
    LiesInOpenDisk (vertexBall T v r) := by
  obtain ⟨p, hp⟩ := exists_simplex_vertex T w
  refine ⟨{p}ᶜ, isOpen_compl_singleton, fun y hy hyp => ?_,
    nonempty_homeomorph_compl_singleton_sphere p⟩
  rw [Set.mem_singleton_iff] at hyp
  subst hyp
  simp only [vertexBall, Set.mem_iUnion, exists_prop] at hy
  obtain ⟨s, ⟨-, hdist⟩, a, ha, hay⟩ := hy
  obtain ⟨b, hb, hby⟩ : y ∈ T.simplex {w} := by rw [hp]; rfl
  obtain rfl : a = b := T.toHomeomorph.injective (hay.trans hby.symm)
  have hb' : (a : Fin T.numVertices → ℝ) = Pi.single w 1 := by
    have := hb
    rw [Set.mem_preimage, closedFace_vertex] at this
    exact this
  have hw : w ∈ s := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero ha (i := w)
    (by rw [hb', Pi.single_eq_same]; exact one_ne_zero)
  exact absurd (hdist w hw) (not_le.2 h)

/-- A triangulation of the sphere with four vertices, one of them joined to all the others. -/
noncomputable def sphere4 : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (exists_triangulation_sphere_fan 4 le_rfl).choose

/-- The triangulation `sphere4` has four vertices. -/
theorem numVertices_sphere4 : sphere4.numVertices = 4 :=
  (exists_triangulation_sphere_fan 4 le_rfl).choose_spec.1

/-- Some vertex of `sphere4` spans an edge with every vertex. -/
theorem exists_forall_mem_faces_sphere4 :
    ∃ v, ∀ w, ({v, w} : Finset (Fin sphere4.numVertices)) ∈ sphere4.complex.faces :=
  (exists_triangulation_sphere_fan 4 le_rfl).choose_spec.2

/-- The part of the sphere within no edge of a vertex of `sphere4` is the vertex. -/
theorem vertexBall_sphere4_zero (v : Fin sphere4.numVertices) :
    vertexBall sphere4 v 0 = sphere4.simplex {v} :=
  vertexBall_zero _ sphere4 v

/-- Each vertex of `sphere4` lies in an open disk of the sphere. -/
theorem liesInOpenDisk_vertexBall_sphere4 (v : Fin sphere4.numVertices) :
    LiesInOpenDisk (vertexBall sphere4 v 0) :=
  liesInOpenDisk_vertexBall_zero sphere4 (by rw [numVertices_sphere4]; norm_num) v

/-- The part of the sphere within two edges of a vertex of `sphere4` is the whole sphere:
every vertex is within one edge of the vertex that is joined to all. -/
theorem vertexBall_sphere4_two (v : Fin sphere4.numVertices) :
    vertexBall sphere4 v 2 = Set.univ := by
  obtain ⟨a, ha⟩ := exists_forall_mem_faces_sphere4
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := sphere4.toHomeomorph.surjective y
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 x.2
  simp only [vertexBall, Set.mem_iUnion, exists_prop]
  refine ⟨s, ⟨hs, fun w _ => ?_⟩, x, hx, rfl⟩
  have h1 : (skeleton sphere4.complex).edist v a ≤ 1 :=
    edist_le_one_of_mem_faces (ha v) (by simp) (by simp)
  have h2 : (skeleton sphere4.complex).edist a w ≤ 1 :=
    edist_le_one_of_mem_faces (ha w) (by simp) (by simp)
  calc (skeleton sphere4.complex).edist v w
      ≤ (skeleton sphere4.complex).edist v a + (skeleton sphere4.complex).edist a w :=
        SimpleGraph.edist_triangle
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = ((2 : ℕ) : ℕ∞) := by norm_num

/-- The part of the sphere within two edges of a vertex of `sphere4` lies in no open disk. -/
theorem not_liesInOpenDisk_vertexBall_sphere4 (v : Fin sphere4.numVertices) :
    ¬ LiesInOpenDisk (vertexBall sphere4 v 2) := by
  rw [vertexBall_sphere4_two]
  exact not_liesInOpenDisk_univ

/-- In a complex in which any two vertices span an edge the vertices beyond any distance from a
vertex are joined to one another. -/
theorem isConnectedBeyond_of_forall_mem_faces {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (h : ∀ x y : Fin n, x ≠ y → {x, y} ∈ K.faces) (v : Fin n) (k : ℕ) :
    IsConnectedBeyond K v k :=
  preconnected_induce_skeleton_of_forall_mem_faces h _

/-- The vertices of a complex other than `v` are joined to one another when one of them is
joined to every vertex. -/
theorem isConnectedBeyond_zero_of_forall_mem_faces {n : ℕ}
    {K : AbstractSimplicialComplex (Fin n)} {a v : Fin n} (ha : ∀ w, {a, w} ∈ K.faces)
    (hav : a ≠ v) : IsConnectedBeyond K v 0 :=
  preconnected_induce_skeleton_beyond_zero ha hav

/-- The sphere triangulated by the boundary of a tetrahedron: four vertices, any two of them
joined by an edge, and the four triangles. -/
def tetrahedron : TriangulationB (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization :=
  TriangulationB.simplexBoundaryB 2

/-- On the boundary of the tetrahedron the vertices beyond any distance from a vertex are
joined to one another: the three other vertices span a triangle, and none is beyond one
edge. -/
theorem isConnectedBeyond_tetrahedron (v : Fin tetrahedron.numVertices) (k : ℕ) :
    IsConnectedBeyond tetrahedron.complex v k :=
  preconnected_induce_skeleton_simplexBoundary _

/-- The sphere with seven vertices of the two tests that follow: the boundary of the
tetrahedron `0123` with the triangles `012`, `123` and `124` subdivided at the new vertices
`4`, `5` and `6`. -/
def sphere7 : AbstractSimplicialComplex (Fin 7) :=
  sevenVertexSphere

/-- A hole. On the sphere with seven vertices the vertices beyond one edge of the vertex `0`
are `5` and `6`, and they are not joined to one another: the part of the sphere within one
edge of `0`, the four triangles at `0` and the edge `12`, separates them. -/
theorem not_isConnectedBeyond_sphere7_zero : ¬ IsConnectedBeyond sphere7 0 1 :=
  not_preconnected_induce_sevenVertexSphere_zero

/-- No hole. On the sphere with seven vertices the vertices beyond one edge of the vertex `5`
are `0`, `4` and `6`, and they are joined to one another: the part of the sphere within one
edge of `5` is the subdivided triangle `123`, a disk. -/
theorem isConnectedBeyond_sphere7_five : IsConnectedBeyond sphere7 5 1 :=
  preconnected_induce_sevenVertexSphere_five

/-- On a complex whose vertices are all joined to one another by paths of edges, as the complex
of a triangulation of a connected surface is, every vertex lies in the component of `v`: the
condition is that the vertices farther than `k` edges from `v` span a connected graph. -/
theorem isConnectedBeyond_iff_of_preconnected {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : (skeleton K).Preconnected) (v : Fin n) (k : ℕ) :
    IsConnectedBeyond K v k ↔
      ((skeleton K).induce {x | (k : ℕ∞) < (skeleton K).edist v x}).Preconnected :=
  preconnected_induce_reachable_beyond_iff hK v k

end Regions

/-! ### Schemas -/

section Schemas

variable {n : ℕ} {d : ℕ} {c : Set ℕ}

/-- The Hamiltonian of the region of all sites is the Hamiltonian of the complex. -/
theorem regionHamiltonian_univ (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) :
    S.regionHamiltonian K Finset.univ = S.hamiltonian K := by
  rw [HamiltonianSchema.regionHamiltonian, HamiltonianSchema.hamiltonian, sumLocalTerms,
    Finset.filter_true_of_mem fun s _ => Finset.subset_univ _]

/-- A region lies in the region with its nearest neighbours added. -/
theorem subset_starNeighbourhood {K : AbstractSimplicialComplex (Fin n)}
    (A : Finset (sites c K)) : A ⊆ starNeighbourhood A := fun t ht =>
  starSites_subset_starNeighbourhood ht
    (mem_starSites.2 (by rw [Finset.union_self]; exact (mem_sites.1 t.2).1))

/-- The nearest neighbours of the sites within `r` edges of a vertex lie within `r + 1` edges
of it. -/
theorem starNeighbourhood_siteDisk_subset (K : AbstractSimplicialComplex (Fin n)) (v : Fin n)
    (r : ℕ) : starNeighbourhood (siteDisk c K v r) ⊆ siteDisk c K v (r + 1) := by
  intro u hu
  obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.1 hu
  rw [mem_siteDisk]
  intro x hx
  obtain ⟨y, hy⟩ := faces_nonempty (mem_sites.1 t.2).1
  have h1 : (skeleton K).edist v y ≤ r := mem_siteDisk.1 ht y hy
  have h2 : (skeleton K).edist y x ≤ 1 := edist_le_one_of_mem_faces (mem_starSites.1 hut)
    (Finset.mem_union_right _ hy) (Finset.mem_union_left _ hx)
  calc (skeleton K).edist v x ≤ (skeleton K).edist v y + (skeleton K).edist y x :=
        SimpleGraph.edist_triangle
    _ ≤ r + 1 := add_le_add h1 h2
    _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Below the scale zero the two axioms ask nothing: no radius is negative. -/
theorem isTQO_of_neg (Y : Type) [TopologicalSpace Y] (d : ℕ) (c : Set ℕ)
    (S : HamiltonianSchema d c) (T : TriangulationB Y) (Lstar : ℝ) (h : Lstar < 0) :
    S.IsTQO T Lstar := fun _ r hr _ _ =>
  absurd (lt_of_le_of_lt hr h) (not_lt.2 (Nat.cast_nonneg r))

/-- The two axioms up to a scale give them up to every smaller scale. -/
theorem isTQO_mono {Y : Type} [TopologicalSpace Y] {S : HamiltonianSchema d c}
    {T : TriangulationB Y} {Lstar Lstar' : ℝ} (hS : S.IsTQO T Lstar) (h : Lstar' ≤ Lstar) :
    S.IsTQO T Lstar' := fun v r hr hdisk hbeyond => hS v r (hr.trans h) hdisk hbeyond

/-- Below the scale zero nothing is asked of the Hamiltonian that a schema gives the sphere
with four vertices. -/
theorem isTQO_sphere4_of_neg (d : ℕ) (c : Set ℕ) (S : HamiltonianSchema d c) (Lstar : ℝ)
    (h : Lstar < 0) : S.IsTQO sphere4 Lstar :=
  isTQO_of_neg _ d c S sphere4 Lstar h

/-- At the scale zero the schema without terms on qubits fails the two axioms on the sphere
with four vertices: every state is a ground state, and the projector onto the state `1` of the
qubit of a vertex tells two of them apart. -/
theorem not_isTQO_zeroSchema_sphere4 : ¬ (zeroSchema 2 {1}).IsTQO sphere4 0 := by
  intro h
  obtain ⟨a, ha⟩ := exists_forall_mem_faces_sphere4
  obtain ⟨v, hva⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [Fintype.card_fin, numVertices_sphere4]; norm_num) a
  have hsite : ({v} : Finset (Fin sphere4.numVertices)) ∈ sites {1} sphere4.complex :=
    mem_sites.2 ⟨sphere4.complex.singleton_mem _, by simp⟩
  have h1 := (h v 0 (by simp) (liesInOpenDisk_vertexBall_sphere4 _)
    (isConnectedBeyond_zero_of_forall_mem_faces ha hva.symm)).1
  rw [zeroSchema_hamiltonian, groundSpace_zero] at h1
  refine Quantum.not_isTQO1_top (L := fun _ : sites {1} sphere4.complex => Fin 2) _ ⟨_, hsite⟩
    (mem_siteDisk.2 fun x hx => ?_) (fun _ => 0) (fun _ => 1) (by decide) h1
  rw [Finset.mem_singleton.1 hx]
  simp

open Classical in
/-- The energy of a configuration in the part of the product-state schema made of the terms of
the sets in `F`: the number of the simplices in `F` whose closed star has a qubit that is not
in the state `0`. -/
noncomputable def productPartEnergy (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Finset (Fin n))) (x : sites c K → Fin 2) : ℝ :=
  ((F.filter fun s => s ∈ K.faces ∧ ∃ t ∈ starSites c K s, x t ≠ 0).card : ℝ)

/-- The sum of the terms of the product-state schema over the sets in `F` is diagonal in the
basis of configurations, with the energies `productPartEnergy`. -/
theorem sum_localOpOn_productSchema (c : Set ℕ) {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K)
    (F : Finset (Finset (Fin n))) :
    ∑ s ∈ F, localOpOn (L := fun _ : sites c K => Fin 2) (starSites c K s)
        ((productSchema c).localTerm K s) =
      diagonalHamiltonian (productPartEnergy c K F) := by
  classical
  have hterm : ∀ s : Finset (Fin n),
      localOpOn (L := fun _ : sites c K => Fin 2) (starSites c K s)
          ((productSchema c).localTerm K s) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : sites c K → Fin 2 =>
          if s ∈ K.faces ∧ ∃ t ∈ starSites c K s, x t ≠ 0 then (1 : ℂ) else 0) := by
    intro s
    have h1 : (productSchema c).localTerm K s = Matrix.diagonal
        (fun x : starSites c K s → Fin 2 => if s ∈ K.faces ∧ x ≠ 0 then (1 : ℂ) else 0) := by
      rw [show (productSchema c).localTerm K s = productTerm c K s from
        HamiltonianSchema.ofRule_localTerm hK s, productTerm]
      by_cases hs : s ∈ K.faces
      · refine (if_pos hs).trans (congrArg Matrix.diagonal (funext fun x => ?_))
        by_cases hx : x = 0
        · rw [if_pos hx, if_neg fun h => h.2 hx]
        · rw [if_neg hx, if_pos ⟨hs, hx⟩]
      · refine (if_neg hs).trans ?_
        have : (fun x : starSites c K s → Fin 2 => if s ∈ K.faces ∧ x ≠ 0 then (1 : ℂ) else 0) =
            fun _ => 0 := funext fun x => if_neg fun h => hs h.1
        rw [this]
        exact Matrix.diagonal_zero.symm
    rw [h1, localOpOn_diagonal (L := fun _ => Fin 2)]
    congr 2
    funext x
    have h2 : (fun i : starSites c K s => x i) ≠ 0 ↔ ∃ t ∈ starSites c K s, x t ≠ 0 := by
      constructor
      · intro h
        by_contra hne
        push Not at hne
        exact h (funext fun t => hne t t.2)
      · rintro ⟨t, ht, hxt⟩ h
        exact hxt (congrFun h ⟨t, ht⟩)
    simp only [h2]
  simp only [hterm]
  rw [← map_sum]
  congr 1
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, productPartEnergy]
    rw [Finset.sum_boole]
    push_cast
    rfl
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- A stable schema of the source's kind: the product-state schema, a gapped sum of commuting
local projectors, is stable. Its ground states are the multiples of the product state `|0…0⟩`
on every triangulation, so that no operator tells two of them apart; and the terms of the
sites of a region already force its qubits to be in the state `0`. -/
theorem isStable_productSchema (c : Set ℕ) : (productSchema c).IsStable := by
  classical
  refine ⟨1, one_pos, 1, one_pos, fun Y _ _ _ _ T v r _ _ _ => ?_⟩
  rw [productSchema_hamiltonian c (isSurfaceComplex_complex T),
    HamiltonianSchema.regionHamiltonian,
    sum_localOpOn_productSchema c (isSurfaceComplex_complex T)]
  refine isTQO_of_diagonal _ _ _ ((productEnergy_eq_zero_iff c T.complex 0).2 rfl)
    (fun w hw => lt_of_le_of_ne (Nat.cast_nonneg _)
      fun h => hw ((productEnergy_eq_zero_iff c T.complex w).1 h.symm)) ?_
    (fun w => Nat.cast_nonneg _) ?_
  · rw [productPartEnergy, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s - ⟨-, t, -, ht⟩
    exact ht rfl
  · rintro w ⟨i, hi, hwi⟩
    rw [productPartEnergy, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    have hface : (i : Finset (Fin T.numVertices)) ∈ T.complex.faces := (mem_sites.1 i.2).1
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      starSites_subset_starNeighbourhood hi⟩, hface, i,
      mem_starSites.2 (by rw [Finset.union_self]; exact hface), hwi⟩⟩

/-- The source's example of a stable topological schema: the toric code, with a qubit on each
edge and the Hamiltonian `-Je ∑ A_v - Jm ∑ B_f`, is stable for all positive couplings: on a
region in a disk no operator tells two ground states apart, and the terms near the region
already fix the ground states on it. -/
theorem isStable_toricCode (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    (toricCode Je Jm hJe hJm).1.IsStable :=
  toricCode.isStable Je Jm hJe hJm

/-- A stable schema that is not gapped: the schema that charges a qubit away from `0` the
inverse of the number of sites in its closed star has the same ground states as the
product-state schema, and it is stable for the same reason. Stability does not see the size of
the excitation energies. -/
theorem isStable_starWeightedSchema (c : Set ℕ) : (starWeightedSchema c).IsStable :=
  Quantum.isStable_starWeightedSchema c

/-- A stable schema rescaled by a positive number is stable. -/
theorem isStable_scale {S : HamiltonianSchema d c} (hS : S.IsStable) {b : ℝ} (hb : 0 < b) :
    (S.scale b).IsStable :=
  hS.scale hb

/-- A schema that is not stable: without any term every state of the qubits is a ground state,
and on the sphere with four vertices the projector onto the state `1` of the qubit of one vertex
tells two ground states apart. The region is that one vertex, which lies in an open disk of the
sphere. -/
theorem not_isStable_zeroSchema : ¬ (zeroSchema 2 {1}).IsStable := by
  rintro ⟨a, ha, α, hα, h⟩
  exact not_isTQO_zeroSchema_sphere4 (isTQO_mono
    (h (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) sphere4) (by positivity))

/-- The neighbour schema satisfies the error correction axiom on every region of every
triangulated closed surface: its ground states are the multiples of `|0…0⟩`. -/
theorem isTQO1_neighbourSchema {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (T : TriangulationB Y)
    (A : Finset (sites {1} T.complex)) :
    IsTQO1 (groundSpace (neighbourSchema.hamiltonian T.complex)) A :=
  isTQO1_of_single (L := fun _ : sites {1} T.complex => Fin 2) 0 _
    (fun ψ hψ => (mem_groundSpace_neighbourSchema_iff (isSurfaceComplex_complex T) ψ).1 hψ) A

/-- Homogeneity at work. The neighbour schema satisfies the error correction axiom everywhere
and is not stable, for the second axiom fails: on a sphere with a vertex `v` joined to every
vertex but `w`, the closed star of a neighbour of `w` contains `v` and so does not lie next to
`w`, and the terms that do leave the qubit of `w` free. The projector onto the state `1` of that
qubit annihilates the ground states and not those of the terms near `w`. -/
theorem not_isStable_neighbourSchema : ¬ neighbourSchema.IsStable := by
  classical
  rintro ⟨a, ha, α, hα, h⟩
  obtain ⟨T, -, v, w, hadj, hvw, -, -, -⟩ := exists_triangulation_sphere_apex 0
  have hvw' : v ≠ w := fun e =>
    hvw {v} (T.complex.singleton_mem v) (Finset.mem_singleton_self v) (by rw [e]; simp)
  have hlt : ((0 : ℕ) : ℕ∞) < (skeleton T.complex).edist w v := by
    rw [Nat.cast_zero, pos_iff_ne_zero]
    exact fun e => hvw' (SimpleGraph.edist_eq_zero_iff.1 e).symm
  have hbeyond : IsConnectedBeyond T.complex w 0 := by
    by_cases hr : (skeleton T.complex).Reachable w v
    · refine preconnected_induce_of_forall_adj_left ⟨hr, hlt⟩ fun x hx hxv => ?_
      have hxw : x ≠ w := fun e => by simpa [e] using hx.2
      exact ⟨hxv.symm, hadj x hxw⟩
    · intro x y
      have hx : (x : Fin T.numVertices) = w := by
        by_contra hxw
        refine hr (x.2.1.trans ?_)
        by_cases hxv : (x : Fin T.numVertices) = v
        · rw [hxv]
        · have hvx : (skeleton T.complex).Adj v x := ⟨Ne.symm hxv, hadj x hxw⟩
          exact hvx.symm.reachable
      exact absurd x.2.2 (by simp [hx])
  have h2 := (h (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) T w 0
    (by rw [Nat.cast_zero]; positivity) (liesInOpenDisk_vertexBall_of_lt T hlt) hbeyond).2
  have hwsite : ({w} : Finset (Fin T.numVertices)) ∈ sites {1} T.complex :=
    mem_sites.2 ⟨T.complex.singleton_mem w, Finset.card_singleton w⟩
  have hmem : (⟨{w}, hwsite⟩ : sites {1} T.complex) ∈ siteDisk {1} T.complex w 0 :=
    mem_siteDisk.2 fun x hx => by rw [Finset.mem_singleton.1 hx]; simp
  set e₁ : sites {1} T.complex → Fin 2 := Pi.single ⟨{w}, hwsite⟩ 1
  have he₁ : EuclideanSpace.single e₁ (1 : ℂ) ∈ groundSpace (neighbourSchema.regionHamiltonian
      T.complex (starNeighbourhood (siteDisk {1} T.complex w 0))) := by
    refine single_mem_groundSpace_sum_neighbourSchema (isSurfaceComplex_complex T) _ _ ?_
    rintro s hs ⟨hsf, hs1, t, hts, htx⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hs1
    have htw : ((t : sites {1} T.complex) : Finset (Fin T.numVertices)) = {w} := by
      by_contra hne
      exact htx (Pi.single_eq_of_ne (fun e => hne (congrArg Subtype.val e)) 1)
    have huw : u ≠ w := fun e => hts (htw.trans (by rw [e]))
    have htu := mem_starSites.1 t.2
    rw [htw, Finset.singleton_union] at htu
    have hvsite : ({v} : Finset (Fin T.numVertices)) ∈ sites {1} T.complex :=
      mem_sites.2 ⟨T.complex.singleton_mem v, Finset.card_singleton v⟩
    have hvu : (⟨{v}, hvsite⟩ : sites {1} T.complex) ∈ starSites {1} T.complex {u} :=
      mem_starSites.2 (by rw [Finset.singleton_union]; exact hadj u huw)
    obtain ⟨a', ha', hva'⟩ := Finset.mem_biUnion.1 ((Finset.mem_filter.1 hs).2 hvu)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (mem_sites.1 a'.2).2
    have hxw : x = w := by
      have := mem_siteDisk.1 ha' x (hx ▸ Finset.mem_singleton_self x)
      rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at this
      exact this.symm
    have hvaw := mem_starSites.1 hva'
    rw [hx, hxw] at hvaw
    exact hvw _ hvaw (by simp) (by simp)
  have h3 := congrArg (fun χ : EuclideanSpace ℂ (sites {1} T.complex → Fin 2) => χ.ofLp e₁)
    ((h2 (Matrix.diagonal fun x => if x ⟨_, hmem⟩ = 1 then 1 else 0)).1 (fun ψ hψ => by
      ext y
      rw [localOpOn_diagonal_apply (L := fun _ : sites {1} T.complex => Fin 2)]
      by_cases hy : y = 0
      · simp [hy]
      · simp [(mem_groundSpace_neighbourSchema_iff (isSurfaceComplex_complex T) ψ).1 hψ y hy])
      _ he₁)
  simp [localOpOn_diagonal_apply (L := fun _ : sites {1} T.complex => Fin 2), e₁] at h3

/-- A schema that fails stability only beyond the radius zero. Without any term on qubits
placed on the edges every state is a ground state, and the region of radius `0` about a vertex
contains no edge, so that nothing fails there. On a sphere with many vertices, about a vertex
joined to every vertex but one, the region of radius `1` lies in an open disk, encloses no hole
and contains an edge, and the projector onto the state `1` of the qubit of that edge tells two
ground states apart. The radius `1` is asked because the scale `a N ^ α` grows with the number
of vertices. -/
theorem not_isStable_zeroSchema_edges : ¬ (zeroSchema 2 {2}).IsStable := by
  rintro ⟨a, ha, α, hα, h⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((a⁻¹) ^ (α⁻¹))
  obtain ⟨T, hT, v, w, hadj, hvw, u, huv, huw⟩ := exists_triangulation_sphere_apex n
  have hwv : w ≠ v := fun e =>
    hvw {v} (T.complex.singleton_mem v) (Finset.mem_singleton_self v) (by rw [e]; simp)
  have hle : ∀ x, x ≠ w → (skeleton T.complex).edist v x ≤ 1 := fun x hx =>
    edist_le_one_of_mem_faces (hadj x hx) (by simp) (by simp)
  have hlt : ((1 : ℕ) : ℕ∞) < (skeleton T.complex).edist v w := by
    rw [Nat.cast_one, ← not_le, SimpleGraph.edist_le_one_iff_adj_or_eq]
    rintro (hvw' | rfl)
    · exact hvw _ hvw'.2 (by simp) (by simp)
    · exact hwv rfl
  have hscale : ((1 : ℕ) : ℝ) ≤ a * (T.numVertices : ℝ) ^ α := by
    have h1 : (a⁻¹) ^ (α⁻¹) ≤ (T.numVertices : ℝ) := hn.trans (by exact_mod_cast hT)
    have h2 : a⁻¹ ≤ (T.numVertices : ℝ) ^ α := by
      have := Real.rpow_le_rpow (by positivity) h1 hα.le
      rwa [Real.rpow_inv_rpow (inv_nonneg.2 ha.le) hα.ne'] at this
    calc ((1 : ℕ) : ℝ) = a * a⁻¹ := by rw [Nat.cast_one, mul_inv_cancel₀ ha.ne']
      _ ≤ a * (T.numVertices : ℝ) ^ α := mul_le_mul_of_nonneg_left h2 ha.le
  have hbeyond : IsConnectedBeyond T.complex v 1 := by
    have key : ∀ x : {x | (skeleton T.complex).Reachable v x ∧
        ((1 : ℕ) : ℕ∞) < (skeleton T.complex).edist v x}, (x : _) = w :=
      fun x => by
        by_contra hx
        exact absurd (hle x hx) (not_le.2 (by simpa using x.2.2))
    intro x y
    obtain rfl : x = y := Subtype.ext ((key x).trans (key y).symm)
    exact SimpleGraph.Reachable.refl _
  have h1 := (h (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) T v 1 hscale
    (liesInOpenDisk_vertexBall_of_lt T hlt) hbeyond).1
  have hsite : ({v, u} : Finset (Fin T.numVertices)) ∈ sites {2} T.complex :=
    mem_sites.2 ⟨hadj u huw, by rw [Finset.card_pair huv.symm]; rfl⟩
  rw [zeroSchema_hamiltonian, groundSpace_zero] at h1
  refine Quantum.not_isTQO1_top (L := fun _ : sites {2} T.complex => Fin 2) _ ⟨_, hsite⟩
    (mem_siteDisk.2 fun x hx => ?_) (fun _ => 0) (fun _ => 1) (by decide) h1
  rcases Finset.mem_insert.1 hx with rfl | hx
  · simp
  · rw [Finset.mem_singleton.1 hx]
    exact_mod_cast hle u huw

/-- The schema without terms is stable when the qudits have one state only: the Hilbert space
of every triangulation is a line. -/
theorem isStable_zeroSchema_one (c : Set ℕ) : (zeroSchema 1 c).IsStable := by
  classical
  refine ⟨1, one_pos, 1, one_pos, fun Y _ _ _ _ T v r _ _ _ => ?_⟩
  rw [HamiltonianSchema.regionHamiltonian, sum_localOpOn_zeroSchema, zeroSchema_hamiltonian,
    groundSpace_zero]
  exact ⟨isTQO1_of_single (L := fun _ : sites c T.complex => Fin 1) (fun _ => 0) _
    (fun ψ _ w hw => absurd (Subsingleton.elim _ _) hw) _, Quantum.isTQO2_refl _ _⟩

/-! ### The open disk at work -/

/-- The Hamiltonian of a region is Hermitian. -/
theorem isSelfAdjoint_regionHamiltonian (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) (B : Finset (sites c K)) :
    IsSelfAdjoint (S.regionHamiltonian K B) := by
  unfold HamiltonianSchema.regionHamiltonian
  exact isSelfAdjoint_sum
    (R := EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)) _
    fun s _ => isSelfAdjoint_localOpOn (L := fun _ => Fin d) (starSites c K s) (S.localTerm K s)
      (S.isHermitian_localTerm K s)

/-- On the boundary of the tetrahedron the part of the sphere within `r ≥ 1` edges of a vertex
is the whole sphere: any two vertices are joined by an edge. -/
theorem vertexBall_tetrahedron (v : Fin tetrahedron.numVertices) {r : ℕ}
    (hr : 1 ≤ r) : vertexBall tetrahedron v r = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := tetrahedron.toHomeomorph.surjective y
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 x.2
  simp only [vertexBall, Set.mem_iUnion, exists_prop]
  exact ⟨s, ⟨hs, fun w _ => (edist_simplexBoundary_le_one v w).trans (by exact_mod_cast hr)⟩,
    x, hx, rfl⟩

/-- On the boundary of the tetrahedron the part of the sphere within `r ≥ 1` edges of a vertex
lies in no open disk. -/
theorem not_liesInOpenDisk_vertexBall_tetrahedron (v : Fin tetrahedron.numVertices) {r : ℕ}
    (hr : 1 ≤ r) : ¬ LiesInOpenDisk (vertexBall tetrahedron v r) := by
  rw [vertexBall_tetrahedron v hr]
  exact not_liesInOpenDisk_univ

/-- The open disk at work, first half. The star terms of the toric code, the schema with the
term `-A_v` at each vertex and a qubit on each edge, satisfy the two axioms on the boundary of
the tetrahedron at every scale: the region of radius `0` about a vertex contains no edge, and
the regions of radius `r ≥ 1` are not asked, since the part of the sphere within one edge of a
vertex lies in no open disk. -/
theorem isTQO_toricCode_starSchema_tetrahedron (Lstar : ℝ) :
    toricCode.starSchema.IsTQO tetrahedron Lstar := by
  intro v r _ hdisk _
  have hr : r = 0 := by
    by_contra h
    exact not_liesInOpenDisk_vertexBall_tetrahedron v (Nat.one_le_iff_ne_zero.2 h) hdisk
  subst hr
  rw [siteDisk_two_zero]
  exact ⟨isTQO1_empty _,
    isTQO2_empty (toricCode.groundSpace_starSchema_ne_bot _ isSurfaceComplex_simplexBoundary)
    (GroundSpaceTest.groundSpace_ne_bot _ (isSelfAdjoint_regionHamiltonian _ _ _))⟩

/-- The open disk at work, second half. On the boundary of the tetrahedron the ground space of
the star terms of the toric code is degenerate and fails the error correction axiom on the
region of radius `1` about a vertex, which consists of all six edges: the plaquette operator of
a triangle tells two ground states apart. Without the open disk in the definition, the schema
would fail the two axioms there at the scale `1`. -/
theorem not_isTQO1_toricCode_starSchema_tetrahedron (v : Fin tetrahedron.numVertices) :
    ¬ IsTQO1 (groundSpace (toricCode.starSchema.hamiltonian tetrahedron.complex))
      (siteDisk {2} tetrahedron.complex v 1) := by
  intro h
  obtain ⟨f⟩ := exists_triangle_simplexBoundary
  obtain ⟨M, hM⟩ := toricCode.exists_matrix_forall_exists_inner_ne_starSchema
    (AbstractSimplicialComplex.simplexBoundaryB 2) isSurfaceComplex_simplexBoundary f
    (siteDisk {2} (AbstractSimplicialComplex.simplexBoundaryB 2) v 1)
    (fun e _ => by rw [siteDisk_simplexBoundary {2} v le_rfl]; exact Finset.mem_univ e)
  obtain ⟨z, hz⟩ := h M
  obtain ⟨ψ, hψ, φ, hφ, hne⟩ := hM z
  exact hne (hz ψ hψ φ hφ)

/-! ### A degenerate ground space that detects errors -/

/-- On the boundary of the tetrahedron each vertex lies in an open disk: the sphere without
another vertex. -/
theorem liesInOpenDisk_vertexBall_tetrahedron_zero (v : Fin tetrahedron.numVertices) :
    LiesInOpenDisk (vertexBall tetrahedron v 0) := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [Fintype.card_fin]; exact (by decide : 1 < 4)) v
  obtain ⟨p, hp⟩ := exists_simplex_vertex tetrahedron w
  obtain ⟨q, hq⟩ := exists_simplex_vertex tetrahedron v
  have hqp : q ≠ p := fun h => hw (eq_of_simplex_vertex_eq tetrahedron (by rw [hp, hq, h]))
  have e : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := SphereFan.base.homeo
  rw [vertexBall_zero _ tetrahedron v, hq]
  exact ⟨{p}ᶜ, isOpen_compl_singleton, Set.singleton_subset_iff.2 hqp,
    (nonempty_homeomorph_compl_singleton_sphere (e p)).map fun g =>
      ((e.image {p}ᶜ).trans (Homeomorph.setCongr (by
        rw [Set.image_compl_eq e.bijective, Set.image_singleton]))).trans g⟩

/-- On the boundary of the tetrahedron the two axioms are asked of the region of radius `0`
about each vertex, which lies in an open disk and encloses no hole: a Hamiltonian that
satisfies them at a scale `Lstar ≥ 0` has a ground space with the error correction axiom on the
sites at each vertex. -/
theorem isTQO1_siteDisk_zero_of_isTQO_tetrahedron {S : HamiltonianSchema d c} {Lstar : ℝ}
    (hL : 0 ≤ Lstar) (h : S.IsTQO tetrahedron Lstar) (v : Fin tetrahedron.numVertices) :
    IsTQO1 (groundSpace (S.hamiltonian tetrahedron.complex))
      (siteDisk c tetrahedron.complex v 0) :=
  (h v 0 (by simpa using hL) (liesInOpenDisk_vertexBall_tetrahedron_zero v)
    (isConnectedBeyond_tetrahedron v 0)).1

/-- With a qubit on each vertex of the boundary of the tetrahedron, the schema without terms
fails the two axioms at the scale zero: the region of radius `0` about a vertex is the qubit of
that vertex, and every state is a ground state. -/
theorem not_isTQO_zeroSchema_tetrahedron : ¬ (zeroSchema 2 {1}).IsTQO tetrahedron 0 := by
  intro h
  have h1 := isTQO1_siteDisk_zero_of_isTQO_tetrahedron le_rfl h ⟨0, by decide⟩
  rw [zeroSchema_hamiltonian, groundSpace_zero] at h1
  have hsite : ({⟨0, by decide⟩} : Finset (Fin tetrahedron.numVertices)) ∈
      sites {1} tetrahedron.complex :=
    mem_sites.2 ⟨tetrahedron.complex.singleton_mem _, by simp⟩
  refine Quantum.not_isTQO1_top (L := fun _ : sites {1} tetrahedron.complex => Fin 2) _
    ⟨_, hsite⟩ (mem_siteDisk.2 fun x hx => ?_) (fun _ => 0) (fun _ => 1) (by decide) h1
  rw [Finset.mem_singleton.1 hx]
  simp

/-- With a qubit on each vertex of the boundary of the tetrahedron, the region of radius `0`
about a vertex is one qubit, that of the vertex. -/
theorem card_siteDisk_tetrahedron_zero (v : Fin tetrahedron.numVertices) :
    (siteDisk {1} tetrahedron.complex v 0).card = 1 := by
  rw [siteDisk_one_zero]
  exact Finset.card_singleton _

/-- On the boundary of the tetrahedron the ground states of the vertex code, the schema with a
qubit on each vertex and the term `-X_v - Z_v` at each vertex `v`, are the states fixed by the
product of the operators `σˣ` of the four vertices and by the product of their operators `σᶻ`:
every closed star contains the four vertices, and the Hamiltonian is `-4 (XXXX + ZZZZ)`. -/
theorem mem_groundSpace_vertexCodeSchema_tetrahedron
    (ψ : EuclideanSpace ℂ (sites {1} tetrahedron.complex → ZMod 2)) :
    ψ ∈ groundSpace (vertexCodeSchema.hamiltonian tetrahedron.complex) ↔
      pauliXString (fun _ => 1) ψ = ψ ∧ pauliZString (fun _ => 1) ψ = ψ :=
  mem_groundSpace_vertexCodeSchema_simplexBoundary ψ

/-- A degenerate ground space on regions that are not empty, first half. The vertex code, the
schema with a qubit on each vertex and the term `-X_v - Z_v` at each vertex `v`, for the
products `X_v` of the `σˣ` and `Z_v` of the `σᶻ` over the closed star of `v`, satisfies the two
axioms on the boundary of the tetrahedron at every scale. Its ground space there is the
four-qubit code that detects one error: no operator on the qubit of a vertex tells two ground
states apart, and the terms near a vertex are all the terms. The regions of radius `r ≥ 1` are
not asked. -/
theorem isTQO_vertexCodeSchema_tetrahedron (Lstar : ℝ) :
    vertexCodeSchema.IsTQO tetrahedron Lstar := by
  intro v r _ hdisk _
  have hr : r = 0 := by
    by_contra h
    exact not_liesInOpenDisk_vertexBall_tetrahedron v (Nat.one_le_iff_ne_zero.2 h) hdisk
  subst hr
  refine ⟨isTQO1_vertexCodeSchema_simplexBoundary v, ?_⟩
  have hB : starNeighbourhood (siteDisk {1} tetrahedron.complex v 0) = Finset.univ :=
    starNeighbourhood_siteDisk_one_simplexBoundary v
  rw [hB, regionHamiltonian_univ]
  exact isTQO2_refl _ _

/-- A degenerate ground space on regions that are not empty, second half. On the boundary of
the tetrahedron the ground space of the vertex code fails the error correction axiom on the
region of radius `1` about a vertex, the four qubits: the product of the operators `σᶻ` at two
vertices tells two ground states apart. So the ground space is no line, and the axiom that it
satisfies on each single qubit is not automatic. -/
theorem not_isTQO1_vertexCodeSchema_tetrahedron (v : Fin tetrahedron.numVertices) :
    ¬ IsTQO1 (groundSpace (vertexCodeSchema.hamiltonian tetrahedron.complex))
      (siteDisk {1} tetrahedron.complex v 1) :=
  not_isTQO1_vertexCodeSchema_simplexBoundary v le_rfl

/-! ### A surface with two components -/

/-- Two disjoint spheres, each triangulated by the boundary of a tetrahedron: eight vertices,
the first four those of the first sphere. -/
noncomputable def twoSpheres :
    TriangulationB ((AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ⊕
      (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization) :=
  tetrahedron.sum tetrahedron

/-- The vertex `v` of the boundary of the tetrahedron as a vertex of the first of the two
disjoint spheres. -/
def firstVertex (v : Fin tetrahedron.numVertices) : Fin twoSpheres.numVertices :=
  Fin.castAdd tetrahedron.numVertices v

/-- Two components, first half. On two disjoint spheres the vertices of the component of a
vertex `v` of the first sphere beyond any distance from `v` are joined to one another: they
are vertices of the first sphere, any two of which are joined by an edge. The vertices of the
second sphere, which no path joins to `v`, do not enter. -/
theorem isConnectedBeyond_twoSpheres (v : Fin tetrahedron.numVertices) (k : ℕ) :
    IsConnectedBeyond twoSpheres.complex (firstVertex v) k :=
  preconnected_induce_of_forall_mem_adj fun x hx y hy hxy => by
    obtain ⟨x', rfl⟩ := mem_range_castAdd_of_reachable_sum tetrahedron tetrahedron hx.1
    obtain ⟨y', rfl⟩ := mem_range_castAdd_of_reachable_sum tetrahedron tetrahedron hy.1
    have hxy' : x' ≠ y' := fun e => hxy (congrArg _ e)
    exact adj_sum_castAdd tetrahedron tetrahedron
      (⟨hxy', pair_mem_faces_simplexBoundary x' y'⟩ :
        (skeleton tetrahedron.complex).Adj x' y')

/-- Two components, second half. On two disjoint spheres the seven vertices other than a
vertex `v` of the first sphere are not joined to one another: no path leads from one sphere to
the other. Were the vertices of the other components counted among the vertices beyond a
distance, no region of a surface with two components would be without a hole, and nothing
would be asked there. -/
theorem not_preconnected_induce_twoSpheres_zero (v : Fin tetrahedron.numVertices) :
    ¬ ((skeleton twoSpheres.complex).induce {x | ((0 : ℕ) : ℕ∞) <
      (skeleton twoSpheres.complex).edist (firstVertex v) x}).Preconnected := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [Fintype.card_fin]; exact (by decide : 1 < 4)) v
  exact not_preconnected_induce_sum_beyond_zero tetrahedron tetrahedron hw v

/-- On two disjoint spheres each vertex of the first sphere lies in an open disk: the first
sphere without another vertex. -/
theorem liesInOpenDisk_vertexBall_twoSpheres_zero (v : Fin tetrahedron.numVertices) :
    LiesInOpenDisk (vertexBall twoSpheres (firstVertex v) 0) := by
  have h := liesInOpenDisk_vertexBall_tetrahedron_zero v
  rw [vertexBall_zero _ tetrahedron v] at h
  rw [vertexBall_zero _ twoSpheres (firstVertex v)]
  have hs : twoSpheres.simplex {firstVertex v} = Sum.inl '' tetrahedron.simplex {v} :=
    simplex_sum_map_castAdd tetrahedron tetrahedron {v}
  rw [hs]
  exact exists_isOpen_image_inl_subset h

/-- The two axioms are asked on a surface with two components. With a qubit on each vertex of
two disjoint spheres, the schema without terms fails the two axioms at the scale zero: the
region of radius `0` about a vertex is the qubit of that vertex, it lies in an open disk and
encloses no hole in its sphere, and every state is a ground state. -/
theorem not_isTQO_zeroSchema_twoSpheres : ¬ (zeroSchema 2 {1}).IsTQO twoSpheres 0 := by
  intro h
  obtain ⟨v⟩ : Nonempty (Fin tetrahedron.numVertices) := ⟨⟨0, by decide⟩⟩
  have h1 := (h (firstVertex v) 0 (by simp)
    (liesInOpenDisk_vertexBall_twoSpheres_zero v) (isConnectedBeyond_twoSpheres v 0)).1
  rw [zeroSchema_hamiltonian, groundSpace_zero] at h1
  have hsite : ({firstVertex v} : Finset (Fin twoSpheres.numVertices)) ∈
      sites {1} twoSpheres.complex :=
    mem_sites.2 ⟨twoSpheres.complex.singleton_mem _, Finset.card_singleton _⟩
  refine Quantum.not_isTQO1_top (L := fun _ : sites {1} twoSpheres.complex => Fin 2) _
    ⟨_, hsite⟩ (mem_siteDisk.2 fun x hx => ?_) (fun _ => 0) (fun _ => 1) (by decide) h1
  rw [Finset.mem_singleton.1 hx, SimpleGraph.edist_self]
  exact zero_le

end Schemas

end HamiltonianSchema.IsStable.Test

end Quantum

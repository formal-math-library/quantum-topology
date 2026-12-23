import Canon.Other.Proofs.Lemmas.Combinatorics.SpanningTreeComplement
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EdgeCycle
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum.Incidence

/-!
# A spanning tree and cotree of a triangulation

In a connected triangulated closed three-manifold the tetrahedra are joined through triangles and
the vertices along edges. A spanning tree of each of these two graphs leaves out as many edges as
triangles: one more than the number of tetrahedra.

## Main results

* `Canon.Kuperberg.exists_tree_cotree`
-/

namespace Canon.Kuperberg

open OrderedSimplicialComplex

variable {n : ℕ} (T : OrientedSingularManifold (Fin n))

/-- The two ends of an edge. -/
def edgeEnds (e : T.Simplex 1) : Fin n × Fin n :=
  (e.1 0, e.1 1)

/-- The two tetrahedra at a triangle, first the one inducing the positive sign. -/
noncomputable def triangleEnds (s : T.Simplex 2) : T.Simplex 3 × T.Simplex 3 :=
  ((coface T s 1).1, (coface T s (-1)).1)

/-- A triangle whose vertices are in a tetrahedron is a face of it. -/
theorem exists_face_eq {s : T.Simplex 2} {τ : T.Simplex 3} (h : s.vertices ⊆ τ.vertices) :
    ∃ i, τ.face i = s := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (τ.vertices \ s.vertices).card = 1 by
    rw [Finset.card_sdiff_of_subset h, τ.card_vertices, s.card_vertices])
  have hv' : v ∈ τ.vertices \ s.vertices := hv.symm ▸ Finset.mem_singleton_self v
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hv').1
  refine ⟨i, Simplex.eq_of_vertices_eq ?_⟩
  rw [Simplex.vertices_face, Finset.erase_eq, ← hv, Finset.sdiff_sdiff_eq_self h]

/-- The complex has as many 0-simplices as vertices. -/
theorem card_simplex_zero : Fintype.card (T.Simplex 0) = n := by
  refine (Fintype.card_congr (Equiv.ofBijective (fun s : T.Simplex 0 => s.1 0)
    ⟨fun s s' h => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact h),
        fun v => ?_⟩)).trans
    (Fintype.card_fin n)
  obtain ⟨s, hs⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 0) (T.singleton_mem v)
    (Finset.card_singleton v)
  exact ⟨s, Finset.mem_singleton.1 (hs ▸ Finset.mem_image_of_mem s.1 (Finset.mem_univ 0))⟩

variable {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)
  (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)

include f hM

omit [ConnectedSpace M] in
/-- Every face lies in a tetrahedron. -/
theorem exists_tetrahedron_superset {s : Finset (Fin n)} (hs : s ∈ T.faces) :
    ∃ τ : T.Simplex 3, s ⊆ τ.vertices := by
  let Tr : Triangulation M := ⟨n, T.toAbstractSimplicialComplex, f⟩
  obtain ⟨t, ht, hst⟩ := Tr.exists_tet_superset (Tr.isPLManifoldSet_geometricComplex hM) hs
  obtain ⟨htf, htc⟩ := Tr.mem_tets.1 ht
  obtain ⟨τ, hτ⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) htf htc
  exact ⟨τ, hτ.symm ▸ hst⟩

/-- The graph of tetrahedra and triangles is connected. -/
theorem triangleGraph_connected :
    (SimpleGraph.fromRel fun x y => ∃ s, triangleEnds T s = (x, y)).Connected := by
  classical
  let Tr : Triangulation M := ⟨n, T.toAbstractSimplicialComplex, f⟩
  have : PreconnectedSpace Tr.geometricComplex.space :=
    Tr.spaceHomeo.symm.surjective.denseRange.preconnectedSpace Tr.spaceHomeo.symm.continuous
  set G := SimpleGraph.fromRel fun x y => ∃ s, triangleEnds T s = (x, y)
  have hstep : ∀ a b : T.Simplex 3, (a.vertices ∩ b.vertices).card = 3 → G.Reachable a b := by
    intro a b h
    rcases eq_or_ne a b with rfl | hne
    · exact .refl a
    obtain ⟨s, hs⟩ := exists_simplex (K := T.toOrderedSimplicialComplex)
      (s := a.vertices ∩ b.vertices) ((T.isRelLowerSet_faces a.2.2).2 Finset.inter_subset_left
        (Finset.card_pos.1 (by omega))) h
    obtain ⟨i, hi⟩ := exists_face_eq T (s := s) (τ := a) (hs ▸ Finset.inter_subset_left)
    obtain ⟨j, hj⟩ := exists_face_eq T (s := s) (τ := b) (hs ▸ Finset.inter_subset_right)
    refine SimpleGraph.Adj.reachable ⟨hne, ?_⟩
    have hsign : T.inducedSign (b, j) = -T.inducedSign (a, i) :=
      T.sign_coherent a b i j hne (hi.trans hj.symm)
    rcases Int.units_eq_one_or (T.inducedSign (a, i)) with hε | hε
    · refine .inl ⟨s, ?_⟩
      rw [triangleEnds, ← eq_coface T (q := (a, i)) hi hε,
        ← eq_coface T (q := (b, j)) hj (hsign.trans (by rw [hε]))]
    · refine .inr ⟨s, ?_⟩
      rw [triangleEnds, ← eq_coface T (q := (a, i)) hi hε,
        ← eq_coface T (q := (b, j)) hj (hsign.trans (by rw [hε, neg_neg]))]
  have hne : Nonempty (T.Simplex 3) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 (f.symm x).2
    obtain ⟨τ, -⟩ := exists_tetrahedron_superset T f hM hs
    exact ⟨τ⟩
  refine SimpleGraph.connected_iff _ |>.2 ⟨fun a b => ?_, hne⟩
  have htop : ∀ τ : T.Simplex 3,
      τ.vertices.map unitVertex ∈ topFaces Tr.finite_faces_geometricComplex 3 := fun τ =>
    (mem_topFaces _).2 ⟨Tr.map_mem_faces_geometricComplex.2 τ.2.2,
      by rw [Finset.card_map, τ.card_vertices]⟩
  suffices ∀ q, Relation.ReflTransGen (AdjAround Tr.geometricComplex 3 ∅)
      (a.vertices.map unitVertex) q → ∀ c : T.Simplex 3, c.vertices.map unitVertex = q →
        G.Reachable a c from
    this _ (reflTransGen_adjAround_empty Tr.finite_faces_geometricComplex
      (hM.of_homeomorph Tr.spaceHomeo.symm) (htop a) (htop b)) b rfl
  intro q h
  induction h with
  | refl =>
    intro c hc
    rw [Simplex.eq_of_vertices_eq (Finset.map_injective _ hc)]
  | @tail p q _ hpq ih =>
    intro c hc
    obtain ⟨⟨⟨u, hu, rfl⟩, -, hpc⟩, -, hcard⟩ := hpq
    obtain ⟨d, hd⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 3) hu
      (by rwa [Finset.card_map] at hpc)
    refine (ih d (by rw [hd])).trans (hstep d c ?_)
    subst hc
    rw [← Finset.map_inter, Finset.card_map] at hcard
    rw [hd]
    exact hcard

/-- The graph of vertices and edges is connected. -/
theorem edgeGraph_connected :
    (SimpleGraph.fromRel fun x y => ∃ e, edgeEnds T e = (x, y)).Connected := by
  classical
  set G := SimpleGraph.fromRel fun x y => ∃ e, edgeEnds T e = (x, y)
  have hsame : ∀ (τ : T.Simplex 3) (v w : Fin n),
      v ∈ τ.vertices → w ∈ τ.vertices → G.Reachable v w := by
    intro τ v w hv hw
    rcases eq_or_ne v w with rfl | h
    · exact .refl v
    obtain ⟨e, he⟩ := exists_simplex (K := T.toOrderedSimplicialComplex)
      (s := {v, w}) ((T.isRelLowerSet_faces τ.2.2).2
        (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _))
      (Finset.card_pair h)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_insert_self v _)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1
      (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    refine SimpleGraph.Adj.reachable ⟨h, ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd (hi.symm.trans hj) h
    · exact .inl ⟨e, Prod.ext hi hj⟩
    · exact .inr ⟨e, Prod.ext hj hi⟩
    · exact absurd (hi.symm.trans hj) h
  have hvert : ∀ v : Fin n, ∃ τ : T.Simplex 3, v ∈ τ.vertices := fun v => by
    obtain ⟨τ, hτ⟩ := exists_tetrahedron_superset T f hM (T.singleton_mem v)
    exact ⟨τ, hτ (Finset.mem_singleton_self v)⟩
  have hD := triangleGraph_connected T f hM
  have hne : Nonempty (Fin n) := by
    obtain ⟨τ⟩ := hD.nonempty
    exact ⟨τ.1 0⟩
  refine SimpleGraph.connected_iff _ |>.2 ⟨fun v w => ?_, hne⟩
  obtain ⟨a, ha⟩ := hvert v
  obtain ⟨b, hb⟩ := hvert w
  obtain ⟨p⟩ := hD.preconnected a b
  induction p generalizing v with
  | @nil u => exact hsame u v w ha hb
  | @cons u u' _ hadj _ ih =>
    obtain ⟨x, hxu, hxu'⟩ : ∃ x, x ∈ u.vertices ∧ x ∈ u'.vertices := by
      have hmem : ∀ (s : T.Simplex 2) ε, s.1 0 ∈ (coface T s ε).1.vertices := fun s ε => by
        have h : s.1 0 ∈ s.vertices := Finset.mem_image_of_mem s.1 (Finset.mem_univ 0)
        rw [show s.vertices = _ from (congrArg Simplex.vertices (coface_face T s ε)).symm.trans
          (Simplex.vertices_face _ _)] at h
        exact (Finset.mem_erase.1 h).2
      obtain ⟨-, ⟨s, hs⟩ | ⟨s, hs⟩⟩ := hadj <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hs
      · exact ⟨s.1 0, (show (coface T s 1).1 = u from h₁) ▸ hmem s 1,
          (show (coface T s (-1)).1 = u' from h₂) ▸ hmem s (-1)⟩
      · exact ⟨s.1 0, (show (coface T s (-1)).1 = u from h₂) ▸ hmem s (-1),
          (show (coface T s 1).1 = u' from h₁) ▸ hmem s 1⟩
    exact (hsame u v x ha hxu).trans (ih x hxu' hb)

include hb

/-- A spanning tree of the vertices and edges and one of the tetrahedra and triangles, the edges
and triangles outside them numbered by `σ` and `τ`: there are as many of either. -/
theorem exists_tree_cotree :
    ∃ (g : ℕ) (σ : Fin g → T.Simplex 1) (τ : Fin g → T.Simplex 2),
      Function.Injective σ ∧ Function.Injective τ ∧
      g + Fintype.card (T.Simplex 0) = Fintype.card (T.Simplex 1) + 1 ∧
      g + Fintype.card (T.Simplex 3) = Fintype.card (T.Simplex 2) + 1 ∧
      (∀ x y, Relation.ReflTransGen (fun a b => ∃ e, e ∉ Set.range σ ∧
        s((edgeEnds T e).1, (edgeEnds T e).2) = s(a, b)) x y) ∧
      (∀ e, e ∉ Set.range σ → ¬Relation.ReflTransGen (fun a b => ∃ e', e' ∉ Set.range σ ∧ e' ≠ e ∧
        s((edgeEnds T e').1, (edgeEnds T e').2) = s(a, b)) (edgeEnds T e).1 (edgeEnds T e).2) ∧
      (∀ x y, Relation.ReflTransGen (fun a b => ∃ s, s ∉ Set.range τ ∧
        s((triangleEnds T s).1, (triangleEnds T s).2) = s(a, b)) x y) ∧
      ∀ s, s ∉ Set.range τ → ¬Relation.ReflTransGen (fun a b => ∃ s', s' ∉ Set.range τ ∧ s' ≠ s ∧
        s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b))
          (triangleEnds T s).1 (triangleEnds T s).2 := by
  obtain ⟨g, σ, hσ, hg, hσc, hσb⟩ :=
    exists_spanningTree_complement (edgeEnds T) (edgeGraph_connected T f hM)
  obtain ⟨g', τ, hτ, hg', hτc, hτb⟩ :=
    exists_spanningTree_complement (triangleEnds T) (triangleGraph_connected T f hM)
  have h0 := card_simplex_zero T
  rw [Fintype.card_fin] at hg
  have h1 := T.card_simplex_one_eq f hM hb
  have h2 := T.card_simplex_two_eq f hM hb
  obtain rfl : g' = g := by omega
  exact ⟨g', σ, τ, hσ, hτ, by omega, hg', hσc, hσb, hτc, hτb⟩

end Canon.Kuperberg

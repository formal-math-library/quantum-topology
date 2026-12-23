/-
Tests for the depth of a vertex of a pointed graph.
-/
import Canon.Lemmas.Subfactor.Gap.GradedFields
import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Published2.PointedGraph.Depth

/-!
# Tests for the depth of a vertex of a pointed graph

The depth is characterised by its value at the base vertex and by how it changes along edges.  It
is computed for the second graph of the extended Haagerup pair, for a path and for a double edge,
and for the principal graph of a λ-lattice it is the level of the algebra from which a vertex
comes.
-/

namespace Published2.PointedGraph.DepthSanity

universe u v

variable {V : Type u} {W : Type v}

/-! ### Properties -/

/-- Value. The base vertex has depth `0`. -/
theorem depth_base (G : PointedGraph V) : depth G G.base = 0 :=
  SimpleGraph.edist_self

/-- Property. No other vertex has depth `0`. -/
theorem depth_eq_zero_iff (G : PointedGraph V) (v : V) : depth G v = 0 ↔ v = G.base :=
  SimpleGraph.edist_eq_zero_iff.trans eq_comm

/-- Property. The depths of the two ends of an edge differ by at most one. -/
theorem depth_le_add_one (G : PointedGraph V) {v w : V} (h : G.adj v w ≠ 0) :
    depth G w ≤ depth G v + 1 := by
  rcases eq_or_ne v w with rfl | hvw
  · exact le_self_add
  · refine SimpleGraph.edist_triangle.trans (add_le_add_right ?_ _)
    exact (SimpleGraph.edist_eq_one_iff_adj.2 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, .inl h⟩)).le

/-- Property. A vertex has a finite depth exactly when a walk joins it to the base vertex. -/
theorem depth_ne_top_iff (G : PointedGraph V) (v : V) :
    depth G v ≠ ⊤ ↔ (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Reachable G.base v :=
  SimpleGraph.edist_ne_top_iff_reachable

/-- Characterisation. A function on the vertices is the depth when it vanishes at the base vertex,
grows by at most one along each edge, and drops by one along some edge at every other vertex. -/
theorem depth_eq (G : PointedGraph V) (d : V → ℕ) (h0 : d G.base = 0)
    (h1 : ∀ v w, G.adj v w ≠ 0 → d w ≤ d v + 1)
    (h2 : ∀ v, v ≠ G.base → ∃ w, G.adj w v ≠ 0 ∧ d v = d w + 1) (v : V) : depth G v = d v := by
  apply le_antisymm
  · induction hn : d v generalizing v with
    | zero =>
      have hv : v = G.base := by
        by_contra hne
        obtain ⟨w, -, hw⟩ := h2 v hne
        omega
      rw [hv, depth_base]
      exact le_rfl
    | succ n ih =>
      have hv : v ≠ G.base := by
        rintro rfl
        omega
      obtain ⟨w, hw, hwv⟩ := h2 v hv
      refine (depth_le_add_one G hw).trans ?_
      rw [Nat.cast_succ]
      exact add_le_add_left (ih w (by omega)) 1
  · refine le_iInf fun p => ?_
    have key : ∀ {a b : V} (p : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Walk a b),
        d b ≤ d a + p.length := by
      intro a b p
      induction p with
      | nil => simp
      | cons h p ih =>
        have h3 := ((SimpleGraph.fromRel_adj _ _ _).1 h).2
        rw [SimpleGraph.Walk.length_cons]
        have h4 := h1 _ _ (h3.elim id fun h => by rwa [G.adj_comm])
        omega
    have := key p
    rw [h0, zero_add] at this
    exact_mod_cast this

/-- Property. A map of vertices that keeps the base vertex and sends edges to edges does not
increase depths. -/
theorem depth_map_le (G : PointedGraph V) (H : PointedGraph W) {f : V → W}
    (hb : f G.base = H.base) (hi : Function.Injective f)
    (hf : ∀ v w, G.adj v w ≠ 0 → H.adj (f v) (f w) ≠ 0) (v : V) : depth H (f v) ≤ depth G v := by
  let F : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0) →g
      (SimpleGraph.fromRel fun v w => H.adj v w ≠ 0) :=
    { toFun := f
      map_rel' := fun h => (SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun h' => h.ne (hi h'), h.2.imp (hf _ _) (hf _ _)⟩ }
  rw [depth, ← hb]
  exact le_iInf fun p => ((p.map F).edist_le).trans_eq (by rw [SimpleGraph.Walk.length_map])

/-- Property. An isomorphism of pointed graphs keeps depths. -/
theorem depth_equiv (G : PointedGraph V) (H : PointedGraph W) (e : V ≃ W)
    (hb : e G.base = H.base) (he : ∀ v w, H.adj (e v) (e w) = G.adj v w) (v : V) :
    depth H (e v) = depth G v := by
  refine le_antisymm (depth_map_le G H hb e.injective (fun v w h => by rwa [he]) v) ?_
  have := depth_map_le H G (f := e.symm) (by rw [← hb, e.symm_apply_apply]) e.symm.injective
    (fun v w h => by rwa [← he, e.apply_symm_apply, e.apply_symm_apply]) (e v)
  rwa [e.symm_apply_apply] at this

/-! ### Even and odd vertices -/

/-- Value. The base vertex is even. -/
theorem base_mem_evenVertices (G : PointedGraph V) : G.base ∈ evenVertices G :=
  ⟨0, Even.zero, depth_base G⟩

/-- Value. The neighbours of the base vertex are odd, unless they are the base vertex itself. -/
theorem mem_oddVertices_of_adj_base (G : PointedGraph V) {v : V} (hv : v ≠ G.base)
    (h : G.adj G.base v ≠ 0) : v ∈ oddVertices G :=
  ⟨1, odd_one, SimpleGraph.edist_eq_one_iff_adj.2 ((SimpleGraph.fromRel_adj _ _ _).2
    ⟨hv.symm, .inl h⟩)⟩

/-- Property. No vertex is both even and odd. -/
theorem disjoint_evenVertices_oddVertices (G : PointedGraph V) :
    Disjoint (evenVertices G) (oddVertices G) := by
  rw [Set.disjoint_left]
  rintro v ⟨k, hk, hk'⟩ ⟨l, hl, hl'⟩
  obtain rfl : k = l := Nat.cast_injective (hk'.symm.trans hl')
  exact Nat.not_even_iff_odd.2 hl hk

/-- Property. In a connected graph, such as a principal graph, every vertex is even or odd. -/
theorem evenVertices_union_oddVertices (G : PointedGraph V) (hG : G.IsConnected) :
    evenVertices G ∪ oddVertices G = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ((depth_ne_top_iff G v).2 (hG.preconnected G.base v))
  exact (Nat.even_or_odd n).imp (fun h => ⟨n, h, hn.symm⟩) fun h => ⟨n, h, hn.symm⟩

/-! ### Examples -/

/-- Example. The depths in the second graph of the extended Haagerup pair. -/
theorem depth_extendedHaagerupDual (v : Fin 12) :
    depth PointedGraph.extendedHaagerupDual v = (![0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9] v : ℕ) :=
  depth_eq _ _ rfl (by decide) (by decide) v

/-- Example. The even vertices of this graph. -/
theorem evenVertices_extendedHaagerupDual :
    evenVertices PointedGraph.extendedHaagerupDual = {0, 2, 4, 6, 8, 9} := by
  ext v
  simp only [evenVertices, Set.mem_ofPred_eq, depth_extendedHaagerupDual, Nat.cast_inj,
    exists_eq_right']
  revert v
  decide

/-- Example. The odd vertices of this graph: there are six of them. -/
theorem oddVertices_extendedHaagerupDual :
    oddVertices PointedGraph.extendedHaagerupDual = {1, 3, 5, 7, 10, 11} := by
  ext v
  simp only [oddVertices, Set.mem_ofPred_eq, depth_extendedHaagerupDual, Nat.cast_inj,
    exists_eq_right']
  revert v
  decide

/-- Example. A double edge counts as one step. -/
theorem depth_affineDynkinA_one (v : Fin 2) : depth (PointedGraph.affineDynkinA 1) v = v.val :=
  depth_eq _ _ rfl (by decide) (by decide) v

/-- Example. On the path without end the depth is the number of the vertex. -/
theorem depth_dynkinAInfty (n : ℕ) : depth PointedGraph.dynkinAInfty n = n := by
  have h (i j : ℕ) : PointedGraph.dynkinAInfty.adj i j ≠ 0 ↔ i + 1 = j ∨ j + 1 = i := by
    simp only [PointedGraph.dynkinAInfty, PointedGraph.ofSimpleGraph, SimpleGraph.adjMatrix_apply,
      SimpleGraph.fromRel_adj, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    omega
  refine depth_eq _ (fun n => n) rfl (fun v w hvw => ?_) (fun v hv => ?_) n
  · have := (h v w).1 hvw
    omega
  · have hv' : v ≠ 0 := hv
    exact ⟨v - 1, (h _ _).2 (by omega), by omega⟩

/-- Non-example. In a graph with two vertices and no edges the second vertex has no finite depth,
and it is neither even nor odd. -/
theorem not_mem_evenVertices_union_oddVertices :
    true ∉ evenVertices (PointedGraph.ofSimpleGraph (⊥ : SimpleGraph Bool) false) ∪
      oddVertices (PointedGraph.ofSimpleGraph (⊥ : SimpleGraph Bool) false) := by
  have h : depth (PointedGraph.ofSimpleGraph (⊥ : SimpleGraph Bool) false) true = ⊤ := by
    by_contra h
    rw [← ne_eq, depth_ne_top_iff] at h
    obtain ⟨p⟩ := h
    cases p with
    | cons h p =>
      have := (SimpleGraph.fromRel_adj _ _ _).1 h
      simp [PointedGraph.ofSimpleGraph] at this
  rintro (⟨k, -, hk⟩ | ⟨k, -, hk⟩) <;> exact ENat.natCast_ne_top k (hk.symm.trans h)

/-- Link. The depth of a vertex of the principal graph of a λ-lattice is the level of the algebra
whose minimal projections form the vertex. -/
theorem depth_principalGraph {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (v : L.PrincipalVertex) : depth L.principalGraph v = v.1 := by
  refine depth_eq L.principalGraph (fun v => v.1) rfl (fun v w h => ?_) (fun v hv => ?_) v
  · change (if w.1 = v.1 + 1 then _ else if v.1 = w.1 + 1 then _ else 0) ≠ 0 at h
    split_ifs at h <;> omega
  · have hv' : v.1 ≠ 0 := by
      intro h0
      refine hv (L.eq_of_projectionEquiv_out h0 rfl ?_)
      rw [L.eq_one_of_isMinimalProjection_alg_zero_zero (L.isMinimalProjection_out v h0).1,
        L.out_base_eq_one]
      exact LambdaLattice.ProjectionEquiv.refl _ (one_mem _) ⟨IsIdempotentElem.one, star_one 𝔄⟩
    obtain ⟨u, hu, hne⟩ := L.exists_adj_ne_zero_of_fst_ne_zero v hv'
    exact ⟨u, hne, hu.symm⟩

end Published2.PointedGraph.DepthSanity

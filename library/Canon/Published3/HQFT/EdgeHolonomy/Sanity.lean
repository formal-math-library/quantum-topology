/-
Tests of the holonomies along the edges of a triangulation.
-/
import Canon.DefectTQFT.HQFT.StateSumTheory.Sanity
import Canon.Lemmas.Links3.HQFT.VertexPaths
import Canon.Lemmas.Links3.HQFT.Winding
import Canon.Published3.HQFT.EdgeHolonomy

/-!
# Holonomies along edges, tested

* The elements are the labels `edgeLabel` of the state sum theories.
* The boundary of a triangle has trivial holonomy.
* Other paths at the vertices change the elements by the action of functions on the vertices.
* Homotopic maps have the same elements, for suitable paths.
* An interval that runs `k` times round the circle has the holonomy `k`.
-/

namespace Published3.EdgeHolonomySanity

open DefectTQFT PreAbstractSimplicialComplex Winding
open BVBFV.IntervalEdge (edge)

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type*} [TopologicalSpace M] {T : TriangulationB M}
  {g : C(M, X)} {δ : ∀ v, Path (g (T.vertex v)) x}

open HQFT in
/-- Property. The holonomies are the labels of the state sum theories. -/
theorem hasLabelling_iff {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G} :
    edgeLabel (φ : FundamentalGroup.Concat X x →* G) T g δ = α ↔ edgeHolonomy φ T g δ = α :=
  Iff.rfl

open AbstractSimplicialComplex in
/-- Two paths in one simplex with the same ends are homotopic. -/
private theorem homotopic_of_face {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    {a b : M} {p q : Path a b}
    (hp : ∀ t, ∀ k ∉ s, (T.toHomeomorph.symm (p t)).1 k = 0)
    (hq : ∀ t, ∀ k ∉ s, (T.toHomeomorph.symm (q t)).1 k = 0) : p.Homotopic q := by
  have hstd (m : M) : (T.toHomeomorph.symm m).1 ∈ stdSimplex ℝ (Fin T.numVertices) := by
    obtain ⟨_, _, hm⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm m).2
    exact hm.1
  have hcp : Continuous fun t => (T.toHomeomorph.symm (p t)).1 :=
    continuous_subtype_val.comp (T.toHomeomorph.symm.continuous.comp p.continuous)
  have hcq : Continuous fun t => (T.toHomeomorph.symm (q t)).1 :=
    continuous_subtype_val.comp (T.toHomeomorph.symm.continuous.comp q.continuous)
  let y (z : unitInterval × unitInterval) : Fin T.numVertices → ℝ :=
    (1 - (z.1 : ℝ)) • (T.toHomeomorph.symm (p z.2)).1 +
      (z.1 : ℝ) • (T.toHomeomorph.symm (q z.2)).1
  have hy (z : unitInterval × unitInterval) : y z ∈ stdSimplex ℝ (Fin T.numVertices) :=
    convex_stdSimplex ℝ _ (hstd (p z.2)) (hstd (q z.2)) (sub_nonneg.2 z.1.2.2) z.1.2.1
      (sub_add_cancel _ _)
  have hy0 (z : unitInterval × unitInterval) : ∀ k ∉ s, y z k = 0 := fun k hk => by
    simp [y, hp _ k hk, hq _ k hk]
  have hmem (z : unitInterval × unitInterval) : y z ∈ closedFace s := by
    first
    | exact ⟨hy z, hy0 z⟩
    | exact ⟨hy z, fun k hk => not_imp_comm.1 (hy0 z k) hk⟩
  have hu : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous y := by
    refine continuous_pi fun k => ?_
    have hpk : Continuous fun z : unitInterval × unitInterval =>
        (T.toHomeomorph.symm (p z.2)).1 k :=
      (continuous_apply k).comp (hcp.comp continuous_snd)
    have hqk : Continuous fun z : unitInterval × unitInterval =>
        (T.toHomeomorph.symm (q z.2)).1 k :=
      (continuous_apply k).comp (hcq.comp continuous_snd)
    have h : Continuous fun z : unitInterval × unitInterval =>
        (1 - (z.1 : ℝ)) * (T.toHomeomorph.symm (p z.2)).1 k +
          (z.1 : ℝ) * (T.toHomeomorph.symm (q z.2)).1 k :=
      ((continuous_const.sub hu).mul hpk).add (hu.mul hqk)
    exact h
  have h0 (t : unitInterval) : y (0, t) = (T.toHomeomorph.symm (p t)).1 := by simp [y]
  have h1 (t : unitInterval) : y (1, t) = (T.toHomeomorph.symm (q t)).1 := by simp [y]
  have h2 (u t : unitInterval) (ht : t ∈ ({0, 1} : Set unitInterval)) :
      y (u, t) = (T.toHomeomorph.symm (p t)).1 := by
    have hpq : q t = p t := by
      rcases ht with rfl | rfl <;> simp
    change (1 - (u : ℝ)) • (T.toHomeomorph.symm (p t)).1 +
      (u : ℝ) • (T.toHomeomorph.symm (q t)).1 = (T.toHomeomorph.symm (p t)).1
    rw [hpq, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨⟨⟨⟨fun z => T.toHomeomorph ⟨y z, Set.mem_iUnion₂.2 ⟨s, hs, hmem z⟩⟩,
    T.toHomeomorph.continuous.comp (hc.subtype_mk _)⟩, fun t => ?_, fun t => ?_⟩,
    fun u t ht => ?_⟩⟩
  · refine (congrArg (⇑T.toHomeomorph) (Subtype.ext ?_)).trans
      (T.toHomeomorph.apply_symm_apply (p t))
    exact h0 t
  · refine (congrArg (⇑T.toHomeomorph) (Subtype.ext ?_)).trans
      (T.toHomeomorph.apply_symm_apply (q t))
    exact h1 t
  · refine (congrArg (⇑T.toHomeomorph) (Subtype.ext ?_)).trans
      (T.toHomeomorph.apply_symm_apply (p t))
    exact h2 u t ht

/-- Two edges of a triangle, one after the other, are homotopic to the third. -/
private theorem edgePath_trans {i j l : Fin T.numVertices} (hij : {i, j} ∈ T.complex.faces)
    (hjl : {j, l} ∈ T.complex.faces) (hil : {i, l} ∈ T.complex.faces)
    (h : {i, j, l} ∈ T.complex.faces) :
    ((T.edgePath hij).trans (T.edgePath hjl)).Homotopic (T.edgePath hil) := by
  have hline {u v : Fin T.numVertices} (hf : {u, v} ∈ T.complex.faces) (t : unitInterval)
      (k : Fin T.numVertices) (hu : k ≠ u) (hv : k ≠ v) :
      (T.toHomeomorph.symm (T.edgePath hf t)).1 k = 0 := by
    have hy : T.toHomeomorph.symm (T.edgePath hf t) = _ := T.toHomeomorph.symm_apply_apply _
    rw [hy, AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.coe_vertex,
      AbstractSimplicialComplex.coe_vertex]
    simp [AffineMap.lineMap_apply, Pi.single_apply, hu, hv]
  refine homotopic_of_face h (fun t k hk => ?_) (fun t k hk => ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Path.trans_apply]
    split_ifs
    · exact hline hij _ k hk.1 hk.2.1
    · exact hline hjl _ k hk.2.1 hk.2.2
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hline hil _ k hk.1 hk.2.2

/-- Property. Along a triangle `i < j < l` the holonomies of `ij` and of `jl` multiply to that of
`il`. -/
theorem edgeHolonomy_mul (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    edgeHolonomy φ T g δ t.edge2 * edgeHolonomy φ T g δ t.edge0 = edgeHolonomy φ T g δ t.edge1 := by
  have key {a b c : X} (d : Path a x) (e : Path b x) (f : Path c x) {p : Path a b} {q : Path b c}
      {r : Path a c} (h : (p.trans q).Homotopic r) :
      φ (FundamentalGroup.Concat.mk ((d.symm.trans p).trans e)) *
        φ (FundamentalGroup.Concat.mk ((e.symm.trans q).trans f)) =
          φ (FundamentalGroup.Concat.mk ((d.symm.trans r).trans f)) := by
    rw [← map_mul, FundamentalGroup.Concat.mk_mul_mk]
    refine congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q))) ?_
    have h' := Path.Homotopic.Quotient.eq.2 h
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc] at h' ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk e)
        (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk e)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p), h']
  have h := (edgePath_trans (T := T) (i := t.1.1) (j := t.1.2.1) (l := t.1.2.2) t.edge2.2.2
    t.edge0.2.2 t.edge1.2.2 t.2.2.2).map g
  rw [Path.map_trans] at h
  exact key (δ t.1.1) (δ t.1.2.1) (δ t.1.2.2) h

/-- Property. When the path at every vertex `v` is followed by a loop `c v`, the holonomy of the
edge `i < j` is multiplied by the inverse of `c i` on the left and by `c j` on the right. -/
theorem edgeHolonomy_trans (c : Fin T.numVertices → Path x x)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeHolonomy φ T g (fun v => (δ v).trans (c v)) e =
      (φ (FundamentalGroup.Concat.mk (c e.1.1)))⁻¹ * edgeHolonomy φ T g δ e *
        φ (FundamentalGroup.Concat.mk (c e.1.2)) :=
  VertexPaths.edgeHolonomy_trans T φ g δ c e

/-- Property. If `H` is a homotopy from `g` to `g'` and `δ'` are paths for `g'`, then `g` has the
same holonomies as `g'` for the tracks of the vertices followed by `δ'`. -/
theorem edgeHolonomy_homotopy {g' : C(M, X)} (H : g.Homotopy g')
    (δ' : ∀ v, Path (g' (T.vertex v)) x) :
    edgeHolonomy φ T g (fun v => (H.evalAt (T.vertex v)).trans (δ' v)) =
      edgeHolonomy φ T g' δ' := by
  funext e
  refine congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q))) ?_
  have h := Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.map_trans_evalAt H (T.edgePath (v := e.1.1) (w := e.1.2) e.2.2))
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at h ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (Path.map _ _)), h,
    Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
      (Path.Homotopic.Quotient.mk (H.evalAt _)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Value. An interval that runs `k` times counterclockwise round the circle, with constant paths at
its ends, has the holonomy `k`. -/
theorem edgeHolonomy_winding (k : ℤ) (δ : ∀ v, Path (winding k (edge.vertex v)) 1)
    (hδ : ∀ v t, δ v t = 1) (e) :
    edgeHolonomy (circleEquiv 1) edge (winding k) δ e = Multiplicative.ofAdd k :=
  circleEquiv_edge k δ hδ e.2.1 e.2.2

end Published3.EdgeHolonomySanity

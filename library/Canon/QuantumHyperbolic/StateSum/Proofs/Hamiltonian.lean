/-
H-triangulations of a closed 3-manifold with a tame link.
-/
import Canon.RelativeModular.Spherical.HTriangulation
import Canon.Lemmas.TopManifold.Closed
import Canon.QuantumHyperbolic.StateSum.Proofs.Absorption
import Canon.QuantumHyperbolic.StateSum.Proofs.Gluing

/-!
# Existence of H-triangulations

A simplicial triangulation in which a link is a union of edges through all vertices is glued from
embedded tetrahedra, so it is an H-triangulation. Every non-empty tame link in a closed connected
oriented 3-manifold has such a triangulation.

## Main results

* `SpineCalculus.exists_linkEdges_of_isLinkEdges`
* `SpineCalculus.exists_hTriangulation_of_isLinkEdges`
* `SpineCalculus.exists_hTriangulation`
-/

noncomputable section

open scoped Manifold
open Set TuraevViro Manifold3 QuantumHyperbolic

namespace SpineCalculus

universe u

variable {M : Type*} [TopologicalSpace M] {W : Weights M ℕ} {G : GluedTetrahedra M}
  {hG : ∀ t a, ¬ G.ideal t a} {v : G.Tet → Fin 4 → ℕ}

/-- Without cut-off vertices the map of a tetrahedron is the point with given barycentric
coordinates. -/
theorem tetrahedronMap_eq_point (t : G.Tet) (x : TuraevViro.truncatedTetrahedron (G.ideal t)) :
    G.tetrahedronMap t x = point G hG t ⟨x.1, x.2.1⟩ :=
  rfl

/-- The barycentric coordinates of a tetrahedron are the weights at its vertices. -/
theorem weight_tetrahedronMap (hpt : ∀ t x a, W.weight (v t a) (point G hG t x) = x.1 a)
    (t : G.Tet) (x : TuraevViro.truncatedTetrahedron (G.ideal t)) (a : Fin 4) :
    W.weight (v t a) (G.tetrahedronMap t x) = x.1 a :=
  tetrahedronMap_eq_point (hG := hG) t x ▸ hpt t _ a

/-- A point of a tetrahedron has its carrier among the vertices where its coordinates are
positive. -/
theorem carrier_tetrahedronMap (hpt : ∀ t x a, W.weight (v t a) (point G hG t x) = x.1 a)
    (hv : ∀ t, Function.Injective (v t)) (t : G.Tet)
    (x : TuraevViro.truncatedTetrahedron (G.ideal t)) :
    W.carrier (G.tetrahedronMap t x) = (Finset.univ.filter fun a => 0 < x.1 a).image (v t) := by
  have hw := weight_tetrahedronMap hpt t x
  refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) (Finset.card_le_card fun u hu => ?_)).symm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    exact W.mem_carrier.2 ((hw a).symm ▸ (Finset.mem_filter.1 ha).2)
  · by_contra h
    have hsum : ∑ w ∈ (Finset.univ.filter fun a => 0 < x.1 a).image (v t),
        W.weight w (G.tetrahedronMap t x) = 1 := by
      rw [Finset.sum_image fun a _ b _ hab => hv t hab, Finset.sum_filter_of_ne fun a _ ha =>
        lt_of_le_of_ne (x.2.1.1 a) fun he => ha (by rw [hw, ← he])]
      simp only [hw, x.2.1.2]
    have hlt := Finset.sum_lt_sum_of_subset
      (f := fun w => W.weight w (G.tetrahedronMap t x))
      (show (Finset.univ.filter fun a => 0 < x.1 a).image (v t) ⊆ W.carrier (G.tetrahedronMap t x)
        from fun w hw' => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw'
          exact W.mem_carrier.2 ((hw a).symm ▸ (Finset.mem_filter.1 ha).2))
      hu h (W.mem_carrier.1 hu) fun w _ _ => W.weight_nonneg w _
    rw [hsum, W.sum_carrier] at hlt
    exact lt_irrefl _ hlt

/-- Tetrahedra with pairwise different vertices and the weights as coordinates are embedded. -/
theorem isQuasiRegular_of_weight (hG : ∀ t a, ¬ G.ideal t a)
    (hpt : ∀ t x a, W.weight (v t a) (point G hG t x) = x.1 a) : G.IsQuasiRegular :=
  ⟨hG, fun t x y h => Subtype.ext (funext fun a =>
    (weight_tetrahedronMap hpt t x a).symm.trans
      ((congrArg _ h).trans (weight_tetrahedronMap hpt t y a)))⟩

/-- The point set of an edge is the closed simplex of its two vertices. -/
theorem edgeSet_eq_closedFace (hpt : ∀ t x a, W.weight (v t a) (point G hG t x) = x.1 a)
    (hv : ∀ t, Function.Injective (v t))
    (hrange : ∀ t a b, range (edgePath G hG t a b) = W.closedFace {v t a, v t b})
    (hedge : ∀ t t' (s s' : TetEdge),
      G.edge t s = G.edge t' s' ↔ s.1.image (v t) = s'.1.image (v t'))
    (t : G.Tet) (s : TetEdge) : G.edgeSet (G.edge t s) = W.closedFace (s.1.image (v t)) := by
  ext p
  constructor
  · rintro ⟨t', s', x, he, hx, rfl⟩ u hu
    rw [carrier_tetrahedronMap hpt hv] at hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    rw [← (hedge _ _ _ _).1 he]
    exact Finset.mem_image_of_mem _ (Classical.byContradiction fun h =>
      ((Finset.mem_filter.1 ha).2).ne' (hx a h))
  · intro hp
    obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 s.2
    rw [hab, Finset.image_insert, Finset.image_singleton, ← hrange] at hp
    obtain ⟨r, rfl⟩ := hp
    refine ⟨t, s, ⟨_, ⟨(⟨_, convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ a)
      (single_mem_stdSimplex ℝ b) (sub_nonneg.2 r.2.2) r.2.1 (by ring)⟩ :
        stdSimplex ℝ (Fin 4)).2, fun c hc => absurd hc (hG t c)⟩⟩, rfl, fun c hc => ?_, rfl⟩
    rw [hab] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [hc.1, hc.2]

variable {H : Finset (Finset ℕ)} {L : Set M}

/-- The edges of glued tetrahedra that lie over link edges of the weights cover the link, as many
at a vertex as the link edges there. -/
theorem exists_linkEdges_of_isLinkEdges (hex : ∀ e ∈ H, ∃ t, ∃ s : TetEdge, s.1.image (v t) = e)
    (hH : IsLinkEdges W H L) (hpt : ∀ t x a, W.weight (v t a) (point G hG t x) = x.1 a)
    (hv : ∀ t, Function.Injective (v t))
    (hrange : ∀ t a b, range (edgePath G hG t a b) = W.closedFace {v t a, v t b})
    (hedge : ∀ t t' (s s' : TetEdge),
      G.edge t s = G.edge t' s' ↔ s.1.image (v t) = s'.1.image (v t')) :
    ∃ E : Set G.Edge, (∀ t s, G.edge t s ∈ E ↔ s.1.image (v t) ∈ H) ∧
      (∀ t (a : Fin 4) (x : TuraevViro.truncatedTetrahedron (G.ideal t)),
        (x : Fin 4 → ℝ) = Pi.single a 1 →
          {e ∈ E | G.tetrahedronMap t x ∈ G.edgeSet e}.ncard = (H.filter (v t a ∈ ·)).card) ∧
      ⋃ e ∈ E, G.edgeSet e = L := by
  classical
  have hset := edgeSet_eq_closedFace hpt hv hrange hedge
  choose te se hse using hex
  refine ⟨{d | ∃ e he, G.edge (te e he) (se e he) = d},
    fun t s => ⟨fun ⟨e, he, h⟩ => (hedge _ _ _ _).1 h ▸ (hse e he).symm ▸ he,
      fun h => ⟨_, h, (hedge _ _ _ _).2 (hse _ h)⟩⟩, fun t a x hx => ?_, ?_⟩
  · have hc : W.carrier (G.tetrahedronMap t x) = {v t a} := by
      rw [carrier_tetrahedronMap hpt hv, show (Finset.univ.filter fun b => 0 < x.1 b) = {a} by
        ext b; rcases eq_or_ne b a with rfl | hb <;> simp [*], Finset.image_singleton]
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_congr (fun e he => G.edge (te e (Finset.mem_filter.1 he).1)
      (se e (Finset.mem_filter.1 he).1)) (fun e he => ?_) (fun e e' he he' h => ?_)
      fun d hd => ?_).symm
    · refine ⟨⟨e, (Finset.mem_filter.1 he).1, rfl⟩, ?_⟩
      show G.tetrahedronMap t x ∈ G.edgeSet _
      rw [hset, hse, Weights.mem_closedFace, hc]
      exact Finset.singleton_subset_iff.2 (Finset.mem_filter.1 he).2
    · simpa only [hse] using (hedge _ _ _ _).1 h
    · obtain ⟨⟨e, he, rfl⟩, hp⟩ := hd
      rw [hset, hse, Weights.mem_closedFace, hc] at hp
      exact ⟨e, Finset.mem_filter.2 ⟨he, Finset.singleton_subset_iff.1 hp⟩, rfl⟩
  · rw [← hH.iUnion_eq]
    ext p
    simp only [mem_iUnion₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, ⟨e, he, rfl⟩, hp⟩
      exact ⟨e, he, by rwa [hset, hse] at hp⟩
    · rintro ⟨e, he, hp⟩
      exact ⟨_, ⟨e, he, rfl⟩, by rwa [hset, hse]⟩

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A triangulation by weights in which a link is a union of edges, two at each vertex, is an
H-triangulation of the link: its tetrahedra are numbered by increasing vertices, with the weights
as barycentric coordinates. -/
theorem exists_hTriangulation_of_isLinkEdges (μ : TopManifold.ROrientation ℤ 3 M)
    (P : VertexMaps W) (hfin : W.faces.Finite)
    (hH : IsLinkEdges W H L) (h2 : ∀ a, {a} ∈ W.faces → (H.filter (a ∈ ·)).card = 2) :
    ∃ (K : HTriangulation M L) (v : K.tri.Tet → Fin 4 → ℕ),
      (∀ t, StrictMono (v t)) ∧
      (∀ t t', Finset.univ.image (v t) = Finset.univ.image (v t') → t = t') ∧
      (∀ s, s ∈ W.faces ∧ s.card = 4 ↔ ∃ t, Finset.univ.image (v t) = s) ∧
      (∀ t t' (s s' : TetEdge),
        K.tri.edge t s = K.tri.edge t' s' ↔ s.1.image (v t) = s'.1.image (v t')) ∧
      (∀ t x a, W.weight (v t a) (K.tri.tetrahedronMap t x) = x.1 a) ∧
      ∀ t s, K.tri.edge t s ∈ K.linkEdges ↔ s.1.image (v t) ∈ H := by
  classical
  set T := hfin.toFinset.filter fun t => t.card = 4
  have hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4 := fun t => by simp [T]
  obtain ⟨htri, hconn, hfan, -, -⟩ := exists_sphereLinks P hT μ hfin
  obtain ⟨G, hG, v, hv, hinj, hsurj, -, hedge, hpt, hrange⟩ :=
    exists_gluedTetrahedra P hT htri hconn hfan
  have hv' := fun t => (hv t).injective
  have hex : ∀ e ∈ H, ∃ t, ∃ s : TetEdge, s.1.image (v t) = e := fun e he => by
    obtain ⟨c, hc, hec, hc4⟩ := P.exists_tetrahedron (hH.mem_faces e he)
    obtain ⟨t, rfl⟩ := (hsurj c).1 ((hT c).2 ⟨hc, hc4⟩)
    obtain ⟨r, -, rfl⟩ := Finset.subset_image_iff.1 hec
    exact ⟨t, ⟨r, by rw [← Finset.card_image_of_injective _ (hv' t), hH.card_eq_two _ he]⟩, rfl⟩
  obtain ⟨E, hLink, hncard, hunion⟩ :=
    exists_linkEdges_of_isLinkEdges hex hH hpt hv' hrange hedge
  let K : HTriangulation M L :=
    { tri := G
      quasiRegular := isQuasiRegular_of_weight hG hpt
      linkEdges := E
      two_edges := fun t a x hx => by
        rw [hncard t a x hx]
        refine h2 _ (W.mono _ (W.carrier_mem (G.tetrahedronMap t x)) _ ?_
          (Finset.singleton_nonempty _))
        exact Finset.singleton_subset_iff.2 (W.mem_carrier.2 (by
          rw [weight_tetrahedronMap hpt, hx, Pi.single_eq_same]; exact zero_lt_one))
      union_edges := hunion }
  exact ⟨K, v, hv, hinj, fun s => (hT s).symm.trans (hsurj s), hedge,
    weight_tetrahedronMap hpt, hLink⟩

/-- Every non-empty tame link in a closed connected oriented 3-manifold has an
H-triangulation. -/
theorem exists_hTriangulation {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) (μ : TopManifold.ROrientation ℤ 3 M) {L : Set M}
    (hL : IsTameLink L) (hne : L.Nonempty) : Nonempty (HTriangulation M L) := by
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hM
  obtain ⟨W₀, P₀, H₀, hfin₀, hH₀⟩ := hL.exists_isLinkEdges fun y =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  obtain ⟨B, P, H, hfin, hH, h2⟩ := exists_hamiltonian_isLinkEdges μ hne P₀ hfin₀ hH₀
  obtain ⟨K, -⟩ := exists_hTriangulation_of_isLinkEdges μ P hfin hH h2
  exact ⟨K⟩

end SpineCalculus

end

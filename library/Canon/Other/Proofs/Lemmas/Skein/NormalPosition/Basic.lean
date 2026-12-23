import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedSigns
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Diagrams in normal position

A diagram on a triangulated surface is in normal position when it is embedded and the inverse
images in the pieces of a cutting into triangles consist of arcs between different edges. The
numbers of its crossings with the edges are then the numbers of ends over each edge of each piece.

## Main declarations

* `Canon.IdealTriangulation.crossingCount`: the numbers of crossings with the edges.
* `Canon.SurfaceGluing.IsNormal`: normal position with respect to a cutting.
* `Canon.SurfaceGluing.IsNormal.crossingCount_eq_card`: crossings are ends in each piece.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

namespace IdealTriangulation

variable (T : IdealTriangulation S)

/-- The number of points at which the projection of a tangle meets an open edge. -/
def crossingCount (α : Tangle S.punctured) (i : Fin T.numEdges) : ℕ :=
  ((fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.image ∩ (T.edge i).inner).ncard

end IdealTriangulation

namespace SurfaceGluing

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- A point over an edge lies on an edge of its piece lying over that edge, when every edge of the
pieces is on the boundary. -/
lemma exists_edge_over (hb : ∀ k e, ((Tp k).edge e).IsBoundary) (hG : G.IsCompatible T Tp π)
    {k : Fin G.numPieces} {z : (G.piece k).punctured} {i : Fin T.numEdges}
    (hz : (G.proj k z : S.carrier) ∈ (T.edge i).inner) :
    ∃ e, π k e = i ∧ (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
  have hzb : (𝓡∂ 2).IsBoundaryPoint z := by
    by_cases hc : ∃ c, (G.proj k z : S.carrier) ∈ (G.cutArc c).inner
    · exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        ((G.fibre_cut _ hc).2 ⟨k, z⟩ rfl)
    · obtain ⟨k', e, rfl⟩ := hG.2.1 i
      obtain ⟨x, hx, he⟩ := (hG.1 k' e).symm.subset hz
      have := G.injective_off_cut ⟨k', x⟩ ⟨k, z⟩ (Subtype.ext he) fun c h =>
        hc ⟨c, he ▸ h⟩
      obtain ⟨rfl, hxz⟩ := Sigma.mk.inj this
      obtain rfl := eq_of_heq hxz
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb _ e hx)
  obtain ⟨e, he⟩ := (Tp k).exists_edge_of_isBoundaryPoint hzb
  refine ⟨e, ?_, he⟩
  by_contra h
  exact Set.disjoint_left.1 (T.edge_disjoint h) ((hG.1 k e).subset ⟨z, he, rfl⟩) hz

/-- The projection is one to one on each edge of a piece, when every edge of the pieces is on the
boundary. -/
lemma injOn_proj_edge (hb : ∀ k e, ((Tp k).edge e).IsBoundary) (hG : G.IsCompatible T Tp π)
    {k : Fin G.numPieces} (e : Fin (Tp k).numEdges) :
    InjOn (fun z : (G.piece k).punctured => (G.proj k z : S.carrier))
      {z | (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner} := by
  classical
  set i := π k e
  by_cases hcut : ∃ c, (G.cutArc c).inner = (T.edge i).inner
  swap
  · intro z hz w _ h
    have hzi : (G.proj k z : S.carrier) ∈ (T.edge i).inner := (hG.1 k e).subset ⟨z, hz, rfl⟩
    have := G.injective_off_cut ⟨k, z⟩ ⟨k, w⟩ (Subtype.ext h) fun c hc => by
      obtain ⟨j, hj⟩ := hG.2.2 c
      obtain rfl : j = i := by
        by_contra hne
        exact Set.disjoint_left.1 (T.edge_disjoint hne) (hj ▸ hc) hzi
      exact hcut ⟨c, hj⟩
    exact eq_of_heq (Sigma.mk.inj this).2
  obtain ⟨c, hc⟩ := hcut
  have hm : ∀ y ∈ (T.edge i).inner, y ∈ S.punctured := by
    rintro _ ⟨t, ht, rfl⟩
    exact (T.edge i).notMem_marked t ht
  let fib : S.punctured → Set (Σ k, (G.piece k).punctured) := fun y =>
    {x | G.proj x.1 x.2 = y}
  have hfib : ∀ y (hy : y ∈ (T.edge i).inner), (fib ⟨y, hm y hy⟩).ncard = 2 := fun y hy =>
    (G.fibre_cut ⟨y, hm y hy⟩ ⟨c, hc.symm.subset hy⟩).1
  intro z hz w hw h
  have hzi : (G.proj k z : S.carrier) ∈ (T.edge i).inner := (hG.1 k e).subset ⟨z, hz, rfl⟩
  by_contra hne
  -- two points of the edge over one point are all the points over it
  obtain ⟨x, x', hxx, hx⟩ := ncard_eq_two.1 (hfib _ hzi)
  have hmem : ∀ u : (G.piece k).punctured, (G.proj k u : S.carrier) = G.proj k z →
      (⟨k, u⟩ : Σ k, (G.piece k).punctured) ∈ ({x, x'} : Set _) := fun u hu =>
    hx.subset (Subtype.ext hu)
  -- so no other edge lies over this one
  have honly : ∀ k' e', π k' e' = i → (⟨k', e'⟩ : Σ k, Fin (Tp k).numEdges) = ⟨k, e⟩ := by
    intro k' e' he'
    obtain ⟨u, hu, hu'⟩ := (hG.1 k' e').symm.subset (he'.symm ▸ hzi)
    have hu2 : (⟨k', u⟩ : Σ k, (G.piece k).punctured) ∈ ({x, x'} : Set _) :=
      hx.subset (Subtype.ext hu')
    have key : (⟨k', u⟩ : Σ k, (G.piece k).punctured) = ⟨k, z⟩ ∨
        (⟨k', u⟩ : Σ k, (G.piece k).punctured) = ⟨k, w⟩ := by
      have hzw : (⟨k, z⟩ : Σ k, (G.piece k).punctured) ≠ ⟨k, w⟩ := fun h' =>
        hne (eq_of_heq (Sigma.mk.inj h').2)
      rcases hu2 with a | a <;> rcases hmem z rfl with b | b <;>
        rcases hmem w h.symm with d | d
      all_goals first
        | exact absurd (b.trans d.symm) hzw
        | exact Or.inl (a.trans b.symm)
        | exact Or.inr (a.trans d.symm)
    rcases key with hk | hk <;>
    · obtain ⟨rfl, hk⟩ := Sigma.mk.inj hk
      obtain rfl := eq_of_heq hk
      congr 1
      by_contra h'
      exact Set.disjoint_left.1 ((Tp k').edge_disjoint h') hu (by assumption)
  -- and the edge would cover the arc below twice
  let a : ℝ → (G.piece k).carrier := ((Tp k).edge e).toFun
  have hp : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∈ (G.piece k).punctured := ((Tp k).edge e).notMem_marked
  let g : ℝ → S.carrier := fun t =>
    if ht : a t ∈ (G.piece k).punctured then (G.proj k ⟨a t, ht⟩ : S.carrier)
    else (G.proj k z : S.carrier)
  have hgv : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), g t = (G.proj k ⟨a t, hp t ht⟩ : S.carrier) :=
    fun t ht => dif_pos (hp t ht)
  have hgc : ContinuousOn g (Ioo 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp (G.proj_contMDiff k).continuous).comp
      ((continuousOn_iff_continuous_domRestrict.1
        (((Tp k).edge e).continuousOn.mono Ioo_subset_Icc_self)).subtype_mk
          fun t => hp t.1 t.2)).congr fun t => (hgv t.1 t.2).symm
  refine (T.edge i).not_twoToOne_inner hgc (fun t ht => ?_) fun y hy => ?_
  · rw [hgv t ht]
    exact (hG.1 k e).subset ⟨⟨a t, hp t ht⟩, mem_image_of_mem _ ht, rfl⟩
  rw [← hfib y hy]
  refine ncard_congr (fun t ht => ⟨k, ⟨a t, hp t ht.1⟩⟩)
    (fun t ht => Subtype.ext ((hgv t ht.1).symm.trans ht.2)) (fun s t hs ht hst => ?_) ?_
  · exact ((Tp k).edge e).injOn hs.1 ht.1 (by simpa using hst)
  · rintro ⟨k', u⟩ hu
    have hu' : (G.proj k' u : S.carrier) = y := congrArg Subtype.val hu
    obtain ⟨e', he', hue⟩ := exists_edge_over hb hG (z := u) (hu'.symm ▸ hy)
    obtain ⟨rfl, he''⟩ := Sigma.mk.inj (honly k' e' he')
    obtain rfl := eq_of_heq he''
    obtain ⟨t, ht, htu⟩ := hue
    have : (⟨a t, hp t ht⟩ : (G.piece k').punctured) = u := Subtype.ext htu
    exact ⟨t, ⟨ht, by rw [hgv t ht, this, hu']⟩, congrArg _ this⟩

/-- A tangle with inverse images `β` in the pieces of a cutting into triangles is in normal
position: it is an embedded diagram and in each piece there are only arcs, each between two
different edges. -/
structure IsNormal (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
    (α : Tangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) : Prop where
  isPreimage : G.IsPreimage α β
  isEmbeddedDiagram : α.IsEmbeddedDiagram
  numLoops_eq : ∀ k, (β k).numLoops = 0
  endEdge_ne : ∀ k i, (Tp k).endEdge (β k) (i, false) ≠ (Tp k).endEdge (β k) (i, true)

/-- An embedded diagram has one point over each point of the surface. -/
lemma _root_.Canon.Skein.Tangle.IsEmbeddedDiagram.injOn_fst {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {α : Tangle F}
    (h : α.IsEmbeddedDiagram) : InjOn Prod.fst α.image := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := h
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  simp only [Tangle.support, mem_union, mem_iUnion, mem_range, mem_image] at hx hy
  rcases hx with ⟨i, s, rfl⟩ | ⟨i, s, hs, rfl⟩ <;>
    rcases hy with ⟨j, t, rfl⟩ | ⟨j, t, ht, rfl⟩
  · obtain ⟨rfl, k, rfl⟩ := h₁ i j s t e
    have hk := (α.isTangleBand.loops.periodic i).int_mul k s
    rw [mul_one] at hk
    rw [hk]
  · exact absurd e (h₂ i j s t ht)
  · exact absurd e.symm (h₂ j i t s hs)
  · obtain ⟨rfl, rfl⟩ := h₃ i j s hs t ht e
    rfl

open scoped Classical in
/-- The crossings of a normal diagram with an edge at points of a set are, in each piece, the ends
over each edge of the piece above it that lie over the set. -/
theorem IsNormal.ncard_crossings_inter {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (h : G.IsNormal Tp α β)
    (hb : ∀ k e, ((Tp k).edge e).IsBoundary) (hG : G.IsCompatible T Tp π) (A : Set S.carrier)
    (k : Fin G.numPieces) (e : Fin (Tp k).numEdges) :
    ((fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.image ∩ (T.edge (π k e)).inner ∩ A).ncard =
      (Finset.univ.filter fun p => (Tp k).endEdge (β k) p = e ∧
        (G.proj k ((β k).endPoint p).proj.1 : S.carrier) ∈ A).card := by
  rw [← ncard_coe_finset, eq_comm]
  refine ncard_congr (fun p _ => (G.proj k ((β k).endPoint p).proj.1 : S.carrier)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpe, hpA⟩ := (Finset.mem_filter.1 hp).2
    exact ⟨⟨⟨_, ⟨_, (h.isPreimage k).subset ((β k).endPoint_mem_support p), rfl⟩, rfl⟩,
      (hG.1 k e).subset ⟨_, (Tp k).endEdge_eq_iff.1 hpe, rfl⟩⟩, hpA⟩
  · intro p q hp hq hpq
    have hp' := (Tp k).endEdge_eq_iff.1 (Finset.mem_filter.1 hp).2.1
    have hq' := (Tp k).endEdge_eq_iff.1 (Finset.mem_filter.1 hq).2.1
    have h1 := injOn_proj_edge hb hG e hp' hq' hpq
    have hmem : ∀ p, G.thickProj k ((β k).endPoint p).proj ∈ α.image := fun p =>
      ⟨_, (h.isPreimage k).subset ((β k).endPoint_mem_support p), rfl⟩
    have h2 := congrArg Prod.snd
      (h.isEmbeddedDiagram.injOn_fst (hmem p) (hmem q) (Subtype.ext hpq))
    exact (β k).endPoint_injective (Prod.ext h1 h2)
  · rintro y ⟨⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hy⟩, hyA⟩
    obtain ⟨z, hz, hzy⟩ := (hG.1 k e).symm.subset hy
    obtain ⟨q, hq, hqw⟩ := exists_framedProj_eq_over w k z (Subtype.ext hzy)
    have hqs : q ∈ (β k).support := by
      rw [h.isPreimage k, mem_preimage, hqw]
      exact hw
    have hzb : (𝓡∂ 2).IsBoundaryPoint q.proj.1 := by
      rw [hq]
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb k e hz)
    obtain ⟨p, hp⟩ := (β k).exists_endPoint_of_mem_support hqs hzb
    have hp1 : ((β k).endPoint p).proj.1 = z := by rw [hp, hq]
    refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Tp k).endEdge_eq_iff.2 ?_,
      by rw [hp1, show (G.proj k z : S.carrier) = _ from hzy]; exact hyA⟩, ?_⟩
    · show (((β k).endPoint p).proj.1 : (G.piece k).carrier) ∈ _
      rw [hp1]
      exact hz
    · rw [hp1]
      exact hzy

/-- The crossings of a normal diagram with an edge are, in each piece, the ends over each edge of
the piece above it. -/
theorem IsNormal.crossingCount_eq_card {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (h : G.IsNormal Tp α β)
    (hb : ∀ k e, ((Tp k).edge e).IsBoundary) (hG : G.IsCompatible T Tp π) (k : Fin G.numPieces)
    (e : Fin (Tp k).numEdges) :
    T.crossingCount α (π k e) =
      (Finset.univ.filter fun p => (Tp k).endEdge (β k) p = e).card := by
  classical
  simpa [IdealTriangulation.crossingCount] using h.ncard_crossings_inter hb hG univ k e

end SurfaceGluing

end Canon

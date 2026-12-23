/-
Tests of banded graphs in surfaces and of their skein elements.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Exists
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Final
import Canon.Lemmas.FurtherTheory.Dumbbell.Value
import Canon.Lemmas.FurtherTheory.GraphLike.ForkElement
import Canon.Lemmas.FurtherTheory.GraphLike.Upright
import Canon.Lemmas.FurtherTheory.GraphPoints.Basic
import Canon.Lemmas.FurtherTheory.GraphPoints.EdgePair
import Canon.Lemmas.FurtherTheory.GraphPoints.EdgeTurn
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.ForkGraph
import Canon.Lemmas.Skein.LollipopTwoGraph
import Canon.Lemmas.Skein.RingTwoStrands
import Canon.Lemmas.Skein.StickGraphState
import Canon.Lemmas.Skein.StripGraph.Final
import Canon.Lemmas.Skein.StripGraph.Inadmissible
import Canon.Lemmas.Skein.StripGraph.PlaneRing
import Canon.Lemmas.Skein.StripGraph.Reparam
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum
import Canon.Skein.StripGraph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for banded graphs and their skein elements

Examples: in the plane, two boxes joined by `n ≤ 3` parallel straight strips, so two points, an
edge, a circle with two vertices and a theta graph; in the plane without two points, two loops
joined by a stick, whose discs and strips fill a neighbourhood onto which that surface retracts by
deformation; in the annulus, a loop with a stick to a univalent vertex, onto which the annulus
retracts, as for a lollipop tree with one marked point; the valences are computed.  Non-examples: no
vertex is a point, no vertex has four half-edges, and two edges do not share a point.  Properties:
discs are disjoint, so the neighbourhood of two vertices without an edge is not connected; the
middle of a strip lies in no disc and its middle line is a regular curve; twice the edges are at
most three times the vertices.  Values: a graph coloured by zeros is the
empty link, the unit of the skein algebra; an edge ending at a univalent vertex and coloured
positively has no state and gives no skein, as the idempotents admit no turnback; a loop of a round
annulus coloured one is the class of the vertical band over the core circle; coloured two it is
killed by the augmentation at `A + A⁻¹ = 1`, where the loop value is one.  The choice of the states
does not matter: a coloured graph has at most one skein.  Nor does it matter from which end the
strips are run and on which side they lie.  A stick coloured zero counts for nothing:
with it the loop coloured one is still the band over the core circle.  Trivalent vertices: the theta
graph coloured one, one, two has exactly one skein, the two strands of the last edge going to the
two other edges.  In the plane a loop coloured one is the loop value `-A² - A⁻²` times the empty
link.  Colours inadmissible at a vertex, of odd sum or with one larger than the sum of the others,
give no skein.  The uni-trivalent graphs are the banded graphs without isolated and bivalent
vertices; for them twice the edges are the univalent vertices and three times the trivalent ones.
Lollipop trees: that of genus two with loops coloured one and stick two, and that of genus one with
two marked points coloured zero have exactly one skein each.  The lollipop lying in a disc vanishes:
the dumbbell in the plane with loops coloured one and stick coloured two is zero.  An edge
may be straight up to its middle and bend after it.

Coloured points, `Skein.StripGraph.IsColouredRelSkein`: without univalent vertices nothing is cut
off, the states are the same, and forgetting the neighbourhood carries every element to the one of
the absolute module.  The edge coloured one between two points is the straight flat band, where the
absolute module has no element; coloured two it is `f₂`, the two strands across minus `δ⁻¹` times
the two half rings; points of the wrong number, points standing upright, and points directed the
same way across the edge give none.  A graph coloured by zeros is the empty tangle and nothing else,
and at `A ^ 4 = -1` a graph of points is not zero.  The forked stick with prongs coloured one has at
its trivalent vertex a band between its two points.  The lollipop in the annulus with a marked point
gives nothing when its loop is coloured zero and its stick positively, as no strand turns back at a
vertex; for the same reason two parallel edges coloured one and zero have no tangle state.
Colours admissible at the vertices which are no points have an element, for suitably directed
points, and no coloured graph with coloured points has two, so the states and links chosen for the
diagrams do not matter.
-/

noncomputable section

namespace Skein.StripGraphSanity

open scoped Manifold ContDiff
open Set

open LadderGraph StripGraph StripGraphExamples

/-- The theta graph has two vertices with three half-edges each. -/
theorem card_halfEdges_theta :
    ∀ v, ((ladder 3 le_rfl).halfEdges v).card = 3 := by
  simp only [halfEdges, ladder]; decide

/-- The vertices of a single edge are univalent and are its two ends. -/
theorem halfEdges_edge :
    (ladder 1 (by norm_num)).halfEdges 0 = {(0, false)} ∧
      (ladder 1 (by norm_num)).halfEdges 1 = {(0, true)} := by
  simp only [halfEdges, ladder]; decide

/-- There are banded graphs with two points and no edge. -/
theorem nonempty_points : Nonempty (StripGraph (EuclideanSpace ℝ (Fin 2)) 2 0) :=
  ⟨ladder 0 (by norm_num)⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ}

/-- No vertex of a banded graph has four half-edges. -/
theorem not_exists_four_valent :
    ¬ ∃ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 4, (G.halfEdges 0).card = 4 := by
  rintro ⟨G, hG⟩
  have := G.valence_le 0
  rw [halfEdges] at hG
  omega

/-- No banded graph has more than three half-edges for each vertex. -/
theorem two_mul_edges_le (G : StripGraph F nV nE) : 2 * nE ≤ 3 * nV := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun h : Fin nE × Bool => G.ends h.1 h.2)
    (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have := h.le.trans (Finset.sum_le_sum fun v _ => G.valence_le v)
  simp [Fintype.card_prod, mul_comm] at this ⊢
  linarith

/-- Two edges do not share a point. -/
theorem strip_disjoint :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 2,
      Disjoint (G.strip 0 '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.strip 1 '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  intro G
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
  exact Fin.zero_ne_one (G.strip_injective 0 1 q hq q' hq' hqq.symm).1

/-- Two vertices have disjoint discs. -/
theorem disc_disjoint :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 0, Disjoint (G.disc 0) (G.disc 1) :=
  fun G => G.disjoint_disc 0 1 Fin.zero_ne_one

/-- Two vertices without an edge lie apart: the neighbourhood of such a graph is not connected. -/
theorem not_isPreconnected_support_points :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 0, ¬ IsPreconnected G.support := by
  intro G h
  have hc : ∀ v, IsClosed (G.disc v) := fun v =>
    (isCompact_iff_compactSpace.2 (G.disc_homeomorph v).some.symm.compactSpace).isClosed
  have hn : ∀ v, (G.disc v).Nonempty := fun v =>
    ⟨_, ((G.disc_homeomorph v).some.symm ⟨0, by simp⟩).2⟩
  have hd := G.disjoint_disc 0 1 Fin.zero_ne_one
  have hs : ∀ v, G.disc v ⊆ G.support := fun v =>
    (subset_iUnion G.disc v).trans subset_union_left
  have hu : G.support ⊆ G.disc 0 ∪ G.disc 1 := by
    rintro x (hx | hx)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
      fin_cases v
      exacts [.inl hv, .inr hv]
    · exact (mem_iUnion.1 hx).choose.elim0
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h _ _ (hc 0) (hc 1) hu
    (by rw [hd.inter_eq, inter_empty]) with h' | h'
  · obtain ⟨x, hx⟩ := hn 1
    exact disjoint_left.1 hd (h' (hs 1 hx)) hx
  · obtain ⟨x, hx⟩ := hn 0
    exact disjoint_left.1 hd hx (h' (hs 0 hx))

/-- The middle of a strip lies in no disc. -/
theorem strip_middle_not_mem_disc :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1) (v : Fin 2),
      G.strip 0 (1 / 2, 0) ∉ G.disc v := by
  intro G v hv
  have hmem : (((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  obtain ⟨b, -, s, hs, hsx⟩ : G.strip 0 (1 / 2, 0) ∈
      {x | ∃ b, G.ends 0 b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1, G.strip 0 (if b then 1 else 0, s) = x} :=
    G.strip_inter_disc 0 v ▸ ⟨mem_image_of_mem _ hmem, hv⟩
  have := (G.strip_injective 0 0 _ ⟨by cases b <;> simp, hs⟩ _ hmem hsx).2
  cases b <;> simp at this

/-- The middle line of a strip is a regular curve: its velocity vanishes nowhere. -/
theorem strip_middle_regular :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1) (e : Fin 1), ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun t => G.strip e (t, 0)) (Icc 0 1) t ≠ 0 := by
  intro G e t ht
  have hq : (t, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨ht, by norm_num⟩
  have hd : DifferentiableWithinAt ℝ (G.strip e) (Icc 0 1 ×ˢ Icc (-1) 1) (t, 0) :=
    ((contMDiffOn_iff_contDiffOn.1 (G.contMDiffOn_strip e)).differentiableOn (by simp)) _ hq
  have hinj := G.mfderivWithin_strip_injective e _ hq
  rw [mfderivWithin_eq_fderivWithin] at hinj
  have hline : HasDerivWithinAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) (Icc 0 1) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ (0 : ℝ))
  have hc : HasDerivWithinAt (fun t => G.strip e (t, 0))
      (fderivWithin ℝ (G.strip e) (Icc 0 1 ×ˢ Icc (-1) 1) (t, 0) (1, 0)) (Icc 0 1) t :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (t := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) t
      hd.hasFDerivWithinAt hline fun s hs => ⟨hs, by norm_num⟩
  rw [hc.derivWithin (uniqueDiffOn_Icc one_pos t ht)]
  intro h0
  have h : ((1, 0) : ℝ × ℝ) = 0 := hinj (h0.trans (map_zero _).symm)
  simp at h

/-- An edge may be straight up to its middle and bend after it: strips are smooth, not analytic. -/
theorem exists_bent_edge : ∃ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1,
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), G.strip 0 (t, 0) 1 = 0) ∧ G.strip 0 (1, 0) 1 = 1 := by
  let f : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (by fun_prop)
  let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => rung 0 q + f q.1 • u
  have h0 : ∀ q, b q 0 = 2 * q.1 - 1 := fun q => by simp [b, u]
  have h1 : ∀ q, b q 1 = q.2 + f q.1 := fun q => by simp [b, u]
  have hd : ∀ q, HasFDerivAt b (rungLinear +
      (deriv f q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u) q := fun q =>
    (rungLinear.hasFDerivAt.const_add _).add
      (((hf.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt q
        hasFDerivAt_fst).smul_const u)
  have hl : ∀ c : ℝ, Function.Injective
      (rungLinear + (c • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u) := fun c v w h => by
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simp [rungLinear, u] at e0 e1
    exact Prod.ext e0 (by rw [e0] at e1; linarith)
  have hb : Function.Injective b := fun q q' h => by
    have e0 := (h0 q).symm.trans ((congrArg (· 0) h).trans (h0 q'))
    have e1 := (h1 q).symm.trans ((congrArg (· 1) h).trans (h1 q'))
    have e : q.1 = q'.1 := by linarith
    exact Prod.ext e (by rw [e] at e1; linarith)
  refine ⟨{
    ends := fun _ b => if b then 1 else 0
    disc := fun v => side 4 (decide (v = 1))
    strip := fun _ => b
    valence_le := by decide
    disc_homeomorph := fun _ => side_homeomorph (by norm_num) _
    disjoint_disc := fun v w h => disjoint_side _ (by revert v w h; decide)
    contMDiffOn_strip := fun _ => ContDiff.contMDiff ?_ |>.contMDiffOn
    mfderivWithin_strip_injective := fun _ q hq => ?_
    strip_injective := fun _ _ _ _ _ _ h => ⟨Subsingleton.elim _ _, hb h⟩
    strip_inter_disc := fun _ v => ?_ }, fun t ht => ?_, ?_⟩
  · exact (contDiff_const.add rungLinear.contDiff).add ((hf.comp contDiff_fst).smul contDiff_const)
  · rw [mfderivWithin_eq_fderivWithin, (hd q).hasFDerivWithinAt.fderivWithin
      ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq)]
    exact hl _
  · ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      refine ⟨decide (v = 1), by fin_cases v <;> simp, q.2, hq.2, congrArg b (Prod.ext ?_ rfl)⟩
      fin_cases v <;> simp [side, box, h0] at hx ⊢
      · linarith [hx.1.2, hq.1.1]
      · linarith [hx.1.1, hq.1.2]
    · rintro ⟨c, rfl, s, hs, rfl⟩
      have hc : ∀ t, b (t, s) 1 ∈ Icc (-1 : ℝ) (4 + 1) := fun t => by
        have := Real.smoothTransition.nonneg (2 * t - 1)
        have := Real.smoothTransition.le_one (2 * t - 1)
        rw [h1]
        constructor <;> linarith [hs.1, hs.2]
      refine ⟨mem_image_of_mem b ⟨by cases c <;> simp, hs⟩, ?_⟩
      cases c
      · exact show b (0, s) ∈ box (-3) (-1) (-1) (4 + 1) from ⟨by norm_num [h0], hc 0⟩
      · exact show b (1, s) ∈ box 1 3 (-1) (4 + 1) from ⟨by norm_num [h0], hc 1⟩
  · rw [show b (t, 0) 1 = 0 + f t from h1 _, zero_add]
    exact Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
  · exact (h1 _).trans (by norm_num [f])

/-- The ends of an edge lie in the discs of its vertices. -/
theorem endPoint_mem_disc (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (e : Fin nE) (b : Bool)
    (k : Fin (colour e)) : G.endPoint colour e b k ∈ G.disc (G.ends e b) := by
  have hk : cableCentre (colour e) k ∈ Icc (-1 : ℝ) 1 := by
    have : (k : ℝ) + 1 ≤ colour e := by exact_mod_cast k.2
    have hpos : (0 : ℝ) < colour e := by exact_mod_cast Fin.pos k
    constructor
    · unfold cableCentre
      have : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / colour e := by positivity
      linarith
    · unfold cableCentre
      have : (2 * (k : ℝ) + 1) / colour e ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
      linarith
  have : G.endPoint colour e b k ∈
      {x | ∃ b', G.ends e b' = G.ends e b ∧
        ∃ s ∈ Icc (-1 : ℝ) 1, G.strip e (if b' then 1 else 0, s) = x} :=
    ⟨b, rfl, _, hk, rfl⟩
  rw [← G.strip_inter_disc] at this
  exact this.2

/-- The uni-trivalent graphs are the banded graphs without isolated and bivalent vertices. -/
theorem uniTrivalent_iff (G : StripGraph F nV nE) :
    (∀ v, (G.halfEdges v).card = 1 ∨ (G.halfEdges v).card = 3) ↔
      ∀ v, (G.halfEdges v).Nonempty ∧ (G.halfEdges v).card ≠ 2 := by
  refine forall_congr' fun v => ⟨fun h => ⟨Finset.card_pos.1 (by omega), by omega⟩, fun h => ?_⟩
  have h3 : (G.halfEdges v).card ≤ 3 := G.valence_le v
  have := Finset.card_pos.2 h.1
  omega

/-- In a uni-trivalent graph twice the edges are the univalent vertices and three times the
trivalent ones. -/
theorem two_mul_edges_of_uniTrivalent (G : StripGraph F nV nE)
    (h : ∀ v, (G.halfEdges v).card = 1 ∨ (G.halfEdges v).card = 3) :
    2 * nE = (Finset.univ.filter fun v => (G.halfEdges v).card = 1).card +
      3 * (Finset.univ.filter fun v => (G.halfEdges v).card = 3).card := by
  have hsum : (Finset.univ : Finset (Fin nE × Bool)).card = ∑ v, (G.halfEdges v).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun h : Fin nE × Bool => G.ends h.1 h.2)
      fun _ _ => Finset.mem_univ _
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_congr rfl fun v _ => show (G.halfEdges v).card =
      (if (G.halfEdges v).card = 1 then 1 else 0) + 3 * (if (G.halfEdges v).card = 3 then 1 else 0)
      by rcases h v with hv | hv <;> simp [hv], ← hsum]
  simp [mul_comm]

/-- The loop with a stick and the theta graph are uni-trivalent; two edges side by side between
two vertices are not. -/
theorem uniTrivalent_examples :
    (∀ v, (StickGraph.graph.halfEdges v).card = 1 ∨ (StickGraph.graph.halfEdges v).card = 3) ∧
      (∀ v, ((ladder 3 le_rfl).halfEdges v).card = 1 ∨ ((ladder 3 le_rfl).halfEdges v).card = 3) ∧
      ¬ ∀ v, ((ladder 2 (by norm_num)).halfEdges v).card = 1 ∨
        ((ladder 2 (by norm_num)).halfEdges v).card = 3 := by
  simp only [halfEdges, ladder, StickGraph.graph, StickGraph.ends]
  decide

/-- The loop of the annulus is a neighbourhood onto which the annulus retracts. -/
theorem isDeformationRetract_support_ring : Topology.IsDeformationRetract ring.support :=
  support_ring.symm ▸ RingGraph.isDeformationRetract_ring

/-- Two loops joined by a stick: the twice punctured plane retracts onto the discs and strips. -/
theorem isDeformationRetract_support_two :
    Topology.IsDeformationRetract LollipopTwoGraph.graph.support :=
  LollipopTwoGraph.support_graph ▸ TwicePuncturedPlane.isDeformationRetract_holed

/-- The two vertices of that graph are trivalent. -/
theorem card_halfEdges_two : ∀ v, (LollipopTwoGraph.graph.halfEdges v).card = 3 := by
  simp only [halfEdges, LollipopTwoGraph.graph]; decide

/-- A loop with a stick: a banded graph with a trivalent and a univalent vertex onto which the
annulus retracts. -/
theorem exists_univalent :
    ∃ G : StripGraph RingGraph.region 2 2, (G.halfEdges 0).card = 3 ∧
      G.halfEdges 1 = {(1, true)} ∧ Topology.IsDeformationRetract G.support :=
  ⟨StickGraph.graph, by simp only [halfEdges, StickGraph.graph]; decide,
    by simp only [halfEdges, StickGraph.graph]; decide,
    StickGraph.isDeformationRetract_support⟩

/-- The disc of a vertex can be contracted, so it is no ring. -/
theorem contractibleSpace_disc (G : StripGraph F nV nE) (v : Fin nV) :
    ContractibleSpace (G.disc v) := by
  obtain ⟨e⟩ := G.disc_homeomorph v
  have := Convex.contractibleSpace (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact e.contractibleSpace

/-- No vertex is a point. -/
theorem not_subsingleton_disc :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 1 0, ¬ (G.disc 0).Subsingleton := by
  intro G h
  obtain ⟨e⟩ := G.disc_homeomorph 0
  have hs : Subsingleton (G.disc 0) := h.coe_sort
  have := e.symm.injective.subsingleton
  have h01 := congrArg (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => x.1 0)
    (Subsingleton.elim (⟨0, by simp⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ⟨EuclideanSpace.single 0 1, by simp⟩)
  simp at h01

/-- A positively coloured edge with a univalent end has no state. -/
theorem not_isState_of_univalent (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (e : Fin nE)
    (b : Bool) (h : G.halfEdges (G.ends e b) = {(e, b)}) (hc : 0 < colour e)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) (C : Set F) :
    ¬ G.IsState colour D C := by
  intro hC
  have hx : G.endPoint colour e b ⟨0, hc⟩ ∈
      C ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 :=
    (hC.2.1 e b).symm ▸ mem_range_self _
  obtain ⟨h₁, hh₁, h₂, hh₂, hne, -⟩ :=
    hC.2.2.2 _ _ ⟨hx.1, endPoint_mem_disc G colour e b ⟨0, hc⟩⟩
  rw [h, Finset.mem_singleton] at hh₁ hh₂
  exact hne (hh₁.trans hh₂.symm)

/-- A positively coloured edge with a univalent end gives no skein. -/
theorem not_isColouredSkein_of_univalent [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE) (colour : Fin nE → ℕ)
    (e : Fin nE) (b : Bool) (h : G.halfEdges (G.ends e b) = {(e, b)}) (hc : 0 < colour e)
    (x : SkeinModule (thickenedOrientation o) ℂ A) : ¬ G.IsColouredSkein o A colour x := by
  rintro ⟨L, hL, -⟩
  obtain ⟨C, hC, -⟩ := hL fun e => TemperleyLiebB.Diagram.id (colour e)
  exact not_isState_of_univalent G colour e b h hc _ C hC

/-- The only state of a graph coloured by zeros is the empty set. -/
theorem isState_zero_iff (G : StripGraph F nV nE) (D : Fin nE → TemperleyLiebB.Diagram 0 0)
    (C : Set F) : G.IsState (fun _ => 0) D C ↔ C = ∅ :=
  StripGraphExamples.isState_zero_iff G D C

/-- A graph coloured by zeros is the unit of the skein algebra, the empty link. -/
theorem isColouredSkein_zero_iff [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    (x : SkeinModule (thickenedOrientation o) ℂ A) :
    G.IsColouredSkein o A (fun _ => 0) x ↔ x = 1 :=
  StripGraphExamples.isColouredSkein_zero_iff o A G x

/-- The choices of the states do not matter: a coloured graph has at most one skein. -/
theorem isColouredSkein_unique [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE) (colour : Fin nE → ℕ)
    {x y : SkeinModule (thickenedOrientation o) ℂ A} (hx : G.IsColouredSkein o A colour x)
    (hy : G.IsColouredSkein o A colour y) : x = y := by
  obtain ⟨L, hL, rfl⟩ := hx
  obtain ⟨L', hL', rfl⟩ := hy
  refine Finset.sum_congr rfl fun D _ => congrArg _ ?_
  obtain ⟨C, hC, hCL⟩ := hL D
  obtain ⟨C', hC', hCL'⟩ := hL' D
  exact mk_eq_of_isState o ℂ A hC hC' hCL hCL'

/-- **The parameters of the strips do not matter**: the graph `G'` whose strips are those of `G`,
some run from their other end and some reflected across, has the same skein. -/
theorem isColouredSkein_iff_of_reparam [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G G' : StripGraph F nV nE) (colour : Fin nE → ℕ)
    (turn across : Fin nE → Bool) (hends : ∀ e b, G'.ends e b = G.ends e (xor b (turn e)))
    (hdisc : G'.disc = G.disc) (hstrip : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      G'.strip e (t, s) = G.strip e (if turn e then 1 - t else t, if across e then -s else s))
    (hA : ∀ e, ∀ j < colour e,
      (Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ≠ 0)
    (x : SkeinModule (thickenedOrientation o) ℂ A) :
    G'.IsColouredSkein o A colour x ↔ G.IsColouredSkein o A colour x := by
  have hsum : ∀ v, ∑ h ∈ G'.halfEdges v, colour h.1 = ∑ h ∈ G.halfEdges v, colour h.1 := fun v =>
    Finset.sum_nbij' (fun h => (h.1, xor h.2 (turn h.1))) (fun h => (h.1, xor h.2 (turn h.1)))
      (fun h hh => by simpa [halfEdges, hends, Bool.xor_assoc] using hh)
      (fun h hh => by simpa [halfEdges, hends, Bool.xor_assoc] using hh)
      (fun h _ => by simp) (fun h _ => by simp) (fun h _ => rfl)
  by_cases heven : ∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1)
  · by_cases hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1
    · refine StripGraph.isColouredSkein_iff_of_reparam G G' o A hends (fun v => hdisc ▸ subset_rfl)
        (φ := fun e s => if across e then -s else s) (fun e => ?_) (fun e s _ t _ h => ?_)
        (fun e s hs => ?_) hstrip hadm heven (fun e j hj => (hA e j hj).isUnit) x
      · cases across e
        · exact continuousOn_id
        · exact continuousOn_neg
      · cases h' : across e <;> simpa [h'] using h
      · cases h' : across e
        · simpa [h'] using hs
        · exact ⟨by simpa [h'] using hs.2, by simpa [h'] using neg_le.1 hs.1⟩
    · push Not at hadm
      obtain ⟨v, h, hh, hlt⟩ := hadm
      exact iff_of_false (not_isColouredSkein_of_lt (v := v) (h := (h.1, xor h.2 (turn h.1)))
        (by simpa [halfEdges, hends, Bool.xor_assoc] using hh) (by rwa [hsum]) o A x)
        (not_isColouredSkein_of_lt hh hlt o A x)
  · obtain ⟨v, hv⟩ := not_forall.1 heven
    rw [Nat.not_even_iff_odd] at hv
    exact iff_of_false (not_isColouredSkein_of_odd (v := v) (by rwa [hsum]) o A x)
      (not_isColouredSkein_of_odd hv o A x)

/-- The theta graph coloured one, one and two has exactly one skein: at both trivalent vertices
the two strands of the last edge go to the two others. -/
theorem existsUnique_isColouredSkein_theta
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ) :
    ∃! x, (ladder 3 le_rfl).IsColouredSkein o A ![1, 1, 2] x :=
  existsUnique_isColouredSkein _ o A _ (by simp only [halfEdges, ladder]; decide)
    (by simp only [halfEdges, ladder]; decide)

/-- A loop in the plane coloured one is the loop value times the empty link. -/
theorem isColouredSkein_planeRing
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ)
    (x : SkeinModule (thickenedOrientation o) ℂ A) :
    planeRing.IsColouredSkein o A (fun _ => 1) x ↔
      x = (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 : SkeinModule (thickenedOrientation o) ℂ A) :=
  isColouredSkein_planeRing_iff o A x

/-- Colours inadmissible at the vertices of the theta graph give no skein: three ones have an odd
sum, and four is more than one and one. -/
theorem not_isColouredSkein_theta (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (A : ℂˣ) (x : SkeinModule (thickenedOrientation o) ℂ A) :
    ¬ (ladder 3 le_rfl).IsColouredSkein o A ![1, 1, 1] x ∧
      ¬ (ladder 3 le_rfl).IsColouredSkein o A ![4, 1, 1] x := by
  have h0 : (ladder 3 le_rfl).halfEdges 0 = {(0, false), (1, false), (2, false)} := by
    simp only [halfEdges, ladder]; decide
  constructor
  · exact not_isColouredSkein_of_odd (v := 0) (by rw [h0]; simp; decide) o A x
  · exact not_isColouredSkein_of_lt (v := 0) (h := (0, false)) (by simp [h0])
      (by rw [h0]; simp) o A x

/-- An edge with two univalent ends in the plane, coloured one, has no state. -/
theorem not_isState_edge :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1) (D : Fin 1 → TemperleyLiebB.Diagram 1 1)
      (C : Set (EuclideanSpace ℝ (Fin 2))),
      G.ends 0 false = 0 → G.ends 0 true = 1 → ¬ G.IsState (fun _ => 1) D C := by
  intro G D C h0 h1
  refine not_isState_of_univalent G _ 0 false ?_ Nat.one_pos D C
  ext ⟨e, b⟩
  cases b <;> simp [halfEdges, Subsingleton.elim e 0, h0, h1]

/-- An edge with two univalent ends in the plane, coloured one, gives no skein. -/
theorem not_isColouredSkein_edge :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1)
      (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ)
      (x : SkeinModule (thickenedOrientation o) ℂ A),
      G.ends 0 false = 0 → G.ends 0 true = 1 → ¬ G.IsColouredSkein o A (fun _ => 1) x := by
  rintro G o A x h0 h1 ⟨L, hL, -⟩
  obtain ⟨C, hC, -⟩ := hL fun _ => TemperleyLiebB.Diagram.id 1
  exact not_isState_edge G _ C h0 h1 hC

/-- Graphs without edges in the plane do not give zero: at a unit with fourth power `-1` the
empty link is not zero. -/
theorem isColouredSkein_points_ne_zero :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 0)
      (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ)
      (x : SkeinModule (thickenedOrientation o) ℂ A),
      (A : ℂ) ^ 4 = -1 → G.IsColouredSkein o A (fun _ => 0) x → x ≠ 0 := by
  intro G o A x hA hx
  rw [(isColouredSkein_zero_iff o A G x).1 hx]
  exact SkeinModule.mk_empty_ne_zero _ _ _ hA

/-- The vertex of a loop has two half-edges. -/
theorem card_halfEdges_ring : (ring.halfEdges 0).card = 2 :=
  StripGraphExamples.card_halfEdges_ring

/-- The core circle is a state of the loop coloured one. -/
theorem isState_ring_core :
    ring.IsState (fun _ => 1) (fun _ => TemperleyLiebB.Diagram.id 1) RingGraph.core :=
  StripGraphExamples.isState_ring_core

/-- The loop coloured one is the class of the vertical band over its core circle. -/
theorem exists_isColouredSkein_ring (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (RingGraph.region × ℝ),
      (L : Set (RingGraph.region × ℝ)) = RingGraph.core ×ˢ Icc (-1) 1 ∧
      ring.IsColouredSkein o A (fun _ => 1) (SkeinModule.mk (thickenedOrientation o) ℂ A L) :=
  StripGraphExamples.exists_isColouredSkein_ring o A

/-- The loop with a stick has exactly one skein when the stick is coloured zero. -/
theorem existsUnique_isColouredSkein_stick (o : Manifold.Orientation (𝓡 2) RingGraph.region)
    (A : ℂˣ) (n : ℕ) : ∃! x, StickGraph.graph.IsColouredSkein o A ![n, 0] x := by
  have h0 : StickGraph.graph.halfEdges 0 = {(0, false), (0, true), (1, false)} := by
    simp only [halfEdges, StickGraph.graph]; decide
  have h1 : StickGraph.graph.halfEdges 1 = {(1, true)} := by
    simp only [halfEdges, StickGraph.graph]; decide
  refine StripGraph.existsUnique_isColouredSkein _ o A _
    (Fin.forall_fin_two.2 ⟨fun h hh => ?_, fun h hh => ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [h0] at hh ⊢
    fin_cases hh <;> simp [two_mul]
  · rw [h1] at hh ⊢
    fin_cases hh
    simp
  · simp [h0]
  · simp [h1]

/-- With the stick coloured zero, the loop coloured one is the class of the vertical band over
the core circle, as without the stick. -/
theorem exists_isColouredSkein_stick (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (RingGraph.region × ℝ),
      (L : Set (RingGraph.region × ℝ)) = RingGraph.core ×ˢ Icc (-1) 1 ∧
      StickGraph.graph.IsColouredSkein o A ![1, 0]
        (SkeinModule.mk (thickenedOrientation o) ℂ A L) :=
  StickGraph.exists_isColouredSkein o A

/-- At a parameter with `A + A⁻¹ = 1` the loop value is one and the idempotent on two strands has
coefficients of sum zero: the augmentation kills a loop coloured two. -/
theorem augmentation_isColouredSkein_two :
    ∀ (G : StripGraph RingGraph.region 1 1)
      (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ)
      (hA : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1) (x : SkeinModule (thickenedOrientation o) ℂ A),
      G.IsColouredSkein o A (fun _ => 2) x →
        SkeinAlgebra.augmentationLinear o ℂ A hA x = 0 := by
  rintro G o A hA x ⟨L, -, rfl⟩
  rw [map_sum]
  simp only [map_smul, SkeinAlgebra.augmentationLinear_mk, smul_eq_mul, mul_one]
  have hm : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    linear_combination (-(A : ℂ) - ((A⁻¹ : ℂˣ) : ℂ) - 1) * hA + 2 * hm
  rw [TemperleyLiebB.sum_repr_jonesWenzl_two, hδ, Ring.inverse_one, sub_self]

/-- The lollipop tree of genus two with loops coloured one and one and stick coloured two, a small
colouring of the source's basis, has exactly one skein. -/
theorem existsUnique_isColouredSkein_lollipopTwo
    (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (A : ℂˣ) :
    ∃! x, LollipopTwoGraph.graph.IsColouredSkein o A ![1, 1, 2] x :=
  existsUnique_isColouredSkein _ o A _
    (by simp only [halfEdges, LollipopTwoGraph.graph]; decide)
    (by simp only [halfEdges, LollipopTwoGraph.graph]; decide)

/-- The lollipop tree of genus one with a trunk and two marked points coloured zero, which count
for nothing: with the loop coloured one and the other edges zero it has exactly one skein. -/
theorem existsUnique_isColouredSkein_fork
    (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) :
    ∃! x, ForkGraph.graph.IsColouredSkein o A ![1, 0, 0, 0] x :=
  existsUnique_isColouredSkein _ o A _
    (by simp only [halfEdges, ForkGraph.graph, ForkGraph.ends]; decide)
    (by simp only [halfEdges, ForkGraph.graph, ForkGraph.ends]; decide)

/-- **The lollipop in a disc vanishes.**  In the plane the loops of the dumbbell bound discs, and
with stick coloured two and loops coloured one its skein is zero, and nothing else. -/
theorem isColouredSkein_dumbbell
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ)
    (x : SkeinModule (thickenedOrientation o) ℂ A) :
    dumbbell.IsColouredSkein o A ![1, 1, 2] x ↔ x = 0 :=
  FurtherTheory.Dumbbell.isColouredSkein_iff o A x

open FurtherTheory.GraphPoints in
/-- Without univalent vertices nothing is cut off and the tangle states are the states. -/
theorem isTangleState_of_no_univalent (G : StripGraph F nV nE)
    (hG : ∀ v, (G.halfEdges v).card ≠ 1) (colour : Fin nE → ℕ)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) (C : Set F) :
    G.pointSurface = G.support ∧ (G.IsTangleState colour D C ↔ G.IsState colour D C) :=
  ⟨pointSurface_eq_support hG, isTangleState_iff_isState hG colour D C⟩

/-- A straight edge between two points, cut off at them, is the square between them, whatever
the discs of its vertices. -/
theorem pointSurface_edge :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1,
      G.ends 0 false = 0 → G.ends 0 true = 1 → G.strip 0 = rung 0 →
      G.pointSurface = box (-1) 1 (-1) 1 :=
  fun _ => FurtherTheory.GraphPoints.pointSurface_of_strip

/-- The points of the edge coloured one are intervals of width one half about the middles of its
ends, directed as the boundary of the square is. -/
theorem isPointCable_edge :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1,
      G.ends 0 false = 0 → G.ends 0 true = 1 → G.strip 0 = rung 0 →
      G.IsPointCable (fun _ => 1) (fun (i : Fin 2) (t : ℝ) =>
        if i = 1 then (rung 0 (1, t / 2), 0) else (rung 0 (0, -t / 2), 0)) :=
  fun _ => FurtherTheory.GraphPoints.isPointCable_straight

/-- The points of a coloured edge are as wide as the strands of its cable: the intervals with the
half-width `w` about the middles of the ends of a straight edge coloured one are its points only
if `w` is one half, up to the direction. -/
theorem isPointCable_edge_iff :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1,
      G.ends 0 false = 0 → G.ends 0 true = 1 → G.strip 0 = rung 0 → ∀ w : ℝ,
      (G.IsPointCable (fun _ => 1) (fun (i : Fin 2) (t : ℝ) =>
        (rung 0 (if i = 1 then 1 else 0, w * t), 0)) ↔ |w| = 1 / 2) := by
  intro G h0 h1 hs w
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨σ, hσ, h⟩ := hφ 1
    have he := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) (h 1 (by norm_num))
    have hw : w = σ / 2 := by
      simpa [Subsingleton.elim (φ 1).1.1.1 0, hs, cableStrand, cableCentre,
        Subsingleton.elim (α := Fin 1) (φ 1).2 0] using he
    rcases hσ with rfl | rfl <;> rw [hw] <;> norm_num [abs_div]
  · intro hw
    refine ⟨FurtherTheory.GraphPoints.endsEquiv h0 h1, fun i => ⟨2 * w, ?_, fun t _ => ?_⟩⟩
    · rcases (abs_eq (by norm_num)).1 hw with rfl | rfl <;> norm_num
    · fin_cases i <;>
        simp [FurtherTheory.GraphPoints.endsEquiv, hs, cableStrand, cableCentre] <;> ring_nf

/-- The points of a coloured graph are intervals with the times from `-1` to `1`: the values of
`ξ` at other times do not count. -/
theorem isPointCable_congr (G : StripGraph F nV nE) (colour : Fin nE → ℕ) {k : ℕ}
    {ξ ξ' : Fin k → ℝ → F × ℝ} (h : ∀ i, EqOn (ξ i) (ξ' i) (Icc (-1) 1)) :
    G.IsPointCable colour ξ ↔ G.IsPointCable colour ξ' := by
  refine exists_congr fun φ => forall_congr' fun i => exists_congr fun σ => and_congr_right
    fun _ => forall₂_congr fun t ht => ?_
  rw [h i ht]

/-- **The edge coloured one between two points has an element**, the straight flat band of width
one half, in the relative module of the thickened square, although it has none in the absolute
module. -/
theorem isColouredRelSkein_edge (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (A : ℂˣ) :
    let ξ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun i t =>
      if i = 1 then (rung 0 (1, t / 2), 0) else (rung 0 (0, -t / 2), 0)
    (ladder 1 (by norm_num)).IsColouredRelSkein o A (fun _ => 1) ξ
      (RelSkeinModule.mk (thickenedOrientation o) _ ξ ℂ A
        ((fun q : ℝ × ℝ => (rung 0 (q.1, q.2 / 2), (0 : ℝ))) '' (Icc 0 1 ×ˢ Icc (-1) 1))) :=
  FurtherTheory.GraphPoints.straight_isColouredRelSkein rfl rfl (by simp [ladder]) o A

open FurtherTheory.GraphPoints in
/-- **The edge coloured two between two points carries `f₂ = 1 - δ⁻¹ e₁`**: its element is the
pair of straight bands of width one quarter across minus `δ⁻¹` times the pair of half rings which
turn back to the two ends, where `δ = -A² - A⁻²`. -/
theorem isColouredRelSkein_edge_two (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (A : ℂˣ) :
    let ξ : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun i t =>
      (rung 0 (![(0, -1 / 2 - t / 4), (0, 1 / 2 - t / 4), (1, -1 / 2 + t / 4),
        (1, 1 / 2 + t / 4)] i), 0)
    let R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
    let through : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (fun q => (rung 0 (q.1, -1 / 2 + q.2 / 4), 0)) '' R ∪
        (fun q => (rung 0 (q.1, 1 / 2 + q.2 / 4), 0)) '' R
    let backwards : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (fun q => (rung 0 ((1 / 2 - q.2 / 4) * Real.sin (Real.pi * q.1) / 2,
          -((1 / 2 - q.2 / 4) * Real.cos (Real.pi * q.1))), 0)) '' R ∪
        (fun q => (rung 0 (1 - (1 / 2 + q.2 / 4) * Real.sin (Real.pi * q.1) / 2,
          -((1 / 2 + q.2 / 4) * Real.cos (Real.pi * q.1))), 0)) '' R
    (ladder 1 (by norm_num)).IsColouredRelSkein o A (fun _ => 2) ξ
      (RelSkeinModule.mk (thickenedOrientation o) _ ξ ℂ A through -
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹ •
          RelSkeinModule.mk (thickenedOrientation o) _ ξ ℂ A backwards) := by
  intro ξ R through backwards
  have h : through = flat (across 0) '' R ∪ flat (across 1) '' R ∧
      backwards = flat (back 0) '' R ∪ flat (back 1) '' R := by
    constructor <;> congr! 3 with q q <;>
      norm_num [flat, across, back, strandMid] <;> ring_nf
  rw [h.1, h.2]
  exact pair_isColouredRelSkein rfl rfl (by simp [ladder]) o A

/-- **No tangle state turns back at a vertex that is not a point**: two edges between two
vertices coloured one and zero have none, as the strand would join a cable to itself. -/
theorem not_isTangleState_turn :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 2)
      (D : ∀ e, TemperleyLiebB.Diagram (![1, 0] e) (![1, 0] e))
      (C : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ e, G.ends e false = 0) → (∀ e, G.ends e true = 1) → ¬ G.IsTangleState ![1, 0] D C := by
  intro G D C hf ht
  have h0 : G.halfEdges 0 = {((0 : Fin 2), false), (1, false)} := by
    ext ⟨e, b⟩
    fin_cases e <;> cases b <;> simp [halfEdges, hf, ht]
  refine FurtherTheory.GraphPoints.not_isTangleState_of_single _ (v := 0) (h := (0, false))
    ?_ ?_ ?_ ?_ D C
  · rw [h0]; decide
  · rw [h0]; simp
  · simp
  · rw [h0]
    intro h hh hne
    fin_cases hh <;> simp at hne ⊢

/-- **A trivalent vertex between coloured points**: on the forked stick in the annulus, loop and
trunk coloured zero and the two prongs one, the prongs end in two coloured points and meet at a
trivalent vertex, and the element is the class of a flat band in the graph between the points. -/
theorem isColouredRelSkein_fork (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) :
    let ξ : Fin 2 → ℝ → RingGraph.region × ℝ := fun i t =>
      (ForkGraph.graph.strip (if i = 0 then 2 else 3) (1, t / 2), 0)
    (ForkGraph.graph.halfEdges 1).card = 3 ∧ ForkGraph.graph.pointEnds = {(2, true), (3, true)} ∧
      ∃ L : Set (RingGraph.region × ℝ), L ⊆ univ ×ˢ {0} ∧
        IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ForkGraph.graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L ∧
        ForkGraph.graph.IsColouredRelSkein o A ![0, 0, 1, 1] ξ
          (RelSkeinModule.mk (thickenedOrientation o) _ ξ ℂ A L) := by
  refine ⟨?_, ?_, _, ?_, FurtherTheory.ForkBand.isRelFramingOf_band.1,
    FurtherTheory.ForkBand.band_isColouredRelSkein o A⟩
  · simp only [halfEdges, ForkGraph.graph, ForkGraph.ends]; decide
  · simp only [pointEnds, halfEdges, ForkGraph.graph, ForkGraph.ends]; decide
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨mem_univ _, rfl⟩

/-- Points directed the same way across a straight edge fit no flat band and give no element. -/
theorem not_isColouredRelSkein_sameWay :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1)
      (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ) (x),
      G.ends 0 false = 0 → G.ends 0 true = 1 → G.strip 0 = rung 0 →
      ¬ G.IsColouredRelSkein o A (fun _ => 1)
        (fun (i : Fin 2) (t : ℝ) => (rung 0 (if i = 1 then 1 else 0, t / 2), 0)) x :=
  fun _ o A x h0 h1 hs => FurtherTheory.GraphPoints.not_isColouredRelSkein_sameWay
    (FurtherTheory.GraphPoints.pointSurface_of_strip h0 h1 hs) o A _ x

/-- The coloured points are counted by the colours: the edge coloured `n` has elements only for
`2 n` framed points. -/
theorem card_points_edge (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ)
    (n k : ℕ) (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) :
    ∀ x, (ladder 1 (by norm_num)).IsColouredRelSkein o A (fun _ => n) ξ x → k = 2 * n := by
  intro x hx
  rw [FurtherTheory.GraphPoints.card_of_isPointCable hx.1, Finset.sum_const, smul_eq_mul,
    show (ladder 1 (by norm_num)).pointEnds.card = 2 by
      simp only [pointEnds, halfEdges, ladder]; decide]

/-- The coloured points lie in the level of the graph: intervals standing upright give no
element. -/
theorem not_isColouredRelSkein_upright
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ) :
    let ξ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun i t =>
      (rung 0 (if i = 1 then 1 else 0, 0), t / 2)
    ∀ x, ¬ (ladder 1 (by norm_num)).IsColouredRelSkein o A (fun _ => 1) ξ x := by
  intro ξ x hx
  obtain ⟨φ, hφ⟩ := hx.1
  obtain ⟨σ, -, hσ⟩ := hφ 0
  have := congrArg Prod.snd (hσ 1 (by norm_num))
  simp [ξ] at this

/-- **No strand turns back at a vertex**: the lollipop of the annulus with the loop coloured zero
and the stick to its marked point coloured `n + 1` has no element, whatever the framed points. -/
theorem not_isColouredRelSkein_turn (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ)
    (n : ℕ) {k : ℕ} (ξ : Fin k → ℝ → RingGraph.region × ℝ) :
    ∀ x, ¬ StickGraph.graph.IsColouredRelSkein o A ![0, n + 1] ξ x := by
  intro x
  have h0 : StickGraph.graph.halfEdges 0 = {(0, false), (0, true), (1, false)} := by
    simp only [halfEdges, StickGraph.graph]; decide
  refine FurtherTheory.GraphPoints.not_isColouredRelSkein_of_single o A _ (v := 0)
    (h := (1, false)) (by rw [h0]; decide) (by rw [h0]; simp) (by simp) ?_ x
  rw [h0]
  intro h hh hne
  fin_cases hh <;> simp at hne ⊢

/-- A graph coloured by zeros is the empty tangle, and has no other element. -/
theorem isColouredRelSkein_zero_iff [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    {ξ : Fin 0 → ℝ → F × ℝ}
    (x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A) :
    G.IsColouredRelSkein o A (fun _ => 0) ξ x ↔
      x = RelSkeinModule.mk (thickenedOrientation o) _ ξ ℂ A ∅ :=
  FurtherTheory.GraphPoints.isColouredRelSkein_zero_iff o A x

/-- **The element is unique**: neither the tangle states chosen for the diagrams nor the flat
links over them matter. -/
theorem isColouredRelSkein_unique [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE) (colour : Fin nE → ℕ)
    {k : ℕ} (ξ : Fin k → ℝ → F × ℝ)
    {x y : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : G.IsColouredRelSkein o A colour ξ x) (hy : G.IsColouredRelSkein o A colour ξ y) :
    x = y :=
  FurtherTheory.ColouredRelUnique.isColouredRelSkein_unique o A colour hx hy

/-- **Admissible colours have an element**: in an oriented surface, if at each vertex which is no
point the colours have an even sum and none exceeds the sum of the others, then for suitable
framed points there is an element. -/
theorem exists_isColouredRelSkein [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE) (colour : Fin nE → ℕ)
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1) :
    ∃ (k : ℕ) (ξ : Fin k → ℝ → F × ℝ)
      (x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A),
      G.IsColouredRelSkein o A colour ξ x :=
  FurtherTheory.ColouredRelExists.exists_isColouredRelSkein G o A heven hadm

/-- **Without univalent vertices the notion gives back the absolute one**: the linear map to the
skein algebra which sends the class of a link to its class carries every element of the coloured
graph to its skein, so any two elements have one image. -/
theorem isColouredRelSkein_absolute [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    (hv : ∀ v, (G.halfEdges v).card ≠ 1) (colour : Fin nE → ℕ) (ξ : Fin 0 → ℝ → F × ℝ) :
    ∃ Φ : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A →ₗ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ A,
      (∀ (L : Set (F × ℝ)) (L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L →
        (L' : Set (F × ℝ)) = L → Φ (RelSkeinModule.mk (thickenedOrientation o) _ ξ ℂ A L) =
          SkeinModule.mk (thickenedOrientation o) ℂ A L') ∧
      (∀ y, G.IsColouredRelSkein o A colour ξ y → G.IsColouredSkein o A colour (Φ y)) ∧
      ∀ y y', G.IsColouredRelSkein o A colour ξ y → G.IsColouredRelSkein o A colour ξ y' →
        Φ y = Φ y' := by
  obtain ⟨Φ, hΦ, h⟩ :=
    FurtherTheory.exists_absolute_isColouredSkein (o := o) (A := A) hv colour ξ
  exact ⟨Φ, hΦ, h, fun y y' hy hy' => isColouredSkein_unique o A G colour (h y hy) (h y' hy')⟩

/-- A graph without edges gives the empty tangle with coefficient one: at a unit with fourth
power `-1` it is not zero. -/
theorem isColouredRelSkein_points_ne_zero :
    ∀ (G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 0)
      (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ)
      (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (x),
      (A : ℂ) ^ 4 = -1 → G.IsColouredRelSkein o A (fun _ => 0) ξ x → x ≠ 0 := by
  rintro G o A ξ x hA hx rfl
  have hv : ∀ v, (G.halfEdges v).card ≠ 1 := fun v => by simp [halfEdges]
  obtain ⟨Φ, -, h⟩ := FurtherTheory.exists_absolute_isColouredSkein (o := o) (A := A) hv _ ξ
  exact isColouredSkein_points_ne_zero G o A _ hA (h 0 hx) (map_zero Φ)

end Skein.StripGraphSanity

end

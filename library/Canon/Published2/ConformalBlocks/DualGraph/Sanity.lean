/-
Tests for trivalent graphs dual to a family of discs.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.EssentialDisc
import Canon.Manifold3.TrivalentGraph.Sanity
import Canon.Published2.ConformalBlocks.DualGraph

/-!
# Tests for `Published2.ConformalBlocks.IsDualGraph`

* Properties: no disc passes through a vertex, a disc meets the whole graph in one point, distinct
  edges have distinct discs, a graph is dual to a family of discs exactly when its image under an
  embedding is dual to the images.
* Examples: the core circle of a solid torus is dual to a meridian disc, and the theta graph in the
  handlebody of genus two is dual to three discs, one on each side of the two holes and one between
  them.
* Non-examples: the core circle is not dual to two meridian discs taken together, nor to a disc that
  it misses; two circles are not dual to discs that meet both; the theta graph is not dual to its
  three discs when two of them are exchanged; a point is not a graph.
-/

namespace Published2.ConformalBlocks.DualGraphSanity

open Manifold3 Set

section Properties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {V E : Type*}
  {ends : V → Fin 3 → E} {vert : V → X} {edge D : E → Set X}

/-- No disc passes through a vertex of the graph: the three half-edges at a vertex do not all lie on
one edge. -/
theorem vert_notMem (h : IsDualGraph ends vert edge D) (v : V) (e : E) : vert v ∉ D e := by
  intro hv
  have hi (i : Fin 3) : ends v i = e := by
    by_contra hne
    exact disjoint_left.1 (h.2.2 e _ hne) hv (h.1.vert_mem_edge v i)
  rcases h.1.2.2.2 e with h1 | ⟨p, q, -, h1, -⟩
  · exact h1.1 v 0 (hi 0)
  · have h2 (i : Fin 3) := (h1 (v, i)).1 (hi i)
    have h3 {i j : Fin 3} {r : V × Fin 3} (hr : (v, i) = r) (hr' : (v, j) = r) : i = j :=
      congrArg Prod.snd (hr.trans hr'.symm)
    rcases h2 0 with a | a <;> rcases h2 1 with b | b <;> rcases h2 2 with c | c <;>
      first
        | exact absurd (h3 a b) (by decide)
        | exact absurd (h3 a c) (by decide)
        | exact absurd (h3 b c) (by decide)

/-- A disc meets the whole graph in exactly one point. -/
theorem existsUnique_mem_iUnion (h : IsDualGraph ends vert edge D) (e : E) :
    ∃! x, x ∈ D e ∩ ⋃ e', edge e' := by
  obtain ⟨x, hx, hx'⟩ := h.2.1 e
  refine ⟨x, ⟨hx.1, mem_iUnion.2 ⟨e, hx.2⟩⟩, fun y ⟨hy, hy'⟩ => ?_⟩
  obtain ⟨e', he'⟩ := mem_iUnion.1 hy'
  by_cases hee : e' = e
  · exact hx' y ⟨hy, hee ▸ he'⟩
  · exact absurd he' (disjoint_left.1 (h.2.2 e e' hee) hy)

/-- Distinct edges have distinct discs. -/
theorem injective_disc (h : IsDualGraph ends vert edge D) : Function.Injective D := by
  intro e e' hD
  by_contra hne
  obtain ⟨x, hx, -⟩ := h.2.1 e'
  exact disjoint_left.1 (h.2.2 e e' (Ne.symm hne)) (hD ▸ hx.1) hx.2

/-- Duality does not depend on the space beyond the graph and the discs: it is preserved and
reflected by embeddings, such as the inclusion of a handlebody in the 3-sphere. -/
theorem isDualGraph_image_iff {f : X → Y} (hf : Topology.IsEmbedding f) :
    IsDualGraph ends (fun v => f (vert v)) (fun e => f '' edge e) (fun e => f '' D e) ↔
      IsDualGraph ends vert edge D := by
  refine and_congr (isTrivalentGraph_image_iff hf) (and_congr (forall_congr' fun e => ?_)
    (forall₃_congr fun e e' _ => disjoint_image_iff hf.injective))
  rw [← image_inter hf.injective]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, fun y hy => hf.injective (h _ (mem_image_of_mem f hy))⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨f x, mem_image_of_mem f hx, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg f (h y hy)

/-- A graph without vertices, such as the core circle of a solid torus, is dual to a family of discs
exactly when its edges are disjoint simple closed curves and each disc meets its own curve once and
the others not at all. -/
theorem isDualGraph_iff_of_isEmpty [IsEmpty V] :
    IsDualGraph ends vert edge D ↔ (∀ e, Surface.IsSimpleClosedCurve (edge e)) ∧
      (∀ e e', e ≠ e' → Disjoint (edge e) (edge e')) ∧ ∀ e, ∃ x, ∀ e', D e ∩ edge e' =
        {y | y = x ∧ e' = e} := by
  rw [IsDualGraph, isTrivalentGraph_iff_of_isEmpty, and_assoc]
  refine and_congr_right' (and_congr_right' ⟨fun h e => ?_, fun h => ⟨fun e => ?_, fun e e' hne => ?_⟩⟩)
  · obtain ⟨x, hx, hx'⟩ := h.1 e
    refine ⟨x, fun e' => ?_⟩
    by_cases hee : e' = e
    · subst hee
      ext y
      exact ⟨fun hy => ⟨hx' y hy, rfl⟩, fun hy => hy.1 ▸ hx⟩
    · rw [(h.2 e e' hee).inter_eq]
      exact (eq_empty_of_forall_notMem fun y hy => hee hy.2).symm
  · obtain ⟨x, hx⟩ := h e
    rw [hx e]
    exact ⟨x, ⟨rfl, rfl⟩, fun y hy => hy.1⟩
  · obtain ⟨x, hx⟩ := h e
    rw [disjoint_iff_inter_eq_empty, hx e']
    exact eq_empty_of_forall_notMem fun y hy => hne hy.2

end Properties

section SolidTorus

/-- The meridian disc `D² × {v}` is properly embedded in the solid torus. -/
theorem isProperDisc_meridianDisc (v : Circle) :
    IsProperDisc {x : Metric.closedBall (0 : ℂ) 1 × Circle | x.2 = v} := by
  refine ⟨fun z => (z, v), isEmbedding_prodMkLeft v, ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨z, hz⟩ => (congrArg Prod.snd hz).symm, fun h => ⟨x.1, Prod.ext rfl (Eq.symm h)⟩⟩
  · rw [TopManifold.boundary_solidTorus]
    rfl

/-- The core circle `{0} × S¹` of the solid torus, a graph with one edge and no vertex, is dual to
the meridian disc `D² × {v}`. -/
theorem isDualGraph_core (v : Circle) :
    IsDualGraph (Empty.elim : Empty → Fin 3 → Unit) Empty.elim
      (fun _ => {x : Metric.closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0})
      fun _ => {x | x.2 = v} := by
  rw [isDualGraph_iff_of_isEmpty]
  refine ⟨fun _ => ⟨fun v => (⟨0, by simp⟩, v), isEmbedding_prodMkRight _, ?_⟩,
    fun e e' h => absurd (Subsingleton.elim e e') h, fun _ => ⟨(⟨0, by simp⟩, v), fun _ => ?_⟩⟩
  · ext x
    exact ⟨fun ⟨v, hv⟩ => congrArg (fun y : Metric.closedBall (0 : ℂ) 1 × Circle => (y.1 : ℂ)) hv.symm,
      fun h => ⟨x.2, Prod.ext (Subtype.ext (Eq.symm h)) rfl⟩⟩
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Prod.ext (Subtype.ext h2) h1, rfl⟩
    · rintro ⟨rfl, -⟩
      exact ⟨rfl, rfl⟩

/-- The core circle is not dual to two meridian discs taken together: it meets them in two
points. -/
theorem not_isDualGraph_two_discs :
    ¬ IsDualGraph (Empty.elim : Empty → Fin 3 → Unit) Empty.elim
      (fun _ => {x : Metric.closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0})
      fun _ => {x | x.2 = Circle.exp 0 ∨ x.2 = Circle.exp Real.pi} := by
  intro h
  obtain ⟨x, -, hx⟩ := h.2.1 ()
  have h1 := hx (⟨0, by simp⟩, Circle.exp 0) ⟨Or.inl rfl, rfl⟩
  have h2 := hx (⟨0, by simp⟩, Circle.exp Real.pi) ⟨Or.inr rfl, rfl⟩
  have h3 := congrArg (fun y : Metric.closedBall (0 : ℂ) 1 × Circle => (y.2 : ℂ)) (h1.trans h2.symm)
  simp at h3
  norm_num at h3

/-- The core circle is not dual to a disc that it misses. -/
theorem not_isDualGraph_of_disjoint {D : Set (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hD : ∀ x ∈ D, (x.1 : ℂ) ≠ 0) :
    ¬ IsDualGraph (Empty.elim : Empty → Fin 3 → Unit) Empty.elim
      (fun _ => {x : Metric.closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0}) fun _ => D := by
  intro h
  obtain ⟨x, hx, -⟩ := h.2.1 ()
  exact hD x hx.1 hx.2

end SolidTorus

section Plane

/-- Two concentric circles are not dual to two rays from their centre: each ray meets both circles
once. -/
theorem not_isDualGraph_rays :
    ¬ IsDualGraph (Empty.elim : Empty → Fin 3 → Fin 2) Empty.elim
      ![Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 2]
      ![{z | z.im = 0 ∧ 0 < z.re}, {z | z.im = 0 ∧ z.re < 0}] := by
  intro h
  have h1 : (2 : ℂ) ∈ ({z | z.im = 0 ∧ 0 < z.re} : Set ℂ) := by simp
  exact disjoint_left.1 (h.2.2 0 1 (by decide)) h1 (by simp)

/-- A point is not a graph, so it is not dual to a disc that contains it. -/
theorem not_isDualGraph_point :
    ¬ IsDualGraph (Empty.elim : Empty → Fin 3 → Unit) Empty.elim (fun _ => {(0 : ℂ)})
      fun _ => Metric.closedBall 0 1 := fun h =>
  Surface.not_isSimpleClosedCurve_singleton _ ((isTrivalentGraph_iff_of_isEmpty.1 h.1).1 ())

end Plane

section Theta

/-- The vertices of the theta graph in the handlebody of genus two. -/
noncomputable def thetaVert (v : Fin 2) : handlebody 2 :=
  ⟨(1 / 2 - Complex.I * ![(-1 : ℂ), 1] v, 1 / 2), PlaneGraph.lift_vert_mem_handlebody v⟩

/-- The edges of the theta graph in the handlebody of genus two: the first to the left of both
holes, the second between them and the third to the right. -/
def thetaEdge (e : Fin 3) : Set (handlebody 2) :=
  {x | ∃ t : unitInterval, x.1 = ((1 / 2 : ℂ) - Complex.I *
    ⟨2 * t - 1, ((e : ℕ) - 1 : ℝ) * (1 - (2 * t - 1) ^ 2)⟩, (1 / 2 : ℝ))}

/-- The three vertical discs of the handlebody of genus two over the real line: the first to the
left of the hole about `0`, the second between the holes about `0` and `1`, and the third to the
right of the hole about `1`. -/
def thetaDisc : Fin 3 → Set (handlebody 2) :=
  ![{x | x.1.1.im = 0 ∧ x.1.1.re < 0}, {x | x.1.1.im = 0 ∧ 0 < x.1.1.re ∧ x.1.1.re < 1},
    {x | x.1.1.im = 0 ∧ 1 < x.1.1.re}]

/-- The edge `e` of the theta graph crosses the real line only at the point `e - 1 / 2`. -/
theorem eq_of_mem_thetaEdge {e : Fin 3} {x : handlebody 2} (hx : x ∈ thetaEdge e)
    (h : x.1.1.im = 0) : x.1.1.re = (e : ℕ) - 1 / 2 ∧ x.1.2 = 1 / 2 := by
  obtain ⟨t, ht⟩ := hx
  rw [ht] at h ⊢
  have h1 : (t : ℝ) = 1 / 2 := by
    simp at h
    linarith
  refine ⟨?_, rfl⟩
  simp [h1]
  ring

/-- The edge `e` of the theta graph crosses the real line. -/
theorem exists_mem_thetaEdge (e : Fin 3) : ∃ x ∈ thetaEdge e, x.1.1.im = 0 := by
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨PlaneGraph.lift (PlaneGraph.arc (((e : ℕ) : ℝ) - 1) t),
    PlaneGraph.lift_mem_handlebody_of_mem_thetaEdge ⟨t, rfl⟩⟩, ⟨t, rfl⟩, ?_⟩
  simp [PlaneGraph.lift, PlaneGraph.arc_re, t]

/-- The point where the edge `e'` crosses the real line lies in the disc `e` exactly for
`e = e'`. -/
theorem mem_thetaDisc_iff {e e' : Fin 3} {x : handlebody 2} (hx : x ∈ thetaEdge e')
    (h : x.1.1.im = 0) : x ∈ thetaDisc e ↔ e = e' := by
  have h1 := (eq_of_mem_thetaEdge hx h).1
  fin_cases e <;> fin_cases e' <;> simp at h1 <;> simp [thetaDisc, h, h1] <;> norm_num

/-- The theta graph in the handlebody of genus two is dual to the three vertical discs. -/
theorem isDualGraph_theta :
    IsDualGraph (fun (_ : Fin 2) (i : Fin 3) => i) thetaVert thetaEdge thetaDisc := by
  have him {e : Fin 3} {x : handlebody 2} (hx : x ∈ thetaDisc e) : x.1.1.im = 0 := by
    fin_cases e <;> exact hx.1
  refine ⟨isTrivalentGraph_theta_handlebody_two, fun e => ?_, fun e e' hne => ?_⟩
  · obtain ⟨x, hx, h0⟩ := exists_mem_thetaEdge e
    refine ⟨x, ⟨(mem_thetaDisc_iff hx h0).2 rfl, hx⟩, fun y hy => ?_⟩
    have h1 := eq_of_mem_thetaEdge hx h0
    have h2 := eq_of_mem_thetaEdge hy.2 (him hy.1)
    exact Subtype.ext (Prod.ext (Complex.ext (h2.1.trans h1.1.symm) ((him hy.1).trans h0.symm))
      (h2.2.trans h1.2.symm))
  · exact disjoint_left.2 fun x hx hx' => hne ((mem_thetaDisc_iff hx' (him hx)).1 hx).symm

/-- The theta graph is not dual to the three discs when the first two are exchanged. -/
theorem not_isDualGraph_theta_swap :
    ¬ IsDualGraph (fun (_ : Fin 2) (i : Fin 3) => i) thetaVert thetaEdge
      (thetaDisc ∘ Equiv.swap 0 1) := by
  intro h
  obtain ⟨x, hx, -⟩ := h.2.1 0
  have h1 : (1 : Fin 3) = 0 := (mem_thetaDisc_iff hx.2 hx.1.1).1 hx.1
  exact absurd h1 (by decide)

end Theta

end Published2.ConformalBlocks.DualGraphSanity

/-
Tests of lollipop trees, their small colourings and their graph-like elements.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.ForkElement
import Canon.Lemmas.FurtherTheory.GraphLike.Link
import Canon.Lemmas.FurtherTheory.GraphLike.RingAction
import Canon.Lemmas.FurtherTheory.GraphLike.Unique
import Canon.Lemmas.Manifold3.HandlebodyInteriorConnected
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.ForkGraph
import Canon.Lemmas.Skein.LollipopThreeGraph
import Canon.Lemmas.Skein.LollipopTwoGraph
import Canon.Lemmas.Skein.StickGraph
import Canon.Lemmas.Skein.StripGraph.Final
import Canon.Lemmas.Skein.StripGraph.Inadmissible
import Canon.Lemmas.Skein.TrunkGraph
import Canon.Lemmas.Topology.CircleMissesPoint
import Canon.Lemmas.WRT.LollipopShape
import Canon.Lemmas.WRT.LollipopTrunkless
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.WRT.LollipopTree

/-!
# Tests for lollipop trees

Examples: the loop of the round open annulus is a lollipop tree of genus one, and two loops joined
by a stick in the plane without two points one of genus two, and the loop of the annulus with a
stick to a univalent vertex one of genus one with a trunk, which is the stick; when the stick forks
to two univalent vertices the trunk is the stick alone, at neither of them; two loops whose sticks
meet in a vertex with a third edge to a marked point are one of genus two, and that third edge, at
neither loop, is the only trunk. Non-examples: trees
of genus zero, graphs without edges, and graphs whose edges all join two vertices, as the theta
graph does; two loops and two univalent vertices with every property but the trunk are none, and
on that graph two points of colour one allow odd colours on the edges between them; a single edge
between two univalent vertices has no trunk, the stick of the dumbbell
separates its two loops and a rung of the theta graph does not separate it, so neither is one; the
dumbbell has the incidences of genus two. Values: the single loop has the colours below
`(p - 1) / 2`, three of them at `p = 7`; the dumbbell has five small colourings at `p = 5`, the
dimension of the space of genus two; the loop with a stick has three at `p = 7` if its point is not
coloured, two if it has colour two and none if it has an odd colour; on a theta graph the colours
must be admissible; graphs that are no lollipop trees have no graph-like elements; the
graph-like element of the loop of colour `a` is the power `a` of `(1 - A²)⁻¹ (z + 2)`, with `z`
the core circle, and a colouring has at most one graph-like element; in genus two with stick two
and loops one only the factor `(1 - A²)⁻¹` is left, and there is exactly one such element, and
with loops two the factor of each loop appears once; in genus three, the least in which the
halves of the stick colours can have an odd sum, three sticks two give the power `-1` of
`1 - A²`, rounded down from `-3 / 2`. Properties: cleared of the powers of `1 - A²` a graph-like
element is the product of the powers `(z_i + 2) ^ b_i` times the coloured tree, so it is a
combination of the `z ^ k` times that tree with `k_i ≤ b_i`, and these span what the graph-like
elements `g(a, b', c)` with `b' ≤ b` span. With coloured points: half the trunk's colour and the
powers of `1 - A²` it gives; the element is then the coloured graph itself where the power and the
`b_i` vanish, needs as many cables as the colour of the point, and lies in the span of the actions
`T ^ k` on its tree; without univalent vertices it goes to the graph-like element, and on the
annulus there is one of each colour, none of them zero at `A⁴ = -1` for colour one; with two
points of colour one below a trunk of colour zero there is one for each colour of the loop, the
flat band through the fork when that colour is zero; for small colourings the trunk term cuts
nothing off. A lollipop tree in the annulus goes around the hole, and the surface of every lollipop
tree is connected; sticks four may not meet in a vertex at `p = 7`.
-/

noncomputable section

namespace WRT.LollipopTreeSanity

open scoped Manifold ContDiff
open Set Skein Skein.StripGraph Skein.StripGraphExamples

/-- The loop of the annulus is a lollipop tree of genus one. -/
theorem isLollipopTree_ring : IsLollipopTree ring (id : Fin 1 → Fin 1) :=
  ⟨RingGraph.nonempty_homeomorph_region,
    support_ring.symm ▸ RingGraph.isDeformationRetract_ring, Function.injective_id,
    fun e => ⟨fun _ => ⟨e, rfl⟩, fun _ => rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩, fun ⟨v, hv⟩ => by
      rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring] at hv
      omega⟩

/-- There are lollipop trees of genus one in the annulus. -/
theorem exists_isLollipopTree_one :
    ∃ (G : StripGraph RingGraph.region 1 1) (loop : Fin 1 → Fin 1), IsLollipopTree G loop :=
  ⟨ring, id, isLollipopTree_ring⟩

/-- Two loops joined by a stick in the plane without two points are a lollipop tree of genus
two. -/
theorem isLollipopTree_two :
    IsLollipopTree LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) := by
  refine ⟨TwicePuncturedPlane.nonempty_homeomorph_region,
    LollipopTwoGraph.support_graph ▸ TwicePuncturedPlane.isDeformationRetract_holed,
    IsClosedLollipopShape.isLollipopShape ⟨by decide, ?_, Or.inr ⟨le_rfl, ?_⟩⟩⟩
  · simp only [LollipopTwoGraph.graph, Set.mem_range]; decide
  · simp only [halfEdges, LollipopTwoGraph.graph]; decide

/-- There are lollipop trees of genus two, with all vertices trivalent. -/
theorem exists_isLollipopTree_genus_two :
    ∃ (G : StripGraph TwicePuncturedPlane.region 2 3) (loop : Fin 2 → Fin 3),
      IsLollipopTree G loop ∧ ∀ v, (G.halfEdges v).card = 3 :=
  ⟨_, _, isLollipopTree_two, by simp only [halfEdges, LollipopTwoGraph.graph]; decide⟩

/-- The loop of the annulus with a stick to a univalent vertex is a lollipop tree of genus one
with a marked point. -/
theorem isLollipopTree_stick :
    IsLollipopTree StickGraph.graph (![0] : Fin 1 → Fin 2) := by
  refine ⟨RingGraph.nonempty_homeomorph_region, StickGraph.isDeformationRetract_support,
    Function.injective_of_subsingleton _, ?_, Or.inr ⟨Or.inr ⟨1, ?_⟩, ?_⟩,
    fun _ => ⟨1, {0}, ?_, ?_, ?_⟩⟩
  · simp only [StickGraph.graph, StickGraph.ends, Set.mem_range]; decide
  · simp only [halfEdges, StickGraph.graph]; decide
  · simp only [halfEdges, StickGraph.graph]; decide
  · simp only [StickGraph.graph, StickGraph.ends, Set.mem_singleton_iff]; decide
  · simp only [StickGraph.graph, StickGraph.ends, Set.mem_singleton_iff]; decide
  · simp only [halfEdges, StickGraph.graph, Set.mem_singleton_iff]; decide

/-- There are lollipop trees of genus one with a univalent vertex, for a coloured point. -/
theorem exists_isLollipopTree_one_point :
    ∃ (G : StripGraph RingGraph.region 2 2) (loop : Fin 1 → Fin 2),
      IsLollipopTree G loop ∧ (G.halfEdges 1).card = 1 :=
  ⟨_, _, isLollipopTree_stick, by simp only [halfEdges, StickGraph.graph]; decide⟩

/-- Its only trunk is the stick. -/
theorem isTrunk_stick_iff (e : Fin 2) :
    IsTrunk StickGraph.graph (![0] : Fin 1 → Fin 2) e ↔ e = 1 := by
  constructor
  · rintro ⟨U, hU, -, -⟩
    by_contra he
    obtain rfl : e = 0 := by omega
    exact (hU 0).1 (by simp [StickGraph.graph, StickGraph.ends]) rfl
  · rintro rfl
    refine ⟨{0}, ?_, ?_, ?_⟩
    · simp only [StickGraph.graph, StickGraph.ends, Set.mem_singleton_iff]; decide
    · simp only [StickGraph.graph, StickGraph.ends, Set.mem_singleton_iff]; decide
    · simp only [halfEdges, StickGraph.graph, Set.mem_singleton_iff]; decide

/-- The loop of the annulus with a stick which forks to two univalent vertices is a lollipop tree
of genus one with two marked points, below one trunk. -/
theorem isLollipopTree_fork :
    IsLollipopTree ForkGraph.graph (![0] : Fin 1 → Fin 4) := by
  refine ⟨RingGraph.nonempty_homeomorph_region, ForkGraph.isDeformationRetract_support,
    Function.injective_of_subsingleton _, ?_, Or.inr ⟨Or.inr ⟨2, ?_⟩, ?_⟩,
    fun _ => ⟨1, {0}, ?_, ?_, ?_⟩⟩
  · simp only [ForkGraph.graph, ForkGraph.ends, Set.mem_range]; decide
  · simp only [halfEdges, ForkGraph.graph]; decide
  · simp only [halfEdges, ForkGraph.graph]; decide
  · simp only [ForkGraph.graph, ForkGraph.ends, Set.mem_singleton_iff]; decide
  · simp only [ForkGraph.graph, ForkGraph.ends, Set.mem_singleton_iff]; decide
  · simp only [halfEdges, ForkGraph.graph, Set.mem_singleton_iff]; decide

/-- There are lollipop trees with two marked points. -/
theorem exists_isLollipopTree_two_points :
    ∃ (G : StripGraph RingGraph.region 4 4) (loop : Fin 1 → Fin 4),
      IsLollipopTree G loop ∧ (G.halfEdges 2).card = 1 ∧ (G.halfEdges 3).card = 1 :=
  ⟨_, _, isLollipopTree_fork, by simp only [halfEdges, ForkGraph.graph]; decide,
    by simp only [halfEdges, ForkGraph.graph]; decide⟩

/-- The trunk of the forked stick is the edge from the loop to the fork, both ends of which are
trivalent: the edges to the points are none. -/
theorem isTrunk_fork_iff (e : Fin 4) :
    IsTrunk ForkGraph.graph (![0] : Fin 1 → Fin 4) e ↔ e = 1 := by
  constructor
  · rintro ⟨U, hU, hl, hu⟩
    have hends : ∀ e' b, ForkGraph.graph.ends e' b = ForkGraph.ends e' b := fun _ _ => rfl
    have h0 : (0 : Fin 4) ∈ U := hl 0
    have h2 : (2 : Fin 4) ∉ U := hu 2 (by simp only [halfEdges, ForkGraph.graph]; decide)
    have h3 : (3 : Fin 4) ∉ U := hu 3 (by simp only [halfEdges, ForkGraph.graph]; decide)
    by_contra he
    have h1 := (hU 1).2 (Ne.symm he)
    simp only [hends, ForkGraph.ends] at h1
    have h1' : (1 : Fin 4) ∈ U := h1.1 h0
    fin_cases e
    · exact (hU 0).1 (by simp only [hends, ForkGraph.ends]) rfl
    · exact he rfl
    · have h := (hU 3).2 (by decide)
      simp only [hends, ForkGraph.ends] at h
      exact h3 (h.1 h1')
    · have h := (hU 2).2 (by decide)
      simp only [hends, ForkGraph.ends] at h
      exact h2 (h.1 h1')
  · rintro rfl
    refine ⟨{0}, ?_, ?_, ?_⟩
    · simp only [ForkGraph.graph, ForkGraph.ends, Set.mem_singleton_iff]; decide
    · simp only [ForkGraph.graph, ForkGraph.ends, Set.mem_singleton_iff]; decide
    · simp only [halfEdges, ForkGraph.graph, Set.mem_singleton_iff]; decide

/-- Two loops, their sticks to a middle vertex and an edge from there to a univalent vertex are
a lollipop tree of genus two with a marked point. -/
theorem isLollipopTree_trunk :
    IsLollipopTree TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) := by
  refine ⟨TwicePuncturedPlane.nonempty_homeomorph_region, TrunkGraph.isDeformationRetract_support,
    by decide, ?_, Or.inr ⟨Or.inl le_rfl, ?_⟩, fun _ => ⟨4, {0, 1, 2}, ?_, ?_, ?_⟩⟩
  · simp only [TrunkGraph.graph, TrunkGraph.ends, Set.mem_range]; decide
  · simp only [halfEdges, TrunkGraph.graph]; decide
  · simp only [TrunkGraph.graph, TrunkGraph.ends, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · simp only [TrunkGraph.graph, TrunkGraph.ends, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · simp only [halfEdges, TrunkGraph.graph, Set.mem_insert_iff, Set.mem_singleton_iff]; decide

/-- Its only trunk is the edge to the point, an ordinary edge: neither of its ends is at a
loop. -/
theorem isTrunk_trunk_iff (e : Fin 5) :
    (IsTrunk TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) e ↔ e = 4) ∧
      ∀ b i, TrunkGraph.graph.ends 4 b ≠
        TrunkGraph.graph.ends ((![0, 1] : Fin 2 → Fin 5) i) false := by
  refine ⟨⟨?_, ?_⟩, by simp only [TrunkGraph.graph]; decide⟩
  · rintro ⟨U, hU, hl, hu⟩
    have hends : ∀ e' b, TrunkGraph.graph.ends e' b = TrunkGraph.ends e' b := fun _ _ => rfl
    have h0 : (0 : Fin 4) ∈ U := hl 0
    have h1 : (1 : Fin 4) ∈ U := hl 1
    have h3 : (3 : Fin 4) ∉ U := hu 3 (by simp only [halfEdges, TrunkGraph.graph]; decide)
    by_contra he
    have h4 := (hU 4).2 (Ne.symm he)
    simp only [hends, TrunkGraph.ends] at h4
    have h2 : (2 : Fin 4) ∉ U := fun h => h3 (h4.1 h)
    fin_cases e
    · exact (hU 0).1 (by simp only [hends, TrunkGraph.ends]) rfl
    · exact (hU 1).1 (by simp only [hends, TrunkGraph.ends]) rfl
    · have h := (hU 3).2 (by decide)
      simp only [hends, TrunkGraph.ends] at h
      exact h2 (h.2 h1)
    · have h := (hU 2).2 (by decide)
      simp only [hends, TrunkGraph.ends] at h
      exact h2 (h.1 h0)
    · exact he rfl
  · rintro rfl
    refine ⟨{0, 1, 2}, ?_, ?_, ?_⟩
    · simp only [TrunkGraph.graph, TrunkGraph.ends, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · simp only [TrunkGraph.graph, TrunkGraph.ends, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · simp only [halfEdges, TrunkGraph.graph, Set.mem_insert_iff, Set.mem_singleton_iff]; decide

/-- A single edge between two univalent vertices has no trunk, so the incidences of no lollipop
tree. -/
theorem not_isLollipopShape_edge :
    ¬ IsLollipopShape (ladder 1 (by norm_num)) (Fin.elim0 : Fin 0 → Fin 1) := by
  intro h
  have h1 : ∀ v, ((ladder 1 (by norm_num)).halfEdges v).card = 1 := by
    simp only [halfEdges, ladder]; decide
  obtain ⟨e, U, hU, -, h0⟩ := h.2.2.2 ⟨0, h1 0⟩
  exact (hU e).1 (iff_of_false (h0 _ (h1 _)) (h0 _ (h1 _))) rfl

/-- The stick of the dumbbell is no trunk: it parts the two loops. -/
theorem not_isTrunk_dumbbell : ¬ IsTrunk dumbbell (![0, 1] : Fin 2 → Fin 3) 2 := by
  rintro ⟨U, hU, hl, -⟩
  refine (hU 2).1 (iff_of_true ?_ ?_) rfl
  · simpa [dumbbell] using hl 0
  · simpa [dumbbell] using hl 1

/-- A rung of the theta graph is no trunk: it does not part the two vertices. -/
theorem not_isTrunk_theta : ¬ IsTrunk (ladder 3 le_rfl) (Fin.elim0 : Fin 0 → Fin 3) 0 := by
  rintro ⟨U, hU, -, -⟩
  have h0 := hU 0
  have h1 := hU 1
  simp [ladder] at h0 h1
  tauto

/-- A lollipop tree in the annulus goes around the hole: its surface retracts onto it, so it
does not lie in a half plane. -/
theorem exists_mem_support_neg :
    ∀ (G : StripGraph RingGraph.region 1 1) (loop : Fin 1 → Fin 1), IsLollipopTree G loop →
      ∃ x ∈ G.support, (x : EuclideanSpace ℝ (Fin 2)) 0 < 0 := by
  rintro G loop ⟨-, ⟨r, hr, ⟨H⟩⟩, -⟩
  by_contra! hpos
  let c : C(RingGraph.region, ℂ) := ⟨fun x => ⟨x.1 0, x.1 1⟩, by
    have h : Continuous fun x : RingGraph.region => (x.1 0, x.1 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val)
    exact Complex.equivRealProdCLM.symm.continuous.comp h⟩
  have hne : ∀ x, c x ≠ 0 := fun x h => by
    have h0 : x.1 0 = 0 := congrArg Complex.re h
    have h1 : x.1 1 = 0 := congrArg Complex.im h
    have : ‖x.1‖ = 0 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
    linarith [x.2.1]
  have hmem : ∀ x, c x / ((‖c x‖ : ℝ) : ℂ) ∈ Submonoid.unitSphere ℂ := fun x => by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne x))]
  let angle : C(RingGraph.region, Circle) := ⟨fun x => ⟨_, hmem x⟩,
    (c.continuous.div (Complex.continuous_ofReal.comp (continuous_norm.comp c.continuous))
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x))).subtype_mk hmem⟩
  let core : C(Circle, RingGraph.region) :=
    ⟨fun z => ⟨!₂[2 * (z : ℂ).re, 2 * (z : ℂ).im], by
      have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply] at this
        linarith [this, sq (z : ℂ).re, sq (z : ℂ).im]
      have h2 : ‖(!₂[2 * (z : ℂ).re, 2 * (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          zero_le_two]
        simp [mul_pow, sq_abs]
        linarith
      show 1 < ‖_‖ ∧ ‖_‖ < 3
      rw [h2]; norm_num⟩, by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => ?_)) _
      fin_cases i <;> simp <;> fun_prop⟩
  have hid : angle.comp core = ContinuousMap.id Circle := by
    ext z
    show c (core z) / ((‖c (core z)‖ : ℝ) : ℂ) = z
    have hcz : c (core z) = 2 * (z : ℂ) := by
      change (⟨(!₂[2 * (z : ℂ).re, 2 * (z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) 0,
        (!₂[2 * (z : ℂ).re, 2 * (z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) = _
      apply Complex.ext <;> simp
    rw [hcz, norm_mul, Circle.norm_coe]
    norm_num
  have hnull : (angle.comp (r.comp core)).Nullhomotopic :=
    Circle.nullhomotopic_of_forall_ne _ (Circle.exp Real.pi) fun z h => by
      have hre := congrArg Complex.re (congrArg Subtype.val h)
      have h0 := hpos _ (hr (core z))
      change (c (r (core z)) / ((‖c (r (core z))‖ : ℝ) : ℂ)).re = _ at hre
      have hn : 0 < ‖c (r (core z))‖ := norm_pos_iff.2 (hne _)
      rw [Complex.div_ofReal_re, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.neg_re,
        Complex.one_re, div_eq_iff hn.ne'] at hre
      change (r (core z)).1 0 = _ at hre
      linarith
  obtain ⟨a, ha⟩ := hnull
  have hhom : (angle.comp core).Homotopic (angle.comp (r.comp core)) :=
    (ContinuousMap.Homotopic.refl angle).comp
      (ContinuousMap.Homotopic.comp ⟨H.toHomotopy⟩ (ContinuousMap.Homotopic.refl core))
  exact Circle.not_nullhomotopic_of_comp_eq_id (ContinuousMap.id Circle) (ContinuousMap.id Circle)
    (fun _ => rfl) ⟨a, hid ▸ hhom.trans ha⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ}

/-- A lollipop tree without univalent vertices has positive genus. -/
theorem genus_pos {G : StripGraph F nV nE} {loop : Fin g → Fin nE} (h : IsLollipopTree G loop)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) : 0 < g := by
  obtain ⟨-, -, -, -, ⟨rfl, -⟩ | ⟨h2, -⟩⟩ := h.closed hc <;> omega

/-- The surface of a lollipop tree is connected. -/
theorem connectedSpace_of_isLollipopTree {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
    (h : IsLollipopTree G loop) : ConnectedSpace F := by
  obtain ⟨⟨e⟩, -⟩ := h
  have hne : (interior (Manifold3.discWithHoles g)).Nonempty := by
    refine ⟨Complex.I / 2, ?_⟩
    rw [Manifold3.interior_discWithHoles]
    refine ⟨?_, fun k _ => ?_⟩
    · have : (0 : ℝ) ≤ g := g.cast_nonneg
      simp
      linarith
    · refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
      norm_num
  have := isConnected_iff_connectedSpace.1
    ⟨hne, Manifold3.isPreconnected_interior_discWithHoles g⟩
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- A graph without univalent vertices in which every edge joins two different vertices is no
lollipop tree. -/
theorem not_isLollipopTree_of_no_loop (G : StripGraph F nV nE)
    (h : ∀ e, G.ends e false ≠ G.ends e true) (hc : ∀ v, (G.halfEdges v).card ≠ 1)
    (loop : Fin g → Fin nE) : ¬ IsLollipopTree G loop := fun hG =>
  h _ ((hG.2.2.2.1 (loop ⟨0, genus_pos hG hc⟩)).2 ⟨_, rfl⟩)

/-- The theta graph is no lollipop tree. -/
theorem not_isLollipopTree_theta (loop : Fin g → Fin 3) :
    ¬ IsLollipopTree (ladder 3 le_rfl) loop :=
  not_isLollipopTree_of_no_loop _ (by simp [ladder])
    (by simp only [halfEdges, ladder]; decide) loop

/-- The dumbbell has the incidences of a lollipop tree of genus two. -/
theorem isLollipopShape_dumbbell : IsLollipopShape dumbbell (![0, 1] : Fin 2 → Fin 3) := by
  refine IsClosedLollipopShape.isLollipopShape ⟨by decide, ?_, Or.inr ⟨le_rfl, ?_⟩⟩
  · simp only [dumbbell, Set.mem_range]; decide
  · simp only [halfEdges, dumbbell]; decide

/-- The theta graph does not have them in genus zero. -/
theorem not_isLollipopShape_theta :
    ¬ IsLollipopShape (ladder 3 le_rfl) (Fin.elim0 : Fin 0 → Fin 3) := by
  intro h
  obtain ⟨-, -, h' | h'⟩ := h.closed (by simp only [halfEdges, ladder]; decide) <;> omega

/-- In genus at least two without univalent vertices the half-edges are three times as many as the
vertices. -/
theorem two_mul_edges_eq {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
    (h : IsLollipopTree G loop) (hc : ∀ v, (G.halfEdges v).card ≠ 1) (hg : 2 ≤ g) :
    2 * nE = 3 * nV := by
  have h3 : ∀ v, (G.halfEdges v).card = 3 := by
    obtain ⟨-, -, -, -, ⟨h1, -⟩ | ⟨-, h3⟩⟩ := h.closed hc
    · omega
    · exact h3
  have := Finset.card_eq_sum_card_fiberwise (f := fun h : Fin nE × Bool => G.ends h.1 h.2)
    (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have h3' : ∀ v, ({a | G.ends a.1 a.2 = v} : Finset (Fin nE × Bool)).card = 3 := h3
  simp only [h3'] at this
  simp [Fintype.card_prod] at this
  linarith

/-- Two loops and two points, each point beside another loop: the surface retracts onto the graph,
whose vertices are univalent or trivalent and whose other edges form a tree, but it has no trunk,
so it is no lollipop tree. -/
theorem not_isLollipopTree_twoPoint :
    ¬ IsLollipopTree TwoPointGraph.graph (![0, 1] : Fin 2 → Fin 7) :=
  TwoPointTree.not_isLollipopTree

/-- With two points of colour one the edges to the points and the edge between are odd: such a
colouring is small at `5`. -/
theorem mem_lollipopColourings_twoPoint :
    (![1, 1, 2, 1, 2, 1, 1] : Fin 7 → ℕ) ∈
      lollipopColourings TwoPointGraph.graph (![0, 1] : Fin 2 → Fin 7) 5 (fun _ => 1) := by
  have hst : ∀ i, stickColour TwoPointGraph.graph (![0, 1] : Fin 2 → Fin 7)
      ![1, 1, 2, 1, 2, 1, 1] i = 2 := by
    unfold stickColour halfEdges TwoPointGraph.graph TwoPointGraph.ends
    decide
  have h1 : ∀ v : Fin 6, (TwoPointGraph.graph.halfEdges v).card = 1 →
      ∀ h ∈ TwoPointGraph.graph.halfEdges v,
        (![1, 1, 2, 1, 2, 1, 1] : Fin 7 → ℕ) h.1 = (fun _ => 1) v := by
    simp only [halfEdges, TwoPointGraph.graph, TwoPointGraph.ends]; decide
  refine ⟨fun i => ⟨1, hst i, ?_⟩, h1, fun v h3 a ha b hb c hc hab hbc hca => ?_⟩
  · fin_cases i <;> simp
  · have key : ∀ v : Fin 6, ∀ a b c : Fin 7 × Bool, TwoPointGraph.ends a.1 a.2 = v →
        TwoPointGraph.ends b.1 b.2 = v → TwoPointGraph.ends c.1 c.2 = v → a ≠ b → b ≠ c →
        c ≠ a → TuraevViro.Admissible 5 ((![1, 1, 2, 1, 2, 1, 1] : Fin 7 → ℕ) a.1)
          ((![1, 1, 2, 1, 2, 1, 1] : Fin 7 → ℕ) b.1)
          ((![1, 1, 2, 1, 2, 1, 1] : Fin 7 → ℕ) c.1) := by
      decide
    exact key v a b c (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      (Finset.mem_filter.1 hc).2 hab hbc hca

/-- With two points of colour one below one trunk the trunk and the stick are even: the colours
`1, 2, 1, 1` of loop, trunk and edges to the points are small at `5`, and with the trunk of colour
one they are not. -/
theorem mem_lollipopColourings_fork :
    (![1, 2, 1, 1] : Fin 4 → ℕ) ∈
        lollipopColourings ForkGraph.graph (![0] : Fin 1 → Fin 4) 5 (fun _ => 1) ∧
      (![1, 1, 1, 1] : Fin 4 → ℕ) ∉
        lollipopColourings ForkGraph.graph (![0] : Fin 1 → Fin 4) 5 (fun _ => 1) := by
  have hst : ∀ (a : Fin 4 → ℕ) i,
      stickColour ForkGraph.graph (![0] : Fin 1 → Fin 4) a i = a 1 := by
    intro a i
    fin_cases i
    have hf : (ForkGraph.graph.halfEdges (ForkGraph.graph.ends 0 false)).filter
        (fun h => h.1 ≠ 0) = {((1 : Fin 4), false)} := by
      simp only [halfEdges, ForkGraph.graph]; decide
    simp only [stickColour]
    simp [hf]
  refine ⟨⟨fun i => ⟨1, hst _ i, ?_⟩, ?_, fun v h3 a ha b hb c hc hab hbc hca => ?_⟩, fun h => ?_⟩
  · fin_cases i; simp
  · simp only [halfEdges, ForkGraph.graph, ForkGraph.ends]; decide
  · have key : ∀ v : Fin 4, ∀ a b c : Fin 4 × Bool, ForkGraph.ends a.1 a.2 = v →
        ForkGraph.ends b.1 b.2 = v → ForkGraph.ends c.1 c.2 = v → a ≠ b → b ≠ c →
        c ≠ a → TuraevViro.Admissible 5 ((![1, 2, 1, 1] : Fin 4 → ℕ) a.1)
          ((![1, 2, 1, 1] : Fin 4 → ℕ) b.1) ((![1, 2, 1, 1] : Fin 4 → ℕ) c.1) := by
      decide
    exact key v a b c (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      (Finset.mem_filter.1 hc).2 hab hbc hca
  · obtain ⟨c, hc, -⟩ := h.1 0
    rw [hst] at hc
    simp at hc
    omega

/-- A single loop has no stick. -/
theorem stickColour_ring (σ : Fin 1 → ℕ) (i : Fin 1) :
    stickColour ring (id : Fin 1 → Fin 1) σ i = 0 := by
  rw [stickColour, Finset.sum_eq_zero]
  intro h hh
  exact absurd (Subsingleton.elim h.1 i) (Finset.mem_filter.1 hh).2

/-- The small colourings of a single loop are the colours below `(p - 1) / 2`. -/
theorem lollipopColourings_ring (p : ℕ) :
    lollipopColourings ring (id : Fin 1 → Fin 1) p = {σ | σ 0 + 1 ≤ (p - 1) / 2} := by
  ext σ
  simp only [lollipopColourings, stickColour_ring, mem_ofPred_eq]
  constructor
  · rintro ⟨h, -, -⟩
    obtain ⟨c, -, -, h⟩ := h 0
    exact h
  · intro h
    refine ⟨fun i => ⟨0, rfl, Nat.zero_le _, by rwa [Subsingleton.elim (id i) 0]⟩,
      fun v hv => ?_, fun v hv => ?_⟩ <;>
    · rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring] at hv
      omega

/-- A single loop has three small colourings at `7`. -/
theorem ncard_lollipopColourings_ring :
    (lollipopColourings ring (id : Fin 1 → Fin 1) 7).ncard = 3 := by
  rw [lollipopColourings_ring,
    show {σ : Fin 1 → ℕ | σ 0 + 1 ≤ (7 - 1) / 2} =
      ↑({(fun _ => 0), (fun _ => 1), (fun _ => 2)} : Finset (Fin 1 → ℕ)) from ?_,
    ncard_coe_finset]
  · decide
  · ext σ
    simp [funext_iff, Fin.forall_fin_one]
    omega

/-- The loops of the dumbbell. -/
def loops : Fin 2 → Fin 3 := ![0, 1]

/-- The stick of the dumbbell is the same at both loops. -/
theorem stickColour_dumbbell (σ : Fin 3 → ℕ) (i : Fin 2) :
    stickColour dumbbell loops σ i = σ 2 := by
  have h0 : (dumbbell.halfEdges 0).filter (fun h => h.1 ≠ 0) = {(2, false)} := by
    simp only [halfEdges, dumbbell]; decide
  have h1 : (dumbbell.halfEdges 1).filter (fun h => h.1 ≠ 1) = {(2, true)} := by
    simp only [halfEdges, dumbbell]; decide
  fin_cases i
  · show ∑ h ∈ (dumbbell.halfEdges 0).filter (fun h => h.1 ≠ 0), σ h.1 = σ 2
    rw [h0, Finset.sum_singleton]
  · show ∑ h ∈ (dumbbell.halfEdges 1).filter (fun h => h.1 ≠ 1), σ h.1 = σ 2
    rw [h1, Finset.sum_singleton]

/-- The small colourings of the dumbbell: a stick `2 c` and two loops between `c` and
`(p - 1) / 2 - 1`. -/
theorem mem_lollipopColourings_dumbbell (p : ℕ) (σ : Fin 3 → ℕ) :
    σ ∈ lollipopColourings dumbbell loops p ↔
      ∃ c, σ 2 = 2 * c ∧ c ≤ σ 0 ∧ c ≤ σ 1 ∧
        σ 0 + 1 ≤ (p - 1) / 2 ∧ σ 1 + 1 ≤ (p - 1) / 2 := by
  simp only [lollipopColourings, stickColour_dumbbell, mem_ofPred_eq]
  constructor
  · rintro ⟨h, -, -⟩
    obtain ⟨c, hc, h0, h0'⟩ := h 0
    obtain ⟨c', hc', h1, h1'⟩ := h 1
    obtain rfl : c' = c := by omega
    exact ⟨c', hc, h0, h1, h0', h1'⟩
  · rintro ⟨c, hc, h0, h1, h0', h1'⟩
    refine ⟨fun i => ⟨c, hc, ?_⟩, fun v hv => ?_, fun v _ h hh h' hh' h'' hh'' n₁ n₂ n₃ => ?_⟩
    · fin_cases i
      · exact ⟨h0, h0'⟩
      · exact ⟨h1, h1'⟩
    · exact absurd hv
        (by revert v; simp only [halfEdges, dumbbell]; decide)
    · obtain ⟨l, b, hv⟩ : ∃ (l : Fin 3) (b : Bool),
          dumbbell.halfEdges v = {(l, false), (l, true), (2, b)} ∧ (l = 0 ∨ l = 1) := by
        fin_cases v
        · exact ⟨0, false, by simp only [halfEdges, dumbbell]; decide, Or.inl rfl⟩
        · exact ⟨1, true, by simp only [halfEdges, dumbbell]; decide, Or.inr rfl⟩
      rw [hv.1] at hh hh' hh''
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh' hh''
      have key : σ h.1 + σ h'.1 + σ h''.1 = 2 * σ l + 2 * c ∧
          (σ h.1 = σ l ∨ σ h.1 = 2 * c) ∧ (σ h'.1 = σ l ∨ σ h'.1 = 2 * c) ∧
          (σ h''.1 = σ l ∨ σ h''.1 = 2 * c) := by
        rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;>
          rcases hh'' with rfl | rfl | rfl <;> first
            | exact absurd rfl n₁ | exact absurd rfl n₂ | exact absurd rfl n₃ | skip
        all_goals simp [hc]
        all_goals ring
      have hl : c ≤ σ l ∧ σ l + 1 ≤ (p - 1) / 2 := by
        rcases hv.2 with rfl | rfl <;> constructor <;> assumption
      obtain ⟨hsum, e₁, e₂, e₃⟩ := key
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨σ l + c, by omega⟩, ?_⟩ <;> omega

/-- The dumbbell has five small colourings at `5`: the dimension of the space of genus two. -/
theorem ncard_lollipopColourings_dumbbell :
    (lollipopColourings dumbbell loops 5).ncard = 5 := by
  have h : lollipopColourings dumbbell loops 5 =
      ↑({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 2]} :
        Finset (Fin 3 → ℕ)) := by
    ext σ
    rw [mem_lollipopColourings_dumbbell]
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    simp
    constructor
    · rintro ⟨c, hc, h0, h1, h0', h1'⟩
      omega
    · intro h
      exact ⟨σ 2 / 2, by omega, by omega, by omega, by omega, by omega⟩
  rw [h, ncard_coe_finset]
  decide

/-- The stick `2` with two loops of colour `1` is a small colouring at `5`. -/
theorem mem_lollipopColourings_dumbbell_five :
    (![1, 1, 2] : Fin 3 → ℕ) ∈ lollipopColourings dumbbell loops 5 :=
  (mem_lollipopColourings_dumbbell 5 _).2 ⟨1, rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- The colour `2` of a single loop is not small at `5`. -/
theorem not_mem_lollipopColourings_ring :
    (fun _ => 2) ∉ lollipopColourings ring (id : Fin 1 → Fin 1) 5 := by
  rw [lollipopColourings_ring]
  decide

/-- The stick of the loop with a stick has the colour of its one edge. -/
theorem stickColour_stick (σ : Fin 2 → ℕ) (i : Fin 1) :
    stickColour StickGraph.graph (![0] : Fin 1 → Fin 2) σ i = σ 1 := by
  have h : ∀ i : Fin 1, (StickGraph.graph.halfEdges (StickGraph.graph.ends
      ((![0] : Fin 1 → Fin 2) i) false)).filter (fun h => h.1 ≠ (![0] : Fin 1 → Fin 2) i) =
      {(1, false)} := by
    unfold halfEdges StickGraph.graph StickGraph.ends
    decide
  rw [stickColour, h, Finset.sum_singleton]

/-- The small colourings of the loop with a stick to a point of colour `n`: the stick has the
colour `n`, which is even, and the loop is between its half and `(p - 1) / 2`. -/
theorem mem_lollipopColourings_stick (p : ℕ) (σ : Fin 2 → ℕ) (point : Fin 2 → ℕ) :
    σ ∈ lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) p point ↔
      σ 1 = point 1 ∧ ∃ c, σ 1 = 2 * c ∧ c ≤ σ 0 ∧ σ 0 + 1 ≤ (p - 1) / 2 := by
  have h1 : StickGraph.graph.halfEdges 1 = {(1, true)} := by
    simp only [halfEdges, StickGraph.graph, StickGraph.ends]; decide
  have h0 : StickGraph.graph.halfEdges 0 = {(0, false), (0, true), (1, false)} := by
    simp only [halfEdges, StickGraph.graph, StickGraph.ends]; decide
  simp only [lollipopColourings, stickColour_stick, mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hp, -⟩
    exact ⟨hp 1 (by rw [h1]; rfl) (1, true) (by simp [h1]), hs 0⟩
  · rintro ⟨hn, c, hc, hle, hlt⟩
    refine ⟨fun i => ⟨c, hc, ?_⟩, fun v hv h hh => ?_,
      fun v hv h hh h' hh' h'' hh'' n₁ n₂ n₃ => ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨hle, hlt⟩
    · obtain rfl : v = 1 := by
        by_contra hne
        obtain rfl : v = 0 := by omega
        rw [h0] at hv
        simp at hv
      simp only [h1, Finset.mem_singleton] at hh
      rw [hh, hn]
    · obtain rfl : v = 0 := by
        by_contra hne
        obtain rfl : v = 1 := by omega
        rw [h1] at hv
        simp at hv
      simp only [h0, Finset.mem_insert, Finset.mem_singleton] at hh hh' hh''
      have key : σ h.1 + σ h'.1 + σ h''.1 = 2 * σ 0 + 2 * c ∧
          (σ h.1 = σ 0 ∨ σ h.1 = 2 * c) ∧ (σ h'.1 = σ 0 ∨ σ h'.1 = 2 * c) ∧
          (σ h''.1 = σ 0 ∨ σ h''.1 = 2 * c) := by
        rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;>
          rcases hh'' with rfl | rfl | rfl <;> first
            | exact absurd rfl n₁ | exact absurd rfl n₂ | exact absurd rfl n₃ | skip
        all_goals simp [hc]
        all_goals ring
      obtain ⟨hsum, e₁, e₂, e₃⟩ := key
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨σ 0 + c, by omega⟩, ?_⟩ <;> omega

/-- The numbers of small colourings of the loop with a stick at `7`, the dimensions of the spaces
of the torus with a point: three if the point is not coloured, two if its colour is two and none
if it is odd. -/
theorem ncard_lollipopColourings_stick :
    (lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) 7).ncard = 3 ∧
      (lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) 7 (fun _ => 2)).ncard = 2 ∧
      lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) 7 (fun _ => 1) = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) 7 =
        ↑({![0, 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ℕ)) from ?_, ncard_coe_finset]
    · decide
    · ext σ
      rw [mem_lollipopColourings_stick]
      simp [funext_iff, Fin.forall_fin_two]
      constructor
      · rintro ⟨h, c, hc, h0, h1⟩
        omega
      · intro h
        exact ⟨by omega, 0, by omega, by omega⟩
  · rw [show lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) 7 (fun _ => 2) =
        ↑({![1, 2], ![2, 2]} : Finset (Fin 2 → ℕ)) from ?_, ncard_coe_finset]
    · decide
    · ext σ
      rw [mem_lollipopColourings_stick]
      simp [funext_iff, Fin.forall_fin_two]
      constructor
      · rintro ⟨h, c, hc, h0, h1⟩
        omega
      · intro h
        exact ⟨by omega, 1, by omega, by omega⟩
  · refine eq_empty_of_forall_notMem fun σ h => ?_
    obtain ⟨h1, c, hc, -⟩ := (mem_lollipopColourings_stick 7 σ _).1 h
    omega

/-- On a theta graph with no loop the colours at a vertex are admissible. -/
theorem not_mem_lollipopColourings_theta :
    ∀ G : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 3, (∀ e, G.ends e false = 0 ∧ G.ends e true = 1) →
      (![2, 0, 0] : Fin 3 → ℕ) ∉ lollipopColourings G (Fin.elim0 : Fin 0 → Fin 3) 5 := by
  intro G hG h
  have he : G.halfEdges 0 = {(0, false), (1, false), (2, false)} := by
    ext ⟨e, b⟩
    fin_cases e <;> cases b <;> simp [halfEdges, (hG _).1, (hG _).2]
  have := h.2.2 0 (by rw [he]; decide) (0, false) (by simp [he]) (1, false) (by simp [he])
    (2, false) (by simp [he]) (by decide) (by decide) (by decide)
  exact absurd this (by decide)

/-- A theta graph with no loop has the colouring by twos at `5`. -/
theorem mem_lollipopColourings_theta :
    (fun _ => 2) ∈ lollipopColourings (ladder 3 le_rfl) (Fin.elim0 : Fin 0 → Fin 3) 5 :=
  ⟨fun i => i.elim0, fun v hv => absurd hv (by revert v; simp only [halfEdges, ladder]; decide),
    fun _ _ _ _ _ _ _ _ _ _ _ => show TuraevViro.Admissible 5 2 2 2 by decide⟩

/-- The loop of the colouring of a dumbbell takes half the colour of the stick. -/
theorem halfStickColouring_dumbbell :
    halfStickColouring dumbbell loops ![1, 1, 2] = ![1, 1, 2] ∧
      halfStickColouring dumbbell loops ![3, 1, 0] = ![0, 0, 0] := by
  constructor <;>
  · funext e
    unfold halfStickColouring
    fin_cases e
    · rw [dif_pos ⟨0, rfl⟩, stickColour_dumbbell]; simp
    · rw [dif_pos ⟨1, rfl⟩, stickColour_dumbbell]; simp
    · rw [dif_neg (by rintro ⟨i, hi⟩; fin_cases i <;> simp [loops, Fin.ext_iff] at hi)]
      try simp

/-- A single loop is coloured zero in the element of its graph. -/
theorem halfStickColouring_ring (σ : Fin 1 → ℕ) :
    halfStickColouring ring (id : Fin 1 → Fin 1) σ = fun _ => 0 := by
  funext e
  unfold halfStickColouring
  rw [dif_pos ⟨e, rfl⟩, stickColour_ring]

/-- A dumbbell with the stick `2` carries the factor `(1 - A²)⁻¹`, a single loop none. -/
theorem lollipopFactor_values :
    ∀ A : ℂˣ, lollipopFactor dumbbell loops A ![1, 1, 2] = (1 - (A : ℂ) ^ 2)⁻¹ ∧
      lollipopFactor ring (id : Fin 1 → Fin 1) A (fun _ => 3) = 1 := by
  intro A
  simp [lollipopFactor, stickColour_dumbbell, stickColour_ring]

/-- When the sum of the halves of the stick colours is odd the power of `1 - A²` is rounded
down: sums `1` and `3` give the exponents `0` and `-1`, and not `-1` and `-2` as in the
variant rounded up.  Only the sticks enter: the factor is the one for graphs without coloured
points. -/
theorem lollipopFactor_stick_odd :
    ∀ A : ℂˣ, lollipopFactor StickGraph.graph (![0] : Fin 1 → Fin 2) A ![1, 2] = 1 ∧
      lollipopFactor StickGraph.graph (![0] : Fin 1 → Fin 2) A ![3, 6] =
        (1 - (A : ℂ) ^ 2)⁻¹ := by
  intro A
  have h1 : ∀ i, stickColour StickGraph.graph (![0] : Fin 1 → Fin 2) ![1, 2] i = 2 := by
    unfold stickColour halfEdges StickGraph.graph StickGraph.ends
    decide
  have h3 : ∀ i, stickColour StickGraph.graph (![0] : Fin 1 → Fin 2) ![3, 6] i = 6 := by
    unfold stickColour halfEdges StickGraph.graph StickGraph.ends
    decide
  simp [lollipopFactor, h1, h3]

/-- The graph-like element of a loop of colour `a` is a power of `(1 - A²)⁻¹ (z + 2)`. -/
theorem exists_isGraphLikeElement_ring (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ)
    (a : ℕ) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (RingGraph.region × ℝ),
      (L : Set (RingGraph.region × ℝ)) = RingGraph.core ×ˢ Icc (-1) 1 ∧
      IsGraphLikeElement ring (id : Fin 1 → Fin 1) o A (fun _ => a)
        (((1 - (A : ℂ) ^ 2)⁻¹ •
          ((SkeinModule.mk (thickenedOrientation o) ℂ A L : SkeinAlgebra o ℂ A) + 2)) ^ a) := by
  obtain ⟨L, hL, hring⟩ := StripGraphExamples.exists_isColouredSkein_ring o A
  refine ⟨L, hL, isLollipopTree_ring, fun _ => SkeinModule.mk (thickenedOrientation o) ℂ A L, 1, fun i => ?_, ?_, ?_⟩
  · rw [show Pi.single (id i) 1 = fun _ : Fin 1 => 1 from
      funext fun j => by simp [Subsingleton.elim j i]]
    exact hring
  · rw [halfStickColouring_ring]
    exact (StripGraphExamples.isColouredSkein_zero_iff o A ring 1).2 rfl
  · simp [lollipopFactor, stickColour_ring]

/-- At a unit with fourth power `-1` the empty link has the coefficient `2 / (1 - A²)` in the
graph-like element of the loop of colour one. -/
theorem emptyIndicator_isGraphLikeElement_ring :
    ∀ (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = -1)
      (x : SkeinModule (thickenedOrientation o) ℂ A),
      IsGraphLikeElement ring (id : Fin 1 → Fin 1) o A (fun _ => 1) x →
        SkeinModule.emptyIndicator (thickenedOrientation o) ℂ A hA x =
          2 * (1 - (A : ℂ) ^ 2)⁻¹ := by
  rintro o A hA x ⟨-, z, y, hz, hy, rfl⟩
  rw [halfStickColouring_ring, StripGraphExamples.isColouredSkein_zero_iff] at hy
  subst hy
  have hz0 : SkeinModule.emptyIndicator (thickenedOrientation o) ℂ A hA (z 0) = 0 := by
    obtain ⟨L, hL, hx⟩ := hz 0
    rw [hx, map_sum]
    refine Finset.sum_eq_zero fun D _ => ?_
    obtain ⟨C, hC, hLC⟩ := hL D
    have hk : (0 : ℕ) < (Pi.single (id (0 : Fin 1)) 1 : Fin 1 → ℕ) 0 := by simp
    have hp : ring.endPoint _ 0 false ⟨0, hk⟩ ∈
        C ∩ (fun s => ring.strip 0 (if false then 1 else 0, s)) '' Icc (-1) 1 :=
      (hC.2.1 0 false).symm ▸ mem_range_self _
    rw [map_smul, SkeinModule.emptyIndicator_mk_of_nonempty _ _ _ hA, smul_zero]
    exact ⟨(ring.endPoint _ 0 false ⟨0, hk⟩, 0), by
      show _ ∈ (L D : Set (RingGraph.region × ℝ))
      rw [hLC]; exact ⟨hp.1, by norm_num⟩⟩
  have h1 : SkeinModule.emptyIndicator (thickenedOrientation o) ℂ A hA
      (1 : SkeinAlgebra o ℂ A) = 1 :=
    SkeinModule.emptyIndicator_mk_empty _ _ _ hA
  have h2 : (2 : SkeinAlgebra o ℂ A) = (2 : ℂ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  simp [lollipopFactor, stickColour_ring, hz0, h1, h2, mul_comm]

/-- At a unit with fourth power `-1` zero is not the graph-like element of the loop of colour
one. -/
theorem not_isGraphLikeElement_ring_zero :
    ∀ (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ), (A : ℂ) ^ 4 = -1 →
      ¬ IsGraphLikeElement ring (id : Fin 1 → Fin 1) o A (fun _ => 1)
        (0 : SkeinModule (thickenedOrientation o) ℂ A) := by
  intro o A hA h
  have h0 := emptyIndicator_isGraphLikeElement_ring o A hA 0 h
  rw [map_zero, eq_comm, mul_eq_zero, inv_eq_zero, sub_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact two_ne_zero h0
  · rw [pow_mul (A : ℂ) 2 2, ← h0] at hA
    norm_num at hA

/-- A graph that is no lollipop tree, as the theta graph, has no graph-like elements, though it
has coloured skeins. -/
theorem not_isGraphLikeElement_theta :
    ∀ (g : ℕ) (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : ℂˣ)
      (σ : Fin 3 → ℕ) (loop : Fin g → Fin 3) (x : SkeinModule (thickenedOrientation o) ℂ A),
      ¬ IsGraphLikeElement (ladder 3 le_rfl) loop o A σ x :=
  fun _ _ _ _ loop _ h => not_isLollipopTree_theta loop h.1

/-- A graph-like element exists only for colourings which are zero at every univalent vertex, so
that no colour of a point enters its power of `1 - A²`. -/
theorem colour_eq_zero_of_isGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) {G : StripGraph F nV nE}
    {loop : Fin g → Fin nE} {σ : Fin nE → ℕ} {x : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : IsGraphLikeElement G loop o A σ x) {v : Fin nV} (hv : (G.halfEdges v).card = 1)
    {h : Fin nE × Bool} (hh : h ∈ G.halfEdges v) : σ h.1 = 0 := by
  obtain ⟨⟨-, -, -, hloop, -, -⟩, -, y, -, hy, -⟩ := hx
  obtain ⟨h₀, hsing⟩ := Finset.card_eq_one.1 hv
  have hnl : ¬ ∃ i, loop i = h.1 := by
    rintro ⟨i, hi⟩
    have he := (hloop h.1).2 ⟨i, hi⟩
    have hmem : ∀ b, (h.1, b) ∈ G.halfEdges v := fun b => by
      have h' := (Finset.mem_filter.1 hh).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨e, c⟩ := h
      cases b <;> cases c <;> first | exact h' | exact he.trans h' | exact he.symm.trans h'
    have ht := hmem true
    have hf := hmem false
    rw [hsing, Finset.mem_singleton] at ht hf
    exact Bool.noConfusion (Prod.mk.inj (ht.trans hf.symm)).2
  rw [hsing, Finset.mem_singleton] at hh
  by_contra hne
  refine not_isColouredSkein_of_lt (hsing ▸ Finset.mem_singleton.2 hh) ?_ o A y hy
  rw [hsing, Finset.sum_singleton, ← hh,
    show halfStickColouring G loop σ h.1 = σ h.1 from dif_neg hnl]
  omega

/-- A colouring has at most one graph-like element. -/
theorem isGraphLikeElement_unique [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    (loop : Fin g → Fin nE) (σ : Fin nE → ℕ)
    {x y : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : IsGraphLikeElement G loop o A σ x) (hy : IsGraphLikeElement G loop o A σ y) :
    x = y := by
  have huniq : ∀ (colour : Fin nE → ℕ) (u v : SkeinModule (thickenedOrientation o) ℂ A),
      G.IsColouredSkein o A colour u → G.IsColouredSkein o A colour v → u = v := by
    rintro colour _ _ ⟨L, hL, rfl⟩ ⟨L', hL', rfl⟩
    refine Finset.sum_congr rfl fun D _ => congrArg _ ?_
    obtain ⟨C, hC, hCL⟩ := hL D
    obtain ⟨C', hC', hCL'⟩ := hL' D
    exact mk_eq_of_isState o ℂ A hC hC' hCL hCL'
  obtain ⟨-, z, w, hz, hw, rfl⟩ := hx
  obtain ⟨-, z', w', hz', hw', rfl⟩ := hy
  have hzz : z = z' := funext fun i => huniq _ _ _ (hz i) (hz' i)
  have hww : w = w' := huniq _ _ _ hw hw'
  rw [hzz, hww]

/-- In genus two with both loops coloured one and the stick two, no loop factor is left: the
graph-like element is the coloured graph itself times `(1 - A²)⁻¹`. -/
theorem exists_eq_smul_of_isGraphLikeElement_two
    (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (A : ℂˣ)
    {x : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : IsGraphLikeElement LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) o A ![1, 1, 2] x) :
    ∃ y, LollipopTwoGraph.graph.IsColouredSkein o A ![1, 1, 2] y ∧
      x = (1 - (A : ℂ) ^ 2)⁻¹ • y := by
  obtain ⟨-, z, y, -, hy, rfl⟩ := hx
  have hst : ∀ i,
      stickColour LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2] i = 2 := by
    unfold stickColour halfEdges LollipopTwoGraph.graph
    decide
  have hhalf : halfStickColouring LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2] =
      ![1, 1, 2] := by
    funext e
    unfold halfStickColouring
    split_ifs with h
    · rw [hst]
      obtain ⟨i, hi⟩ := h
      fin_cases i <;> simp at hi <;> subst hi <;> rfl
    · rfl
  refine ⟨y, hhalf ▸ hy, ?_⟩
  simp only [lollipopFactor, hst]
  simp [List.ofFn_succ]

/-- In genus two the colouring with loops one and stick two has exactly one graph-like
element. -/
theorem existsUnique_isGraphLikeElement_two
    (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (A : ℂˣ) :
    ∃! x, IsGraphLikeElement LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) o A ![1, 1, 2] x := by
  have hz : ∀ i : Fin 2, ∃ z, LollipopTwoGraph.graph.IsColouredSkein o A
      (Pi.single ((![0, 1] : Fin 2 → Fin 3) i) 1) z := fun i =>
    (existsUnique_isColouredSkein _ o A _
      (by fin_cases i <;> simp only [halfEdges, LollipopTwoGraph.graph] <;> decide)
      (by fin_cases i <;> simp only [halfEdges, LollipopTwoGraph.graph] <;> decide)).exists
  choose z hz using hz
  have hst : ∀ i,
      stickColour LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2] i = 2 := by
    unfold stickColour halfEdges LollipopTwoGraph.graph
    decide
  have hhalf : halfStickColouring LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2] =
      ![1, 1, 2] := by
    funext e
    unfold halfStickColouring
    split_ifs with h
    · rw [hst]
      obtain ⟨i, hi⟩ := h
      fin_cases i <;> simp at hi <;> subst hi <;> rfl
    · rfl
  obtain ⟨y, hy⟩ := (existsUnique_isColouredSkein LollipopTwoGraph.graph o A ![1, 1, 2]
    (by simp only [halfEdges, LollipopTwoGraph.graph]; decide)
    (by simp only [halfEdges, LollipopTwoGraph.graph]; decide)).exists
  exact ⟨_, ⟨isLollipopTree_two, z, y, hz, hhalf.symm ▸ hy, rfl⟩, fun x hx =>
    isGraphLikeElement_unique o A _ _ _ hx ⟨isLollipopTree_two, z, y, hz, hhalf.symm ▸ hy, rfl⟩⟩

/-- In genus two with loops coloured two and stick two each loop factor is left once: the exponent
is the colour of the loop less half that of the stick. -/
theorem isGraphLikeElement_two_loops_two
    (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (A : ℂˣ)
    (z : Fin 2 → SkeinAlgebra o ℂ A) (y : SkeinAlgebra o ℂ A)
    (hz : ∀ i, LollipopTwoGraph.graph.IsColouredSkein o A
      (Pi.single ((![0, 1] : Fin 2 → Fin 3) i) 1) (z i))
    (hy : LollipopTwoGraph.graph.IsColouredSkein o A ![1, 1, 2] y) :
    IsGraphLikeElement LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) o A ![2, 2, 2]
      ((1 - (A : ℂ) ^ 2)⁻¹ • ((1 - (A : ℂ) ^ 2)⁻¹ • (z 0 + 2) *
        ((1 - (A : ℂ) ^ 2)⁻¹ • (z 1 + 2)) * y)) := by
  have hst : ∀ i,
      stickColour LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![2, 2, 2] i = 2 := by
    unfold stickColour halfEdges LollipopTwoGraph.graph
    decide
  have hhalf : halfStickColouring LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![2, 2, 2] =
      ![1, 1, 2] := by
    funext e
    unfold halfStickColouring
    split_ifs with h
    · rw [hst]
      obtain ⟨i, hi⟩ := h
      fin_cases i <;> simp at hi <;> subst hi <;> rfl
    · fin_cases e
      · exact absurd ⟨0, rfl⟩ h
      · exact absurd ⟨1, rfl⟩ h
      · rfl
  refine ⟨isLollipopTree_two, z, y, hz, hhalf.symm ▸ hy, ?_⟩
  simp [lollipopFactor, hst, List.ofFn_succ]

/-- Three loops whose sticks meet in a vertex, in the disc with three holes, are a lollipop tree
of genus three. -/
theorem isLollipopTree_three :
    IsLollipopTree LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6) := by
  refine ⟨LollipopThreeGraph.nonempty_homeomorph_region,
    LollipopThreeGraph.isDeformationRetract_support,
    IsClosedLollipopShape.isLollipopShape ⟨by decide, ?_, Or.inr ⟨by decide, ?_⟩⟩⟩
  · simp only [LollipopThreeGraph.graph, Set.mem_range]; decide
  · simp only [halfEdges, LollipopThreeGraph.graph]; decide

/-- Three loops one and three sticks two are a small colouring at `7`. -/
theorem mem_lollipopColourings_three :
    ![1, 1, 1, 2, 2, 2] ∈
      lollipopColourings LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6) 7 := by
  refine ⟨fun i => ⟨1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · revert i; unfold stickColour halfEdges LollipopThreeGraph.graph; decide
  · revert i; decide
  · revert i; decide
  · intro v hv
    exact absurd hv (by revert v; simp only [halfEdges, LollipopThreeGraph.graph]; decide)
  · simp only [halfEdges, LollipopThreeGraph.graph]
    decide +kernel

/-- Three loops two and three sticks four are no small colouring at `7`: the sum twelve of the
colours at the vertex where the sticks meet exceeds `2 · 7 - 4`, and nothing else is amiss. -/
theorem notMem_lollipopColourings_three :
    ![2, 2, 2, 4, 4, 4] ∉
      lollipopColourings LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6) 7 := by
  rintro ⟨-, -, h⟩
  revert h
  simp only [halfEdges, LollipopThreeGraph.graph]
  decide +kernel

/-- In genus three with loops one and sticks two the loops keep their colours. -/
theorem halfStickColouring_three :
    halfStickColouring LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6)
      ![1, 1, 1, 2, 2, 2] = ![1, 1, 1, 2, 2, 2] := by
  have hst : ∀ i, stickColour LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6)
      ![1, 1, 1, 2, 2, 2] i = 2 := by
    unfold stickColour halfEdges LollipopThreeGraph.graph
    decide
  funext e
  unfold halfStickColouring
  split_ifs with h
  · rw [hst]
    obtain ⟨i, hi⟩ := h
    fin_cases i <;> simp at hi <;> subst hi <;> rfl
  · rfl

/-- In genus three with loops one and sticks two the halves of the stick colours have the odd sum
three and the exponent is rounded down: the graph-like element is the coloured tree times the
power `-1` of `1 - A²`, and not times the power `-2`. -/
theorem exists_eq_smul_of_isGraphLikeElement_three
    (o : Manifold.Orientation (𝓡 2) LollipopThreeGraph.region) (A : ℂˣ)
    {x : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : IsGraphLikeElement LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6) o A
      ![1, 1, 1, 2, 2, 2] x) :
    ∃ y, LollipopThreeGraph.graph.IsColouredSkein o A ![1, 1, 1, 2, 2, 2] y ∧
      x = (1 - (A : ℂ) ^ 2)⁻¹ • y := by
  obtain ⟨-, z, y, -, hy, rfl⟩ := hx
  have hst : ∀ i, stickColour LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6)
      ![1, 1, 1, 2, 2, 2] i = 2 := by
    unfold stickColour halfEdges LollipopThreeGraph.graph
    decide
  refine ⟨y, halfStickColouring_three ▸ hy, ?_⟩
  simp only [lollipopFactor, hst]
  simp [List.ofFn_succ]

/-- In genus three that colouring, whose halves have an odd sum, has exactly one graph-like
element. -/
theorem existsUnique_isGraphLikeElement_three
    (o : Manifold.Orientation (𝓡 2) LollipopThreeGraph.region) (A : ℂˣ) :
    ∃! x, IsGraphLikeElement LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6) o A
      ![1, 1, 1, 2, 2, 2] x := by
  have hz : ∀ i : Fin 3, ∃ z, LollipopThreeGraph.graph.IsColouredSkein o A
      (Pi.single ((![0, 1, 2] : Fin 3 → Fin 6) i) 1) z := fun i =>
    (existsUnique_isColouredSkein _ o A _
      (by fin_cases i <;> simp only [halfEdges, LollipopThreeGraph.graph] <;> decide)
      (by fin_cases i <;> simp only [halfEdges, LollipopThreeGraph.graph] <;> decide)).exists
  choose z hz using hz
  obtain ⟨y, hy⟩ := (existsUnique_isColouredSkein LollipopThreeGraph.graph o A
    ![1, 1, 1, 2, 2, 2]
    (by simp only [halfEdges, LollipopThreeGraph.graph]; decide)
    (by simp only [halfEdges, LollipopThreeGraph.graph]; decide)).exists
  rw [← halfStickColouring_three] at hy
  exact ⟨_, ⟨isLollipopTree_three, z, y, hz, hy, rfl⟩, fun x hx =>
    isGraphLikeElement_unique o A _ _ _ hx ⟨isLollipopTree_three, z, y, hz, hy, rfl⟩⟩

/-- A product of powers of multiples has the sum of the exponents as the power of the factor. -/
theorem prod_ofFn_smul_pow {R : Type*} [Ring R] [Algebra ℂ R] (c : ℂ) :
    ∀ {k : ℕ} (w : Fin k → R) (n : Fin k → ℕ),
      (List.ofFn fun i => (c • w i) ^ n i).prod =
        c ^ (∑ i, n i) • (List.ofFn fun i => w i ^ n i).prod := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro w n
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ,
      smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]

/-- Cleared of the powers of `1 - A²`, a graph-like element is the product of the powers
`(z_i + 2) ^ b_i` times the tree with halved loops, with `b_i` the colour of the loop less half
that of its stick: the power cleared is `∑ b_i + ⌊(∑ c_i) / 2⌋`. -/
theorem pow_smul_of_isGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (hA : (A : ℂ) ^ 2 ≠ 1)
    {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {σ : Fin nE → ℕ}
    {x : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : IsGraphLikeElement G loop o A σ x) :
    ∃ (z : Fin g → SkeinAlgebra o ℂ A) (y : SkeinAlgebra o ℂ A),
      (∀ i, G.IsColouredSkein o A (Pi.single (loop i) 1) (z i)) ∧
      G.IsColouredSkein o A (halfStickColouring G loop σ) y ∧
      (1 - (A : ℂ) ^ 2) ^ ((∑ i, (σ (loop i) - stickColour G loop σ i / 2)) +
          (∑ i, stickColour G loop σ i / 2) / 2) • (x : SkeinAlgebra o ℂ A) =
        (List.ofFn fun i => (z i + 2) ^ (σ (loop i) - stickColour G loop σ i / 2)).prod * y := by
  obtain ⟨-, z, y, hz, hy, rfl⟩ := hx
  refine ⟨z, y, hz, hy, ?_⟩
  rw [prod_ofFn_smul_pow, smul_mul_assoc, lollipopFactor, smul_smul, smul_smul, pow_add,
    inv_pow, inv_pow]
  have h : (1 - (A : ℂ) ^ 2) ≠ 0 := sub_ne_zero.2 (Ne.symm hA)
  field_simp
  simp

/-- A power of `w + c` is a combination of the powers of `w` up to that power. -/
theorem add_const_pow_mem_span {R : Type*} [Ring R] [Algebra ℂ R] (w : R) (c : ℂ) (n : ℕ) :
    (w + algebraMap ℂ R c) ^ n ∈ Submodule.span ℂ ((fun m => w ^ m) '' Set.Iic n) := by
  have hc : Commute w (algebraMap ℂ R c) := (Algebra.commutes c w).symm
  rw [hc.add_pow]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [show w ^ m * (algebraMap ℂ R c) ^ (n - m) * ((n.choose m : ℕ) : R) =
      (c ^ (n - m) * (n.choose m : ℕ)) • w ^ m by
    rw [Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
    exact ((hc.pow_pow m (n - m)).mul_right (Nat.commute_cast _ _)).eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm), rfl⟩)

/-- A product of powers of `w_i + c` is a combination of the products of no higher powers of the
`w_i`. -/
theorem prod_ofFn_add_const_pow_mem_span {R : Type*} [Ring R] [Algebra ℂ R] (c : ℂ) :
    ∀ {k : ℕ} (w : Fin k → R) (n : Fin k → ℕ),
      (List.ofFn fun i => (w i + algebraMap ℂ R c) ^ n i).prod ∈ Submodule.span ℂ
        ((fun m : Fin k → ℕ => (List.ofFn fun i => w i ^ m i).prod) '' Set.Iic n) := by
  intro k
  induction k with
  | zero => intro w n; exact Submodule.subset_span ⟨n, Set.mem_Iic.2 le_rfl, by simp⟩
  | succ k ih =>
    intro w n
    have h := Submodule.mul_mem_mul (add_const_pow_mem_span (w 0) c (n 0))
      (ih (fun i => w i.succ) fun i => n i.succ)
    rw [Submodule.span_mul_span] at h
    rw [List.ofFn_succ, List.prod_cons]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨Fin.cons a m, fun i => by
      induction i using Fin.cases with
      | zero => exact ha
      | succ i => exact hm i, by simp [List.ofFn_succ]⟩

/-- A graph-like element is a combination of the products `z ^ k` times its coloured tree with
`k_i ≤ b_i`, the exponents in each handle independently. -/
theorem mem_span_of_isGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {σ : Fin nE → ℕ}
    {x : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : IsGraphLikeElement G loop o A σ x) :
    ∃ (z : Fin g → SkeinAlgebra o ℂ A) (y : SkeinAlgebra o ℂ A),
      (∀ i, G.IsColouredSkein o A (Pi.single (loop i) 1) (z i)) ∧
      G.IsColouredSkein o A (halfStickColouring G loop σ) y ∧
      (x : SkeinAlgebra o ℂ A) ∈ Submodule.span ℂ
        ((fun k : Fin g → ℕ => (List.ofFn fun i => z i ^ k i).prod * y) ''
          Set.Iic fun i => σ (loop i) - stickColour G loop σ i / 2) := by
  obtain ⟨-, z, y, hz, hy, rfl⟩ := hx
  refine ⟨z, y, hz, hy, ?_⟩
  rw [prod_ofFn_smul_pow, smul_mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  have h := Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ y)
    (prod_ofFn_add_const_pow_mem_span 2 z fun i => σ (loop i) - stickColour G loop σ i / 2)
  rw [map_ofNat] at h
  rwa [Submodule.map_span, Set.image_image] at h

/-- Changing the colours of the loops alone changes neither the colours of their sticks nor the
colouring with halved loops. -/
theorem stickColour_congr {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
    (hG : IsLollipopShape G loop) {σ σ' : Fin nE → ℕ}
    (h : ∀ e, e ∉ Set.range loop → σ' e = σ e) :
    (∀ i, stickColour G loop σ' i = stickColour G loop σ i) ∧
      halfStickColouring G loop σ' = halfStickColouring G loop σ := by
  have hst : ∀ i, stickColour G loop σ' i = stickColour G loop σ i := fun i => by
    refine Finset.sum_congr rfl fun e he => h e.1 fun hr => ?_
    obtain ⟨he, hne⟩ := Finset.mem_filter.1 he
    have hl := (hG.2.1 (loop i)).2 ⟨i, rfl⟩
    have hl' := (hG.2.1 e.1).2 hr
    have hev : G.ends e.1 e.2 = G.ends (loop i) false := (Finset.mem_filter.1 he).2
    have hsub : ({(loop i, false), (loop i, true), (e.1, false), (e.1, true)} :
        Finset (Fin nE × Bool)) ⊆
        Finset.univ.filter fun x => G.ends x.1 x.2 = G.ends (loop i) false := by
      intro x hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have he' : ∀ b, G.ends e.1 b = G.ends (loop i) false := fun b => by
        cases b <;> rcases e with ⟨e, _ | _⟩ <;> first
          | exact hev | exact hl'.trans hev | exact hl'.symm.trans hev
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [rfl, hl.symm, he' false, he' true]
    have := (Finset.card_le_card hsub).trans (G.valence_le _)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at this <;> simp [Ne.symm hne] at this ⊢
  refine ⟨hst, funext fun e => ?_⟩
  unfold halfStickColouring
  split_ifs with he
  · rw [hst]
  · exact h e he

/-- The products `z ^ k` times the coloured tree, `k_i ≤ b_i`, span the same as the graph-like
elements `g(a, b', c)` with `b' ≤ b`: those of the colourings which differ on the loops only and
have there a colour between half that of the stick and that of the loop. -/
theorem span_eq_span_isGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (hA : (A : ℂ) ^ 2 ≠ 1)
    {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {σ : Fin nE → ℕ}
    {x : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : IsGraphLikeElement G loop o A σ x) :
    ∃ (z : Fin g → SkeinAlgebra o ℂ A) (y : SkeinAlgebra o ℂ A),
      (∀ i, G.IsColouredSkein o A (Pi.single (loop i) 1) (z i)) ∧
      G.IsColouredSkein o A (halfStickColouring G loop σ) y ∧
      Submodule.span ℂ ((fun k : Fin g → ℕ => (List.ofFn fun i => z i ^ k i).prod * y) ''
          Set.Iic fun i => σ (loop i) - stickColour G loop σ i / 2) =
        Submodule.span ℂ {x' : SkeinAlgebra o ℂ A | ∃ σ' : Fin nE → ℕ,
          (∀ e, e ∉ Set.range loop → σ' e = σ e) ∧
          (∀ i, stickColour G loop σ i / 2 ≤ σ' (loop i) ∧
            σ' (loop i) - stickColour G loop σ i / 2 ≤ σ (loop i) - stickColour G loop σ i / 2) ∧
          IsGraphLikeElement G loop o A σ' x'} := by
  obtain ⟨hlol, z, y, hz, hy, -⟩ := hx
  refine ⟨z, y, hz, hy, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hexp := Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ y)
      (prod_ofFn_add_const_pow_mem_span (-2) (fun i => z i + 2) k)
    rw [Submodule.map_span, Set.image_image] at hexp
    simp only [map_neg, map_ofNat, add_neg_cancel_right] at hexp
    refine Submodule.span_le.2 ?_ hexp
    rintro _ ⟨m, hm, rfl⟩
    let σ' : Fin nE → ℕ := fun e =>
      open Classical in
      if h : ∃ i, loop i = e then stickColour G loop σ h.choose / 2 + m h.choose else σ e
    have hoff : ∀ e, e ∉ Set.range loop → σ' e = σ e := fun e he => dif_neg he
    have hon : ∀ i, σ' (loop i) = stickColour G loop σ i / 2 + m i := fun i => by
      have h : ∃ j, loop j = loop i := ⟨i, rfl⟩
      simp only [σ', dif_pos h, hlol.2.2.1 h.choose_spec]
    obtain ⟨hst, hhalf⟩ := stickColour_congr hlol.2.2 hoff
    have hx' : IsGraphLikeElement G loop o A σ'
        (lollipopFactor G loop A σ' • ((List.ofFn fun i => ((1 - (A : ℂ) ^ 2)⁻¹ • (z i + 2)) ^
          (σ' (loop i) - stickColour G loop σ' i / 2)).prod * y)) :=
      ⟨hlol, z, y, hz, hhalf.symm ▸ hy, rfl⟩
    have hmem := Submodule.subset_span (R := ℂ) (s := {x' : SkeinAlgebra o ℂ A | ∃ σ' : Fin nE → ℕ,
        (∀ e, e ∉ Set.range loop → σ' e = σ e) ∧
        (∀ i, stickColour G loop σ i / 2 ≤ σ' (loop i) ∧
          σ' (loop i) - stickColour G loop σ i / 2 ≤ σ (loop i) - stickColour G loop σ i / 2) ∧
        IsGraphLikeElement G loop o A σ' x'})
      ⟨σ', hoff, fun i => ⟨by rw [hon]; omega, by
        rw [hon, Nat.add_sub_cancel_left]; exact (hm i).trans (hk i)⟩, hx'⟩
    simp only [hst, hon, Nat.add_sub_cancel_left, prod_ofFn_smul_pow, smul_mul_assoc,
      smul_smul] at hmem
    refine (Submodule.smul_mem_iff _ ?_).1 hmem
    have h : (1 - (A : ℂ) ^ 2) ≠ 0 := sub_ne_zero.2 (Ne.symm hA)
    simp [lollipopFactor, h]
  · rintro x' ⟨σ', hoff, hon, hx'⟩
    obtain ⟨hst, hhalf⟩ := stickColour_congr hlol.2.2 hoff
    rw [isGraphLikeElement_unique o A _ _ _ hx' ⟨hlol, z, y, hz, hhalf.symm ▸ hy, rfl⟩,
      prod_ofFn_smul_pow, smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have h := Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ y)
      (prod_ofFn_add_const_pow_mem_span 2 z fun i => σ' (loop i) - stickColour G loop σ' i / 2)
    rw [map_ofNat, Submodule.map_span, Set.image_image] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, fun i => (hk i).trans (by simp only [hst]; exact (hon i).2), rfl⟩

/-- Half the trunk's colour: that of the stick for one loop and one point, that of the edge to
the point for two loops and one point, zero without points. -/
theorem trunkHalf_values :
    (∀ σ : Fin 2 → ℕ, trunkHalf StickGraph.graph (![0] : Fin 1 → Fin 2) σ = σ 1 / 2) ∧
      (∀ σ : Fin 5 → ℕ, trunkHalf TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) σ = σ 4 / 2) ∧
      ∀ σ : Fin 1 → ℕ, trunkHalf ring (id : Fin 1 → Fin 1) σ = 0 := by
  classical
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ => ?_⟩
  · rw [trunkHalf, if_pos ⟨1, by simp only [halfEdges, StickGraph.graph]; decide⟩,
      show Finset.univ.filter (IsTrunk StickGraph.graph (![0] : Fin 1 → Fin 2)) = {1} from
        Finset.ext fun e => by simp [isTrunk_stick_iff], Finset.sum_singleton]
  · rw [trunkHalf, if_pos ⟨3, by simp only [halfEdges, TrunkGraph.graph]; decide⟩,
      show Finset.univ.filter (IsTrunk TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5)) = {4} from
        Finset.ext fun e => by simp [(isTrunk_trunk_iff e).1], Finset.sum_singleton]
  · exact if_neg fun ⟨v, hv⟩ => by
      rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring] at hv
      omega

/-- The trunk enters the power of `1 - A²`: sticks six and six with a trunk two give
`-⌊(6 - 1) / 2⌋ = -2` and not `-3`; a stick six that is the trunk gives `0`, and so do sticks two
with trunk two; without univalent vertices the factor is that of the absolute elements. -/
theorem relLollipopFactor_values (A : ℂˣ) :
    relLollipopFactor StickGraph.graph (![0] : Fin 1 → Fin 2) A ![3, 6] = 1 ∧
      relLollipopFactor TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) A ![1, 1, 2, 2, 2] = 1 ∧
      relLollipopFactor TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) A ![3, 3, 6, 6, 2] =
        ((1 - (A : ℂ) ^ 2)⁻¹) ^ 2 := by
  have h₁ : ∀ i, stickColour TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) ![1, 1, 2, 2, 2] i = 2 := by
    unfold stickColour halfEdges TrunkGraph.graph TrunkGraph.ends
    decide
  have h₃ : ∀ i, stickColour TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) ![3, 3, 6, 6, 2] i = 6 := by
    unfold stickColour halfEdges TrunkGraph.graph TrunkGraph.ends
    decide
  simp [relLollipopFactor, trunkHalf_values.1, trunkHalf_values.2.1, stickColour_stick, h₁, h₃]

/-- Without univalent vertices the factor is that of the elements without points. -/
theorem relLollipopFactor_eq (A : ℂˣ) {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
    (hv : ∀ v, (G.halfEdges v).card ≠ 1) (σ : Fin nE → ℕ) :
    relLollipopFactor G loop A σ = lollipopFactor G loop A σ := by
  rw [relLollipopFactor, lollipopFactor, trunkHalf, if_neg fun ⟨v, h⟩ => hv v h, Nat.sub_zero]

/-- The trunk lowers the power of `1 - A²`: for one loop coloured three with stick six to a point
coloured six the power is zero, and `-1` without the term `-e`, so the element is the coloured
graph itself. -/
theorem isColouredRelSkein_of_isRelGraphLikeElement_stick
    (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) {k : ℕ}
    {ξ : Fin k → ℝ → RingGraph.region × ℝ}
    {x : RelSkeinModule (thickenedOrientation o)
      (StickGraph.graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement StickGraph.graph (![0] : Fin 1 → Fin 2) o A ![3, 6] ξ x) :
    StickGraph.graph.IsColouredRelSkein o A ![3, 6] ξ x := by
  obtain ⟨-, T, y, -, hy, rfl⟩ := hx
  have hhalf : halfStickColouring StickGraph.graph (![0] : Fin 1 → Fin 2) ![3, 6] = ![3, 6] := by
    funext e
    unfold halfStickColouring
    split_ifs with h
    · rw [stickColour_stick]
      obtain ⟨i, hi⟩ := h
      fin_cases i
      simp at hi
      subst hi
      rfl
    · rfl
  rw [hhalf] at hy
  simpa [relLollipopFactor, loopExponent, stickColour_stick, trunkHalf_values.1] using hy

/-- With a point coloured six the stick graph has six cables of points: no element has fewer or
more. -/
theorem eq_six_of_isRelGraphLikeElement_stick
    (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) {k : ℕ}
    {ξ : Fin k → ℝ → RingGraph.region × ℝ}
    {x : RelSkeinModule (thickenedOrientation o)
      (StickGraph.graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement StickGraph.graph (![0] : Fin 1 → Fin 2) o A ![3, 6] ξ x) :
    k = 6 := by
  obtain ⟨⟨φ, -⟩, -⟩ := isColouredRelSkein_of_isRelGraphLikeElement_stick o A hx
  have h := Fintype.card_congr φ
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  simp only [Fintype.card_fin] at h
  have hends : StickGraph.graph.pointEnds = {(1, true)} := by
    simp only [pointEnds, halfEdges, StickGraph.graph]; decide
  rw [h, Finset.sum_coe_sort _ fun e : Fin 2 × Bool => (![3, 6] : Fin 2 → ℕ) e.1, hends,
    Finset.sum_singleton]
  rfl

/-- For two loops coloured one with sticks two and a trunk two to a point coloured two the power
is `⌊(2 - 1) / 2⌋ = 0`, and `-1` without the term `-e`. -/
theorem isColouredRelSkein_of_isRelGraphLikeElement_trunk
    (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (A : ℂˣ) {k : ℕ}
    {ξ : Fin k → ℝ → TwicePuncturedPlane.region × ℝ}
    {x : RelSkeinModule (thickenedOrientation o)
      (TrunkGraph.graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) o A ![1, 1, 2, 2, 2]
      ξ x) :
    TrunkGraph.graph.IsColouredRelSkein o A ![1, 1, 2, 2, 2] ξ x := by
  obtain ⟨-, T, y, -, hy, rfl⟩ := hx
  have hst : ∀ i, stickColour TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) ![1, 1, 2, 2, 2] i = 2 := by
    unfold stickColour halfEdges TrunkGraph.graph TrunkGraph.ends
    decide
  have hhalf : halfStickColouring TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) ![1, 1, 2, 2, 2] =
      ![1, 1, 2, 2, 2] := by
    funext e
    unfold halfStickColouring
    split_ifs with h
    · rw [hst]
      obtain ⟨i, hi⟩ := h
      fin_cases i <;> simp at hi <;> subst hi <;> rfl
    · rfl
  rw [hhalf] at hy
  simp only [relLollipopFactor, loopExponent, hst, trunkHalf_values.2.1]
  simpa [List.ofFn_succ] using hy

/-- The exponent of a hole is the colour of the loop less half the stick's, none left for loop
three and stick six. -/
theorem loopExponent_stick :
    loopExponent StickGraph.graph (![0] : Fin 1 → Fin 2) ![3, 6] 0 = 0 ∧
      loopExponent StickGraph.graph (![0] : Fin 1 → Fin 2) ![4, 2] 0 = 3 := by
  simp [loopExponent, stickColour_stick]

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The squeeze keeps height zero and carries the heights `±1` to `±1/4`. -/
theorem squeezeBelow_values (x : F) :
    squeezeBelow (x, (0 : ℝ)) = (x, 0) ∧ squeezeBelow (x, (1 : ℝ)) = (x, 1 / 4) ∧
      squeezeBelow (x, (-1 : ℝ)) = (x, -(1 / 4)) := by
  norm_num [squeezeBelow]

/-- The factor of a hole: for the zero circle it is `2 / (1 - A²)`, for the circle one it is
`3 / (1 - A²)`. -/
theorem loopFactor_values (A : ℂˣ) :
    loopFactor A (0 : Module.End ℂ ℂ) 1 = 2 * (1 - (A : ℂ) ^ 2)⁻¹ ∧
      loopFactor A (1 : Module.End ℂ ℂ) 1 = 3 * (1 - (A : ℂ) ^ 2)⁻¹ := by
  have h2 : (2 : Module.End ℂ ℂ) = (1 : Module.End ℂ ℂ) + 1 := one_add_one_eq_two.symm
  constructor <;> simp [loopFactor, h2] <;> ring

/-- An element with coloured points is a combination of the circles' actions `T ^ k` on its
coloured tree, with `k_i ≤ b_i`. -/
theorem mem_span_of_isRelGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
    {σ : Fin nE → ℕ} {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}
    {x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement G loop o A σ ξ x) :
    ∃ (T : Fin g → Module.End ℂ (RelSkeinModule (thickenedOrientation o)
        (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A))
      (y : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A),
      (∀ i, IsLoopAction G loop o A ξ i (T i)) ∧
      G.IsColouredRelSkein o A (halfStickColouring G loop σ) ξ y ∧
      x ∈ Submodule.span ℂ ((fun m : Fin g → ℕ => (List.ofFn fun i => T i ^ m i).prod y) ''
        Set.Iic fun i => σ (loop i) - stickColour G loop σ i / 2) := by
  obtain ⟨-, T, y, hT, hy, rfl⟩ := hx
  refine ⟨T, y, hT, hy, Submodule.smul_mem _ _ ?_⟩
  simp only [loopFactor, loopExponent]
  rw [prod_ofFn_smul_pow, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  have h := Submodule.mem_map_of_mem (f := LinearMap.applyₗ (R := ℂ) y)
    (prod_ofFn_add_const_pow_mem_span 2 T fun i => σ (loop i) - stickColour G loop σ i / 2)
  rw [map_ofNat, Submodule.map_span, Set.image_image] at h
  exact h

/-- **Without univalent vertices this gives back the graph-like elements**: the relative module
maps to the skein algebra, class of a link to its class, and each element with no coloured points
goes to the graph-like element. -/
theorem exists_linearMap_isGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    (loop : Fin g → Fin nE) (hv : ∀ v, (G.halfEdges v).card ≠ 1) (ξ : Fin 0 → ℝ → F × ℝ) :
    ∃ Φ : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A →ₗ[ℂ]
        SkeinAlgebra o ℂ A,
      (∀ (L : Set (F × ℝ)) (L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L →
        (L' : Set (F × ℝ)) = L →
          Φ (RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A L) =
            SkeinModule.mk (thickenedOrientation o) ℂ A L') ∧
      ∀ σ x, IsRelGraphLikeElement G loop o A σ ξ x → IsGraphLikeElement G loop o A σ (Φ x) := by
  obtain ⟨Φ, hΦ⟩ := FurtherTheory.exists_linearMap_absolute (thickenedOrientation o)
    (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A
  exact ⟨Φ, hΦ, fun _ _ hx =>
    FurtherTheory.isGraphLikeElement_of_isRelGraphLikeElement hv hΦ hx⟩

/-- The loop of the annulus has an element of every colour `a` in the relative module, and it
goes to `(1 - A²)⁻¹ (z + 2)` to the power `a`, `z` the band over the core circle. -/
theorem exists_isRelGraphLikeElement_ring (o : Manifold.Orientation (𝓡 2) RingGraph.region)
    (A : ℂˣ) (ξ : Fin 0 → ℝ → RingGraph.region × ℝ) (a : ℕ) :
    ∃ (x : RelSkeinModule (thickenedOrientation o) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A)
      (Φ : RelSkeinModule (thickenedOrientation o) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A
        →ₗ[ℂ] SkeinAlgebra o ℂ A)
      (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (RingGraph.region × ℝ)),
      (L : Set (RingGraph.region × ℝ)) = RingGraph.core ×ˢ Icc (-1) 1 ∧
      (∀ (K : Set (RingGraph.region × ℝ))
        (K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (RingGraph.region × ℝ)),
        IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ K →
        (K' : Set (RingGraph.region × ℝ)) = K →
          Φ (RelSkeinModule.mk (thickenedOrientation o) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A K) =
            SkeinModule.mk (thickenedOrientation o) ℂ A K') ∧
      IsRelGraphLikeElement ring (id : Fin 1 → Fin 1) o A (fun _ => a) ξ x ∧
      Φ x = ((1 - (A : ℂ) ^ 2)⁻¹ •
        ((SkeinModule.mk (thickenedOrientation o) ℂ A L : SkeinAlgebra o ℂ A) + 2)) ^ a := by
  obtain ⟨Φ, hspec, hΦ⟩ := exists_linearMap_isGraphLikeElement o A ring (id : Fin 1 → Fin 1)
    (fun v => by rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]; omega) ξ
  obtain ⟨x, hx⟩ :=
    FurtherTheory.exists_isRelGraphLikeElement_ring isLollipopTree_ring o A ξ a
  obtain ⟨L, hL, hg⟩ := exists_isGraphLikeElement_ring o A a
  exact ⟨x, Φ, L, hL, hspec, hx, isGraphLikeElement_unique o A _ _ _ (hΦ _ x hx) hg⟩

/-- At a unit with fourth power `-1` the element with no coloured points of the loop of colour one
goes, under a map sending the class of a link to its class, to a skein in which the empty link has
the coefficient `2 / (1 - A²)`: the band acting is not empty. -/
theorem emptyIndicator_isRelGraphLikeElement_ring :
    ∀ (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = -1)
      (ξ : Fin 0 → ℝ → RingGraph.region × ℝ)
      (Φ : RelSkeinModule (thickenedOrientation o) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A
        →ₗ[ℂ] SkeinAlgebra o ℂ A),
      (∀ (L : Set (RingGraph.region × ℝ))
          (L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (RingGraph.region × ℝ)),
        IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L →
        (L' : Set (RingGraph.region × ℝ)) = L →
          Φ (RelSkeinModule.mk (thickenedOrientation o) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
              ℂ A L) = SkeinModule.mk (thickenedOrientation o) ℂ A L') →
      ∀ x, IsRelGraphLikeElement ring (id : Fin 1 → Fin 1) o A (fun _ => 1) ξ x →
        SkeinModule.emptyIndicator (thickenedOrientation o) ℂ A hA (Φ x) =
          2 * (1 - (A : ℂ) ^ 2)⁻¹ :=
  fun o A hA ξ Φ hΦ x hx => emptyIndicator_isGraphLikeElement_ring o A hA (Φ x)
    (FurtherTheory.isGraphLikeElement_of_isRelGraphLikeElement
      (fun v => by rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]; omega)
      hΦ hx)

/-- Without univalent vertices the choices of bands and states are harmless: two elements with no
coloured points of one colouring go to the same skein. -/
theorem map_eq_of_isRelGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    (loop : Fin g → Fin nE) (hv : ∀ v, (G.halfEdges v).card ≠ 1) {ξ : Fin 0 → ℝ → F × ℝ}
    (σ : Fin nE → ℕ)
    {x x' : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement G loop o A σ ξ x) (hx' : IsRelGraphLikeElement G loop o A σ ξ x') :
    ∀ Φ : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A →ₗ[ℂ]
        SkeinAlgebra o ℂ A,
      (∀ (L : Set (F × ℝ)) (L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L →
        (L' : Set (F × ℝ)) = L →
          Φ (RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A L) =
            SkeinModule.mk (thickenedOrientation o) ℂ A L') → Φ x = Φ x' :=
  fun _ hΦ => isGraphLikeElement_unique o A G loop σ
    (FurtherTheory.isGraphLikeElement_of_isRelGraphLikeElement hv hΦ hx)
    (FurtherTheory.isGraphLikeElement_of_isRelGraphLikeElement hv hΦ hx')

/-- With coloured points the choices are harmless: two graph-like elements of one colouring with
the same cables are equal, whatever bands, states and actions give them. -/
theorem eq_of_isRelGraphLikeElement [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    (loop : Fin g → Fin nE) (σ : Fin nE → ℕ) {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}
    {x x' : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement G loop o A σ ξ x) (hx' : IsRelGraphLikeElement G loop o A σ ξ x') :
    x = x' :=
  FurtherTheory.isRelGraphLikeElement_unique hx hx'

/-- For small colourings the term of the trunk is at most the sum of the `c_i`, so nothing is cut
off in the power: with one loop and a point it is that `c`, with two loops and a point the trunk
is admissible with the two sticks. -/
theorem trunkHalf_le (p : ℕ) :
    (∀ (point : Fin 2 → ℕ), ∀ σ ∈ lollipopColourings StickGraph.graph (![0] : Fin 1 → Fin 2) p point,
      trunkHalf StickGraph.graph (![0] : Fin 1 → Fin 2) σ =
        ∑ i, stickColour StickGraph.graph (![0] : Fin 1 → Fin 2) σ i / 2) ∧
      ∀ (point : Fin 4 → ℕ),
        ∀ σ ∈ lollipopColourings TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) p point,
          trunkHalf TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) σ ≤
            ∑ i, stickColour TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) σ i / 2 := by
  refine ⟨fun _ σ _ => by simp [trunkHalf_values.1, stickColour_stick], fun _ σ hσ => ?_⟩
  obtain ⟨hs, -, hadm⟩ := hσ
  obtain ⟨a, ha, -⟩ := hs 0
  obtain ⟨b, hb, -⟩ := hs 1
  have hst : ∀ i : Fin 2, stickColour TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) σ i =
      σ ((![2, 3] : Fin 2 → Fin 5) i) := by
    intro i
    have h : ∀ i : Fin 2, (TrunkGraph.graph.halfEdges (TrunkGraph.graph.ends
        ((![0, 1] : Fin 2 → Fin 5) i) false)).filter
          (fun h => h.1 ≠ (![0, 1] : Fin 2 → Fin 5) i) =
        (![{(2, false)}, {(3, true)}] : Fin 2 → Finset (Fin 5 × Bool)) i := by
      unfold halfEdges TrunkGraph.graph TrunkGraph.ends
      decide
    rw [stickColour, h i]
    fin_cases i <;> simp
  rw [hst] at ha hb
  have h2 : TrunkGraph.graph.halfEdges 2 = {(2, true), (3, false), (4, false)} := by
    simp only [halfEdges, TrunkGraph.graph, TrunkGraph.ends]; decide
  have h₁ : σ 4 ≤ σ 2 + σ 3 := by
    have := hadm 2 (by rw [h2]; decide) (2, true) (by rw [h2]; decide) (3, false)
      (by rw [h2]; decide) (4, false) (by rw [h2]; decide) (by decide) (by decide) (by decide)
    exact this.2.2.2.1
  rw [trunkHalf_values.2.1, Fin.sum_univ_two, hst, hst]
  simp at ha hb ⊢
  omega

/-- At a unit with fourth power `-1` zero is not the element with no coloured points of the loop
of colour one. -/
theorem not_isRelGraphLikeElement_ring_zero (o : Manifold.Orientation (𝓡 2) RingGraph.region)
    (A : ℂˣ) (hA : (A : ℂ) ^ 4 = -1) (ξ : Fin 0 → ℝ → RingGraph.region × ℝ) :
    ¬ IsRelGraphLikeElement ring (id : Fin 1 → Fin 1) o A (fun _ => 1) ξ 0 := by
  obtain ⟨Φ, -, hΦ⟩ := exists_linearMap_isGraphLikeElement o A ring (id : Fin 1 → Fin 1)
    (fun v => by rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]; omega) ξ
  exact fun h => not_isGraphLikeElement_ring_zero o A hA (map_zero Φ ▸ hΦ _ 0 h)

/-- A graph that is no lollipop tree has no elements with coloured points. -/
theorem not_isRelGraphLikeElement_theta (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (A : ℂˣ) (σ : Fin 3 → ℕ) (loop : Fin g → Fin 3) {k : ℕ}
    (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (x : RelSkeinModule (thickenedOrientation o)
      ((ladder 3 le_rfl).pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A) :
    ¬ IsRelGraphLikeElement (ladder 3 le_rfl) loop o A σ ξ x :=
  fun h => not_isLollipopTree_theta loop h.1

/-- **Example with coloured points.** On the loop with a forked stick, with two points of colour
one and the trunk zero, the loop coloured one is a small colouring at `5`, and the graph-like
element exists for every colour of the loop; for the colour zero it is one flat band, from one
point through the fork to the other. -/
theorem exists_isRelGraphLikeElement_fork (o : Manifold.Orientation (𝓡 2) RingGraph.region)
    (A : ℂˣ) :
    (![1, 0, 1, 1] : Fin 4 → ℕ) ∈
        lollipopColourings ForkGraph.graph (![0] : Fin 1 → Fin 4) 5 (fun _ => 1) ∧
      ∃ (ξ : Fin 2 → ℝ → RingGraph.region × ℝ) (a : ℝ × ℝ → RingGraph.region × ℝ),
        (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i t).2 = 0) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = ξ 0 (-t) ∧ a (1, t) = ξ 1 t) ∧
        IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ForkGraph.graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
          (a '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
        ∀ c : ℕ, ∃ x, IsRelGraphLikeElement ForkGraph.graph (![0] : Fin 1 → Fin 4) o A
            ![c, 0, 1, 1] ξ x ∧
          (c = 0 → x = RelSkeinModule.mk (thickenedOrientation o)
            (ForkGraph.graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A
            (a '' (Icc 0 1 ×ˢ Icc (-1) 1))) := by
  refine ⟨⟨fun i => ⟨0, ?_, ?_⟩, ?_, fun v h3 a ha b hb c hc hab hbc hca => ?_⟩,
    FurtherTheory.ForkBand.points, FurtherTheory.ForkBand.band, fun _ _ _ => rfl, fun t ht => ?_,
    FurtherTheory.ForkBand.isRelFramingOf_band.1,
    FurtherTheory.ForkBand.exists_isRelGraphLikeElement isLollipopTree_fork o A⟩
  · fin_cases i
    have hf : (ForkGraph.graph.halfEdges (ForkGraph.graph.ends 0 false)).filter
        (fun h => h.1 ≠ 0) = {((1 : Fin 4), false)} := by
      simp only [halfEdges, ForkGraph.graph]; decide
    simp [stickColour, hf]
  · fin_cases i; simp
  · simp only [halfEdges, ForkGraph.graph, ForkGraph.ends]; decide
  · have key : ∀ v : Fin 4, ∀ a b c : Fin 4 × Bool, ForkGraph.ends a.1 a.2 = v →
        ForkGraph.ends b.1 b.2 = v → ForkGraph.ends c.1 c.2 = v → a ≠ b → b ≠ c →
        c ≠ a → TuraevViro.Admissible 5 ((![1, 0, 1, 1] : Fin 4 → ℕ) a.1)
          ((![1, 0, 1, 1] : Fin 4 → ℕ) b.1) ((![1, 0, 1, 1] : Fin 4 → ℕ) c.1) := by
      decide
    exact key v a b c (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      (Finset.mem_filter.1 hc).2 hab hbc hca
  · exact FurtherTheory.ForkBand.band_ends t

end WRT.LollipopTreeSanity

end

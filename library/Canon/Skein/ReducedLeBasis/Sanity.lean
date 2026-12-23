/-
Tests for the bad arc components of a stated diagram and for the increasing basis of the reduced
stated skein algebra.
-/
import Canon.Skein.ReducedLeBasis
import Canon.Skein.IncreasingState.Sanity
import Canon.Lemmas.Skein.CornerOrder
import Canon.Lemmas.Skein.StripCornerOrder
import Canon.Lemmas.Skein.CornerPairOrder
import Canon.Lemmas.Skein.PuncturedFarChart

/-!
# Tests for the increasing basis of the reduced stated skein algebra

* Bad arc components: a bad arc component has an end with the state `-` and an end with the
  state `+` on one component of the diagram, so a tangle all of whose ends have one state has
  none; a compact surface has no boundary puncture and so no bad arc component.
* The link with the ideal of bad arcs: every bad arc of an oriented surface
  (`Skein.StatedTangle.IsBadArc`), a generator of the ideal by which the reduced stated skein
  algebra is the quotient, has a bad arc component, cut off by its smooth chart at the puncture;
  so a bad arc is never a diagram of the basis.
* The diagrams of the basis: the empty tangle is one; a positively ordered tangle over a simple
  diagram all of whose ends have one state is one; on a compact surface the condition on bad
  arcs is empty; in a diagram of the basis, of two ends on one edge with the states `-` and `+`
  the end with the state `-` is the lower one.
* The bigon, the strip `[0, 1] × ℝ` with the orientation of the plane, has two boundary
  punctures, its two ends.  The arc across it with the state `-` on the left edge and `+` on
  the right edge is a bad arc at the upper end and, for the chart at the upper end, the arc with
  the states `+`, `-` is not one: the order of the two states matters.  The arc with the states
  `+`, `-` is a bad arc at the lower end.  So the arc across the bigon is a diagram of the basis
  exactly when its two ends have the same state, and then its class is an element of the basis
  (`leBasis_strip_F9`, `leBasis_strip_badArc_F9`).
* The closed annulus `[0, 1] × Circle`: its radial arc is a diagram of the basis for all four
  states of its ends, for every orientation; with the state `-` at an end it is not a diagram
  of Müller's basis, so the two bases are different sets of diagrams.
* The half-plane without the origin has two boundary punctures, the origin and the point at
  infinity.  The arc around the origin is a diagram of the basis exactly when its two ends have
  the same state: with the states `-`, `+` it is a bad arc at the origin, with the states `+`,
  `-` it is a bad arc at the point at infinity, and in both cases its class is zero.  Over the
  field with nine elements the classes with the states `+ +` and `- -` are two different
  elements of the basis, neither is zero and the first is not the unit.
* Increasing states: two parallel arcs around the puncture, the inner one with the state `μ`
  and the outer one with the state `ν`, form a diagram of the basis exactly when `μ = ν`; the
  states have to increase along the edge that arrives at the puncture and along the edge that
  leaves it; for `μ = ν` their class is an element of the basis (`leBasis_cornerPair_F9`).
* The order of the heights: for the opposite orientation of the half-plane without the origin
  the same two parallel arcs, with one state, are not a diagram of the basis, because their
  heights decrease along the edges (`leBasis_cornerPair_neg_F9`).
* Surfaces without boundary: the diagrams of the basis are the stated tangles that stand
  vertically over a multicurve, and the increasing basis is Müller's basis, the usual basis of
  the skein algebra; the curves of coprime slope of the torus give elements of the basis.
* The increasing basis contains the unit, the class of the empty diagram; on the empty surface
  it is the unit alone; for the plane over `ZMod 13` at `r = 2` the elements `0` and `1 + 1`
  are not in it.
* Tangles that are not diagrams of the basis: the U-turn of the half-plane, a trivial arc; a
  framed link over the unit circle of the plane, a trivial loop; a stack of two tangles over a
  common point, which does not stand vertically over its projection.
-/

namespace Skein.ReducedLeBasisSanity

open scoped Manifold ContDiff Topology

open Set Skein.MullerBasisSanity Skein.IncreasingStateSanity Skein.HalfPlaneBoundary
  Skein.StripBoundary Skein.PuncturedHalfPlane Skein.PuncturedBoundary

/-! ### All oriented surfaces -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **The two states of a bad arc.**  If a chart at a boundary puncture cuts a bad arc off the
stated diagram of a tangle, the tangle has an end with the state `-` and an end with the state
`+`, over two points of one component of its diagram. -/
theorem exists_mem_ends_of_isBadArcComponentAt {T : StatedSurfaceTangle I S}
    {ψ : EuclideanHalfSpace 2 → S} (h : T.IsBadArcComponentAt o ψ) :
    ∃ x : S, ∃ p ∈ T.1.2 (-1), ∃ q ∈ T.1.2 1,
      p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x ∧
        q.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x := by
  obtain ⟨-, ⟨x, hx⟩, v, w, hv0, hv1, hw0, hw1, -, ⟨p, hp, hpv⟩, q, hq, hqw⟩ := h
  refine ⟨x, p, hp, q, hq, ?_, ?_⟩
  · rw [hx, hpv]
    refine mem_image_of_mem ψ ?_
    change 4 * v.1 0 = 1 - v.1 1 ^ 2
    rw [hv0, hv1]
    norm_num
  · rw [hx, hqw]
    refine mem_image_of_mem ψ ?_
    change 4 * w.1 0 = 1 - w.1 1 ^ 2
    rw [hw0, hw1]
    norm_num

/-- **One state, no bad arc.**  A stated tangle all of whose ends have one and the same state,
`+` or `-`, has no bad arc among the components of its diagram. -/
theorem not_isBadArcComponentAt_of_forall_eq {T : StatedSurfaceTangle I S} (ε : ℤˣ)
    (h : ∀ l, (T.1.2 l).Nonempty → l = ε) (ψ : EuclideanHalfSpace 2 → S) :
    ¬ T.IsBadArcComponentAt o ψ := by
  intro hb
  obtain ⟨x, p, hp, q, hq, -, -⟩ := exists_mem_ends_of_isBadArcComponentAt o hb
  have h1 := h (-1) ⟨p, hp⟩
  have h2 := h 1 ⟨q, hq⟩
  rw [← h2] at h1
  exact absurd h1 (by decide)

/-- **No puncture, no bad arc.**  A bad arc goes around a boundary puncture: on a compact
surface no stated diagram has a bad arc component. -/
theorem not_isBadArcComponentAt_of_compactSpace [CompactSpace S] (T : StatedSurfaceTangle I S)
    (ψ : EuclideanHalfSpace 2 → S) : ¬ T.IsBadArcComponentAt o ψ :=
  fun h => not_isCornerChart_of_compactSpace ψ h.1

/-- The empty tangle is an increasingly stated simple diagram without bad arcs. -/
theorem isReducedLeDiagram_empty :
    (StatedTangle.empty I (I.boundary S) ℤˣ).IsReducedLeDiagram o := by
  have hM := isMullerDiagram_empty (I := I) (S := S) o
  refine ⟨hM.1, hM.2.1, hM.2.2.1, isIncreasinglyStated_empty o, ?_⟩
  rintro ⟨ψ, hψ⟩
  obtain ⟨x, p, hp, -⟩ := exists_mem_ends_of_isBadArcComponentAt o hψ
  exact absurd hp (notMem_empty _)

/-- The unit of the reduced stated skein algebra, the class of the empty diagram, is an element
of the increasing basis. -/
theorem one_mem_leBasis [FiniteDimensional ℝ E] (R : Type*) [CommRing R] (r : Rˣ) :
    (1 : ReducedStatedSkein o R r) ∈ ReducedStatedSkein.leBasis o R r :=
  ⟨StatedTangle.empty I (I.boundary S) ℤˣ, isReducedLeDiagram_empty o,
    (map_one (ReducedStatedSkein.ofStatedSkein o R r)).symm⟩

/-- **The empty surface.**  On an empty surface the empty diagram is the only stated tangle, and
the increasing basis consists of the unit alone. -/
theorem leBasis_eq_singleton_of_isEmpty [FiniteDimensional ℝ E] [IsEmpty S] (R : Type*)
    [CommRing R] (r : Rˣ) :
    ReducedStatedSkein.leBasis o R r = {(1 : ReducedStatedSkein o R r)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 (one_mem_leBasis o R r))
  rintro x ⟨T, -, rfl⟩
  have hT : T = StatedTangle.empty I (I.boundary S) ℤˣ :=
    Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [hT]
  exact map_one (ReducedStatedSkein.ofStatedSkein o R r)

/-- **One state.**  A positively ordered stated tangle that stands vertically over a simple
diagram and all of whose ends have one and the same state, `+` or `-`, is an increasingly stated
simple diagram without bad arcs. -/
theorem isReducedLeDiagram_of_forall_eq {T : StatedSurfaceTangle I S} (ε : ℤˣ)
    (hD : IsSimpleDiagram I (Prod.fst '' T.1.1))
    (hv : ∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) (hpos : T.IsPositivelyOrdered o)
    (h : ∀ l, (T.1.2 l).Nonempty → l = ε) : T.IsReducedLeDiagram o :=
  ⟨hD, hv, hpos, isIncreasinglyStated_of_forall_eq o ε h,
    fun ⟨ψ, hψ⟩ => not_isBadArcComponentAt_of_forall_eq o ε h ψ hψ⟩

/-- **Compact surfaces.**  A compact surface has no boundary puncture, so the condition on bad
arcs is empty: the increasingly stated simple diagrams without bad arcs are the positively
ordered stated tangles over simple diagrams whose state is increasing. -/
theorem isReducedLeDiagram_iff_of_compactSpace [CompactSpace S] {T : StatedSurfaceTangle I S} :
    T.IsReducedLeDiagram o ↔ IsSimpleDiagram I (Prod.fst '' T.1.1) ∧
      (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧ T.IsPositivelyOrdered o ∧
      T.IsIncreasinglyStated o :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
    fun ⟨ψ, hψ⟩ => not_isBadArcComponentAt_of_compactSpace o T ψ hψ⟩⟩

/-- **The states and the heights.**  In an increasingly stated simple diagram without bad arcs,
of two ends on one boundary edge, one with the state `-` and one with the state `+`, the end
with the state `-` is the lower one. -/
theorem snd_lt_snd_of_isReducedLeDiagram {T : StatedSurfaceTangle I S}
    (hT : T.IsReducedLeDiagram o) {p q : S × ℝ} (hp : p ∈ T.1.2 (-1)) (hq : q ∈ T.1.2 1)
    (h : BoundaryPrecedes o p.1 q.1 ∨ BoundaryPrecedes o q.1 p.1) : p.2 < q.2 :=
  snd_lt_snd_of_isPositivelyOrdered_of_isIncreasinglyStated o hT.2.2.1 hT.2.2.2.1 hp hq h

end General

/-! ### The bad arcs of the reduced stated skein algebra -/

section BadArc

open Skein.CornerProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **The generators of the ideal.**  A corner arc with the states `-`, `+` of the oriented
surface `S`, the standard picture of a bad arc, whose class is a generator of the ideal by
which the reduced stated skein algebra is the quotient, has a bad arc component: the smooth
orientation-preserving chart at the boundary puncture that gives the bad arc cuts it off. -/
theorem exists_isBadArcComponentAt_of_isBadArc [FiniteDimensional ℝ E]
    {T : StatedSurfaceTangle I S} (h : T.IsCornerArc o (-1) 1) :
    ∃ ψ, IsOrientedCorner o ψ ∧ T.IsBadArcComponentAt o ψ := by
  obtain ⟨ψ, f, hψ, -, hB, hE⟩ := h
  have hp : (ψ (bd (-1)), f 0) ∈ T.1.2 (-1) := by
    rw [hE]
    exact Or.inl (Or.inr ⟨map_mem_image_cornerStart ψ f, rfl⟩)
  have hq : (ψ (bd 1), f 1) ∈ T.1.2 1 := by
    rw [hE]
    exact Or.inr ⟨map_mem_image_cornerEnd ψ f, rfl⟩
  refine ⟨ψ, hψ, isCornerChart_of_isOrientedCorner o hψ, ⟨ψ (bd 1), ?_⟩, bd (-1), bd 1,
    by simp only [bd, pt_val_zero], by simp only [bd, pt_val_one],
    by simp only [bd, pt_val_zero], by simp only [bd, pt_val_one],
    fun u hu0 hu hu1 => boundaryPrecedes_of_isOrientedCorner hψ (by simp only [bd, pt_val_zero])
      (by simp only [bd, pt_val_one]) hu0 hu hu1,
    ⟨_, hp, rfl⟩, ⟨_, hq, rfl⟩⟩
  rw [hB, fst_image_map_cornerArc]
  exact (isPreconnected_image_cornerCurve hψ.1.continuousOn).connectedComponentIn
    (mem_image_of_mem ψ (bd_mem_cornerCurve (by norm_num)))

/-- **A bad arc is not a diagram of the basis.**  A corner arc with the states `-`, `+` of an
oriented surface is not an increasingly stated simple diagram without bad arcs. -/
theorem not_isReducedLeDiagram_of_isBadArc [FiniteDimensional ℝ E]
    {T : StatedSurfaceTangle I S} (h : T.IsCornerArc o (-1) 1) :
    ¬ T.IsReducedLeDiagram o := by
  obtain ⟨ψ, -, hψ⟩ := exists_isBadArcComponentAt_of_isBadArc o h
  exact fun hT => hT.2.2.2.2 ⟨ψ, hψ⟩

end BadArc

/-! ### The arc across the bigon -/

section Strip

open Skein.StripCorner

/-- The segment across the strip is the component of the point `(0, 0)` in the diagram of the
arc across the strip. -/
theorem connectedComponentIn_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    connectedComponentIn (Prod.fst '' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1) (leftPt 0) =
      crossSegment := by
  rw [fst_image_stripTangle]
  exact isPreconnected_crossSegment.connectedComponentIn rfl

/-- **A bad arc at the upper end of the bigon.**  The arc across the bigon with the state `-`
on the left edge and the state `+` on the right edge is a bad arc at the upper end of the strip:
the right edge runs upwards and arrives at this puncture, and the left edge leaves it. -/
theorem isBadArcComponentAt_strip (h₀ h₁ r : ℝ) (hr : 0 < r) :
    (stripTangle h₀ h₁ r hr (-1 : ℤˣ) 1).IsBadArcComponentAt Bigon.orientation
      StripCorner.chart := by
  refine ⟨isCornerChart_chart, ⟨leftPt 0, ?_⟩, bpt (-1), bpt 1, bpt_val_zero _, bpt_val_one _,
    bpt_val_zero _, bpt_val_one _, fun u hu0 hu hu1 => ?_,
    ⟨_, left_mem_stripTangle_ends hr (-1) 1, ?_⟩, ⟨_, right_mem_stripTangle_ends hr (-1) 1, ?_⟩⟩
  · rw [connectedComponentIn_strip, chart_image_cornerCurve]
  · rw [eq_bpt hu0, chart_bpt_pos one_pos, chart_bpt_pos hu]
    refine boundaryPrecedes_right ?_
    rw [Real.log_one]
    linarith [Real.log_neg hu hu1]
  · rw [chart_bpt_neg (by norm_num)]
    simp [leftPt]
  · rw [chart_bpt_pos one_pos]
    simp [rightPt]

/-- **The other order of the states at the same puncture.**  The arc across the bigon with the
state `+` on the left edge and the state `-` on the right edge is not a bad arc at the upper end
of the strip: there the state `+` lies on the edge that leaves the puncture. -/
theorem not_isBadArcComponentAt_strip_one_neg (h₀ h₁ r : ℝ) (hr : 0 < r) :
    ¬ (stripTangle h₀ h₁ r hr (1 : ℤˣ) (-1)).IsBadArcComponentAt Bigon.orientation
      StripCorner.chart := by
  rintro ⟨-, -, v, w, hv0, hv1, -, -, -, ⟨p, hp, hpv⟩, -⟩
  rw [eq_bpt hv0, hv1, chart_bpt_neg (by norm_num)] at hpv
  obtain ⟨-, h | h⟩ := (mem_stripTangle_ends hr (1 : ℤˣ) (-1) (-1) p).1 hp
  · exact absurd h.1 (by decide)
  · have h1 : (p.1.1 : ℝ) = 0 := by
      rw [hpv]
      rfl
    rw [h.2.1] at h1
    exact one_ne_zero h1

/-- **A bad arc at the lower end of the bigon.**  The arc across the bigon with the state `+`
on the left edge and the state `-` on the right edge is a bad arc at the lower end of the strip,
whose chart is the chart at the upper end followed by the rotation by a half turn: the left edge
runs downwards and arrives at this puncture. -/
theorem isBadArcComponentAt_strip_rotate (h₀ h₁ r : ℝ) (hr : 0 < r) :
    (stripTangle h₀ h₁ r hr (1 : ℤˣ) (-1)).IsBadArcComponentAt Bigon.orientation
      (Bigon.rotate ∘ StripCorner.chart) := by
  refine ⟨isCornerChart_rotate_comp_chart, ⟨leftPt 0, ?_⟩, bpt (-1), bpt 1, bpt_val_zero _,
    bpt_val_one _, bpt_val_zero _, bpt_val_one _, fun u hu0 hu hu1 => ?_,
    ⟨_, right_mem_stripTangle_ends hr 1 (-1), ?_⟩, ⟨_, left_mem_stripTangle_ends hr 1 (-1), ?_⟩⟩
  · rw [connectedComponentIn_strip, rotate_comp_chart_image_cornerCurve]
  · rw [eq_bpt hu0, Function.comp_apply, Function.comp_apply, chart_bpt_pos one_pos,
      chart_bpt_pos hu, rotate_rightPt, rotate_rightPt]
    refine boundaryPrecedes_left ?_
    rw [Real.log_one]
    linarith [Real.log_neg hu hu1]
  · rw [Function.comp_apply, chart_bpt_neg (by norm_num), rotate_leftPt]
    simp [rightPt]
  · rw [Function.comp_apply, chart_bpt_pos one_pos, rotate_rightPt]
    simp [leftPt]

/-- **The arc across the bigon.**  The arc across the bigon, the strip with the orientation of
the plane, is an increasingly stated simple diagram without bad arcs exactly when its two ends
have the same state: with two different states it is a bad arc, at the upper end of the strip
for the states `-`, `+` and at the lower end for the states `+`, `-`. -/
theorem isReducedLeDiagram_strip_iff (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).IsReducedLeDiagram Bigon.orientation ↔ ε₀ = ε₁ := by
  constructor
  · intro h
    by_contra hne
    rcases Int.units_eq_one_or ε₀ with rfl | rfl <;> rcases Int.units_eq_one_or ε₁ with rfl | rfl
    · exact hne rfl
    · exact h.2.2.2.2 ⟨_, isBadArcComponentAt_strip_rotate h₀ h₁ r hr⟩
    · exact h.2.2.2.2 ⟨_, isBadArcComponentAt_strip h₀ h₁ r hr⟩
    · exact hne rfl
  · rintro rfl
    refine isReducedLeDiagram_of_forall_eq _ ε₀ ?_ (ordConnected_stripTangle hr ε₀ ε₀)
      (isPositivelyOrdered_strip _ _ _ _ hr _ _) fun l hl => ?_
    · rw [fst_image_stripTangle]
      exact isSimpleDiagram_crossSegment
    · obtain ⟨p, hp⟩ := hl
      exact eq_of_mem_stripTangle_ends hr ε₀ hp

/-- The classes of the arc across the bigon with the states `+ +` and with the states `- -` are
elements of the increasing basis of the reduced stated skein algebra of the bigon. -/
theorem mk_strip_mem_leBasis (R : Type*) [CommRing R] (r : Rˣ) (h₀ h₁ w : ℝ) (hw : 0 < w)
    (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein Bigon.orientation R r
        (StatedSkein.mk Bigon.orientation R r (stripTangle h₀ h₁ w hw ε ε)) ∈
      ReducedStatedSkein.leBasis Bigon.orientation R r :=
  ⟨_, (isReducedLeDiagram_strip_iff h₀ h₁ w hw ε ε).2 rfl, rfl⟩

/-- **Which arcs across the bigon give elements of the basis.**  The arc across the bigon is one
of the diagrams whose classes form the increasing basis exactly when its two ends have the same
state, and then its class, over the field with nine elements `𝔽₃[i]` and for its unit `i`, is
an element of the increasing basis of the reduced stated skein algebra of the bigon. -/
theorem leBasis_strip_F9 (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    ((stripTangle h₀ h₁ w hw ε₀ ε₁).IsReducedLeDiagram Bigon.orientation ↔ ε₀ = ε₁) ∧
    (ε₀ = ε₁ →
      ReducedStatedSkein.ofStatedSkein Bigon.orientation F9 F9.i
          (StatedSkein.mk Bigon.orientation F9 F9.i (stripTangle h₀ h₁ w hw ε₀ ε₁)) ∈
        ReducedStatedSkein.leBasis Bigon.orientation F9 F9.i) := by
  refine ⟨isReducedLeDiagram_strip_iff h₀ h₁ w hw ε₀ ε₁, ?_⟩
  rintro rfl
  exact mk_strip_mem_leBasis F9 F9.i h₀ h₁ w hw ε₀

/-- **The four stated arcs across the bigon.**  Over the field with nine elements `𝔽₃[i]`, for
its unit `i`: the arcs across the bigon with the states `+ +` and `- -` give elements of the
increasing basis of the reduced stated skein algebra of the bigon.  The arc with the state `-`
on the left edge and `+` on the right edge is left out as a bad arc at the upper end of the
strip, which the left edge leaves and at which the right edge arrives; at this puncture the arc
with the states `+`, `-` is not a bad arc, and it is left out as a bad arc at the lower end. -/
theorem leBasis_strip_badArc_F9 (h₀ h₁ w : ℝ) (hw : 0 < w) :
    (∀ ε : ℤˣ,
      ReducedStatedSkein.ofStatedSkein Bigon.orientation F9 F9.i
          (StatedSkein.mk Bigon.orientation F9 F9.i (stripTangle h₀ h₁ w hw ε ε)) ∈
        ReducedStatedSkein.leBasis Bigon.orientation F9 F9.i) ∧
    (stripTangle h₀ h₁ w hw (-1 : ℤˣ) 1).IsBadArcComponentAt Bigon.orientation
      StripCorner.chart ∧
    ¬ (stripTangle h₀ h₁ w hw (1 : ℤˣ) (-1)).IsBadArcComponentAt Bigon.orientation
      StripCorner.chart ∧
    (stripTangle h₀ h₁ w hw (1 : ℤˣ) (-1)).IsBadArcComponentAt Bigon.orientation
      (Bigon.rotate ∘ StripCorner.chart) :=
  ⟨fun ε => mk_strip_mem_leBasis F9 F9.i h₀ h₁ w hw ε, isBadArcComponentAt_strip h₀ h₁ w hw,
    not_isBadArcComponentAt_strip_one_neg h₀ h₁ w hw, isBadArcComponentAt_strip_rotate h₀ h₁ w hw⟩

end Strip

/-! ### A radial arc of the annulus -/

section Annulus

open Skein.AnnulusArc

variable (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle))

/-- The radial arc of the closed annulus `[0, 1] × Circle` is increasingly stated, for every
orientation of the annulus and all states: its two ends lie on different boundary circles. -/
theorem isIncreasinglyStated_radial (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    (radialTangle h₀ h₁ r hr ε₀ ε₁).IsIncreasinglyStated o := by
  rintro l l' p hp q hq ⟨ψ, hψ, x, hxD, y, hyD, hx, hy, hyx, hpx, hqy⟩
  have h1 := AnnulusArc.fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx hy
  rw [hpx, hqy] at h1
  have h2 := fst_eq_of_mem_radialTangle hr ε₀ ε₁
    ((radialTangle h₀ h₁ r hr ε₀ ε₁).ends_subset_inter_boundary l hp).1
    ((radialTangle h₀ h₁ r hr ε₀ ε₁).ends_subset_inter_boundary l' hq).1 h1
  rw [← hpx, ← hqy] at h2
  rw [hψ.2.2.1 hxD hyD h2] at hyx
  exact absurd hyx (lt_irrefl _)

/-- **An arc between two boundary circles, with all four states.**  The radial arc of the
closed annulus is an increasingly stated simple diagram without bad arcs for every orientation
of the annulus and all states of its two ends: the ends lie on different boundary circles, and
the annulus, a compact surface, has no boundary puncture and so no bad arc. -/
theorem isReducedLeDiagram_radial (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    (radialTangle h₀ h₁ r hr ε₀ ε₁).IsReducedLeDiagram o := by
  refine (isReducedLeDiagram_iff_of_compactSpace o).2 ⟨?_, ordConnected_radialTangle hr ε₀ ε₁,
    isPositivelyOrdered_radial o _ _ _ hr _ _, isIncreasinglyStated_radial o _ _ _ hr _ _⟩
  rw [fst_image_radialTangle]
  exact isSimpleDiagram_radialSegment

/-- **The increasing basis is not Müller's basis.**  The radial arc of the closed annulus whose
end on the circle `{0} × Circle` has the state `-` is an increasingly stated simple diagram
without bad arcs, and it is not a stated simple diagram of Müller's basis. -/
theorem isReducedLeDiagram_radial_and_not_isMullerDiagram (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₁ : ℤˣ) :
    (radialTangle h₀ h₁ r hr (-1 : ℤˣ) ε₁).IsReducedLeDiagram o ∧
      ¬ (radialTangle h₀ h₁ r hr (-1 : ℤˣ) ε₁).IsMullerDiagram o :=
  ⟨isReducedLeDiagram_radial o h₀ h₁ r hr (-1) ε₁, not_isMullerDiagram_radial_neg o h₀ h₁ r hr ε₁⟩

/-- The classes of the radial arc of the closed annulus, with its product orientation, with
each of the four states of its two ends, are elements of the increasing basis. -/
theorem mk_radial_mem_leBasis (R : Type*) [CommRing R] (r : Rˣ) (ε₀ ε₁ : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) R r
        (StatedSkein.mk _ R r (radialTangle 0 0 1 one_pos ε₀ ε₁)) ∈
      ReducedStatedSkein.leBasis
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) R r :=
  ⟨_, isReducedLeDiagram_radial _ 0 0 1 one_pos ε₀ ε₁, rfl⟩

end Annulus

/-! ### The arcs around the puncture of the half-plane without the origin -/

section Puncture

open Skein.StripCorner

/-- **A corner arc with one state.**  The arc around the puncture of the half-plane without the
origin, with one and the same state at its two ends, `+` or `-`, is an increasingly stated
simple diagram without bad arcs. -/
theorem isReducedLeDiagram_cornerTangle (ε : ℤˣ) :
    (cornerTangle ε ε).IsReducedLeDiagram
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  refine isReducedLeDiagram_of_forall_eq _ ε ?_ (ordConnected_cornerTangle ε ε)
    (isPositivelyOrdered_cornerTangle ε ε) fun l hl => ?_
  · rw [fst_image_cornerTangle]
    exact isSimpleDiagram_image_cornerCurve.2
  · obtain ⟨p, hp⟩ := hl
    exact eq_of_mem_cornerTangle_ends ε hp

/-- **The bad arc.**  The arc around the puncture of the half-plane without the origin with the
state `-` on the edge that leaves the puncture and the state `+` on the edge that arrives at it
is a bad arc: it is not a diagram of the basis, and its class in the reduced stated skein
algebra is zero. -/
theorem not_isReducedLeDiagram_cornerTangle (R : Type*) [CommRing R] (r : Rˣ) :
    ¬ (cornerTangle (-1 : ℤˣ) 1).IsReducedLeDiagram
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        R r (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle (-1) 1)) = 0 :=
  ⟨not_isReducedLeDiagram_of_isBadArc _ (ReducedStatedSanity.isCornerArc_cornerTangle (-1) 1),
    (ReducedStatedSanity.ofStatedSkein_mk_cornerTangle R r).2⟩

/-- **A bad arc at the other puncture.**  The half-plane without the origin has a second
boundary puncture, the point at infinity, and the arc around the origin is also an arc around
it.  With the state `+` at its lower end, on the edge `x₁ < 0` that arrives at the point at
infinity, and the state `-` at its upper end, on the edge `x₁ > 0` that leaves it, the arc is a
bad arc at the point at infinity, for the chart `Skein.StripCorner.farChart`. -/
theorem isBadArcComponentAt_cornerTangle_far :
    (cornerTangle (1 : ℤˣ) (-1)).IsBadArcComponentAt
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) StripCorner.farChart := by
  refine ⟨isCornerChart_farChart, ⟨incl (bd 1), ?_⟩, bpt (-1), bpt 1, bpt_val_zero _,
    bpt_val_one _, bpt_val_zero _, bpt_val_one _,
    fun u hu0 hu hu1 => boundaryPrecedes_farChart hu0 hu hu1,
    ⟨_, high_mem_cornerTangle_ends 1 (-1), ?_⟩, ⟨_, low_mem_cornerTangle_ends 1 (-1), ?_⟩⟩
  · rw [fst_image_cornerTangle, farChart_image_cornerCurve]
    exact isPreconnected_image_cornerCurve.connectedComponentIn
      (incl_bd_mem_image_cornerCurve (by norm_num))
  · rw [farChart_bpt (by norm_num)]
    norm_num
  · rw [farChart_bpt one_ne_zero]
    norm_num

/-- **The arc around the puncture.**  The arc around the origin of the half-plane without the
origin is an increasingly stated simple diagram without bad arcs exactly when its two ends have
the same state: with the states `-`, `+` it is a bad arc at the origin, and with the states
`+`, `-` it is a bad arc at the point at infinity. -/
theorem isReducedLeDiagram_cornerTangle_iff (μ ν : ℤˣ) :
    (cornerTangle μ ν).IsReducedLeDiagram
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ↔ μ = ν := by
  constructor
  · intro h
    by_contra hne
    rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
    · exact hne rfl
    · exact h.2.2.2.2 ⟨_, isBadArcComponentAt_cornerTangle_far⟩
    · exact not_isReducedLeDiagram_of_isBadArc _ (ReducedStatedSanity.isCornerArc_cornerTangle (-1) 1) h
    · exact hne rfl
  · rintro rfl
    exact isReducedLeDiagram_cornerTangle μ

/-- **The diagrams left out have the class zero.**  The class of the arc around the origin of
the half-plane without the origin with two different states at its ends, which is not a
diagram of the basis, is zero in the reduced stated skein algebra. -/
theorem ofStatedSkein_mk_cornerTangle_eq_zero (R : Type*) [CommRing R] (r : Rˣ) {μ ν : ℤˣ}
    (h : ¬ (cornerTangle μ ν).IsReducedLeDiagram
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane)) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle μ ν)) = 0 := by
  rw [isReducedLeDiagram_cornerTangle_iff] at h
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · exact absurd rfl h
  · exact (ReducedStatedSanity.ofStatedSkein_mk_cornerTangle_pos_neg R r).2.2
  · exact (ReducedStatedSanity.ofStatedSkein_mk_cornerTangle R r).2
  · exact absurd rfl h

/-- The classes of the corner arc around the puncture of the half-plane without the origin,
with the state `+` at both ends and with the state `-` at both ends, are elements of the
increasing basis. -/
theorem mk_cornerTangle_mem_leBasis (R : Type*) [CommRing R] (r : Rˣ) (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle ε ε)) ∈
      ReducedStatedSkein.leBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r :=
  ⟨_, isReducedLeDiagram_cornerTangle ε, rfl⟩

/-- **Three different elements of the basis.**  Over the field with nine elements `𝔽₃[i]`, for
its unit `i`, the increasing basis of the reduced stated skein algebra of the half-plane
without the origin contains the unit, the class of the corner arc with the states `+ +` and the
class of the corner arc with the states `- -`; the two classes are different, neither is zero,
and the first is not the unit. -/
theorem leBasis_puncturedHalfPlane_F9 :
    (∀ ε : ℤˣ,
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle ε ε)) ∈
        ReducedStatedSkein.leBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle ε ε)) ≠ 0) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle 1 1)) ≠
        ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle (-1) (-1))) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerTangle 1 1)) ≠ 1 :=
  ⟨fun ε => ⟨mk_cornerTangle_mem_leBasis F9 F9.i ε,
      (mullerBasis_puncturedHalfPlane_F9.1 ε).2⟩,
    mullerBasis_puncturedHalfPlane_F9.2.1, mullerBasis_puncturedHalfPlane_F9.2.2⟩

/-- **The states increase along both edges.**  The two parallel arcs around the puncture of the
half-plane without the origin, the inner one with the state `μ` at both ends and the outer one
with the state `ν` at both ends, form an increasingly stated simple diagram without bad arcs
exactly when `μ = ν`.  On the edge that arrives at the puncture the end of the outer arc comes
first, so `ν ≤ μ`; on the edge that leaves it the end of the inner arc comes first, so
`μ ≤ ν`. -/
theorem isReducedLeDiagram_cornerPair_iff (μ ν : ℤˣ) :
    (cornerPair μ ν).IsReducedLeDiagram
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ↔ μ = ν := by
  constructor
  · intro h
    have h1 := h.2.2.2.1 μ ν _ (inner_mem_cornerPair_ends μ ν) _ (outer_mem_cornerPair_ends μ ν)
      boundaryPrecedes_curve_zero
    have h2 := h.2.2.2.1 ν μ _ (outer_high_mem_cornerPair_ends μ ν) _
      (inner_high_mem_cornerPair_ends μ ν) boundaryPrecedes_outerCurve_one
    exact Units.ext (le_antisymm h1 h2)
  · rintro rfl
    exact isReducedLeDiagram_of_forall_eq _ μ (isSimpleDiagram_cornerPair μ μ)
      (ordConnected_cornerPair μ μ) (isPositivelyOrdered_cornerPair μ μ)
      fun l hl => eq_of_mem_cornerPair_ends μ hl.choose_spec

/-- **The order of the heights.**  For the opposite orientation of the half-plane without the
origin both boundary edges run the other way, and the two parallel arcs around the puncture,
whose heights increase along the edges for the given orientation, are not a diagram of the
basis, although all their ends have one state: the heights of their ends decrease along the
edges. -/
theorem not_isReducedLeDiagram_cornerPair_neg (ε : ℤˣ) :
    ¬ (cornerPair ε ε).IsReducedLeDiagram
      (-(halfPlaneOrientation.restrictOpens puncturedHalfPlane)) := by
  intro h
  have h1 := h.2.2.1 _
    ((cornerPair ε ε).ends_subset_inter_boundary ε (inner_high_mem_cornerPair_ends ε ε)).1 _
    ((cornerPair ε ε).ends_subset_inter_boundary ε (outer_high_mem_cornerPair_ends ε ε)).1
    (boundaryPrecedes_neg boundaryPrecedes_outerCurve_one)
  norm_num at h1

/-- **Two parallel arcs and the increasing states.**  The two parallel arcs around the puncture
of the half-plane without the origin, the inner one with the state `μ` at both ends and the
outer one with the state `ν` at both ends, are one of the diagrams whose classes form the
increasing basis exactly when `μ = ν`, and then their class, over the field with nine elements
`𝔽₃[i]` and for its unit `i`, is an element of the increasing basis of the reduced stated skein
algebra of the half-plane without the origin. -/
theorem leBasis_cornerPair_F9 (μ ν : ℤˣ) :
    ((cornerPair μ ν).IsReducedLeDiagram
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ↔ μ = ν) ∧
    (μ = ν →
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
            F9.i (cornerPair μ ν)) ∈
        ReducedStatedSkein.leBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          F9 F9.i) :=
  ⟨isReducedLeDiagram_cornerPair_iff μ ν,
    fun h => ⟨_, (isReducedLeDiagram_cornerPair_iff μ ν).2 h, rfl⟩⟩

/-- **The basis is taken with the positive order.**  Over the field with nine elements
`𝔽₃[i]`, for its unit `i`, the class of the two parallel arcs around the puncture of the
half-plane without the origin with one state `ε` at all their ends is an element of the
increasing basis of the reduced stated skein algebra; for the opposite orientation of the
surface, for which the heights of the ends of the same tangle decrease along the boundary
edges, this tangle is not one of the diagrams whose classes form the increasing basis. -/
theorem leBasis_cornerPair_neg_F9 (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9
          F9.i (cornerPair ε ε)) ∈
      ReducedStatedSkein.leBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        F9 F9.i ∧
    ¬ (cornerPair ε ε).IsReducedLeDiagram
      (-(halfPlaneOrientation.restrictOpens puncturedHalfPlane)) :=
  ⟨⟨_, (isReducedLeDiagram_cornerPair_iff ε ε).2 rfl, rfl⟩,
    not_isReducedLeDiagram_cornerPair_neg ε⟩

end Puncture

/-! ### Surfaces without boundary -/

section Boundaryless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (r : Rˣ)

/-- **Surfaces without boundary.**  On a surface without boundary a stated tangle is an
increasingly stated simple diagram without bad arcs exactly when its projection is a multicurve,
a union of finitely many pairwise disjoint simple closed curves none of which bounds a disc,
over which it stands vertically: there are no ends, no states and no punctures. -/
theorem isReducedLeDiagram_iff_of_boundaryless {T : StatedSurfaceTangle I S} :
    T.IsReducedLeDiagram o ↔ Surface.IsMulticurve (Prod.fst '' T.1.1) ∧
      ∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected := by
  constructor
  · rintro ⟨hD, hv, -⟩
    exact ⟨isSimpleDiagram_iff_isMulticurve.1 hD, hv⟩
  · rintro ⟨hC, hv⟩
    have hM := (isMullerDiagram_iff_of_boundaryless o).2 ⟨hC, hv⟩
    refine ⟨hM.1, hv, hM.2.2.1, isIncreasinglyStated_of_boundaryless o T, ?_⟩
    rintro ⟨ψ, hψ⟩
    obtain ⟨x, p, hp, -⟩ := exists_mem_ends_of_isBadArcComponentAt o hψ
    rw [ends_eq_empty_of_boundaryless T (-1)] at hp
    exact absurd hp (notMem_empty _)

/-- **The two bases agree on surfaces without boundary.**  On a surface without boundary the
increasing basis and Müller's basis are the same set: the classes of the simple closed diagrams
without trivial loops, the usual basis of the skein algebra. -/
theorem leBasis_eq_mullerBasis_of_boundaryless [FiniteDimensional ℝ E] :
    ReducedStatedSkein.leBasis o R r = ReducedStatedSkein.mullerBasis o R r := by
  ext x
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, (isMullerDiagram_iff_of_boundaryless o).2
      ((isReducedLeDiagram_iff_of_boundaryless o).1 hT), rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, (isReducedLeDiagram_iff_of_boundaryless o).2
      ((isMullerDiagram_iff_of_boundaryless o).1 hT), rfl⟩

end Boundaryless

/-- **Closed curves.**  For all coprime integers `p` and `q` and all heights `a < b` there is a
framed link of the thickened torus whose points are those over the curve of slope `(p, q)` at
the heights between `a` and `b`; it is a diagram of the basis, for every orientation of the
torus, and its class is an element of the increasing basis of the skein algebra of the torus. -/
theorem exists_mem_leBasis_torusCurve
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (r : Rˣ) {p q : ℤ} (h : IsCoprime p q) {a b : ℝ} (hab : a < b) :
    ∃ T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      T.1.1 = torusCurve p q ×ˢ Icc a b ∧ T.IsReducedLeDiagram o ∧
        ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) ∈
          ReducedStatedSkein.leBasis o R r := by
  obtain ⟨T, hT, hM, -⟩ := exists_mem_mullerBasis_torusCurve o R r h hab
  have hL : T.IsReducedLeDiagram o :=
    (isReducedLeDiagram_iff_of_boundaryless o).2 ((isMullerDiagram_iff_of_boundaryless o).1 hM)
  exact ⟨T, hT, hL, T, hL, rfl⟩

/-- **Elements outside the basis.**  In the reduced stated skein algebra of the complex plane
over `ZMod 13`, at `r = 2`, for any of the two orientations of the plane, the unit is an element
of the increasing basis, and the elements `0` and `1 + 1` are not. -/
theorem leBasis_plane (b : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    (1 : ReducedStatedSkein (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13) twoZMod13) ∈
        ReducedStatedSkein.leBasis (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
          twoZMod13 ∧
      (0 : ReducedStatedSkein (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13) twoZMod13) ∉
        ReducedStatedSkein.leBasis (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
          twoZMod13 ∧
      (1 + 1 : ReducedStatedSkein (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13) twoZMod13) ∉
        ReducedStatedSkein.leBasis (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
          twoZMod13 := by
  rw [leBasis_eq_mullerBasis_of_boundaryless]
  exact mullerBasis_plane b

/-! ### Diagrams that are not simple, and tangles that are not diagrams -/

section NonExamples

/-- **A trivial arc.**  The U-turn of the half-plane is not a diagram of the basis, whatever its
heights and its states: it cuts off a half-disc. -/
theorem not_isReducedLeDiagram_uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    ¬ (uTurnTangle h₀ h₁ hh ε₀ ε₁).IsReducedLeDiagram halfPlaneOrientation := by
  intro h
  have hD := h.1
  rw [fst_image_uTurnTangle] at hD
  exact not_isSimpleDiagram_parabola.2 hD

/-- **A trivial loop.**  A framed link that stands over the unit circle of the plane is not a
diagram of the basis: the circle bounds a disc. -/
theorem not_isReducedLeDiagram_circle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    {T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ} (hT : Prod.fst '' T.1.1 = Metric.sphere (0 : ℂ) 1) :
    ¬ T.IsReducedLeDiagram o := by
  intro h
  have hD := h.1
  rw [hT] at hD
  exact not_isSimpleDiagram_unit_circle hD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **A stack is not a diagram.**  A stack of two stated tangles that have points over one and
the same point of the surface is not a diagram of the basis: it does not stand vertically over
its projection.  So the product of two elements of the basis is in general not given by a
diagram of the basis. -/
theorem not_isReducedLeDiagram_stack {T₁ T₂ : StatedSurfaceTangle I S} {z : S} {h₁ h₂ : ℝ}
    (hz₁ : (z, h₁) ∈ T₁.1.1) (hz₂ : (z, h₂) ∈ T₂.1.1) :
    ¬ (T₁.stack T₂).IsReducedLeDiagram o := by
  rintro ⟨-, hord, -⟩
  have hup : (z, Height.up h₁) ∈ (T₁.stack T₂).1.1 := Or.inl ⟨(z, h₁), hz₁, rfl⟩
  have hdown : (z, Height.down h₂) ∈ (T₁.stack T₂).1.1 := Or.inr ⟨(z, h₂), hz₂, rfl⟩
  have h0 : (z, (0 : ℝ)) ∈ (T₁.stack T₂).1.1 :=
    (hord z).out hdown hup ⟨(Height.down_neg h₂).le, (Height.up_pos h₁).le⟩
  rcases h0 with ⟨p, -, hp⟩ | ⟨p, -, hp⟩
  · exact (Height.up_pos p.2).ne' (congrArg Prod.snd hp)
  · exact (Height.down_neg p.2).ne (congrArg Prod.snd hp)

end NonExamples

end Skein.ReducedLeBasisSanity

/-
Tests for the sets of classes of simple, increasingly stated diagrams.
-/
import Canon.Skein.SimpleIncreasingClasses
import Canon.Skein.SimpleTangleDiagram.Sanity
import Canon.Lemmas.Skein.BigonParallelShadow
import Canon.Skein.OrderedAlong.Sanity
import Canon.Skein.HeightOrderState.Sanity
import Canon.Skein.DiagramDegree.Sanity
import Canon.Lemmas.Skein.HeightOrderState
import Canon.Lemmas.Skein.DiagramClasses
import Canon.Lemmas.Skein.HalfPlaneDiagrams
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Skein.BigonCrossedArcs
import Canon.Lemmas.Skein.HalfPlaneSingleArc
import Canon.Lemmas.Skein.StripArcShift
import Canon.Lemmas.Skein.TorusDiagram

/-!
# Tests for the sets of simple increasingly stated diagrams

The state of a diagram of a member increases with the height, whatever representative is chosen;
ordered diagrams stand in diagram position; the diagrams ordered along the induced orientation are
the positively ordered diagrams, with the same isotopies.  The empty diagram gives a member, and on the plane the only one.

Examples: two parallel arcs of the bigon give a member exactly when the state increases on both
edges: as the edges are oriented opposite ways, from the upper arc to the lower one on the left and
from the lower arc to the upper one on the right; the arc across the strip gives a member for every orientation of the boundary, the same
one wherever its end points lie on the two edges; the crossed
arcs and the trivial arc of the half-plane give no member, whatever diagram represents them.
The first axis of the torus, a closed curve that bounds no disc, gives a member.
-/

namespace Skein.SimpleIncreasingClassesSanity

open scoped Manifold ContDiff

open Set Skein.HalfPlaneBoundary Skein.StripBoundary Skein.MullerBasisSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {d : ConnectedComponents (I.boundary S) → ℤˣ}

/-- Isotopic positively ordered diagrams have increasing states together. -/
theorem hasIncreasingState_iff_of_isotopic {D D' : PositiveDiagram o}
    (h : PositiveDiagram.Isotopic D D') :
    D.1.HasIncreasingState ↔ D'.1.HasIncreasingState := by
  have key : ∀ D D' : PositiveDiagram o, PositiveDiagram.Isotopic D D' →
      D.1.HasIncreasingState → D'.1.HasIncreasingState := by
    rintro D D' ⟨n, m, c, a, σ, T, hsm, hT, rfl, rfl⟩ hinc
    exact hasIncreasingState_of_deformation hsm (fun u hu => (hT u hu).1.1)
      (congrArg Prod.snd (hT 0 (left_mem_Icc.2 zero_le_one)).2)
      (congrArg Prod.snd (hT 1 (right_mem_Icc.2 zero_le_one)).2) hinc
  exact ⟨key _ _ h, key _ _ h.symm⟩

/-- **Every representative.**  All diagrams of a class in `B(S)` have increasing states. -/
theorem hasIncreasingState_of_mk_mem {D : PositiveDiagram o}
    (h : PositiveDiagram.Class.mk D ∈ PositiveDiagram.simpleIncreasingClasses o) :
    D.1.HasIncreasingState := by
  obtain ⟨D', e, -, -, hinc⟩ := h
  exact (PositiveDiagram.Class.iff_of_mk_eq
    (P := fun D : PositiveDiagram o => D.1.HasIncreasingState)
    (fun _ _ => hasIncreasingState_iff_of_isotopic) e).1 hinc

/-- **Every representative.**  All diagrams of a class in `B(S; o)` have increasing states. -/
theorem hasIncreasingState_of_orderedMk_mem {D : OrderedDiagram o d}
    (h : OrderedDiagram.Class.mk D ∈ OrderedDiagram.simpleIncreasingClasses o d) :
    D.1.HasIncreasingState := by
  obtain ⟨D', e, -, -, hinc⟩ := h
  have key : ∀ D D' : OrderedDiagram o d, OrderedDiagram.Isotopic D D' →
      (D.1.HasIncreasingState ↔ D'.1.HasIncreasingState) := by
    rintro D D' ⟨n, m, c, a, σ, T, hsm, hT, rfl, rfl⟩
    have h0 := congrArg Prod.snd (hT 0 (left_mem_Icc.2 zero_le_one)).2
    have h1 := congrArg Prod.snd (hT 1 (right_mem_Icc.2 zero_le_one)).2
    refine ⟨hasIncreasingState_of_deformation hsm (fun u hu => (hT u hu).1.1) h0 h1,
      hasIncreasingState_of_deformation (σ := σ)
        (HalfPlaneBand.isSmoothBandDeformation_reverse hsm)
        (fun u hu => (hT (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1.1) ?_ ?_⟩
    · simp only [sub_zero]
      exact h1
    · simp only [sub_self]
      exact h0
  have e' := Quot.eqvGen_exact e
  have hiff : D'.1.HasIncreasingState ↔ D.1.HasIncreasingState := by
    clear hinc e
    induction e' with
    | rel D₁ D₂ hr => exact key D₁ D₂ hr
    | refl D₁ => exact Iff.rfl
    | symm D₁ D₂ _ ih => exact ih.symm
    | trans D₁ D₂ D₃ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hiff.1 hinc

/-- **Degree of a member.**  A simple increasingly stated positive diagram has no decreasing
pair, so its degree counts only its components and its boundary points. -/
theorem degree_of_isSimpleIncreasing {D : PositiveDiagram o} (h : D.IsSimpleIncreasing) :
    D.degree = Nat.card (ConnectedComponents D.1.1.1) +
      (Prod.fst '' D.1.1.1 ∩ I.boundary S).ncard := by
  have hdec : D.1.decreasingPairs o = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨x, y⟩ ⟨⟨k₁, m₁⟩, ⟨k₂, m₂⟩, hpq⟩
    have := HeightOrderStateSanity.isIncreasinglyStated_of_hasIncreasingState D.2.2 h.2.2
      1 (-1) _ m₂ _ m₁ hpq
    norm_num at this
  rw [PositiveDiagram.degree, h.1, hdec, ncard_empty, ncard_empty]
  omega

/-- **Diagram position.**  A diagram ordered along any signs stands in diagram position: it has
parameters with vertical framing whose shadows are immersed curves, so that no strand rises
vertically. -/
theorem exists_isDiagramPosition_of_orderedDiagram (D : OrderedDiagram o d) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → ℤˣ), D.1.1 = (bandSystemSet c a, bandEnds a σ) ∧
      IsDiagramPosition I (I.boundary S) c a ∧
      ∀ κ, ∀ t ∈ coreDomain n m κ, coreVelocity I c a κ t ≠ 0 := by
  obtain ⟨n, m, c, a, σ, h, hD⟩ := D.2.1
  exact ⟨n, m, c, a, σ, hD, h, h.2.2.2.1⟩

/-- The positively ordered diagrams as diagrams ordered along the induced orientation. -/
def orderedOfPositive (o : Manifold.Orientation I S) :
    PositiveDiagram o ≃ OrderedDiagram o (fun _ => 1) :=
  Equiv.subtypeEquivRight fun _ => OrderedAlongSanity.isOrderedAlong_one_iff.symm

/-- **The induced orientation.**  Diagrams ordered along the induced orientation are isotopic
exactly when they are isotopic as positively ordered diagrams. -/
theorem isotopic_orderedOfPositive_iff {D D' : PositiveDiagram o} :
    OrderedDiagram.Isotopic (orderedOfPositive o D) (orderedOfPositive o D') ↔
      PositiveDiagram.Isotopic D D' := by
  constructor
  · rintro ⟨n, m, c, a, σ, T, hsm, hT, h0, h1⟩
    exact ⟨n, m, c, a, σ, fun u => (orderedOfPositive o).symm (T u), hsm, hT,
      by simp [h0], by simp [h1]⟩
  · rintro ⟨n, m, c, a, σ, T, hsm, hT, h0, h1⟩
    exact ⟨n, m, c, a, σ, fun u => orderedOfPositive o (T u), hsm, hT,
      congrArg _ h0, congrArg _ h1⟩

variable (o d) in
/-- The empty diagram as a diagram ordered along any signs. -/
def orderedEmpty : OrderedDiagram o d :=
  ⟨(PositiveDiagram.empty o).1, OrderedAlongSanity.isOrderedAlong_empty d⟩

omit [IsManifold I ∞ S] in
/-- The empty tangle has no double point. -/
theorem doublePoints_empty :
    (StatedTangle.empty I (I.boundary S) ℤˣ).doublePoints = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨h₁, h, h₂, -, -, m₁, -, -⟩
  exact m₁

/-- **The empty diagram.**  Its class lies in `B(S)` and in `B(S; o)`. -/
theorem mk_empty_mem :
    PositiveDiagram.Class.mk (PositiveDiagram.empty o) ∈
        PositiveDiagram.simpleIncreasingClasses o ∧
      OrderedDiagram.Class.mk (orderedEmpty o d) ∈
        OrderedDiagram.simpleIncreasingClasses o d := by
  have himg : Prod.fst '' (StatedTangle.empty I (I.boundary S) ℤˣ).1.1 = ∅ := image_empty _
  refine ⟨⟨_, rfl, doublePoints_empty, ?_, HeightOrderStateSanity.hasIncreasingState_empty⟩,
    ⟨_, rfl, doublePoints_empty, fun x hx => ?_,
      HeightOrderStateSanity.hasIncreasingState_empty⟩⟩
  · change IsSimpleTangleDiagram I (Prod.fst '' (StatedTangle.empty I (I.boundary S) ℤˣ).1.1)
    rw [himg]
    exact SimpleTangleDiagramSanity.isSimpleTangleDiagram_empty
  · change x ∈ Prod.fst '' (StatedTangle.empty I (I.boundary S) ℤˣ).1.1 at hx
    rw [himg] at hx
    exact absurd hx (notMem_empty x)

end General

/-! ### The plane -/

/-- **The plane.**  Every loop of the plane bounds a disc, so both sets have the class of the
empty diagram as their only member. -/
theorem simpleIncreasingClasses_complex (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (d : ConnectedComponents ((𝓘(ℝ, ℂ)).boundary ℂ) → ℤˣ) :
    PositiveDiagram.simpleIncreasingClasses o =
        {PositiveDiagram.Class.mk (PositiveDiagram.empty o)} ∧
      OrderedDiagram.simpleIncreasingClasses o d =
        {OrderedDiagram.Class.mk (orderedEmpty o d)} := by
  have key : ∀ {C : Set ℂ}, IsSimpleTangleDiagram 𝓘(ℝ, ℂ) C → C = ∅ := fun h =>
    Surface.isMulticurve_complex_iff.1
      (SimpleTangleDiagramSanity.isSimpleTangleDiagram_iff_isMulticurve.1 h)
  constructor
  · refine eq_singleton_iff_unique_mem.2 ⟨(mk_empty_mem (d := d)).1, ?_⟩
    rintro _ ⟨D, rfl, -, hS, -⟩
    rw [PositiveDiagram.eq_empty_of_bands_eq_empty (image_eq_empty.1 (key hS))]
  · refine eq_singleton_iff_unique_mem.2 ⟨mk_empty_mem.2, ?_⟩
    rintro _ ⟨D, rfl, -, hS, -⟩
    have hb : D.1.1.1 = ∅ := by
      refine (image_eq_empty (f := Prod.fst)).1 ?_
      refine eq_empty_of_forall_notMem fun x hx => ?_
      exact (key (hS x hx)).subset (mem_connectedComponentIn hx)
    have he : (⟨D.1, D.2.1, fun p hp => absurd (hb.subset hp) (notMem_empty p)⟩ :
        PositiveDiagram o) = PositiveDiagram.empty o :=
      PositiveDiagram.eq_empty_of_bands_eq_empty hb
    refine congrArg OrderedDiagram.Class.mk (Subtype.ext ?_)
    exact congrArg (fun T => T.1) he

/-! ### Parallel and crossed arcs of the bigon -/

open Bigon

/-- The state of the two parallel arcs increases exactly when it does on each edge. -/
theorem hasIncreasingState_inftyDiagram_iff (σ : Fin 2 → Bool → ℤˣ) :
    (inftyDiagram σ).1.HasIncreasingState ↔
      (σ 0 false : ℤ) ≤ σ 1 false ∧ (σ 0 true : ℤ) ≤ σ 1 true := by
  rw [← HeightOrderStateSanity.hasIncreasingState_crossDiagram_iff σ]
  unfold StatedTangle.HasIncreasingState
  rw [inftyDiagram_ends]

/-- **Two parallel arcs.**  Their class lies in `B(S)` exactly when on each edge the state of
the end that comes first in the order is at most that of the other end. -/
theorem mk_inftyDiagram_mem_iff (σ : Fin 2 → Bool → ℤˣ) :
    PositiveDiagram.Class.mk (inftyDiagram σ) ∈
        PositiveDiagram.simpleIncreasingClasses Bigon.orientation ↔
      (σ 0 false : ℤ) ≤ σ 1 false ∧ (σ 0 true : ℤ) ≤ σ 1 true := by
  refine ⟨fun h => (hasIncreasingState_inftyDiagram_iff σ).1 (hasIncreasingState_of_mk_mem h),
    fun h => ⟨_, rfl, doublePoints_inftyTangle σ, ?_,
      (hasIncreasingState_inftyDiagram_iff σ).2 h⟩⟩
  rw [image_fst_inftyDiagram]
  exact isSimpleTangleDiagram_sideArcs.1

/-- **Two parallel arcs.**  Ordered along the induced orientation they give a member of
`B(S; o)` under the same condition on the states. -/
theorem orderedMk_inftyDiagram_mem_iff (σ : Fin 2 → Bool → ℤˣ) :
    OrderedDiagram.Class.mk (orderedOfPositive _ (inftyDiagram σ)) ∈
        OrderedDiagram.simpleIncreasingClasses Bigon.orientation (fun _ => 1) ↔
      (σ 0 false : ℤ) ≤ σ 1 false ∧ (σ 0 true : ℤ) ≤ σ 1 true := by
  refine ⟨fun h => (hasIncreasingState_inftyDiagram_iff σ).1
      (hasIncreasingState_of_orderedMk_mem h),
    fun h => ⟨_, rfl, doublePoints_inftyTangle σ, ?_,
      (hasIncreasingState_inftyDiagram_iff σ).2 h⟩⟩
  change ∀ x ∈ Prod.fst '' (inftyDiagram σ).1.1.1, IsSimpleTangleDiagram _
    (connectedComponentIn (Prod.fst '' (inftyDiagram σ).1.1.1) x)
  rw [image_fst_inftyDiagram]
  exact isSimpleTangleDiagram_sideArcs.2

/-- **The edges run opposite ways.**  Two parallel arcs join `(0, 8)` to `(1, 8)`, with the
states `a` on the left and `b` on the right, and `(0, -8)` to `(1, -8)`, with the states `c` and
`d`.  The induced orientation runs down the left edge and up the right edge, and the heights of
the ends follow it.  So the arcs give a member of `B(S; o)` exactly when `a ≤ c` on the left, from
the upper arc to the lower one, and `d ≤ b` on the right, from the lower arc to the upper one. -/
theorem exists_parallelArcs_mem_iff (a b c d : ℤˣ) :
    ∃ D : OrderedDiagram Bigon.orientation (fun _ => 1),
      Prod.fst '' D.1.1.1 = range (sideArc (-1)) ∪ range (sideArc 1) ∧
      (∀ l q, q ∈ D.1.1.2 l ↔
        (a = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
        (d = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
        (c = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = -8 ∧ |q.2 - 1| ≤ 1 / 4) ∨
        (b = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1| ≤ 1 / 4)) ∧
      (OrderedDiagram.Class.mk D ∈
          OrderedDiagram.simpleIncreasingClasses Bigon.orientation (fun _ => 1) ↔
        (a : ℤ) ≤ c ∧ (d : ℤ) ≤ b) := by
  refine ⟨orderedOfPositive _ (inftyDiagram ![fun e => bif e then d else a,
    fun e => bif e then b else c]), ?_, fun l q => ?_, ?_⟩
  · change Prod.fst '' (inftyDiagram _).1.1.1 = _
    rw [image_fst_inftyDiagram]
  · change q ∈ (inftyDiagram _).1.1.2 l ↔ _
    rw [inftyDiagram_ends, mem_crossDiagram_ends]
    simp
  · rw [orderedMk_inftyDiagram_mem_iff]
    simp

/-- **Constant states along two parallel arcs.**  If each arc has the same state at both of its
ends and the two arcs differ, the state decreases on one of the edges, so whichever of the arcs
has the state `+`, there is no member of `B(S; o)`. -/
theorem not_mem_parallelArcs_constant {D : OrderedDiagram Bigon.orientation (fun _ => 1)}
    (u v : ℤˣ) (huv : u ≠ v)
    (hD : ∀ l q, q ∈ D.1.1.2 l ↔
        (u = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
        (v = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
        (v = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = -8 ∧ |q.2 - 1| ≤ 1 / 4) ∨
        (u = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1| ≤ 1 / 4)) :
    OrderedDiagram.Class.mk D ∉
      OrderedDiagram.simpleIncreasingClasses Bigon.orientation (fun _ => 1) := by
  intro h
  have hinc := hasIncreasingState_of_orderedMk_mem h
  have hends : D.1.1.2 = (crossDiagram ![fun e => bif e then v else u,
      fun e => bif e then u else v]).1.1.2 := by
    funext l
    ext q
    rw [hD, mem_crossDiagram_ends]
    simp
  have hσ : (crossDiagram ![fun e => bif e then v else u,
      fun e => bif e then u else v]).1.HasIncreasingState := by
    unfold StatedTangle.HasIncreasingState at hinc ⊢
    rwa [← hends]
  have := (HeightOrderStateSanity.hasIncreasingState_crossDiagram_iff _).1 hσ
  simp at this
  exact huv (Units.ext (le_antisymm this.1 this.2))

/-- **The orientation of the boundary counts.**  The two parallel arcs of the bigon, at their
heights for the induced orientation, are not a diagram for the reversed orientation. -/
theorem not_exists_orderedDiagram_neg_inftyDiagram (σ : Fin 2 → Bool → ℤˣ) :
    ¬ ∃ D : OrderedDiagram Bigon.orientation (fun _ => -1), D.1 = (inftyDiagram σ).1 := by
  rintro ⟨⟨T, hT⟩, rfl⟩
  have hband : ∀ {l q}, q ∈ (crossDiagram σ).1.1.2 l → q ∈ (inftyDiagram σ).1.1.1 := by
    intro l q hq
    rw [← inftyDiagram_ends σ] at hq
    exact ((inftyDiagram σ).1.ends_subset_inter_boundary _ hq).1
  have hl : ((StripCorner.leftPt 8, (-1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (inftyDiagram σ).1.1.1 := hband ((mem_crossDiagram_ends σ (σ 0 false) _).2
    (Or.inl ⟨rfl, rfl, rfl, by norm_num⟩))
  have hl' : ((StripCorner.leftPt (-8), (1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (inftyDiagram σ).1.1.1 := hband ((mem_crossDiagram_ends σ (σ 1 false) _).2
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by norm_num⟩))))
  have := (OrderedAlongSanity.isOrderedAlong_neg_one_iff.1 hT).2 _ hl _ hl'
    (StripCorner.boundaryPrecedes_left (by norm_num))
  norm_num at this

/-- **Crossed arcs.**  A diagram with a double point is never simple. -/
theorem not_isSimpleIncreasing_crossDiagram (σ : Fin 2 → Bool → ℤˣ) :
    ¬ (crossDiagram σ).IsSimpleIncreasing := by
  rintro ⟨h, -⟩
  obtain ⟨z, h1, h0, h2⟩ := exists_mem_crossDiagram σ
  have hmem : z ∈ (crossDiagram σ).1.doublePoints :=
    ⟨-1, 0, 1, by norm_num, by norm_num, h2, h0, h1⟩
  rw [h] at hmem
  exact hmem

/-- **Every orientation of the boundary.**  The arc across the strip is a diagram for every
orientation of the boundary, and its class lies in the set `B(S; o)`, for all states. -/
theorem exists_stripTangle_mem (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (Icc (0 : ℝ) 1 × ℝ))
    (d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ)
    (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    ∃ D : OrderedDiagram o d, D.1 = stripTangle h₀ h₁ r hr ε₀ ε₁ ∧
      OrderedDiagram.Class.mk D ∈ OrderedDiagram.simpleIncreasingClasses o d := by
  let D : OrderedDiagram o d :=
    ⟨stripTangle h₀ h₁ r hr ε₀ ε₁, OrderedAlongSanity.isOrderedAlong_strip o h₀ h₁ r hr ε₀ ε₁ d⟩
  refine ⟨D, rfl, D, rfl, ?_, ?_, HeightOrderStateSanity.hasIncreasingState_strip h₀ h₁ r hr ε₀ ε₁⟩
  · change (stripTangle h₀ h₁ r hr ε₀ ε₁).doublePoints = ∅
    rw [(isDiagramPosition_stripPath hr).doublePoints_eq rfl,
      coreDoublePoints_stripPath]
  · change ∀ x ∈ Prod.fst '' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1, IsSimpleTangleDiagram _
      (connectedComponentIn (Prod.fst '' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1) x)
    rw [fst_image_stripTangle]
    intro x hx
    rw [isPreconnected_crossSegment.connectedComponentIn hx]
    exact SimpleTangleDiagramSanity.isSimpleTangleDiagram_crossSegment

/-! ### End points moved along the edges -/

/-- The tangle over the shifted path as an ordered diagram. -/
noncomputable def shiftDiagram
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ)
    (y : ℝ) (ε₀ ε₁ : ℤˣ) : OrderedDiagram o d :=
  ⟨shiftTangle y ε₀ ε₁, isOrderedAlong_shiftTangle o d y ε₀ ε₁⟩

/-- Sliding the arc along the two edges is an isotopy of ordered diagrams. -/
theorem isotopic_shiftDiagram
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ)
    (y₀ y₁ : ℝ) (ε₀ ε₁ : ℤˣ) :
    OrderedDiagram.Isotopic (shiftDiagram o d y₀ ε₀ ε₁) (shiftDiagram o d y₁ ε₀ ε₁) := by
  refine ⟨0, 1, fun _ i => i.elim0, fun u _ => shiftBand (y₀ + (y₁ - y₀) * u),
    fun _ b => bif b then ε₁ else ε₀,
    fun u => shiftDiagram o d (y₀ + (y₁ - y₀) * u) ε₀ ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩,
    fun u _ => ⟨isDiagramPosition_shiftBand _, rfl⟩, by simp, by simp⟩
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
      (fun p : ℝ × ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2.1) (univ ×ˢ bandRect) :=
    contMDiffOn_projIcc.comp
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1).contMDiff.contMDiffOn
      fun p hp => hp.2.1
  have hy : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => y₀ + (y₁ - y₀) * p.1) (univ ×ˢ bandRect) :=
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => y₀ + (y₁ - y₀) * p.1).contMDiff.contMDiffOn
  have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => 0 + (0 - 0) * p.2.1 + 1 * p.2.2) (univ ×ˢ bandRect) :=
    (by fun_prop : ContDiff ℝ ∞
      fun p : ℝ × ℝ × ℝ => 0 + (0 - 0) * p.2.1 + 1 * p.2.2).contMDiff.contMDiffOn
  exact (hproj.prodMk hy).prodMk hh

/-- **Isotopy, not equality.**  The arcs across the strip at all heights of the strip are
different diagrams, with different end points on the edges, but give one member of `B(S; o)`. -/
theorem orderedMk_shiftTangle_eq
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ)
    {y₀ y₁ : ℝ} (hy : y₀ ≠ y₁) (ε₀ ε₁ : ℤˣ) :
    ∃ D₀ D₁ : OrderedDiagram o d, D₀.1 = shiftTangle y₀ ε₀ ε₁ ∧ D₁.1 = shiftTangle y₁ ε₀ ε₁ ∧
      Disjoint (Prod.fst '' D₀.1.1.1) (Prod.fst '' D₁.1.1.1) ∧
      OrderedDiagram.Class.mk D₀ = OrderedDiagram.Class.mk D₁ ∧
      OrderedDiagram.Class.mk D₁ ∈ OrderedDiagram.simpleIncreasingClasses o d := by
  refine ⟨shiftDiagram o d y₀ ε₀ ε₁, shiftDiagram o d y₁ ε₀ ε₁, rfl, rfl, disjoint_left.2 ?_,
    Quot.sound (isotopic_shiftDiagram o d y₀ y₁ ε₀ ε₁), ?_⟩
  · rintro z ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact hy ((snd_eq_of_mem_shiftTangle hp).symm.trans
      ((congrArg Prod.snd e.symm).trans (snd_eq_of_mem_shiftTangle hq)))
  · obtain ⟨D, hD, hmem⟩ := exists_stripTangle_mem o d 0 0 1 one_pos ε₀ ε₁
    have e : D = shiftDiagram o d 0 ε₀ ε₁ := Subtype.ext hD
    rw [e] at hmem
    have h01 : OrderedDiagram.Class.mk (shiftDiagram o d 0 ε₀ ε₁) =
        OrderedDiagram.Class.mk (shiftDiagram o d y₁ ε₀ ε₁) :=
      Quot.sound (isotopic_shiftDiagram o d 0 y₁ ε₀ ε₁)
    rwa [← h01]

/-- **Isotopy, not equality.**  The same holds for `B(S)`. -/
theorem mk_shiftTangle_eq
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    {y₀ y₁ : ℝ} (hy : y₀ ≠ y₁) (ε₀ ε₁ : ℤˣ) :
    ∃ D₀ D₁ : PositiveDiagram o, D₀.1 = shiftTangle y₀ ε₀ ε₁ ∧ D₁.1 = shiftTangle y₁ ε₀ ε₁ ∧
      Disjoint (Prod.fst '' D₀.1.1.1) (Prod.fst '' D₁.1.1.1) ∧
      PositiveDiagram.Class.mk D₀ = PositiveDiagram.Class.mk D₁ ∧
      PositiveDiagram.Class.mk D₁ ∈ PositiveDiagram.simpleIncreasingClasses o := by
  let P : ℝ → PositiveDiagram o := fun y =>
    (orderedOfPositive o).symm (shiftDiagram o (fun _ => 1) y ε₀ ε₁)
  have hP : ∀ a b, PositiveDiagram.Class.mk (P a) = PositiveDiagram.Class.mk (P b) := fun a b =>
    Quot.sound (isotopic_orderedOfPositive_iff.1 (by
      simpa only [P, Equiv.apply_symm_apply] using isotopic_shiftDiagram o (fun _ => 1) a b ε₀ ε₁))
  refine ⟨P y₀, P y₁, rfl, rfl, disjoint_left.2 ?_, hP _ _, ?_⟩
  · rintro z ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact hy ((snd_eq_of_mem_shiftTangle hp).symm.trans
      ((congrArg Prod.snd e.symm).trans (snd_eq_of_mem_shiftTangle hq)))
  rw [hP y₁ 0]
  refine ⟨P 0, rfl, ?_, ?_, HeightOrderStateSanity.hasIncreasingState_strip 0 0 1 one_pos ε₀ ε₁⟩
  · change (stripTangle 0 0 1 one_pos ε₀ ε₁).doublePoints = ∅
    rw [(isDiagramPosition_stripPath one_pos).doublePoints_eq rfl, coreDoublePoints_stripPath]
  · change IsSimpleTangleDiagram _ (Prod.fst '' (stripTangle 0 0 1 one_pos ε₀ ε₁).1.1)
    rw [fst_image_stripTangle]
    exact SimpleTangleDiagramSanity.isSimpleTangleDiagram_crossSegment

/-! ### The trivial arc of the half-plane -/

/-- The arc under the standard trivial arc, run through upwards. -/
noncomputable def returnShadow (s : ℝ) (t : unitInterval) : EuclideanHalfSpace 2 :=
  HalfPlaneBand.pt ((1 - s) * ((t : ℝ) * (1 - t))) (2 * (t : ℝ) - 1)

/-- The shadow of the standard trivial arc is an arc that can be moved into the boundary line. -/
theorem not_isSimpleTangleDiagram_returnShadow (μ ν : ℤˣ) :
    Prod.fst '' (returnTangle μ ν).1.1 = range (returnShadow 0) ∧
      Continuous (returnShadow 0) ∧
      ¬ IsSimpleTangleDiagram (𝓡∂ 2) (range (returnShadow 0)) := by
  have h00 : ∀ t : unitInterval, 0 ≤ (t : ℝ) * (1 - t) := fun t =>
    mul_nonneg t.2.1 (by linarith [t.2.2])
  have hcont : Continuous fun p : unitInterval × unitInterval => returnShadow p.1 p.2 := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    simp only [Function.comp_def, returnShadow, HalfPlaneBand.pt_val]
    fun_prop
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have hγc : Continuous (returnShadow 0) :=
    hcont.comp ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)
  have hγ : Topology.IsEmbedding (returnShadow 0) := by
    refine (hγc.isClosedEmbedding fun t t' e => ?_).isEmbedding
    have := (HalfPlaneBand.pt_eq_iff.1 e).2
    exact Subtype.ext (by linarith)
  have hb : ∀ t, returnShadow 0 t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := by
    intro t
    rw [returnShadow, HalfPlaneBand.pt_mem_boundary_iff]
    constructor
    · intro h
      have h0 : (t : ℝ) * (1 - t) = 0 := le_antisymm (by linarith) (h00 t)
      rcases mul_eq_zero.1 h0 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))
    · rintro (rfl | rfl) <;> norm_num
  have htriv : IsTrivialArcOf (𝓡∂ 2) (range (returnShadow 0)) (returnShadow 0) := by
    refine ⟨fun p => returnShadow p.1 p.2, hcont, fun t => rfl, fun s => ⟨?_, ?_⟩,
      fun p hp => hp, returnShadow 1 0, fun t => ?_⟩
    · simp [returnShadow]
    · simp [returnShadow]
    · refine isPreconnected_boundary_halfPlane.subset_connectedComponentIn ?_ subset_rfl ?_
      · rw [returnShadow, HalfPlaneBand.pt_mem_boundary_iff]
        norm_num
      · change returnShadow (1 : ℝ) t ∈ _
        rw [returnShadow, HalfPlaneBand.pt_mem_boundary_iff]
        norm_num
  have hns : ¬ IsSimpleTangleDiagram (𝓡∂ 2) (range (returnShadow 0)) := fun h =>
    (SimpleTangleDiagramSanity.isSimpleTangleDiagram_range_iff hγ hb).1 h htriv
  have himg : Prod.fst '' (returnTangle μ ν).1.1 = range (returnShadow 0) := by
    rw [returnTangle_bands]
    ext z
    constructor
    · rintro ⟨p, ⟨e, -⟩, rfl⟩
      have hnn : 0 ≤ p.1.1 0 := p.1.2
      refine ⟨⟨(p.1.1 1 + 1) / 2, by nlinarith, by nlinarith⟩, EuclideanHalfSpace.ext _ _ ?_⟩
      rw [returnShadow, HalfPlaneBand.pt_val]
      ext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
        rw [max_eq_left (by nlinarith)]
        nlinarith
      · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
    · rintro ⟨t, rfl⟩
      refine ⟨(returnShadow 0 t, (1 - (2 * (t : ℝ) - 1)) / 2), ⟨?_, ?_⟩, rfl⟩
      · rw [returnShadow, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one,
          max_eq_left (by linarith [h00 t])]
        ring
      · rw [returnShadow, HalfPlaneBand.pt_val_one]
        norm_num
  exact ⟨himg, hγc, hns⟩

/-- **A trivial arc.**  The standard trivial arc of the half-plane is not simple, for all
states: it can be moved into the boundary line with its ends fixed. -/
theorem not_isSimpleIncreasing_returnDiagram (μ ν : ℤˣ) :
    ¬ (returnDiagram μ ν).IsSimpleIncreasing := by
  obtain ⟨himg, -, hns⟩ := not_isSimpleTangleDiagram_returnShadow μ ν
  rintro ⟨-, h, -⟩
  exact hns (himg ▸ h)

/-- **A trivial component.**  As a diagram ordered along the induced orientation the standard
trivial arc has a trivial component. -/
theorem not_isSimpleIncreasing_orderedReturnDiagram (μ ν : ℤˣ) :
    ¬ (orderedOfPositive _ (returnDiagram μ ν)).IsSimpleIncreasing := by
  obtain ⟨himg, hγc, hns⟩ := not_isSimpleTangleDiagram_returnShadow μ ν
  rintro ⟨-, h, -⟩
  change ∀ x ∈ Prod.fst '' (returnTangle μ ν).1.1, IsSimpleTangleDiagram _
    (connectedComponentIn (Prod.fst '' (returnTangle μ ν).1.1) x) at h
  rw [himg] at h
  have := h _ (mem_range_self 0)
  rw [(isPreconnected_range hγc).connectedComponentIn (mem_range_self 0)] at this
  exact hns this

/-! ### Classes without a simple representative -/

/-- Crossed tangles of the bigon stay crossed under isotopy of ordered diagrams. -/
theorem isCrossedTangle_of_isotopic
    {d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ}
    {D D' : OrderedDiagram Bigon.orientation d}
    (h : OrderedDiagram.Isotopic D D' ∨ OrderedDiagram.Isotopic D' D)
    (hc : IsCrossedTangle D.1.1.1) : IsCrossedTangle D'.1.1.1 := by
  rcases h with ⟨n, m, c, a, σ, T, hsm, hT, rfl, rfl⟩ | ⟨n, m, c, a, σ, T, hsm, hT, rfl, rfl⟩
  · rw [(hT 0 (left_mem_Icc.2 zero_le_one)).2] at hc
    rw [(hT 1 (right_mem_Icc.2 zero_le_one)).2]
    exact IsCrossedTangle.of_deformation hsm (fun u hu => (hT u hu).1) hc
  · rw [(hT 1 (right_mem_Icc.2 zero_le_one)).2] at hc
    rw [(hT 0 (left_mem_Icc.2 zero_le_one)).2]
    have := IsCrossedTangle.of_deformation (HalfPlaneBand.isSmoothBandDeformation_reverse hsm)
      (fun u hu => (hT (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1) (by
        simp only [sub_zero]
        exact hc)
    simpa only [sub_self] using this

/-- **Crossed arcs.**  Whatever diagram is chosen in the class of the crossing of two arcs of the
bigon, its arcs cross, so this class does not lie in `B(S)`, for all states. -/
theorem mk_crossDiagram_notMem (σ : Fin 2 → Bool → ℤˣ) :
    PositiveDiagram.Class.mk (crossDiagram σ) ∉
        PositiveDiagram.simpleIncreasingClasses Bigon.orientation := by
  rintro ⟨D', e, hd, -⟩
  have hc := (PositiveDiagram.Class.iff_of_mk_eq
    (P := fun D : PositiveDiagram Bigon.orientation => IsCrossedTangle D.1.1.1)
    (fun _ _ h => ⟨isCrossedTangle_of_isotopic (Or.inl (isotopic_orderedOfPositive_iff.2 h)),
      isCrossedTangle_of_isotopic (Or.inr (isotopic_orderedOfPositive_iff.2 h))⟩) e).2
    (isCrossedTangle_crossDiagram σ)
  exact (IsCrossedTangle.doublePoints_nonempty D'.2.1 hc).ne_empty hd

/-- **Crossed arcs.**  The class of the crossing, ordered along the induced orientation, does not
lie in `B(S; o)`. -/
theorem orderedMk_crossDiagram_notMem (σ : Fin 2 → Bool → ℤˣ) :
    OrderedDiagram.Class.mk (orderedOfPositive _ (crossDiagram σ)) ∉
        OrderedDiagram.simpleIncreasingClasses Bigon.orientation (fun _ => 1) := by
  rintro ⟨D', e, hd, -⟩
  generalize hE : orderedOfPositive Bigon.orientation (crossDiagram σ) = E at e
  have hval : E.1 = (crossDiagram σ).1 := by rw [← hE]; rfl
  have e' := Quot.eqvGen_exact e
  have hiff : IsCrossedTangle D'.1.1.1 ↔ IsCrossedTangle E.1.1.1 := by
    clear hd e hval hE
    induction e' with
    | rel D₁ D₂ hr => exact ⟨isCrossedTangle_of_isotopic (Or.inl hr),
        isCrossedTangle_of_isotopic (Or.inr hr)⟩
    | refl D₁ => exact Iff.rfl
    | symm D₁ D₂ _ ih => exact ih.symm
    | trans D₁ D₂ D₃ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (IsCrossedTangle.doublePoints_nonempty D'.2.1
    (hiff.2 (by rw [hval]; exact isCrossedTangle_crossDiagram σ))).ne_empty hd

/-- A diagram of the half-plane with one component and with ends is not simple, and stays one
with one component and with ends under isotopy. -/
theorem singleArc_of_isotopic {o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)}
    {d : ConnectedComponents ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) → ℤˣ}
    {D D' : OrderedDiagram o d}
    (h : OrderedDiagram.Isotopic D D' ∨ OrderedDiagram.Isotopic D' D)
    (hD : IsPreconnected D.1.1.1 ∧
      ∃ p ∈ D.1.1.1, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    IsPreconnected D'.1.1.1 ∧
      ∃ p ∈ D'.1.1.1, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨n, m, c₀, a₀, c₁, a₁, hp₀, hp₁, e₀, e₁⟩ : ∃ (n m : ℕ) (c₀ : Fin n → _) (a₀ : Fin m → _)
      (c₁ : Fin n → _) (a₁ : Fin m → _),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c₀ a₀ ∧
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c₁ a₁ ∧
      D.1.1.1 = bandSystemSet c₀ a₀ ∧ D'.1.1.1 = bandSystemSet c₁ a₁ := by
    rcases h with ⟨n, m, c, a, σ, T, -, hT, rfl, rfl⟩ | ⟨n, m, c, a, σ, T, -, hT, rfl, rfl⟩
    · exact ⟨n, m, c 0, a 0, c 1, a 1, (hT 0 (by norm_num)).1.1, (hT 1 (by norm_num)).1.1,
        congrArg Prod.fst (hT 0 (by norm_num)).2, congrArg Prod.fst (hT 1 (by norm_num)).2⟩
    · exact ⟨n, m, c 1, a 1, c 0, a 0, (hT 1 (by norm_num)).1.1, (hT 0 (by norm_num)).1.1,
        congrArg Prod.fst (hT 1 (by norm_num)).2, congrArg Prod.fst (hT 0 (by norm_num)).2⟩
  obtain ⟨hpre, p, hp, hb⟩ := hD
  rw [e₀] at hpre hp
  obtain ⟨j, -, -, -, -, -⟩ := hp₀.exists_end_of_mem_boundary hp (by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨hb, trivial⟩)
  rw [e₁]
  refine ⟨isPreconnected_bandSystemSet_of_deformation hp₀ hp₁ hpre j, a₁ j (0, 0),
    Or.inr (mem_iUnion.2 ⟨j, _, ⟨by norm_num, by norm_num⟩, rfl⟩),
    (hp₁.2.1 j 0 (by simp) 0 (by norm_num)).1⟩

/-- The standard trivial arc has one component, with ends on the boundary line. -/
theorem isPreconnected_returnTangle (μ ν : ℤˣ) :
    IsPreconnected (returnTangle μ ν).1.1 ∧
      ∃ p ∈ (returnTangle μ ν).1.1, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [returnTangle_bands]
  have himage : {p : EuclideanHalfSpace 2 × ℝ |
      4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 - p.1.1 1) / 2| ≤ 1 / 4} =
      (fun z : ℝ × ℝ => (HalfPlaneBand.pt ((1 - z.1 ^ 2) / 4) z.1, (1 - z.1) / 2 + z.2)) ''
        (Icc (-1) 1 ×ˢ Icc (-(1 / 4)) (1 / 4)) := by
    ext p
    constructor
    · rintro ⟨e, hw⟩
      have hnn : 0 ≤ p.1.1 0 := p.1.2
      refine ⟨(p.1.1 1, p.2 - (1 - p.1.1 1) / 2),
        ⟨⟨by nlinarith, by nlinarith⟩, abs_le.1 hw⟩,
        Prod.ext (EuclideanHalfSpace.ext _ _ ?_) (add_sub_cancel _ _)⟩
      rw [HalfPlaneBand.pt_val, max_eq_left (by nlinarith)]
      ext i
      fin_cases i <;> simp
      linarith
    · rintro ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one,
          max_eq_left (by nlinarith [hx.1, hx.2])]
        ring
      · rw [HalfPlaneBand.pt_val_one, add_sub_cancel_left]
        exact abs_le.2 hw
  rw [himage]
  refine ⟨(isPreconnected_Icc.prod isPreconnected_Icc).image _ ?_,
    _, ⟨((-1 : ℝ), (0 : ℝ)), by norm_num, rfl⟩, HalfPlaneBand.pt_mem_boundary_iff.2 (by norm_num)⟩
  refine ((Topology.IsInducing.subtypeVal.continuous_iff.2 ?_).prodMk (by fun_prop)).continuousOn
  simp only [Function.comp_def, HalfPlaneBand.pt_val]
  fun_prop

/-- **A trivial arc.**  Whatever diagram is chosen in the class of the standard trivial arc of the
half-plane, it can be moved into the boundary line, so this class does not lie in
`B(S)`, for all states. -/
theorem mk_returnDiagram_notMem (μ ν : ℤˣ) :
    PositiveDiagram.Class.mk (returnDiagram μ ν) ∉
        PositiveDiagram.simpleIncreasingClasses halfPlaneOrientation := by
  have h0 := isPreconnected_returnTangle μ ν
  rintro ⟨D', e, -, hS, -⟩
  obtain ⟨hpre, p, hp, hb⟩ := (PositiveDiagram.Class.iff_of_mk_eq
    (P := fun D : PositiveDiagram halfPlaneOrientation => IsPreconnected D.1.1.1 ∧
      ∃ p ∈ D.1.1.1, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (fun _ _ h => ⟨singleArc_of_isotopic (Or.inl (isotopic_orderedOfPositive_iff.2 h)),
      singleArc_of_isotopic (Or.inr (isotopic_orderedOfPositive_iff.2 h))⟩) e).2 h0
  exact not_isSimpleTangleDiagram_of_isPreconnected_halfPlane
    (hpre.image _ continuous_fst.continuousOn) (mem_image_of_mem _ hp) hb hS

/-- **A trivial arc.**  The class of the standard trivial arc, ordered along the induced
orientation, does not lie in `B(S; o)`. -/
theorem orderedMk_returnDiagram_notMem (μ ν : ℤˣ) :
    OrderedDiagram.Class.mk (orderedOfPositive _ (returnDiagram μ ν)) ∉
        OrderedDiagram.simpleIncreasingClasses halfPlaneOrientation (fun _ => 1) := by
  have h0 := isPreconnected_returnTangle μ ν
  rintro ⟨D', e, -, hS, -⟩
  generalize hE : orderedOfPositive halfPlaneOrientation (returnDiagram μ ν) = E at e
  have hval : E.1 = (returnDiagram μ ν).1 := by rw [← hE]; rfl
  have e' := Quot.eqvGen_exact e
  have hiff : (IsPreconnected D'.1.1.1 ∧
      ∃ p ∈ D'.1.1.1, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ↔
      (IsPreconnected E.1.1.1 ∧
        ∃ p ∈ E.1.1.1, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
    clear hS e hval hE
    induction e' with
    | rel D₁ D₂ hr => exact ⟨singleArc_of_isotopic (Or.inl hr),
        singleArc_of_isotopic (Or.inr hr)⟩
    | refl D₁ => exact Iff.rfl
    | symm D₁ D₂ _ ih => exact ih.symm
    | trans D₁ D₂ D₃ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨hpre, p, hp, hb⟩ := hiff.2 (by rw [hval]; exact h0)
  have hpre' := hpre.image _ continuous_fst.continuousOn
  have := hS _ (mem_image_of_mem _ hp)
  rw [hpre'.connectedComponentIn (mem_image_of_mem _ hp)] at this
  exact not_isSimpleTangleDiagram_of_isPreconnected_halfPlane hpre' (mem_image_of_mem _ hp)
    hb this

/-! ### A closed component -/

/-- The vertical ribbon over the first axis of the torus is a band modulo the lattice. -/
theorem isBandFamilyMod_axisBand :
    IsBandFamilyMod gridLattice
      (fun _ : Fin 1 => RibbonGrid.crossBands 0) :=
  have h := RibbonGrid.isBandFamilyMod_crossBands
  ⟨fun _ => h.1 0, fun _ => h.2.1 0, fun _ => h.2.2.1 0, fun i j s t s' t' ht ht' e =>
    ⟨Subsingleton.elim i j, (h.2.2.2 0 0 s t s' t' ht ht' e).2⟩⟩

/-- **A loop that bounds no disc.**  The vertical ribbon over the first axis of the torus is a
diagram with one closed component, which is not empty and has the axis as its shadow; its classes
lie in `B(S)` and, for any signs, in `B(S; o)`. -/
theorem mk_torusLoop_mem
    (d : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℤˣ) :
    ∃ (D : PositiveDiagram Surface.torusOrientation)
      (D' : OrderedDiagram Surface.torusOrientation d),
      D'.1 = D.1 ∧ Prod.fst '' D.1.1.1 = torusCurve 1 0 ∧
      PositiveDiagram.Class.mk D ∈
          PositiveDiagram.simpleIncreasingClasses Surface.torusOrientation ∧
        OrderedDiagram.Class.mk D' ∈
          OrderedDiagram.simpleIncreasingClasses Surface.torusOrientation d := by
  have hb := isBandFamilyMod_axisBand
  have hπ := RibbonGrid.isLatticeCover_torusCover
  let T : StatedSurfaceTangle ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
    linkTangle _ ℤˣ (hπ.isBandFamily hb)
  have hval : ∀ t s : ℝ, RibbonGrid.torusCover (RibbonGrid.crossBands 0 (t, s)) =
      ((Circle.exp (2 * Real.pi * t), 1), RibbonGrid.crossBands 0 (t, s) 2) := fun t s => by
    rw [RibbonGrid.torusCover_apply, (RibbonGrid.crossBands_apply 0 t s).1,
      (RibbonGrid.crossBands_apply 0 t s).2]
    simp [RibbonGrid.crossX, RibbonGrid.crossY]
  have himg : Prod.fst '' T.1.1 = torusCurve 1 0 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨-, t, s, -, rfl⟩, rfl⟩
      exact ⟨Circle.exp (2 * Real.pi * t), by simp [hval]⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      refine ⟨_, ⟨0, θ / (2 * Real.pi), 0, by simp, rfl⟩, ?_⟩
      simp [hval, mul_div_cancel₀ θ (by positivity : 2 * Real.pi ≠ 0)]
  have hends : ∀ l, T.1.2 l = ∅ := fun _ => rfl
  have hinc : T.HasIncreasingState := fun l l' p hp => absurd hp (by rw [hends]; exact id)
  have hinj : ∀ t t' : ℝ, t ∈ Ico (0 : ℝ) 1 → t' ∈ Ico (0 : ℝ) 1 →
      RibbonGrid.torusCurve (RibbonGrid.crossX 0) (RibbonGrid.crossY 0) t =
        RibbonGrid.torusCurve (RibbonGrid.crossX 0) (RibbonGrid.crossY 0) t' → t = t' := by
    intro t t' ht ht' e
    obtain ⟨⟨m, hm⟩, -⟩ := RibbonGrid.torusCurve_eq_iff.1 e
    have hm' : t = t' + m := hm
    have h0 : m = 0 := RibbonGrid.int_eq_zero_of_lt (by linarith [ht.1, ht'.2])
      (by linarith [ht.2, ht'.1])
    simpa [h0] using hm'
  have hpos : T.IsInDiagramPosition := by
    refine ⟨1, 0, fun i p => RibbonGrid.torusCover (RibbonGrid.crossBands 0 p),
      fun j => j.elim0, fun j => j.elim0, ?_, Prod.ext
        (show bandSet (fun (_ : Fin 1) p => RibbonGrid.torusCover (RibbonGrid.crossBands 0 p)) =
            _ from (bandSystemSet_fin_zero_right _ _).symm)
        (funext fun l => (bandEnds_fin_zero _ _ l).symm)⟩
    refine RibbonGrid.isDiagramPosition_torusCover hb (x := fun _ => RibbonGrid.crossX 0)
      (y := fun _ => RibbonGrid.crossY 0) (x' := fun _ _ => 1) (y' := fun _ _ => 0)
      (fun _ => RibbonGrid.crossBands_apply 0) (fun _ t => RibbonGrid.hasDerivAt_crossX 0 t)
      (fun _ t => RibbonGrid.hasDerivAt_crossY 0 t) (fun _ _ => Or.inl one_ne_zero) ?_ ?_
    · refine finite_empty.subset ?_
      rintro z ⟨i, i', t, ht, t', ht', hne, hz, hz'⟩
      exact absurd (Prod.ext (Subsingleton.elim i i') (hinj t t' ht ht' (hz.trans hz'.symm))) hne
    · intro i i' t ht t' ht' hne heq
      exact absurd (Prod.ext (Subsingleton.elim i i') (hinj t t' ht ht' heq)) hne
  have hdouble : T.doublePoints = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨h₁, h, h₂, hlt, hlt', ⟨i, t, s, hs, e₁⟩, hn, ⟨i', t', s', hs', e₂⟩⟩
    change RibbonGrid.torusCover (RibbonGrid.crossBands 0 (t, s)) = _ at e₁
    change RibbonGrid.torusCover (RibbonGrid.crossBands 0 (t', s')) = _ at e₂
    rw [hval, Prod.mk.injEq] at e₁ e₂
    have hp := congrArg Prod.fst (e₁.1.trans e₂.1.symm)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hp
    have ht : t = t' + m := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (hm.trans (by ring))
    have hz : ∀ t s : ℝ, RibbonGrid.crossBands 0 (t, s) 2 =
        s * (1 / 8 / 4) + 1 / 8 * hillWave (1 / 8) t := fun t s => by
      simp [RibbonGrid.crossBands, overBand]
    have h1 := e₁.2
    have h2 := e₂.2
    rw [hz] at h1 h2
    rw [ht, hillWave_add_int] at h1
    refine hn ⟨0, t, (h - 1 / 8 * hillWave (1 / 8) t) / (1 / 8 / 4), ?_, ?_⟩
    · rw [abs_le] at hs hs' ⊢
      rw [ht, hillWave_add_int]
      constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;>
        linarith [hs.1, hs.2, hs'.1, hs'.2]
    · change RibbonGrid.torusCover (RibbonGrid.crossBands 0 _) = _
      rw [hval, Prod.mk.injEq, hz]
      exact ⟨e₁.1, by ring⟩
  have hsimple : IsSimpleTangleDiagram ((𝓡 1).prod (𝓡 1)) (torusCurve 1 0) :=
    SimpleTangleDiagramSanity.isSimpleTangleDiagram_torusCurve isCoprime_one_left
  have hpre : IsPreconnected (torusCurve 1 0) := isPreconnected_range (by fun_prop)
  let D : PositiveDiagram Surface.torusOrientation :=
    ⟨T, hpos, RibbonGrid.isPositivelyOrdered_torus T⟩
  let D' : OrderedDiagram Surface.torusOrientation d :=
    ⟨T, hpos, fun p _ q _ hp =>
      absurd (RibbonGrid.torusBoundary_eq_empty.subset hp) (notMem_empty _)⟩
  refine ⟨D, D', rfl, himg, ⟨D, rfl, hdouble, ?_, hinc⟩, ⟨D', rfl, hdouble, ?_, hinc⟩⟩
  · exact himg ▸ hsimple
  · intro x hx
    change IsSimpleTangleDiagram _ (connectedComponentIn (Prod.fst '' T.1.1) x)
    change x ∈ Prod.fst '' T.1.1 at hx
    rw [himg] at hx ⊢
    rwa [hpre.connectedComponentIn hx]

end Skein.SimpleIncreasingClassesSanity

/-
Tests for the turns, the weak chains and the chains of a curve diagram.
-/
import Canon.Skein.Diagram.KChain
import Canon.Skein.Diagram.Taut
import Canon.Skein.Diagram.Taut.Sanity
import Canon.Lemmas.CurveDiagram.ChainExamples
import Canon.Lemmas.CurveDiagram.HalfPlaneTurn
import Canon.Lemmas.CurveDiagram.KinkShift
import Canon.Lemmas.CurveDiagram.LensSegments
import Canon.Lemmas.CurveDiagram.LoopPieces

/-!
# Tests for `Canon.Skein.Diagram.KChain`

* Turns.  A turn does not change when the neighbourhood is shrunk or the arc is deformed
  (`mk_widen`, `mk_withArc`); there is no turn where the two segments do not meet
  (`isEmpty_turn_of_ne`); the arcs miss the marked points (`arc_notMem`,
  `arc_ne_two_of_mk_eq`).  At the puncture of the monogon the winding round the puncture is a
  function of the turn with infinitely many values (`exists_windAt_turn_monogonArc`,
  `infinite_turn_monogonArc`) and tells turns apart: the constant arc and the circle round the
  puncture give two turns from the end of the arc to its start
  (`exists_turnArc_mk_ne_monogonArc`), while one turn has many arcs
  (`exists_turnArc_ne_mk_eq_monogonArc`).  At a meeting point that is not marked there is
  exactly one turn (`nonempty_unique_turn_of_notMem` for diagrams in the plane,
  `nonempty_unique_turn_kinkedLoop` at the crossing of the kinked loop).  At a marked point on
  the boundary of a surface, which is not a puncture, there is exactly one turn as well
  (`nonempty_unique_turn_of_mem_boundary_halfPlaneArc`, for the straight arc of the closed
  half-plane from a point of the boundary line to a puncture).
* Weak chains.  The weak `0`-chains are the circle components (`bijective_loop`), so the
  crossed arcs have none (`isEmpty_weakKChain_zero_crossedArcs`); the junctions lie over
  crossings and marked points (`junction_mem`).  The half arc of the crossed arcs run
  forwards and then backwards is a weak `2`-chain, with a turn at the marked point and none at
  the crossing; the kinked loop run once round from its crossing is a weak `1`-chain; a half arc
  that does not close up is not one; the core loop has no weak `k`-chain for `k ≥ 1`.
* The bigon `(ℂ, {0, 1})`.  The straight arc and the same arc reversed have a turn at the mark
  `1` (`nonempty_turn_straightArc`); the arc run forwards and then backwards is a weak `2`-chain
  (`exists_weakKChain_two_straightArc`) and not a `2`-chain
  (`not_exists_kChain_two_straightArc`).
* Chains.  The segments of a chain are pairwise different (`KChain.seg_injective`); the kink of
  the kinked loop is a `1`-chain, and so is the arc of the monogon with either of its two turns;
  the kinked loop run once round is not a chain, and neither is a segment followed by the same
  segment run backwards.  On a circle component the parameters count modulo the period: the
  kink followed by the kink one period later is a weak `2`-chain
  (`exists_weakKChain_two_kinkShift`) and not a `2`-chain (`not_exists_kChain_two_kinkShift`).
  The base of the lens followed by its cap is a `2`-chain, the bigon of the lens
  (`exists_kChain_two_lensArcs`).
* Periods.  On a circle component the two parameters of a weak segment are fixed only up to
  whole periods.  `shiftSeg` moves a weak segment by periods.  The moved weak segment runs over
  the same points of the surface (`coe_strandPath_shiftSeg`), between the same two points of
  `X` (`sameStrandPt_shiftSeg`); it is a segment, or disjoint from another weak segment, exactly
  when the first one is (`isSegment_shiftSeg_iff`, `isDisjoint_shiftSeg_iff`); and two weak
  segments over one interval of `X` differ by periods (`exists_eq_shiftSeg`).  A weak chain has
  its turns between weak segments of arcs only (`isLeft_of_junction_mem`), whose parameters are
  the points of the arc.  Hence the weak segments of a weak chain, or the segments of a chain,
  moved by periods form a weak chain, or a chain, with the same turns
  (`exists_weakKChain_shiftSeg`, `exists_kChain_shiftSeg`), and two weak chains over the same
  intervals of `X` differ by periods (`exists_forall_seg_eq_shiftSeg`): the chains of the source
  are the chains here up to periods.  The kink of the kinked loop one period later is the kink
  moved by one period and is a `1`-chain as the kink is (`kinkSegShift_eq_shiftSeg`,
  `exists_kChain_one_kinkShift`).
-/

namespace CurveDiagram.KChainSanity

open Set Topology
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-! ### Turns -/

/-- A stretch of a component between a parameter and itself is a constant path. -/
theorem strandPath_self (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) :
    D.strandPath c s s = Path.refl (D.curve c s) := by
  ext t
  change D.curve c (s + t * (s - s)) = _
  rw [sub_self, mul_zero, add_zero]
  rfl

/-- A path is homotopic, inside its own image, to itself run between two constant paths. -/
theorem exists_homotopy_refl_trans_refl {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) : ∃ F : Path.Homotopy γ ((Path.refl x).trans (γ.trans (Path.refl y))),
      ∀ q, F q ∈ range γ := by
  let γ' : Path (⟨x, 0, γ.source⟩ : range γ) ⟨y, 1, γ.target⟩ :=
    { toFun := fun t ↦ ⟨γ t, t, rfl⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h0 : γ'.map continuous_subtype_val = γ := by
    ext t
    rfl
  have h1 : ((Path.refl _).trans (γ'.trans (Path.refl _))).map continuous_subtype_val =
      (Path.refl x).trans (γ.trans (Path.refl y)) := by
    rw [Path.map_trans, Path.map_trans, h0]
    rfl
  let G := (Path.Homotopy.transRefl γ').symm.trans
    (Path.Homotopy.reflTrans (γ'.trans (Path.refl _))).symm
  exact ⟨(G.map ⟨Subtype.val, continuous_subtype_val⟩).cast h0 h1, fun q ↦ (G q).2⟩

/-- An arc that represents a turn slides to itself. -/
theorem slides_refl {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T : σ.TurnArc τ e₁ e₂) :
    T.Slides T := by
  obtain ⟨F, hF⟩ := exists_homotopy_refl_trans_refl T.arc
  refine ⟨Subset.rfl, ?_⟩
  rw [strandPath_self, strandPath_self]
  exact ⟨F, fun q ↦ T.range_arc (hF q)⟩

/-- The same arc read in a larger closed disc that still contains no other marked point. -/
def widen {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T : σ.TurnArc τ e₁ e₂) (K : Set S)
    (hK : IsClosedDisc S K) (hsub : T.nhd ⊆ K)
    (hP : ↑P ∩ K ⊆ {D.curve σ.comp (σ.endpoint e₁)}) : σ.TurnArc τ e₁ e₂ :=
  .mk K T.fst T.snd T.arc ⟨hK, Filter.mem_of_superset T.mem_nhds hsub, hP, T.endpoint_eq,
    T.fst_mem, T.snd_mem, T.tail_fst.trans hsub, T.tail_snd.trans hsub,
    T.range_arc.trans (sdiff_subset_sdiff_left hsub)⟩

/-- Shrinking the neighbourhood does not change the turn: an arc read in a larger disc and the
arc itself represent one turn. -/
theorem mk_widen {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T : σ.TurnArc τ e₁ e₂) (K : Set S)
    (hK : IsClosedDisc S K) (hsub : T.nhd ⊆ K)
    (hP : ↑P ∩ K ⊆ {D.curve σ.comp (σ.endpoint e₁)}) :
    (Quot.mk _ (widen T K hK hsub hP) : σ.Turn τ e₁ e₂) = Quot.mk _ T := by
  obtain ⟨F, hF⟩ := exists_homotopy_refl_trans_refl T.arc
  refine Quot.sound ⟨hsub, ?_⟩
  change ∃ F' : Path.Homotopy T.arc ((D.strandPath σ.comp T.fst T.fst).trans
    (T.arc.trans (D.strandPath τ.comp T.snd T.snd))), ∀ x, F' x ∈ K \ ↑P
  rw [strandPath_self, strandPath_self]
  exact ⟨F, fun q ↦ sdiff_subset_sdiff_left hsub (T.range_arc (hF q))⟩

/-- The same neighbourhood and the same ends with another arc. -/
def withArc {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T : σ.TurnArc τ e₁ e₂)
    (arc : Path (D.curve σ.comp T.fst) (D.curve τ.comp T.snd))
    (h : range arc ⊆ T.nhd \ ↑P) : σ.TurnArc τ e₁ e₂ :=
  .mk T.nhd T.fst T.snd arc ⟨T.isClosedDisc, T.mem_nhds, T.inter_marks, T.endpoint_eq,
    T.fst_mem, T.snd_mem, T.tail_fst, T.tail_snd, h⟩

/-- Deforming the arc inside the punctured neighbourhood, with fixed ends, does not change the
turn. -/
theorem mk_withArc {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T : σ.TurnArc τ e₁ e₂)
    (arc : Path (D.curve σ.comp T.fst) (D.curve τ.comp T.snd)) (h : range arc ⊆ T.nhd \ ↑P)
    (F : Path.Homotopy T.arc arc) (hF : ∀ q, F q ∈ T.nhd \ ↑P) :
    (Quot.mk _ (withArc T arc h) : σ.Turn τ e₁ e₂) = Quot.mk _ T := by
  obtain ⟨G, hG⟩ := exists_homotopy_refl_trans_refl arc
  refine (Quot.sound ⟨Subset.rfl, ?_⟩).symm
  change ∃ F' : Path.Homotopy T.arc ((D.strandPath σ.comp T.fst T.fst).trans
    (arc.trans (D.strandPath τ.comp T.snd T.snd))), ∀ x, F' x ∈ T.nhd \ ↑P
  rw [strandPath_self, strandPath_self]
  refine ⟨F.trans G, fun q ↦ ?_⟩
  rw [Path.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact h (hG _)

/-- There is no arc from `σ` to `τ` where the chosen endpoints of the two weak segments do not
lie over one point of the surface, and so there is no turn. -/
theorem isEmpty_turn_of_ne {σ τ : D.WeakSegment} {e₁ e₂ : Bool}
    (h : D.curve τ.comp (τ.endpoint e₂) ≠ D.curve σ.comp (σ.endpoint e₁)) :
    IsEmpty (σ.Turn τ e₁ e₂) :=
  ⟨fun t ↦ Quot.inductionOn t fun T ↦ h T.endpoint_eq⟩

/-- The arcs of a turn miss the marked points, and in particular the point at which the two weak
segments meet when this point is marked. -/
theorem arc_notMem {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T : σ.TurnArc τ e₁ e₂)
    (t : unitInterval) : T.arc t ∉ P :=
  fun h ↦ (T.range_arc ⟨t, rfl⟩).2 h

/-- An arc starts at a point of `σ` other than the endpoint at which the turn is taken: the
start of the arc is no marked point, the endpoint may be one. -/
theorem curve_fst_notMem {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T : σ.TurnArc τ e₁ e₂) :
    D.curve σ.comp T.fst ∉ P := by
  have h := arc_notMem T 0
  rwa [T.arc.source] at h

/-- Between two points of an interval, other than its end `e`, and `e` there is a point of the
interval, other than `e`, as close to `e` as we please. -/
theorem exists_mem_uIcc_near {a b e x y : ℝ} (he : e = a ∨ e = b) (hx : x ∈ uIcc a b \ {e})
    (hy : y ∈ uIcc a b \ {e}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ uIcc a b \ {e}, z ∈ uIcc x e ∧ z ∈ uIcc y e ∧ |z - e| < δ := by
  wlog h : e = b generalizing a b
  · have ha : e = a := he.resolve_right h
    rw [uIcc_comm a b] at hx hy ⊢
    exact this (Or.inr ha) hx hy ha
  subst h
  have hx' : x ≠ e := hx.2
  have hy' : y ≠ e := hy.2
  rcases le_total a e with hab | hab
  · rw [uIcc_of_le hab] at hx hy ⊢
    have hx1 : x < e := lt_of_le_of_ne hx.1.2 hx'
    have hy1 : y < e := lt_of_le_of_ne hy.1.2 hy'
    refine ⟨max (max x y) (e - δ / 2), ⟨⟨le_max_of_le_left (le_max_of_le_left hx.1.1),
      max_le (max_le hx.1.2 hy.1.2) (by linarith)⟩, ?_⟩, ?_, ?_, ?_⟩
    · exact (max_lt (max_lt hx1 hy1) (by linarith)).ne
    · rw [uIcc_of_le hx1.le]
      exact ⟨le_max_of_le_left (le_max_left _ _), max_le (max_le hx1.le hy1.le) (by linarith)⟩
    · rw [uIcc_of_le hy1.le]
      exact ⟨le_max_of_le_left (le_max_right _ _), max_le (max_le hx1.le hy1.le) (by linarith)⟩
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (max_le (max_le hx1.le hy1.le) (by linarith)))]
      linarith [le_max_right (max x y) (e - δ / 2)]
  · rw [uIcc_of_ge hab] at hx hy ⊢
    have hx1 : e < x := lt_of_le_of_ne hx.1.1 (Ne.symm hx')
    have hy1 : e < y := lt_of_le_of_ne hy.1.1 (Ne.symm hy')
    refine ⟨min (min x y) (e + δ / 2), ⟨⟨le_min (le_min hx.1.1 hy.1.1) (by linarith),
      min_le_of_left_le (min_le_of_left_le hx.1.2)⟩, ?_⟩, ?_, ?_, ?_⟩
    · exact (lt_min (lt_min hx1 hy1) (by linarith)).ne'
    · rw [uIcc_of_ge hx1.le]
      exact ⟨le_min (le_min hx1.le hy1.le) (by linarith), min_le_of_left_le (min_le_left _ _)⟩
    · rw [uIcc_of_ge hy1.le]
      exact ⟨le_min (le_min hx1.le hy1.le) (by linarith), min_le_of_left_le (min_le_right _ _)⟩
    · rw [abs_of_nonneg (sub_nonneg.2 (le_min (le_min hx1.le hy1.le) (by linarith)))]
      linarith [min_le_right (min x y) (e + δ / 2)]

/-- At a meeting point that is not marked, an arc and an arc in a smaller disc, which leaves
`σ` and reaches `τ` nearer to the meeting point, represent one turn. -/
theorem mk_eq_of_subset {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T T' : σ.TurnArc τ e₁ e₂)
    (hp : D.curve σ.comp (σ.endpoint e₁) ∉ P) (hsub : T'.nhd ⊆ T.nhd)
    (hfst : T'.fst ∈ uIcc T.fst (σ.endpoint e₁)) (hsnd : T'.snd ∈ uIcc (τ.endpoint e₂) T.snd) :
    (Quot.mk _ T : σ.Turn τ e₁ e₂) = Quot.mk _ T' := by
  have hs : ∀ t, D.strandPath σ.comp T.fst T'.fst t ∈ T.nhd := fun t ↦
    T.tail_fst ⟨_, uIcc_subset_uIcc left_mem_uIcc hfst (add_mul_sub_mem_uIcc _ _ t), rfl⟩
  have hs' : ∀ t, D.strandPath τ.comp T'.snd T.snd t ∈ T.nhd := fun t ↦
    T.tail_snd ⟨_, uIcc_subset_uIcc hsnd right_mem_uIcc (add_mul_sub_mem_uIcc _ _ t), rfl⟩
  obtain ⟨F, hF⟩ := T.isClosedDisc.exists_homotopy T.arc
    ((D.strandPath σ.comp T.fst T'.fst).trans (T'.arc.trans (D.strandPath τ.comp T'.snd T.snd)))
    (fun t ↦ (T.range_arc ⟨t, rfl⟩).1) (fun t ↦ by
      rw [Path.trans_apply]
      split_ifs
      · exact hs _
      · rw [Path.trans_apply]
        split_ifs
        · exact hsub (T'.range_arc ⟨_, rfl⟩).1
        · exact hs' _)
  refine Quot.sound ⟨hsub, F, fun x ↦ ⟨hF x, fun h ↦ hp ?_⟩⟩
  have h1 := T.inter_marks ⟨h, hF x⟩
  rw [mem_singleton_iff] at h1
  exact h1 ▸ h

/-! ### Weak chains and chains -/

/-- The weak `0`-chains of a diagram are its circle components. -/
theorem bijective_loop :
    Function.Bijective fun H : D.WeakKChain 0 ↦ H.loop rfl := by
  constructor
  · rintro ⟨seg, loop, junction, turn⟩ ⟨seg', loop', junction', turn'⟩ h
    have h1 : seg = seg' := funext fun i ↦ i.elim0
    subst h1
    have h2 : loop = loop' := funext fun _ ↦ h
    subst h2
    have h3 : turn = turn' := funext fun i ↦ i.elim0
    subst h3
    rfl
  · exact fun j ↦ ⟨⟨Fin.elim0, fun _ ↦ j, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, rfl⟩

/-- The `0`-chains of a diagram are its circle components. -/
theorem bijective_loop_kChain :
    Function.Bijective fun H : D.KChain 0 ↦ H.loop rfl := by
  constructor
  · rintro ⟨H, h1, h2⟩ ⟨H', h1', h2'⟩ h
    obtain rfl : H = H' := bijective_loop.1 h
    rfl
  · intro j
    obtain ⟨H, hH⟩ := bijective_loop.2 j
    exact ⟨⟨H, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, hH⟩

/-- Each junction of a weak chain, where one of its weak segments ends and the next one starts,
lies over a crossing of the diagram or over a marked point. -/
theorem junction_mem {k : ℕ} (H : D.WeakKChain k) (i : Fin k) :
    D.curve (H.seg i).comp (H.seg i).tgt ∈ D.cross ∪ ↑P := by
  have hc : ∀ (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ), s ∈ dom c → D.curve c s = D.path c s := by
    rintro (i | j) s hs
    · change D.path (.inl i) (projIcc 0 1 zero_le_one s) = _
      rw [projIcc_of_mem _ hs]
    · rfl
  rw [hc _ _ (H.seg i).tgt_mem]
  rcases (H.seg i).isSegmentEnd_tgt with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ?_
    rcases hσ : (H.seg i).comp with a | b
    · rcases h2 with h2 | h2 <;> rw [h2]
      · exact (D.end_mem a).1
      · exact (D.end_mem a).2
    · rw [hσ] at h1
      exact Bool.noConfusion h1

/-- A weak segment is not disjoint from itself. -/
theorem not_isDisjoint_self (σ : D.WeakSegment) : ¬ σ.IsDisjoint σ := by
  rintro (h | h)
  · exact h rfl
  · exact h σ.src left_mem_uIcc σ.src left_mem_uIcc 0 (fun _ ↦ rfl) (by simp)

/-- The segments of a chain are pairwise different. -/
theorem KChain.seg_injective {k : ℕ} (H : D.KChain k) : Function.Injective H.seg := by
  intro i j h
  by_contra hij
  have h1 : (H.seg i).IsDisjoint (H.seg j) := H.disjoint hij
  rw [h] at h1
  exact not_isDisjoint_self _ h1

end General

/-! ### The periods of a circle component -/

section Periods

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-- A component of a diagram, as a map of the line, does not change when the parameter is moved
by whole periods: by any integer on a circle component, by `0` on an arc. -/
theorem curve_add_intCast (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) (n : ℤ) (hn : c.isLeft → n = 0) :
    D.curve c (s + n) = D.curve c s := by
  rcases c with i | j
  · rw [hn rfl, Int.cast_zero, add_zero]
  · change D.path (.inr j) (s + n) = D.path (.inr j) s
    simpa using (D.periodic j).int_mul n s

/-- A circle component of a diagram does not pass through a marked point. -/
theorem curve_inr_notMem (j : Fin D.nL) (s : ℝ) : D.curve (.inr j) s ∉ (P : Set S) := by
  have h := D.notMem (.inr j) (Int.fract s) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  have e : D.path (.inr j) s = D.path (.inr j) (Int.fract s) := by
    have := (D.periodic j).int_mul ⌊s⌋ (Int.fract s)
    rw [mul_one, Int.fract_add_floor] at this
    exact this
  change D.path (.inr j) s ∉ _
  rw [e]
  exact fun hP ↦ h (Or.inr hP)

/-- The weak segment `σ` with both its parameters moved by `n` periods of its component: by any
integer on a circle component, by `0` on an arc. -/
def shiftSeg (σ : D.WeakSegment) (n : ℤ) (hn : σ.comp.isLeft → n = 0) : D.WeakSegment where
  comp := σ.comp
  src := σ.src + n
  tgt := σ.tgt + n
  src_mem := by
    have h := σ.src_mem
    rcases hc : σ.comp with i | j
    · rw [hn (by rw [hc]; rfl), Int.cast_zero, add_zero, ← hc]
      exact h
    · exact mem_univ _
  tgt_mem := by
    have h := σ.tgt_mem
    rcases hc : σ.comp with i | j
    · rw [hn (by rw [hc]; rfl), Int.cast_zero, add_zero, ← hc]
      exact h
    · exact mem_univ _
  src_ne_tgt h := σ.src_ne_tgt (add_right_cancel h)
  isSegmentEnd_src := by
    have h := σ.isSegmentEnd_src
    rcases hc : σ.comp with i | j
    · rw [hn (by rw [hc]; rfl), Int.cast_zero, add_zero, ← hc]
      exact h
    · rw [hc] at h
      rcases h with h | ⟨h, -⟩
      · refine Or.inl ?_
        have e : D.path (.inr j) (σ.src + n) = D.path (.inr j) σ.src := by
          simpa using (D.periodic j).int_mul n σ.src
        rw [e]
        exact h
      · exact Bool.noConfusion h
  isSegmentEnd_tgt := by
    have h := σ.isSegmentEnd_tgt
    rcases hc : σ.comp with i | j
    · rw [hn (by rw [hc]; rfl), Int.cast_zero, add_zero, ← hc]
      exact h
    · rw [hc] at h
      rcases h with h | ⟨h, -⟩
      · refine Or.inl ?_
        have e : D.path (.inr j) (σ.tgt + n) = D.path (.inr j) σ.tgt := by
          simpa using (D.periodic j).int_mul n σ.tgt
        rw [e]
        exact h
      · exact Bool.noConfusion h

/-- Moving a weak segment by no period at all leaves it as it is. -/
theorem shiftSeg_of_eq_zero (σ : D.WeakSegment) {n : ℤ} (hn : σ.comp.isLeft → n = 0)
    (h : n = 0) : shiftSeg σ n hn = σ := by
  subst h
  cases σ
  simp only [shiftSeg, Int.cast_zero, add_zero]

/-- A weak segment moved by periods runs over the same points of the surface: the two stretches
of the component are one and the same map of the unit interval. -/
theorem coe_strandPath_shiftSeg (σ : D.WeakSegment) (n : ℤ) (hn : σ.comp.isLeft → n = 0) :
    ⇑(D.strandPath (shiftSeg σ n hn).comp (shiftSeg σ n hn).src (shiftSeg σ n hn).tgt) =
      ⇑(D.strandPath σ.comp σ.src σ.tgt) := by
  funext x
  change D.curve σ.comp (σ.src + n + x * (σ.tgt + n - (σ.src + n))) =
    D.curve σ.comp (σ.src + x * (σ.tgt - σ.src))
  rw [show σ.src + n + x * (σ.tgt + n - (σ.src + n)) = σ.src + x * (σ.tgt - σ.src) + n by ring]
  exact curve_add_intCast _ _ n hn

/-- A weak segment moved by periods has the same two ends in the source `X` of the diagram. -/
theorem sameStrandPt_shiftSeg (σ : D.WeakSegment) (n : ℤ) (hn : σ.comp.isLeft → n = 0) :
    D.SameStrandPt σ.comp (shiftSeg σ n hn).comp σ.src (shiftSeg σ n hn).src ∧
      D.SameStrandPt σ.comp (shiftSeg σ n hn).comp σ.tgt (shiftSeg σ n hn).tgt :=
  ⟨⟨rfl, n, hn, rfl⟩, ⟨rfl, n, hn, rfl⟩⟩

/-- Two weak segments that start at one point of `X` and have the same signed length differ by
whole periods. -/
theorem exists_eq_shiftSeg (σ τ : D.WeakSegment)
    (h : D.SameStrandPt σ.comp τ.comp σ.src τ.src) (h' : τ.tgt - τ.src = σ.tgt - σ.src) :
    ∃ (n : ℤ) (hn : σ.comp.isLeft → n = 0), τ = shiftSeg σ n hn := by
  obtain ⟨hc, n, hn, hs⟩ := h
  refine ⟨n, hn, ?_⟩
  cases σ with
  | mk c s t _ _ _ _ _ =>
    cases τ with
    | mk c' s' t' _ _ _ _ _ =>
      simp only at hc hs h'
      subst hc
      simp only [shiftSeg, WeakSegment.mk.injEq, true_and]
      exact ⟨hs, by linarith⟩

/-- Being a segment does not depend on the periods. -/
theorem isSegment_shiftSeg_iff (σ : D.WeakSegment) (n : ℤ) (hn : σ.comp.isLeft → n = 0) :
    (shiftSeg σ n hn).IsSegment ↔ σ.IsSegment := by
  change σ.comp.isLeft ∨ |σ.tgt + n - (σ.src + n)| < 1 ↔ σ.comp.isLeft ∨ |σ.tgt - σ.src| < 1
  rw [add_sub_add_right_eq_sub]

/-- Being disjoint in `X` does not depend on the periods. -/
theorem isDisjoint_shiftSeg_iff (σ τ : D.WeakSegment) (n m : ℤ) (hn : σ.comp.isLeft → n = 0)
    (hm : τ.comp.isLeft → m = 0) :
    (shiftSeg σ n hn).IsDisjoint (shiftSeg τ m hm) ↔ σ.IsDisjoint τ := by
  by_cases hc : σ.comp = τ.comp
  swap
  · exact ⟨fun _ ↦ Or.inl hc, fun _ ↦ Or.inl hc⟩
  have hm' : σ.comp.isLeft → m = 0 := fun h ↦ hm (hc ▸ h)
  constructor
  · rintro (h | h)
    · exact absurd hc h
    · refine Or.inr fun s hs t ht k hk e ↦ ?_
      refine h (s + n) ?_ (t + m) ?_ (k + n - m) (fun hl ↦ ?_) ?_
      · change s + (n : ℝ) ∈ uIcc (σ.src + n) (σ.tgt + n)
        rw [← image_add_const_uIcc]
        exact ⟨s, hs, rfl⟩
      · change t + (m : ℝ) ∈ uIcc (τ.src + m) (τ.tgt + m)
        rw [← image_add_const_uIcc]
        exact ⟨t, ht, rfl⟩
      · rw [hk hl, hn hl, hm' hl]
        rfl
      · rw [e]
        push_cast
        ring
  · rintro (h | h)
    · exact absurd hc h
    · refine Or.inr fun s hs t ht k hk e ↦ ?_
      change s ∈ uIcc (σ.src + (n : ℝ)) (σ.tgt + n) at hs
      change t ∈ uIcc (τ.src + (m : ℝ)) (τ.tgt + m) at ht
      rw [← image_add_const_uIcc] at hs ht
      obtain ⟨s, hs, rfl⟩ := hs
      obtain ⟨t, ht, rfl⟩ := ht
      refine h s hs t ht (k + m - n) (fun hl ↦ ?_) ?_
      · rw [hk hl, hn hl, hm' hl]
        rfl
      · push_cast
        linarith

/-- Where a weak chain has a turn, at a junction over a marked point, the two weak segments
that meet there lie on arcs of the diagram: a circle component does not pass through a marked
point.  The parameters of an arc are the points of the arc, so that no turn of a chain involves
a choice of periods. -/
theorem isLeft_of_junction_mem {k : ℕ} (H : D.WeakKChain k) (i : Fin k)
    (h : D.curve (H.seg i).comp (H.seg i).tgt ∈ P) :
    (H.seg i).comp.isLeft = true ∧ (H.seg (finRotate k i)).comp.isLeft = true := by
  have h' := h
  rw [H.junction i] at h'
  constructor
  · rcases hc : (H.seg i).comp with a | b
    · rfl
    · rw [hc] at h
      exact absurd h (curve_inr_notMem b _)
  · rcases hc : (H.seg (finRotate k i)).comp with a | b
    · rfl
    · rw [hc] at h'
      exact absurd h' (curve_inr_notMem b _)

/-- The weak segments of a weak chain, each moved by periods of its component, form a weak chain
with the same turns. -/
theorem exists_weakKChain_shiftSeg {k : ℕ} (H : D.WeakKChain k) (n : Fin k → ℤ)
    (hn : ∀ i, (H.seg i).comp.isLeft → n i = 0) :
    ∃ H' : D.WeakKChain k, (∀ i, H'.seg i = shiftSeg (H.seg i) (n i) (hn i)) ∧
      ∀ i h h', HEq (H'.turn i h') (H.turn i h) := by
  have hP : ∀ i, D.curve (shiftSeg (H.seg i) (n i) (hn i)).comp
      (shiftSeg (H.seg i) (n i) (hn i)).tgt ∈ P → D.curve (H.seg i).comp (H.seg i).tgt ∈ P := by
    intro i h
    rw [← curve_add_intCast _ _ _ (hn i)]
    exact h
  have key : ∀ i, D.curve (H.seg i).comp (H.seg i).tgt ∈ P →
      (shiftSeg (H.seg i) (n i) (hn i)).Turn
        (shiftSeg (H.seg (finRotate k i)) (n (finRotate k i)) (hn _)) true false =
      (H.seg i).Turn (H.seg (finRotate k i)) true false := by
    intro i h
    obtain ⟨h1, h2⟩ := isLeft_of_junction_mem H i h
    rw [shiftSeg_of_eq_zero _ _ (hn i h1), shiftSeg_of_eq_zero _ _ (hn _ h2)]
  refine ⟨{ seg := fun i ↦ shiftSeg (H.seg i) (n i) (hn i)
            loop := H.loop
            junction := fun i ↦ ?_
            turn := fun i hi ↦ cast (key i (hP i hi)).symm (H.turn i (hP i hi)) },
    fun i ↦ rfl, fun i h h' ↦ cast_heq _ _⟩
  change D.curve (H.seg i).comp ((H.seg i).tgt + n i) =
    D.curve (H.seg (finRotate k i)).comp ((H.seg (finRotate k i)).src + n (finRotate k i))
  rw [curve_add_intCast _ _ _ (hn i), curve_add_intCast _ _ _ (hn _)]
  exact H.junction i

/-- The segments of a chain, each moved by periods of its component, form a chain with the same
turns: the choice of the periods is harmless. -/
theorem exists_kChain_shiftSeg {k : ℕ} (H : D.KChain k) (n : Fin k → ℤ)
    (hn : ∀ i, (H.seg i).comp.isLeft → n i = 0) :
    ∃ H' : D.KChain k, (∀ i, H'.seg i = shiftSeg (H.seg i) (n i) (hn i)) ∧
      ∀ i h h', HEq (H'.turn i h') (H.turn i h) := by
  obtain ⟨H', hs, ht⟩ := exists_weakKChain_shiftSeg H.toWeakKChain n hn
  refine ⟨⟨H', fun i ↦ ?_, fun i j hij ↦ ?_⟩, hs, ht⟩
  · rw [hs i]
    exact (isSegment_shiftSeg_iff _ _ _).2 (H.isSegment i)
  · change (H'.seg i).IsDisjoint (H'.seg j)
    rw [hs i, hs j]
    exact (isDisjoint_shiftSeg_iff _ _ _ _ _ _).2 (H.disjoint hij)

/-- Conversely, two weak chains whose weak segments start at the same points of `X` and have
the same signed lengths differ by periods. -/
theorem exists_forall_seg_eq_shiftSeg {k : ℕ} (H H' : D.WeakKChain k)
    (h : ∀ i, D.SameStrandPt (H.seg i).comp (H'.seg i).comp (H.seg i).src (H'.seg i).src)
    (h' : ∀ i, (H'.seg i).tgt - (H'.seg i).src = (H.seg i).tgt - (H.seg i).src) :
    ∃ (n : Fin k → ℤ) (hn : ∀ i, (H.seg i).comp.isLeft → n i = 0),
      ∀ i, H'.seg i = shiftSeg (H.seg i) (n i) (hn i) := by
  choose n hn hs using fun i ↦ exists_eq_shiftSeg (H.seg i) (H'.seg i) (h i) (h' i)
  exact ⟨n, hn, hs⟩

end Periods

/-! ### Turns at a point that is not marked -/

section Plane

/-- In the plane, around a meeting point that is not marked, a round disc without marked points
carries an arc from `σ` to `τ` that leaves `σ` after two given points and reaches `τ` before two
given points. -/
theorem exists_turnArc_closedBall {P : Finset ℂ} {D : CurveDiagram 𝓘(ℝ, ℂ) ℂ P}
    {σ τ : D.WeakSegment} {e₁ e₂ : Bool}
    (hmeet : D.curve τ.comp (τ.endpoint e₂) = D.curve σ.comp (σ.endpoint e₁)) {r : ℝ}
    (hr : 0 < r)
    (hP : Metric.closedBall (D.curve σ.comp (σ.endpoint e₁)) r ⊆ (↑P : Set ℂ)ᶜ) {x x' y y' : ℝ}
    (hx : x ∈ uIcc σ.src σ.tgt \ {σ.endpoint e₁}) (hx' : x' ∈ uIcc σ.src σ.tgt \ {σ.endpoint e₁})
    (hy : y ∈ uIcc τ.src τ.tgt \ {τ.endpoint e₂})
    (hy' : y' ∈ uIcc τ.src τ.tgt \ {τ.endpoint e₂}) :
    ∃ T : σ.TurnArc τ e₁ e₂, T.nhd = Metric.closedBall (D.curve σ.comp (σ.endpoint e₁)) r ∧
      T.fst ∈ uIcc x (σ.endpoint e₁) ∧ T.fst ∈ uIcc x' (σ.endpoint e₁) ∧
      T.snd ∈ uIcc (τ.endpoint e₂) y ∧ T.snd ∈ uIcc (τ.endpoint e₂) y' := by
  have key : ∀ (ρ : D.WeakSegment) (e : Bool),
      D.curve ρ.comp (ρ.endpoint e) = D.curve σ.comp (σ.endpoint e₁) →
      ∀ u u' : ℝ, u ∈ uIcc ρ.src ρ.tgt \ {ρ.endpoint e} → u' ∈ uIcc ρ.src ρ.tgt \ {ρ.endpoint e} →
        ∃ z ∈ uIcc ρ.src ρ.tgt \ {ρ.endpoint e}, z ∈ uIcc u (ρ.endpoint e) ∧
          z ∈ uIcc u' (ρ.endpoint e) ∧ D.curve ρ.comp '' uIcc z (ρ.endpoint e) ⊆
            Metric.closedBall (D.curve σ.comp (σ.endpoint e₁)) r := by
    intro ρ e hρ u u' hu hu'
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 (D.curve ρ.comp).continuous (ρ.endpoint e) r hr
    have he : ρ.endpoint e = ρ.src ∨ ρ.endpoint e = ρ.tgt := by
      cases e
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨z, hz, hzu, hzu', hzδ⟩ := exists_mem_uIcc_near he hu hu' hδ
    refine ⟨z, hz, hzu, hzu', ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← hρ]
    refine Metric.mem_closedBall.2 (hcont w ?_).le
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_sub_right_of_mem_uIcc hw).trans_lt (by rwa [abs_sub_comm])
  obtain ⟨a, ha, hax, hax', hat⟩ := key σ e₁ rfl x x' hx hx'
  obtain ⟨b, hb, hby, hby', hbt⟩ := key τ e₂ hmeet y y' hy hy'
  have hj := (convex_closedBall (D.curve σ.comp (σ.endpoint e₁)) r).isPathConnected
    ⟨_, Metric.mem_closedBall_self hr.le⟩ |>.joinedIn _ (hat ⟨a, left_mem_uIcc, rfl⟩) _
      (hbt ⟨b, left_mem_uIcc, rfl⟩)
  refine ⟨.mk _ a b hj.somePath ⟨isClosedDisc_closedBall _ hr, Metric.closedBall_mem_nhds _ hr,
    fun w hw ↦ absurd hw.1 (hP hw.2), hmeet, ha, hb, hat, ?_, ?_⟩, rfl, hax, hax', ?_, ?_⟩
  · rwa [uIcc_comm]
  · rintro _ ⟨t, rfl⟩
    exact ⟨hj.somePath_mem t, hP (hj.somePath_mem t)⟩
  · rwa [uIcc_comm]
  · rwa [uIcc_comm]

/-- In the plane there is exactly one turn at a meeting point that is not marked: there a turn
is no datum. -/
theorem nonempty_unique_turn_of_notMem {P : Finset ℂ} {D : CurveDiagram 𝓘(ℝ, ℂ) ℂ P}
    {σ τ : D.WeakSegment} {e₁ e₂ : Bool}
    (hmeet : D.curve τ.comp (τ.endpoint e₂) = D.curve σ.comp (σ.endpoint e₁))
    (hp : D.curve σ.comp (σ.endpoint e₁) ∉ P) : Nonempty (Unique (σ.Turn τ e₁ e₂)) := by
  have hopen : (↑P : Set ℂ)ᶜ ∈ 𝓝 (D.curve σ.comp (σ.endpoint e₁)) :=
    P.finite_toSet.isClosed.isOpen_compl.mem_nhds hp
  have hother : ∀ (ρ : D.WeakSegment) (e : Bool),
      ρ.endpoint (!e) ∈ uIcc ρ.src ρ.tgt \ {ρ.endpoint e} := by
    intro ρ e
    cases e
    · exact ⟨right_mem_uIcc, fun h ↦ ρ.src_ne_tgt (mem_singleton_iff.1 h).symm⟩
    · exact ⟨left_mem_uIcc, fun h ↦ ρ.src_ne_tgt (mem_singleton_iff.1 h)⟩
  have key : ∀ T T' : σ.TurnArc τ e₁ e₂,
      (Quot.mk _ T : σ.Turn τ e₁ e₂) = Quot.mk _ T' := by
    intro T T'
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem (Filter.inter_mem T.mem_nhds T'.mem_nhds) hopen)
    obtain ⟨T'', hn, h1, h2, h3, h4⟩ := exists_turnArc_closedBall hmeet hr
      (fun w hw ↦ (hball hw).2) T.fst_mem T'.fst_mem T.snd_mem T'.snd_mem
    rw [mk_eq_of_subset T T'' hp (hn ▸ fun w hw ↦ (hball hw).1.1) h1 h3,
      mk_eq_of_subset T' T'' hp (hn ▸ fun w hw ↦ (hball hw).1.2) h2 h4]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hopen
  obtain ⟨T, -⟩ := exists_turnArc_closedBall hmeet hr hball (hother σ e₁) (hother σ e₁)
    (hother τ e₂) (hother τ e₂)
  exact ⟨⟨⟨Quot.mk _ T⟩, fun t ↦ Quot.inductionOn t fun T' ↦ key _ _⟩⟩

end Plane

/-! ### The monogon: turns at a puncture -/

section Monogon

/-- An arc at the puncture `2` of the monogon between two of its weak segments, in the closed
disc of centre `2` and radius `2`: it leaves the first weak segment and reaches the second one
half way, at the point `0`, and follows a given loop at `0` inside the punctured disc. -/
noncomputable def monogonTurnArc (σ τ : monogonArc.WeakSegment) (e₁ e₂ : Bool)
    (h₁ : monogonArc.curve σ.comp (σ.endpoint e₁) = 2)
    (h₂ : monogonArc.curve τ.comp (τ.endpoint e₂) = 2)
    (hσ : (1 / 2 : ℝ) ∈ uIcc σ.src σ.tgt \ {σ.endpoint e₁})
    (hτ : (1 / 2 : ℝ) ∈ uIcc τ.src τ.tgt \ {τ.endpoint e₂}) (arc : Path (0 : ℂ) 0)
    (harc : ∀ t, ‖arc t - 2‖ ≤ 2 ∧ arc t ≠ 2) : σ.TurnArc τ e₁ e₂ :=
  .mk (Metric.closedBall 2 2) (1 / 2) (1 / 2)
    (arc.cast (curve_monogonArc_half _) (curve_monogonArc_half _))
    ⟨isClosedDisc_closedBall 2 two_pos, by
      rw [h₁]
      exact Metric.closedBall_mem_nhds _ two_pos, by
      rw [h₁]
      exact fun x hx ↦ Finset.mem_singleton.1 hx.1, h₂.trans h₁.symm, hσ, hτ,
      image_subset_iff.2 fun s _ ↦ curve_monogonArc_mem_closedBall _ s,
      image_subset_iff.2 fun s _ ↦ curve_monogonArc_mem_closedBall _ s, by
      rintro _ ⟨t, rfl⟩
      exact ⟨mem_closedBall_iff_norm.2 (harc t).1, fun h ↦
        (harc t).2 (Finset.mem_singleton.1 h)⟩⟩

/-- The constant loop at `0` stays in the punctured disc of centre `2` and radius `2`. -/
theorem refl_mem (t : unitInterval) :
    ‖Path.refl (0 : ℂ) t - 2‖ ≤ 2 ∧ Path.refl (0 : ℂ) t ≠ 2 := by
  rw [Path.refl_apply]
  norm_num

/-- The circle round `2` stays in the punctured disc of centre `2` and radius `2`. -/
theorem roundPath_mem (t : unitInterval) : ‖roundPath t - 2‖ ≤ 2 ∧ roundPath t ≠ 2 :=
  ⟨(norm_roundPath_sub t).le, roundPath_ne t⟩

/-- The arc of the monogon ends at its marked point, `true` being the end of the weak segment. -/
theorem curve_monogonSeg_tgt :
    monogonArc.curve monogonSeg.comp (monogonSeg.endpoint true) = 2 :=
  curve_monogonArc_one _

/-- The arc of the monogon starts at its marked point. -/
theorem curve_monogonSeg_src :
    monogonArc.curve monogonSeg.comp (monogonSeg.endpoint false) = 2 :=
  curve_monogonArc_zero _

/-- The parameter `1 / 2` lies on the arc of the monogon and is not its end. -/
theorem half_mem_tgt : (1 / 2 : ℝ) ∈ uIcc monogonSeg.src monogonSeg.tgt \
    {monogonSeg.endpoint true} := by
  change (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {1}
  rw [uIcc_of_le zero_le_one]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The parameter `1 / 2` lies on the arc of the monogon and is not its start. -/
theorem half_mem_src : (1 / 2 : ℝ) ∈ uIcc monogonSeg.src monogonSeg.tgt \
    {monogonSeg.endpoint false} := by
  change (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {0}
  rw [uIcc_of_le zero_le_one]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The arc at the puncture of the monogon, from the end of its arc to the start, that stays at
the point `0`. -/
noncomputable def constTurnArc : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurnArc monogonSeg monogonSeg true false curve_monogonSeg_tgt curve_monogonSeg_src
    half_mem_tgt half_mem_src (Path.refl 0) refl_mem

/-- The arc at the puncture of the monogon, from the end of its arc to the start, that runs once
round the puncture. -/
noncomputable def roundTurnArc : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurnArc monogonSeg monogonSeg true false curve_monogonSeg_tgt curve_monogonSeg_src
    half_mem_tgt half_mem_src roundPath roundPath_mem

/-- The arcs at the puncture `2` of the monogon avoid `2`. -/
theorem arc_ne_two (T : monogonSeg.TurnArc monogonSeg true false) (t : unitInterval) :
    T.arc t ≠ 2 :=
  fun h ↦ arc_notMem T t (by rw [h]; exact Finset.mem_singleton_self _)

/-- An arc at the puncture of the monogon leaves the arc of the monogon strictly between its
two ends. -/
theorem fst_mem_Ioo (T : monogonSeg.TurnArc monogonSeg true false) : T.fst ∈ Ioo (0 : ℝ) 1 := by
  have h := T.fst_mem
  change T.fst ∈ uIcc (0 : ℝ) 1 \ {1} at h
  rw [uIcc_of_le zero_le_one] at h
  refine ⟨lt_of_le_of_ne h.1.1 fun h0 ↦ curve_fst_notMem T ?_, lt_of_le_of_ne h.1.2 h.2⟩
  rw [← h0, curve_monogonArc_zero]
  exact Finset.mem_singleton_self _

/-- An arc at the puncture of the monogon reaches the arc of the monogon strictly between its
two ends. -/
theorem snd_mem_Ioo (T : monogonSeg.TurnArc monogonSeg true false) : T.snd ∈ Ioo (0 : ℝ) 1 := by
  have h := T.snd_mem
  change T.snd ∈ uIcc (0 : ℝ) 1 \ {0} at h
  rw [uIcc_of_le zero_le_one] at h
  refine ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), lt_of_le_of_ne h.1.2 fun h1 ↦ ?_⟩
  have h2 := arc_notMem T 1
  rw [T.arc.target, h1, curve_monogonArc_one] at h2
  exact h2 (Finset.mem_singleton_self _)

/-- A stretch of the arc of the monogon strictly between its ends lies to the left of the
marked point. -/
theorem re_strandPath_monogonArc_lt (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) (t : unitInterval) :
    (monogonArc.strandPath c s s' t).re < (2 : ℂ).re := by
  change (monogonArc.curve c (s + t * (s' - s))).re < (2 : ℂ).re
  have t0 : (0 : ℝ) ≤ t := t.2.1
  have t1 : (t : ℝ) ≤ 1 := t.2.2
  have h : s + t * (s' - s) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · nlinarith [mul_nonneg t0 hs'.1.le, mul_nonneg (sub_nonneg.2 t1) hs.1.le, hs.1, hs'.1]
    · nlinarith [mul_nonneg t0 (sub_nonneg.2 hs'.2.le),
        mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hs.2.le), hs.2, hs'.2]
  exact re_curve_monogonArc_lt c h

/-- The winding round the puncture of the monogon does not change under a move between arcs. -/
theorem windAt_eq_of_slides {T T' : monogonSeg.TurnArc monogonSeg true false}
    (h : T.Slides T') :
    Winding.windAt 2 T.arc (arc_ne_two T) = Winding.windAt 2 T'.arc (arc_ne_two T') := by
  obtain ⟨-, F, hF⟩ := h
  exact Winding.windAt_eq_of_homotopy_trans 2 T.arc T'.arc _ _ (arc_ne_two T) (arc_ne_two T')
    (re_strandPath_monogonArc_lt _ (fst_mem_Ioo T) (fst_mem_Ioo T'))
    (re_strandPath_monogonArc_lt _ (snd_mem_Ioo T') (snd_mem_Ioo T)) F
    (fun q e ↦ (hF q).2 (by rw [e]; exact Finset.mem_singleton_self _))

/-- The winding round the puncture of the monogon is an invariant of the turn. -/
theorem windAt_eq_of_mk_eq {T T' : monogonSeg.TurnArc monogonSeg true false}
    (h : (Quot.mk _ T : monogonSeg.Turn monogonSeg true false) = Quot.mk _ T') :
    Winding.windAt 2 T.arc (arc_ne_two T) = Winding.windAt 2 T'.arc (arc_ne_two T') := by
  have key : ∀ T T' : monogonSeg.TurnArc monogonSeg true false,
      Relation.EqvGen WeakSegment.TurnArc.Slides T T' →
        Winding.windAt 2 T.arc (arc_ne_two T) = Winding.windAt 2 T'.arc (arc_ne_two T') := by
    intro T T' hT
    induction hT with
    | rel x y hxy => exact windAt_eq_of_slides hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key _ _ (Quot.eqvGen_exact h)

/-- The constant arc does not wind round the puncture of the monogon. -/
theorem windAt_constTurnArc :
    Winding.windAt 2 constTurnArc.arc (arc_ne_two constTurnArc) = 0 :=
  Winding.windAt_eq_zero_of_re_lt 2 _ _ fun t ↦ by
    change (Path.refl (0 : ℂ) t).re < (2 : ℂ).re
    rw [Path.refl_apply]
    norm_num

/-- The round arc winds once round the puncture of the monogon. -/
theorem windAt_roundTurnArc :
    Winding.windAt 2 roundTurnArc.arc (arc_ne_two roundTurnArc) = 2 * Real.pi * Complex.I :=
  (Winding.windAt_cast 2 roundPath (curve_monogonArc_half _) (curve_monogonArc_half _)
    roundPath_ne).trans windAt_roundPath

/-- The arcs that represent a turn at the puncture `2` of the monogon avoid the puncture. -/
theorem arc_ne_two_of_mk_eq (t : monogonSeg.Turn monogonSeg true false) :
    ∀ T : monogonSeg.TurnArc monogonSeg true false, Quot.mk _ T = t →
      ∀ s : unitInterval, T.arc s ≠ 2 :=
  fun T _ s ↦ arc_ne_two T s

/-- The loop at `0` that runs `n` times round the puncture `2` of the monogon. -/
noncomputable def roundPow : ℕ → Path (0 : ℂ) 0
  | 0 => Path.refl 0
  | n + 1 => (roundPow n).trans roundPath

/-- The loop that runs `n` times round the puncture stays in the punctured disc of centre `2`
and radius `2`. -/
theorem roundPow_mem (n : ℕ) (t : unitInterval) : ‖roundPow n t - 2‖ ≤ 2 ∧ roundPow n t ≠ 2 := by
  induction n generalizing t with
  | zero => exact refl_mem t
  | succ n ih =>
    change ‖((roundPow n).trans roundPath) t - 2‖ ≤ 2 ∧ ((roundPow n).trans roundPath) t ≠ 2
    rw [Path.trans_apply]
    split_ifs
    · exact ih _
    · exact roundPath_mem _

/-- The loop that runs `n` times round the puncture winds `n` times round it. -/
theorem windAt_roundPow (n : ℕ) :
    Winding.windAt 2 (roundPow n) (fun t ↦ (roundPow_mem n t).2) =
      n * (2 * Real.pi * Complex.I) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Winding.windAt_eq_zero_of_re_lt 2 _ _ fun t ↦ by
      change (Path.refl (0 : ℂ) t).re < (2 : ℂ).re
      rw [Path.refl_apply]
      norm_num
  | succ n ih =>
    rw [show Winding.windAt 2 (roundPow (n + 1)) (fun t ↦ (roundPow_mem (n + 1) t).2) = _ from
      Winding.windAt_trans 2 (roundPow n) roundPath (fun t ↦ (roundPow_mem n t).2) roundPath_ne
        (fun t ↦ (roundPow_mem (n + 1) t).2), ih, windAt_roundPath]
    push_cast
    ring

/-- The arc at the puncture of the monogon, from the end of its arc to the start, that runs `n`
times round the puncture. -/
noncomputable def roundPowTurnArc (n : ℕ) : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurnArc monogonSeg monogonSeg true false curve_monogonSeg_tgt curve_monogonSeg_src
    half_mem_tgt half_mem_src (roundPow n) (roundPow_mem n)

/-- The winding round the puncture of the monogon is a function of the turn, and every multiple
of `2πi` by a natural number is a value: there is a function on the turns from the end of the
arc of the monogon to its start whose value at the turn of an arc is the winding of the arc,
and for each `n` it is `n · 2πi` at some turn. -/
theorem exists_windAt_turn_monogonArc :
    ∃ w : monogonSeg.Turn monogonSeg true false → ℂ,
      (∀ (T : monogonSeg.TurnArc monogonSeg true false) (h : ∀ s, T.arc s ≠ 2),
        w (Quot.mk _ T) = Winding.windAt 2 T.arc h) ∧
      ∀ n : ℕ, ∃ t, w t = n * (2 * Real.pi * Complex.I) :=
  ⟨Quot.lift (fun T ↦ Winding.windAt 2 T.arc (arc_ne_two T)) fun _ _ h ↦ windAt_eq_of_slides h,
    fun _ _ ↦ rfl, fun n ↦ ⟨Quot.mk _ (roundPowTurnArc n),
      (Winding.windAt_cast 2 (roundPow n) (curve_monogonArc_half _) (curve_monogonArc_half _)
        fun t ↦ (roundPow_mem n t).2).trans (windAt_roundPow n)⟩⟩

/-- At a puncture there are infinitely many turns: the turns from the end of the arc of the
monogon to its start form an infinite set. -/
theorem infinite_turn_monogonArc : Infinite (monogonSeg.Turn monogonSeg true false) := by
  obtain ⟨w, -, hw⟩ := exists_windAt_turn_monogonArc
  choose t ht using hw
  refine Infinite.of_injective t fun m n h ↦ ?_
  have h1 := congrArg w h
  rw [ht, ht] at h1
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h1

/-- At the puncture of the monogon there are two different turns from the end of the arc of
the monogon to its start with arcs in one and the same neighbourhood and between the same two
points: the turn of the arc that stays put and the turn of the arc that runs once round the
puncture. -/
theorem exists_turnArc_mk_ne_monogonArc :
    ∃ (t t' : monogonSeg.Turn monogonSeg true false)
      (T T' : monogonSeg.TurnArc monogonSeg true false), T.nhd = Metric.closedBall 2 2 ∧
      T'.nhd = Metric.closedBall 2 2 ∧ T.fst = T'.fst ∧ T.snd = T'.snd ∧
      Quot.mk _ T = t ∧ Quot.mk _ T' = t' ∧ t ≠ t' := by
  refine ⟨_, _, constTurnArc, roundTurnArc, rfl, rfl, rfl, rfl, rfl, rfl, fun h ↦ ?_⟩
  have h1 := windAt_eq_of_mk_eq h
  rw [windAt_constTurnArc, windAt_roundTurnArc] at h1
  exact Complex.two_pi_I_ne_zero h1.symm

/-- At a puncture there is more than one turn: the turns from the end of the arc of the monogon
to its start do not form a single point. -/
theorem not_subsingleton_turn_monogonArc :
    ¬ Subsingleton (monogonSeg.Turn monogonSeg true false) := fun h ↦ by
  obtain ⟨t, t', -, -, -, -, -, -, -, -, hne⟩ := exists_turnArc_mk_ne_monogonArc
  exact hne (h.elim _ _)

/-- A turn is a class of arcs and not an arc, and its arcs need not share a neighbourhood: at
the puncture of the monogon some turn is the turn of two arcs with different neighbourhoods,
the constant arc read in the discs of radius `3` and of radius `2`. -/
theorem exists_turnArc_ne_mk_eq_monogonArc :
    ∃ (t : monogonSeg.Turn monogonSeg true false)
      (T T' : monogonSeg.TurnArc monogonSeg true false), T.nhd ≠ T'.nhd ∧ Quot.mk _ T = t ∧
        Quot.mk _ T' = t := by
  have hsub : constTurnArc.nhd ⊆ Metric.closedBall (2 : ℂ) 3 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hP : ↑({2} : Finset ℂ) ∩ Metric.closedBall (2 : ℂ) 3 ⊆
      {monogonArc.curve monogonSeg.comp (monogonSeg.endpoint true)} := by
    rw [curve_monogonSeg_tgt]
    exact fun x hx ↦ Finset.mem_singleton.1 hx.1
  refine ⟨_, widen constTurnArc _ (isClosedDisc_closedBall 2 (by norm_num)) hsub hP,
    constTurnArc, fun h ↦ ?_, mk_widen _ _ _ _ _, rfl⟩
  have h1 : Metric.closedBall (2 : ℂ) 3 = Metric.closedBall (2 : ℂ) 2 := h
  have h2 : (5 : ℂ) ∈ Metric.closedBall (2 : ℂ) 3 := by
    rw [mem_closedBall_iff_norm]
    norm_num
  rw [h1, mem_closedBall_iff_norm] at h2
  norm_num at h2

/-! ### The monogon: chains -/

/-- The end of the arc of the monogon lies over the marked point. -/
theorem curve_monogonSeg_tgt_mem :
    monogonArc.curve monogonSeg.comp monogonSeg.tgt ∈ ({2} : Finset ℂ) := by
  rw [show monogonArc.curve monogonSeg.comp monogonSeg.tgt = 2 from curve_monogonArc_one _]
  exact Finset.mem_singleton_self _

/-- The arc of the monogon with a turn at the marked point, from its end to its start, as a
`1`-chain. -/
noncomputable def monogonChain (t : monogonSeg.Turn monogonSeg true false) :
    monogonArc.KChain 1 where
  seg _ := monogonSeg
  loop h := absurd h one_ne_zero
  junction _ := (curve_monogonArc_one _).trans (curve_monogonArc_zero _).symm
  turn _ _ := t
  isSegment _ := Or.inl rfl
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The `1`-chain of the monogon remembers its turn. -/
theorem toWeakKChain_monogonChain_injective {t t' : monogonSeg.Turn monogonSeg true false}
    (h : (monogonChain t).toWeakKChain = (monogonChain t').toWeakKChain) : t = t' := by
  injection h with _ _ h2
  exact congr_fun (congr_fun h2 0) curve_monogonSeg_tgt_mem

/-- The arc of the monogon is a `1`-chain: it is a segment, it ends where it starts, at the
marked point, and it takes a turn there. -/
theorem exists_kChain_one_monogonArc : ∃ H : monogonArc.KChain 1, H.seg 0 = monogonSeg :=
  ⟨monogonChain (Quot.mk _ constTurnArc), rfl⟩

/-- The turn is part of a chain: on the monogon there are two different `1`-chains with the
same segment, one for each of two turns at the puncture. -/
theorem exists_kChain_ne_monogonArc :
    ∃ H H' : monogonArc.KChain 1, H.seg = H'.seg ∧ H ≠ H' := by
  obtain ⟨t, t', -, -, -, -, -, -, -, -, hne⟩ := exists_turnArc_mk_ne_monogonArc
  exact ⟨monogonChain t, monogonChain t', rfl, fun h ↦
    hne (toWeakKChain_monogonChain_injective (congrArg KChain.toWeakKChain h))⟩

/-- The same holds for weak chains: two different weak `1`-chains with the same weak segment. -/
theorem exists_weakKChain_ne_monogonArc :
    ∃ H H' : monogonArc.WeakKChain 1, H.seg = H'.seg ∧ H ≠ H' := by
  obtain ⟨t, t', -, -, -, -, -, -, -, -, hne⟩ := exists_turnArc_mk_ne_monogonArc
  exact ⟨(monogonChain t).toWeakKChain, (monogonChain t').toWeakKChain, rfl, fun h ↦
    hne (toWeakKChain_monogonChain_injective h)⟩

/-- The arc of the monogon run forwards and then backwards, with the turns that stay put at its
two ends, as a weak `2`-chain. -/
noncomputable def monogonBackForth : monogonArc.WeakKChain 2 where
  seg := ![monogonSeg, monogonSegRev]
  loop h := absurd h two_ne_zero
  junction i := by
    fin_cases i
    · exact (curve_monogonArc_one _).trans (curve_monogonArc_one _).symm
    · exact (curve_monogonArc_zero _).trans (curve_monogonArc_zero _).symm
  turn i _ := Quot.mk _ (monogonTurnArc _ _ true false
    (by fin_cases i
        · exact curve_monogonArc_one _
        · exact curve_monogonArc_zero _)
    (by fin_cases i
        · exact curve_monogonArc_one _
        · exact curve_monogonArc_zero _)
    (by fin_cases i
        · change (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {1}
          rw [uIcc_of_le zero_le_one]
          exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        · change (1 / 2 : ℝ) ∈ uIcc (1 : ℝ) 0 \ {0}
          rw [uIcc_of_ge zero_le_one]
          exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩)
    (by fin_cases i
        · change (1 / 2 : ℝ) ∈ uIcc (1 : ℝ) 0 \ {1}
          rw [uIcc_of_ge zero_le_one]
          exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        · change (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {0}
          rw [uIcc_of_le zero_le_one]
          exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩)
    (Path.refl 0) refl_mem)

/-- An arc run forwards and then backwards is a weak `2`-chain, whatever the turns: on the
monogon, with the turns that stay put. -/
theorem exists_weakKChain_two_monogonArc :
    ∃ H : monogonArc.WeakKChain 2, H.seg 0 = monogonSeg ∧ H.seg 1 = monogonSegRev :=
  ⟨monogonBackForth, rfl, rfl⟩

/-- An arc and the same arc run backwards are not disjoint: they do not make a `2`-chain. -/
theorem not_exists_kChain_two_monogonArc :
    ¬ ∃ H : monogonArc.KChain 2, H.seg 0 = monogonSeg ∧ H.seg 1 = monogonSegRev := by
  rintro ⟨H, h0, h1⟩
  have h : (H.seg 0).IsDisjoint (H.seg 1) := H.disjoint (by decide)
  rw [h0, h1] at h
  rcases h with h | h
  · exact h rfl
  · exact h 0 left_mem_uIcc 0 right_mem_uIcc 0 (fun _ ↦ rfl) (by simp)

end Monogon

/-! ### The bigon `(ℂ, {0, 1})` -/

section Bigon

/-- The arc of a turn at the mark `1` of the bigon `(ℂ, {0, 1})`, from the straight arc run
forwards to the same arc run backwards: the disc of radius `1 / 2` about the mark, both ends at
the parameter `3 / 4`, and the arc that stays at that point. -/
noncomputable def straightTurnArcFwdBwd : straightArcFwd.TurnArc straightArcBwd true false :=
  .mk (Metric.closedBall 1 (1 / 2)) (3 / 4) (3 / 4) (Path.refl _) (by
    refine ⟨isClosedDisc_closedBall_half 1, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change Metric.closedBall (1 : ℂ) (1 / 2) ∈ 𝓝 (straightArc.curve (.inl (0 : Fin 1)) 1)
      rw [curve_straightArc_one]
      exact Metric.closedBall_mem_nhds _ (by norm_num)
    · change ((({0, 1} : Finset ℂ) : Set ℂ) ∩ Metric.closedBall 1 (1 / 2)) ⊆
        {straightArc.curve (.inl (0 : Fin 1)) 1}
      rw [curve_straightArc_one]
      rintro w ⟨hw, hw'⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · rw [Metric.mem_closedBall, dist_eq_norm] at hw'
        norm_num at hw'
      · rfl
    · change (3 / 4 : ℝ) ∈ uIcc 0 1 \ {1}
      exact ⟨by rw [uIcc_of_le zero_le_one]; norm_num, by norm_num⟩
    · change (3 / 4 : ℝ) ∈ uIcc 1 0 \ {1}
      exact ⟨by rw [uIcc_of_ge zero_le_one]; norm_num, by norm_num⟩
    · change straightArc.curve (.inl (0 : Fin 1)) '' uIcc (3 / 4) 1 ⊆ _
      rw [uIcc_of_le (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦ curve_straightArc_mem_closedBall_one hs
    · change straightArc.curve (.inl (0 : Fin 1)) '' uIcc 1 (3 / 4) ⊆ _
      rw [uIcc_of_ge (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦ curve_straightArc_mem_closedBall_one hs
    · rintro _ ⟨t, rfl⟩
      change straightArc.curve (.inl (0 : Fin 1)) (3 / 4) ∈ _
      refine ⟨curve_straightArc_mem_closedBall_one ⟨le_rfl, by norm_num⟩, ?_⟩
      rw [curve_straightArc ⟨by norm_num, by norm_num⟩]
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      norm_num)

/-- The arc of a turn at the mark `0` of the bigon `(ℂ, {0, 1})`, from the straight arc run
backwards to the same arc run forwards: the disc of radius `1 / 2` about the mark, both ends at
the parameter `1 / 4`, and the arc that stays at that point. -/
noncomputable def straightTurnArcBwdFwd : straightArcBwd.TurnArc straightArcFwd true false :=
  .mk (Metric.closedBall 0 (1 / 2)) (1 / 4) (1 / 4) (Path.refl _) (by
    refine ⟨isClosedDisc_closedBall_half 0, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change Metric.closedBall (0 : ℂ) (1 / 2) ∈ 𝓝 (straightArc.curve (.inl (0 : Fin 1)) 0)
      rw [curve_straightArc_zero]
      exact Metric.closedBall_mem_nhds _ (by norm_num)
    · change ((({0, 1} : Finset ℂ) : Set ℂ) ∩ Metric.closedBall 0 (1 / 2)) ⊆
        {straightArc.curve (.inl (0 : Fin 1)) 0}
      rw [curve_straightArc_zero]
      rintro w ⟨hw, hw'⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · rfl
      · rw [Metric.mem_closedBall, dist_eq_norm] at hw'
        norm_num at hw'
    · change (1 / 4 : ℝ) ∈ uIcc 1 0 \ {0}
      exact ⟨by rw [uIcc_of_ge zero_le_one]; norm_num, by norm_num⟩
    · change (1 / 4 : ℝ) ∈ uIcc 0 1 \ {0}
      exact ⟨by rw [uIcc_of_le zero_le_one]; norm_num, by norm_num⟩
    · change straightArc.curve (.inl (0 : Fin 1)) '' uIcc (1 / 4) 0 ⊆ _
      rw [uIcc_of_ge (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦ curve_straightArc_mem_closedBall_zero hs
    · change straightArc.curve (.inl (0 : Fin 1)) '' uIcc 0 (1 / 4) ⊆ _
      rw [uIcc_of_le (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦ curve_straightArc_mem_closedBall_zero hs
    · rintro _ ⟨t, rfl⟩
      change straightArc.curve (.inl (0 : Fin 1)) (1 / 4) ∈ _
      refine ⟨curve_straightArc_mem_closedBall_zero ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [curve_straightArc ⟨by norm_num, by norm_num⟩]
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      norm_num)

/-- On the bigon `(ℂ, {0, 1})` the straight arc and the same arc reversed meet at the mark `1`,
where the first ends and the second starts, and there is a turn from the first to the second
there: the turn of the arc that stays at the point `3 / 4`. -/
theorem nonempty_turn_straightArc :
    Nonempty (straightArcFwd.Turn straightArcBwd true false) :=
  ⟨Quot.mk _ straightTurnArcFwdBwd⟩

/-- The straight arc of the bigon `(ℂ, {0, 1})` run forwards and then backwards, with the turns
that stay put at the marks `1` and `0`, as a weak `2`-chain. -/
noncomputable def straightBackForth : straightArc.WeakKChain 2 where
  seg := ![straightArcFwd, straightArcBwd]
  loop h := absurd h two_ne_zero
  junction i := by
    fin_cases i
    · rfl
    · rfl
  turn i _ := Fin.cases (motive := fun i : Fin 2 ↦ (![straightArcFwd, straightArcBwd] i).Turn
      (![straightArcFwd, straightArcBwd] (finRotate 2 i)) true false)
    (Quot.mk _ straightTurnArcFwdBwd)
    (fun j ↦ Fin.cases (motive := fun j : Fin 1 ↦
      (![straightArcFwd, straightArcBwd] j.succ).Turn
        (![straightArcFwd, straightArcBwd] (finRotate 2 j.succ)) true false)
      (Quot.mk _ straightTurnArcBwdFwd) (fun l ↦ l.elim0) j) i

/-- On the bigon `(ℂ, {0, 1})` the straight arc run forwards and then backwards is a weak
`2`-chain. -/
theorem exists_weakKChain_two_straightArc :
    ∃ H : straightArc.WeakKChain 2, H.seg 0 = straightArcFwd ∧ H.seg 1 = straightArcBwd :=
  ⟨straightBackForth, rfl, rfl⟩

/-- On the bigon `(ℂ, {0, 1})` the straight arc run forwards and then backwards is not a
`2`-chain: the two segments are not disjoint. -/
theorem not_exists_kChain_two_straightArc :
    ¬ ∃ H : straightArc.KChain 2, H.seg 0 = straightArcFwd ∧ H.seg 1 = straightArcBwd := by
  rintro ⟨H, h0, h1⟩
  have h : (H.seg 0).IsDisjoint (H.seg 1) := H.disjoint (by decide)
  rw [h0, h1] at h
  exact straightArcFwd_ne_bwd_and_not_isDisjoint.2 h

end Bigon

/-! ### The kinked loop: junctions at a crossing -/

section KinkedLoop

/-- The crossing of the kinked loop, under the end of the kink, is not marked. -/
theorem curve_kinkedLoop_notMem (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) {s : ℝ}
    (hs : kinkedLoop.curve c s = -1) : kinkedLoop.curve c s ∉ ({1} : Finset ℂ) := by
  rw [hs]
  exact neg_one_notMem_marks

/-- At the crossing of the kinked loop, which is not marked, there is exactly one turn from the
end of the kink to its start, whereas at the puncture of the monogon there are several
(`not_subsingleton_turn_monogonArc`). -/
theorem nonempty_unique_turn_kinkedLoop : Nonempty (Unique (kinkSeg.Turn kinkSeg true false)) :=
  nonempty_unique_turn_of_notMem
    ((curve_kinkedLoop_one_third _).trans (curve_kinkedLoop_two_thirds _).symm)
    (curve_kinkedLoop_notMem _ (curve_kinkedLoop_two_thirds _))

/-- The kink of the kinked loop is a `1`-chain: a segment that leaves the crossing and comes
back to it on the other branch.  The crossing is not marked, so the chain has no turn. -/
theorem exists_kChain_one_kinkedLoop : ∃ H : kinkedLoop.KChain 1, H.seg 0 = kinkSeg :=
  ⟨{ seg := fun _ ↦ kinkSeg
     loop := fun h ↦ absurd h one_ne_zero
     junction := fun _ ↦
       (curve_kinkedLoop_two_thirds _).trans (curve_kinkedLoop_one_third _).symm
     turn := fun _ h ↦ absurd h (curve_kinkedLoop_notMem _ (curve_kinkedLoop_two_thirds _))
     isSegment := fun _ ↦ Or.inr (by
       change |(2 / 3 : ℝ) - 1 / 3| < 1
       rw [abs_of_pos (by norm_num)]
       norm_num)
     disjoint := fun i j h ↦ absurd (Subsingleton.elim i j) h }, rfl⟩

/-- The kinked loop run once round, from its crossing to the same point of the circle, is a weak
`1`-chain: nothing is asked at a junction where the chain goes straight on. -/
theorem exists_weakKChain_one_kinkedLoop : ∃ H : kinkedLoop.WeakKChain 1, H.seg 0 = roundSeg :=
  ⟨{ seg := fun _ ↦ roundSeg
     loop := fun h ↦ absurd h one_ne_zero
     junction := fun _ ↦
       (curve_kinkedLoop_four_thirds _).trans (curve_kinkedLoop_one_third _).symm
     turn := fun _ h ↦ absurd h (curve_kinkedLoop_notMem _ (curve_kinkedLoop_four_thirds _)) },
    rfl⟩

/-- The kinked loop run once round is not a `1`-chain: it is not a segment. -/
theorem not_exists_kChain_one_kinkedLoop : ¬ ∃ H : kinkedLoop.KChain 1, H.seg 0 = roundSeg := by
  rintro ⟨H, h0⟩
  have h := H.isSegment 0
  rw [h0] at h
  rcases h with h | h
  · exact Bool.noConfusion h
  · change |(4 / 3 : ℝ) - 1 / 3| < 1 at h
    rw [abs_of_pos (by norm_num)] at h
    norm_num at h

/-- The kink followed by the kink run backwards is a weak `2`-chain. -/
theorem exists_weakKChain_two_kinkedLoop :
    ∃ H : kinkedLoop.WeakKChain 2, H.seg 0 = kinkSeg ∧ H.seg 1 = kinkSegRev :=
  ⟨{ seg := ![kinkSeg, kinkSegRev]
     loop := fun h ↦ absurd h two_ne_zero
     junction := fun i ↦ by
       fin_cases i
       · exact (curve_kinkedLoop_two_thirds _).trans (curve_kinkedLoop_two_thirds _).symm
       · exact (curve_kinkedLoop_one_third _).trans (curve_kinkedLoop_one_third _).symm
     turn := fun i h ↦ absurd h (by
       fin_cases i
       · exact curve_kinkedLoop_notMem _ (curve_kinkedLoop_two_thirds _)
       · exact curve_kinkedLoop_notMem _ (curve_kinkedLoop_one_third _)) }, rfl, rfl⟩

/-- The kink followed by the kink run backwards is not a `2`-chain: the two segments are
different but not disjoint. -/
theorem not_exists_kChain_two_kinkedLoop :
    ¬ ∃ H : kinkedLoop.KChain 2, H.seg 0 = kinkSeg ∧ H.seg 1 = kinkSegRev := by
  rintro ⟨H, h0, h1⟩
  have h : (H.seg 0).IsDisjoint (H.seg 1) := H.disjoint (by decide)
  rw [h0, h1] at h
  rcases h with h | h
  · exact h rfl
  · exact h (1 / 3) left_mem_uIcc (1 / 3) right_mem_uIcc 0 (fun _ ↦ rfl) (by simp)

/-- The two segments of a `2`-chain of the kinked loop are different. -/
theorem seg_zero_ne_seg_one_kinkedLoop (H : kinkedLoop.KChain 2) : H.seg 0 ≠ H.seg 1 :=
  fun h ↦ absurd (KChain.seg_injective H h) (by decide)

/-- The kink followed by the kink run one period later is a weak `2`-chain: the two weak
segments, which cover one and the same interval of the circle, follow each other at the
crossing. -/
theorem exists_weakKChain_two_kinkShift :
    ∃ H : kinkedLoop.WeakKChain 2, H.seg 0 = kinkSeg ∧ H.seg 1 = kinkSegShift :=
  ⟨{ seg := ![kinkSeg, kinkSegShift]
     loop := fun h ↦ absurd h two_ne_zero
     junction := fun i ↦ by
       fin_cases i
       · exact (curve_kinkedLoop_two_thirds _).trans (curve_kinkedLoop_four_thirds _).symm
       · exact (curve_kinkedLoop_five_thirds _).trans (curve_kinkedLoop_one_third _).symm
     turn := fun i h ↦ absurd h (by
       fin_cases i
       · exact curve_kinkedLoop_notMem _ (curve_kinkedLoop_two_thirds _)
       · exact curve_kinkedLoop_notMem _ (curve_kinkedLoop_five_thirds _)) }, rfl, rfl⟩

/-- The kink followed by the kink run one period later is not a `2`-chain.  On a circle
component the parameters count modulo the period: the parameter intervals `[1 / 3, 2 / 3]` and
`[4 / 3, 5 / 3]` are disjoint, but the two segments are one interval of the circle, so they are
not disjoint. -/
theorem not_exists_kChain_two_kinkShift :
    ¬ ∃ H : kinkedLoop.KChain 2, H.seg 0 = kinkSeg ∧ H.seg 1 = kinkSegShift := by
  rintro ⟨H, h0, h1⟩
  have h : (H.seg 0).IsDisjoint (H.seg 1) := H.disjoint (by decide)
  rw [h0, h1] at h
  rcases h with h | h
  · exact h rfl
  · exact h (1 / 3) left_mem_uIcc (4 / 3) left_mem_uIcc (-1) (fun h' ↦ Bool.noConfusion h')
      (by norm_num)

/-- The kink of the kinked loop one period later is the kink moved by one period. -/
theorem kinkSegShift_eq_shiftSeg :
    kinkSegShift = shiftSeg kinkSeg 1 fun h ↦ Bool.noConfusion h := by
  simp only [kinkSegShift, shiftSeg, kinkSeg]
  norm_num

/-- The kink of the kinked loop one period later is a `1`-chain, as the kink is: the two are the
same chain of the source, written with two choices of the parameters. -/
theorem exists_kChain_one_kinkShift : ∃ H : kinkedLoop.KChain 1, H.seg 0 = kinkSegShift := by
  obtain ⟨H, hH⟩ := exists_kChain_one_kinkedLoop
  obtain ⟨H', hs, -⟩ := exists_kChain_shiftSeg H (fun _ ↦ 1) fun i h ↦ by
    rw [Subsingleton.elim i 0, hH] at h
    exact Bool.noConfusion h
  refine ⟨H', ?_⟩
  rw [hs 0, kinkSegShift_eq_shiftSeg]
  congr 1

end KinkedLoop

/-! ### The lens: a chain with two segments -/

section Lens

/-- The base of the lens followed by its cap is a `2`-chain, the bigon of the lens.  The two
segments lie on the two different arcs, so they are disjoint, and they follow each other at the
crossings `1` and `-1`, which are not marked, so that there is no turn to choose. -/
theorem exists_kChain_two_lensArcs :
    ∃ H : lensArcs.KChain 2, H.seg 0 = lensBase ∧ H.seg 1 = lensCap :=
  ⟨{ seg := lensSeg
     loop := fun h ↦ absurd h two_ne_zero
     junction := fun i ↦ (curve_lensSeg_tgt i).trans (curve_lensSeg_src i).symm
     turn := fun i h ↦ absurd h (curve_lensSeg_tgt_notMem i)
     isSegment := fun i ↦ Or.inl (by fin_cases i <;> rfl)
     disjoint := fun i j hij ↦ Or.inl fun h ↦ hij (by
       fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)) }, rfl, rfl⟩

end Lens

/-! ### The crossed arcs: a turn at a marked point and a junction at a crossing -/

section CrossedArcs

/-- The half arc of the crossed arcs ends at the marked point `1`. -/
theorem curve_crossedArcs_one : crossedArcs.curve (.inl (0 : Fin 2)) 1 = 1 := by
  rw [curve_crossedArcs_zero (right_mem_Icc.2 zero_le_one)]
  norm_num

/-- The half arc of the crossed arcs starts at the crossing `0`. -/
theorem curve_crossedArcs_half : crossedArcs.curve (.inl (0 : Fin 2)) (1 / 2) = 0 := by
  rw [curve_crossedArcs_zero ⟨by norm_num, by norm_num⟩]
  norm_num

/-- On `[1 / 2, 1]` the horizontal arc of the crossed arcs stays within `1` of the marked point
`1`. -/
theorem curve_crossedArcs_mem_closedBall {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    crossedArcs.curve (.inl (0 : Fin 2)) s ∈ Metric.closedBall (1 : ℂ) 1 := by
  rw [curve_crossedArcs_zero ⟨by linarith [hs.1], hs.2⟩, mem_closedBall_iff_norm,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hs.1, hs.2]

/-- The closed disc of centre `1` and radius `1` contains no marked point of the crossed arcs
other than `1`. -/
theorem marks_inter_closedBall :
    ↑({1, -1, Complex.I, -Complex.I} : Finset ℂ) ∩ Metric.closedBall (1 : ℂ) 1 ⊆ {1} := by
  rintro x ⟨hx, hx'⟩
  rw [mem_closedBall_iff_norm] at hx'
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rfl
  · norm_num at hx'
  · exfalso
    have h2 : ‖Complex.I - 1‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (Complex.I - 1)]
  · exfalso
    have h2 : ‖-Complex.I - 1‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (-Complex.I - 1)]

/-- The arc at the marked point `1` of the crossed arcs, from the half arc to the same half run
backwards, that stays at the point of parameter `3 / 4`. -/
noncomputable def halfTurnArc : halfSeg.TurnArc halfSegRev true false :=
  .mk (Metric.closedBall 1 1) (3 / 4) (3 / 4) (Path.refl _)
    ⟨isClosedDisc_closedBall 1 one_pos, by
      change Metric.closedBall (1 : ℂ) 1 ∈ 𝓝 (crossedArcs.curve (.inl (0 : Fin 2)) 1)
      rw [curve_crossedArcs_one]
      exact Metric.closedBall_mem_nhds _ one_pos, by
      change ↑({1, -1, Complex.I, -Complex.I} : Finset ℂ) ∩ Metric.closedBall (1 : ℂ) 1 ⊆
        ({crossedArcs.curve (.inl (0 : Fin 2)) 1} : Set ℂ)
      rw [curve_crossedArcs_one]
      exact marks_inter_closedBall, rfl, by
      change (3 / 4 : ℝ) ∈ uIcc (1 / 2 : ℝ) 1 \ {1}
      rw [uIcc_of_le (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change (3 / 4 : ℝ) ∈ uIcc (1 : ℝ) (1 / 2) \ {1}
      rw [uIcc_of_ge (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change crossedArcs.curve (.inl (0 : Fin 2)) '' uIcc (3 / 4) 1 ⊆ _
      rw [uIcc_of_le (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦
        curve_crossedArcs_mem_closedBall ⟨by linarith [hs.1], hs.2⟩, by
      change crossedArcs.curve (.inl (0 : Fin 2)) '' uIcc 1 (3 / 4) ⊆ _
      rw [uIcc_of_ge (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦
        curve_crossedArcs_mem_closedBall ⟨by linarith [hs.1], hs.2⟩, by
      rintro _ ⟨t, rfl⟩
      change crossedArcs.curve (.inl (0 : Fin 2)) (3 / 4) ∈ _
      refine ⟨curve_crossedArcs_mem_closedBall ⟨by norm_num, by norm_num⟩, fun h ↦ ?_⟩
      have h1 := marks_inter_closedBall
        ⟨h, curve_crossedArcs_mem_closedBall ⟨by norm_num, by norm_num⟩⟩
      rw [mem_singleton_iff, curve_crossedArcs_zero ⟨by norm_num, by norm_num⟩] at h1
      have h2 := congrArg Complex.re h1
      norm_num at h2⟩

/-- The crossing of the crossed arcs is not marked. -/
theorem zero_notMem_marks : (0 : ℂ) ∉ ({1, -1, Complex.I, -Complex.I} : Finset ℂ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨by norm_num, by norm_num, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Complex.I_ne_zero h.symm
  · exact Complex.I_ne_zero (neg_eq_zero.1 h.symm)

/-- A half arc run from the crossing to the marked point and back is a weak `2`-chain: it has a
turn at the marked point and no datum at the crossing. -/
theorem exists_weakKChain_two_crossedArcs :
    ∃ H : crossedArcs.WeakKChain 2, H.seg 0 = halfSeg ∧ H.seg 1 = halfSegRev :=
  ⟨{ seg := ![halfSeg, halfSegRev]
     loop := fun h ↦ absurd h two_ne_zero
     junction := fun i ↦ by
       fin_cases i <;> rfl
     turn := fun i ↦ match i with
       | 0 => fun _ ↦ Quot.mk _ halfTurnArc
       | 1 => fun h ↦ absurd h (by
         change crossedArcs.curve (.inl (0 : Fin 2)) (1 / 2) ∉ _
         rw [curve_crossedArcs_half]
         exact zero_notMem_marks) }, rfl, rfl⟩

/-- A half arc from a marked point to the crossing does not close up, and is not a weak
`1`-chain. -/
theorem not_exists_weakKChain_one_crossedArcs :
    ¬ ∃ H : crossedArcs.WeakKChain 1, H.seg 0 = firstHalfSeg := by
  rintro ⟨H, h0⟩
  have h := H.junction 0
  rw [show finRotate 1 (0 : Fin 1) = 0 from Subsingleton.elim _ _, h0] at h
  change crossedArcs.curve (.inl (0 : Fin 2)) (1 / 2) = crossedArcs.curve (.inl (0 : Fin 2)) 0
    at h
  rw [curve_crossedArcs_half, curve_crossedArcs_zero (left_mem_Icc.2 zero_le_one)] at h
  have h2 := congrArg Complex.re h
  norm_num at h2

/-- The crossed arcs have no circle component, and so no weak `0`-chain. -/
theorem isEmpty_weakKChain_zero_crossedArcs : IsEmpty (crossedArcs.WeakKChain 0) :=
  ⟨fun H ↦ (H.loop rfl).elim0⟩

end CrossedArcs

/-! ### The core loop -/

section CoreLoop

/-- A diagram without crossing and without arc has no weak `k`-chain for `k ≥ 1`: the core loop
has none. -/
theorem isEmpty_weakKChain_coreLoop (k : ℕ) : IsEmpty (coreLoop.WeakKChain (k + 1)) :=
  ⟨fun H ↦ isEmpty_weakSegment_coreLoop.false (H.seg 0)⟩

/-- The core loop has exactly one `0`-chain, its one circle. -/
theorem nonempty_unique_kChain_zero_coreLoop : Nonempty (Unique (coreLoop.KChain 0)) := by
  obtain ⟨H, -⟩ := (bijective_loop_kChain (D := coreLoop)).2 (0 : Fin 1)
  exact ⟨⟨⟨H⟩, fun H' ↦ (bijective_loop_kChain (D := coreLoop)).1
    (Subsingleton.elim (α := Fin 1) _ _)⟩⟩

end CoreLoop

/-! ### The half-plane: a marked point on the boundary -/

section HalfPlane

open Skein.HalfPlaneBand
open scoped EuclideanSpace

/-- A surface with boundary.  The straight arc of the closed half-plane runs from the marked
point `(0, 0)` of the boundary line to the puncture `(1, 0)`.  At the marked point on the
boundary, which is not a puncture, there is exactly one turn from the arc run backwards to the
arc run forwards: there a turn is no datum. -/
theorem nonempty_unique_turn_of_mem_boundary_halfPlaneArc :
    halfPlaneArc.curve halfPlaneSegRev.comp halfPlaneSegRev.tgt ∈ halfPlaneMarks ∧
      halfPlaneArc.curve halfPlaneSegRev.comp halfPlaneSegRev.tgt ∈
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
      Nonempty (Unique (halfPlaneSegRev.Turn halfPlaneSeg true false)) := by
  have h : halfPlaneArc.curve halfPlaneSegRev.comp halfPlaneSegRev.tgt = pt 0 0 :=
    curve_halfPlaneArc_zero
  rw [h]
  exact ⟨mem_halfPlaneMarks.2 (.inl rfl), pt_mem_boundary_iff.2 le_rfl,
    nonempty_unique_turn_halfPlaneArc⟩

end HalfPlane

end CurveDiagram.KChainSanity

import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrix
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.PillowPoints
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.PlanePieces
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.CrossinglessValue.ComponentCount
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateLinks
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Boxes

/-!
# The components of two states joined by split tangles

Two states drawn on the two sides of the pillow and joined by split tangles in the boxes of the
bands have as many components as the tangles have circles and the states and the matchings of the
tangles close up cycles.
-/

noncomputable section

open Set Function Bundle Relation
open scoped Manifold ContDiff

namespace Canon

namespace Gluing

/-- Two pairings and further isolated points: the classes are the loops and the points. -/
theorem card_quot_eq_loops_add {V C : Type*} [Finite V] [Finite C] {p q : V → V}
    {r : V ⊕ C → V ⊕ C → Prop} (hp : ∀ a, r (.inl a) (.inl (p a)))
    (hq : ∀ a, r (.inl a) (.inl (q a)))
    (hll : ∀ a b, r (.inl a) (.inl b) → EqvGen (fun a b => p a = b ∨ q a = b) a b)
    (hlr : ∀ a i, ¬r (.inl a) (.inr i) ∧ ¬r (.inr i) (.inl a))
    (hrr : ∀ i j, r (.inr i) (.inr j) → i = j) :
    Nat.card (Quot r) = loops p q + Nat.card C := by
  rw [loops, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := Quot.lift (Sum.map (Quotient.mk _) id) ?_
      invFun := Sum.elim (Quotient.lift (fun a => Quot.mk r (.inl a)) ?_)
        fun i => Quot.mk r (.inr i)
      left_inv := ?_
      right_inv := ?_ }
  · rintro (a | i) (b | j) h
    · exact congrArg Sum.inl (Quotient.sound (hll a b h))
    · exact absurd h (hlr a j).1
    · exact absurd h (hlr b i).2
    · exact congrArg Sum.inr (hrr i j h)
  · intro a b h
    induction h with
    | rel a b h => rcases h with rfl | rfl <;> exact Quot.sound (by simp [hp, hq])
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · rintro ⟨a | i⟩ <;> rfl
  · rintro (a | i)
    · induction a using Quotient.inductionOn with | h a => rfl
    · rfl

end Gluing

namespace Skein

open LineKink (Space framed)
open Encircling (SplitTangle HoldsInBoxes inBox halfRange planarLift)
open TL (GraphState RowPoint rowPointEquiv rowSize stateArc bandArc strandEndEquiv)

/-- The place in a row of a strand end of either bundle. -/
theorem rowPos_rowPlace (η : Bool) (a a' : ℕ) :
    (∀ k, rowPos a a' (TL.rowPlace η a a' (.inl k)) = -1 * sidePos a (if η then k.rev else k)) ∧
      ∀ k, rowPos a a' (TL.rowPlace η a a' (.inr k)) = 1 * sidePos a' (if η then k.rev else k) := by
  constructor <;> intro k <;> cases η <;>
    simp [TL.rowPlace, TL.flipPerm, rowPos, finSumFinEquiv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) {a : Γ.Edge → ℕ} {c ν : ℝ} {n : ℕ}

/-- The plane of the middle of a box, along the whole slab, in the manifold. -/
def planeMap (c : ℝ) (n : ℕ) (e : Γ.Edge) (p : ℝ × ℝ) : M :=
  Γ.tube e (bandCoord Γ.width c n !₂[p.1, p.2, 0])

variable {Γ}

/-- The plane of the middle of a box stays in the slab along its whole length. -/
theorem bandCoord_mem_closedSlab (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {p : ℝ × ℝ}
    (h1 : |p.1| ≤ 1) (h2 : p.2 ∈ Icc (-9 : ℝ) 3) (n : ℕ) :
    bandCoord Γ.width c n !₂[p.1, p.2, 0] ∈ closedSlab := by
  have hw := Γ.width_pos
  have hk : 8 * c / Γ.width ≤ 1 / 4 := by rw [div_le_iff₀ hw]; linarith
  have hk0 : 0 ≤ 8 * c / Γ.width := by have := hc.pos; positivity
  have hh : |bandHeight c n p.1 0| ≤ 1 := by
    rw [bandHeight, zero_add, abs_mul, abs_of_nonneg (evenCutoff_mem _ _ _).1]
    exact mul_le_one₀ (evenCutoff_mem _ _ _).2 (abs_nonneg _)
      ((abs_rowShift_le c n p.1 0).trans (by norm_num))
  have h3 : 0 ≤ c / (2 * Γ.width) ∧ c / (2 * Γ.width) ≤ 1 / 8 :=
    ⟨by have := hc.pos; positivity, by rw [div_le_iff₀ (by positivity)]; linarith [hc.le_width]⟩
  rw [abs_le] at h1 hh
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> simp [bandCoord]
  · constructor <;> linarith [h2.1, h2.2]
  · constructor <;> nlinarith
  · constructor <;> nlinarith [h3.1, h3.2]

/-- The plane is embedded along the slab, and different slabs are apart. -/
theorem eq_of_planeMap_eq (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {e e' : Γ.Edge}
    {n n' : ℕ} {p p' : ℝ × ℝ} (h1 : |p.1| ≤ 1) (h2 : p.2 ∈ Icc (-9 : ℝ) 3) (h1' : |p'.1| ≤ 1)
    (h2' : p'.2 ∈ Icc (-9 : ℝ) 3) (h : Γ.planeMap c n e p = Γ.planeMap c n' e' p') :
    e = e' ∧ (n = n' → p = p') := by
  obtain rfl : e = e' := by
    by_contra hne
    exact (Γ.disjoint_tube e e' hne).le_bot ⟨⟨_, bandCoord_mem_closedSlab hc hcw h1 h2 n, rfl⟩,
      _, bandCoord_mem_closedSlab hc hcw h1' h2' n', h.symm⟩
  refine ⟨rfl, fun hn => ?_⟩
  subst hn
  have he := bandCoord_injective Γ.width_pos hc.pos (by linarith [hc.le_one]) n
    ((Γ.isPositiveEmbedding_tube e).1.injective h)
  exact Prod.ext (by simpa using congrArg (fun q : Space => q 0) he)
    (by simpa using congrArg (fun q : Space => q 1) he)

/-- The plane of the middle of a box is the middle plane of the box. -/
theorem rowChart_middle (c : ℝ) (n : ℕ) (e : Γ.Edge) {q : Space} (hq : q ∈ modelBox)
    (h2 : q 2 = 0) : Γ.rowChart c n e q = Γ.planeMap c n e (q 0, q 1) := by
  have hB : boxMap 1 1 q = q := by rw [boxMap_of_mem hq]; ext i; fin_cases i <;> simp
  rw [rowChart, comp_apply, comp_apply, hB, planeMap]
  congr 2
  ext i
  fin_cases i <;> simp [h2]

/-- A point of an arc is off the middle height of the pillow, on the side of its diagram. -/
theorem arcPiece_side (hc : Γ.IsNarrow c) (hν : ν = 1 ∨ ν = -1) (G : Γ.Diagram a)
    (y : Σ v, Fin (∑ j, Γ.portSizes a v j)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ v q, (Γ.arcPiece c ν 1 G y τ).proj = Γ.ball v q ∧ ‖q‖ ≤ 3 ∧ 0 < ν * (q 2 - c / 2) := by
  have hν1 : |ν| ≤ 1 := by rcases hν with rfl | rfl <;> simp
  obtain ⟨-, -, -, -, h2, -, hn⟩ := Γ.pillowArc_row_spec hc hν1 ⟨zero_le_one, le_rfl⟩ y.1 y.2
    ((G y.1).rowMap y.2) hτ rfl rfl
  refine ⟨_, _, rfl, hn, ?_⟩
  have hleg : |(arcLeg (Γ.endLeg c (Γ.endAt y.1 y.2))
      (Γ.endLeg c (Γ.endAt y.1 ((G y.1).rowMap y.2))) τ).2| < c := by
    rw [arcLeg]
    split_ifs <;> exact (Γ.endLeg_spec hc _).1
  rw [h2, pillowHeight, one_mul, add_sub_cancel_left, ← mul_assoc]
  refine mul_pos ?_ (pillowHalfHeight_mem hc.pos hleg _).1
  rcases hν with rfl | rfl <;> norm_num

/-- A strand along the slab runs through the plane of the middle of the box. -/
theorem strandPiece_proj (hc : Γ.IsNarrow c) (hν : ν = 1 ∨ ν = -1) (x : Γ.StrandEnd a)
    (hm : a x.1.1 ≤ n) (σ : ℝ) :
    (Γ.strandPiece c ν 1 x σ).proj = Γ.planeMap c n x.1.1
      (ν * sidePos (a x.1.1) (if x.1.2 then x.2.rev else x.2),
        4 * (-(endSign x.1.2 * slabProgress σ) - 3 / 4)) :=
  congrArg (Γ.tube x.1.1) (Γ.strandPoint_eq_bandCoord hc.pos hν x hm σ).1

/-- The half line at an end is run through by the strand that leaves there, before its other
end. -/
theorem exists_slabProgress_eq (η : Bool) {τ : ℝ} (hτ : τ ∈ halfRange η) :
    ∃ σ ∈ Ico (0 : ℝ) 1, 4 * (-(endSign η * slabProgress σ) - 3 / 4) = τ := by
  obtain ⟨hmono, hsym, hstart⟩ := slabProgress_spec
  have h0 : slabProgress 0 = -(3 / 2) := by rw [hstart 0 (by norm_num)]; ring
  have h1 : slabProgress 1 = 3 / 2 := by
    rw [show (1 : ℝ) = 1 - 0 by ring, hsym, h0, neg_neg]
  have hcont : Continuous slabProgress := by unfold slabProgress; fun_prop
  have hv : -(endSign η * (3 / 4 + τ / 4)) ∈ Icc (-(3 / 2) : ℝ) (1 / 2) := by
    cases η <;> simp [halfRange, endSign] at hτ ⊢ <;> constructor <;> linarith [hτ.1, hτ.2]
  obtain ⟨σ, hσ, hσv⟩ : -(endSign η * (3 / 4 + τ / 4)) ∈ slabProgress '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hcont.continuousOn
      ⟨by rw [h0]; exact hv.1, by rw [h1]; linarith [hv.2]⟩
  refine ⟨σ, ⟨hσ.1, lt_of_le_of_ne hσ.2 fun h => ?_⟩, ?_⟩
  · rw [h, h1] at hσv
    linarith [hv.2]
  · rw [hσv, mul_neg, ← mul_assoc, (endSign_sq η).1]
    ring

/-- A strand stays along the length of the plane of the middle of the box. -/
theorem progress_mem (η : Bool) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    4 * (-(endSign η * slabProgress σ) - 3 / 4) ∈ Icc (-9 : ℝ) 3 := by
  obtain ⟨hmono, hsym, hstart⟩ := slabProgress_spec
  have h0 : slabProgress 0 = -(3 / 2) := by rw [hstart 0 (by norm_num)]; ring
  have h1 : slabProgress 1 = 3 / 2 := by
    rw [show (1 : ℝ) = 1 - 0 by ring, hsym, h0, neg_neg]
  have hl := h0 ▸ hmono.monotone hσ.1
  have hu := h1 ▸ hmono.monotone hσ.2
  cases η <;> simp [endSign] <;> constructor <;> linarith

/-- A diagram keeps to the half lines at the ends where it meets them. -/
theorem arc_meets_line (hc : Γ.IsNarrow c) (hν : ν = 1 ∨ ν = -1) (G : Γ.Diagram a)
    (x y : Γ.StrandEnd a) (hm : a x.1.1 ≤ n) {τ τ' : ℝ} (hτ : τ ∈ halfRange x.1.2)
    (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (h : Γ.planeMap c n x.1.1
      (ν * sidePos (a x.1.1) (if x.1.2 then x.2.rev else x.2), τ) =
      (Γ.arcPiece c ν 1 G (Γ.rowPlace y) τ').proj) :
    x = y ∨ x = Γ.matchEnd G y := by
  have hν1 : |ν| ≤ 1 := by rcases hν with rfl | rfl <;> simp
  obtain ⟨σ, hσ, rfl⟩ := exists_slabProgress_eq x.1.2 hτ
  rw [← strandPiece_proj hc hν x hm] at h
  rcases hτ'.2.lt_or_eq with h1 | rfl
  · exact .inl (Γ.eq_of_strand_proj_eq_arc hc hν1 ⟨zero_le_one, le_rfl⟩ G x y hσ ⟨hτ'.1, h1⟩ h)
  · refine .inr (Γ.eq_of_strand_proj_eq_arc hc hν1 ⟨zero_le_one, le_rfl⟩ G x _ hσ
      ⟨le_rfl, one_pos⟩ ?_)
    rw [h, ← Γ.arcPiece_reverse c ν 1 G y (t := 1) (by norm_num) (by norm_num), sub_self]

variable {N : ℕ}

/-- The ends sorted by the vertices agree for states and diagrams. -/
theorem strandEndEquiv_eq_endAt (t : GraphState Γ.endPoint Γ.portOrder N) (v : Γ.Vertex)
    (i : Fin (∑ j, Γ.portSizes (fun e => (t.1 e : ℕ)) v j)) :
    strandEndEquiv t ⟨v, i⟩ = Γ.endAt v i :=
  rfl

/-- The arcs of a state are those of its diagram. -/
theorem stateArc_eq_matchEnd (t : GraphState Γ.endPoint Γ.portOrder N)
    (x : Γ.StrandEnd fun e => (t.1 e : ℕ)) :
    stateArc t x = Γ.matchEnd (Γ.stateDiagram t) x := by
  conv_lhs => rw [← Γ.endAt_rowPlace x]
  rw [← strandEndEquiv_eq_endAt, TL.stateArc_strandEndEquiv, strandEndEquiv_eq_endAt]
  rfl

/-- The arc of the diagram of either state that leaves from a strand end, in the manifold. -/
def stateArcImage (c : ℝ) (s t : GraphState Γ.endPoint Γ.portOrder N) :
    (Γ.StrandEnd fun e => (t.1 e : ℕ)) ⊕ (Γ.StrandEnd fun e => (s.1 e : ℕ)) → Set M :=
  Sum.elim
    (fun y => (fun τ => (Γ.arcPiece c (-1) 1 (Γ.stateDiagram t) (Γ.rowPlace y) τ).proj) '' Icc 0 1)
    fun y => (fun τ => (Γ.arcPiece c 1 1 (Γ.stateDiagram s) (Γ.rowPlace y) τ).proj) '' Icc 0 1

/-- The arc at an end is that at the end it joins to, and is closed and connected. -/
theorem stateArcImage_spec [T2Space M] (hc : Γ.IsNarrow c)
    (s t : GraphState Γ.endPoint Γ.portOrder N) (y) :
    stateArcImage c s t (Sum.map (stateArc t) (stateArc s) y) = stateArcImage c s t y ∧
      IsClosed (stateArcImage c s t y) ∧ IsConnected (stateArcImage c s t y) := by
  have key : ∀ {b : Γ.Edge → ℕ} (ν : ℝ) (G : Γ.Diagram b) (x : Γ.StrandEnd b),
      (fun τ => (Γ.arcPiece c ν 1 G (Γ.rowPlace (Γ.matchEnd G x)) τ).proj) '' Icc 0 1 =
          (fun τ => (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj) '' Icc 0 1 ∧
        IsClosed ((fun τ => (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj) '' Icc 0 1) ∧
        IsConnected ((fun τ => (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj) '' Icc 0 1) := by
    intro b ν G x
    have hcont : ContinuousOn (fun τ => (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj) (Icc 0 1) := by
      refine ((Γ.isPositiveEmbedding_ball _).2.1.continuous.comp_continuousOn
        ((contDiffOn_pillowArc (isArcInterval_row _ _) hc.pos (Γ.endLeg_spec hc _).1
          (Γ.endLeg_spec hc _).1).1.continuousOn.mono fun τ hτ => ?_))
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨?_, (isCompact_Icc.image_of_continuousOn hcont).isClosed,
      (isConnected_Icc zero_le_one).image _ hcont⟩
    ext z
    constructor <;> rintro ⟨τ, hτ, rfl⟩ <;>
      refine ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, ?_⟩
    · conv_rhs => rw [← sub_sub_cancel 1 τ]
      exact (congrArg (·.proj) (Γ.arcPiece_reverse c ν 1 G x (t := 1 - τ) (by linarith [hτ.2])
        (by linarith [hτ.1]))).symm
    · exact congrArg (·.proj) (Γ.arcPiece_reverse c ν 1 G x (t := τ) (by linarith [hτ.1])
        (by linarith [hτ.2]))
  rcases y with y | y
  · rw [Sum.map_inl, stateArc_eq_matchEnd]
    exact key (-1) (Γ.stateDiagram t) y
  · rw [Sum.map_inr, stateArc_eq_matchEnd]
    exact key 1 (Γ.stateDiagram s) y

/-- Arcs of the two states meet only if they are one arc. -/
theorem eq_or_of_stateArcImage_inter (hc : Γ.IsNarrow c)
    (s t : GraphState Γ.endPoint Γ.portOrder N) {y y'}
    (h : (stateArcImage c s t y ∩ stateArcImage c s t y').Nonempty) :
    y' = y ∨ y' = Sum.map (stateArc t) (stateArc s) y := by
  obtain ⟨z, h1, h2⟩ := h
  have key : ∀ {b : Γ.Edge → ℕ} {ν : ℝ}, (ν = 1 ∨ ν = -1) → ∀ (G : Γ.Diagram b) {x x' τ τ'},
      τ ∈ Icc (0 : ℝ) 1 → τ' ∈ Icc (0 : ℝ) 1 →
      (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj = (Γ.arcPiece c ν 1 G (Γ.rowPlace x') τ').proj →
      x' = x ∨ x' = Γ.matchEnd G x := fun {b ν} hν G {x x' τ τ'} hτ hτ' e =>
    (Γ.eq_or_matchEnd_of_arc_proj_eq hc (by rcases hν with rfl | rfl <;> simp) ⟨zero_le_one, le_rfl⟩
      G x x' hτ hτ' e).imp (fun h => h.1.symm) id
  have apart : ∀ {b b' : Γ.Edge → ℕ} (G : Γ.Diagram b) (G' : Γ.Diagram b') {p p' τ τ'},
      τ ∈ Icc (0 : ℝ) 1 → τ' ∈ Icc (0 : ℝ) 1 →
      (Γ.arcPiece c (-1) 1 G p τ).proj ≠ (Γ.arcPiece c 1 1 G' p' τ').proj := by
    intro b b' G G' p p' τ τ' hτ hτ' e
    obtain ⟨v, q, hq, hn, hs⟩ := arcPiece_side hc (.inr rfl) G p hτ
    obtain ⟨v', q', hq', hn', hs'⟩ := arcPiece_side hc (.inl rfl) G' p' hτ'
    obtain rfl : v = v' := by
      by_contra hne
      exact (Γ.disjoint_ball v v' hne).le_bot ⟨⟨q, mem_closedBall_zero_iff.2 hn, rfl⟩,
        q', mem_closedBall_zero_iff.2 hn', hq'.symm.trans (e.symm.trans hq)⟩
    obtain rfl := (Γ.isPositiveEmbedding_ball v).1.injective (hq.symm.trans (e.trans hq'))
    linarith
  rcases y with y | y <;> rcases y' with y' | y' <;>
    obtain ⟨τ, hτ, rfl⟩ := h1 <;> obtain ⟨τ', hτ', e⟩ := h2
  · simpa [stateArc_eq_matchEnd] using key (.inr rfl) _ hτ hτ' e.symm
  · exact absurd e.symm (apart _ _ hτ hτ')
  · exact absurd e (apart _ _ hτ' hτ)
  · simpa [stateArc_eq_matchEnd] using key (.inl rfl) _ hτ hτ' e.symm

/-- An arc of either state meets a half line of a row only at one of its two ends, and no other
place along a slab. -/
theorem eq_or_of_stateArcImage_planeMap (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width)
    (s t : GraphState Γ.endPoint Γ.portOrder N) {y} {e : Γ.Edge} {p : ℝ × ℝ} (h1 : |p.1| ≤ 1)
    (h2 : p.2 ∈ Icc (-9 : ℝ) 3)
    (h : Γ.planeMap c (rowSize s t e) e p ∈ stateArcImage c s t y) :
    1 < |p.2| ∧ ∀ (η : Bool) (r : Fin (rowSize s t e)),
      p.1 = rowPos (t.1 e) (s.1 e) r → p.2 ∈ halfRange η →
      (⟨(e, η), r⟩ : RowPoint s t) = rowPointEquiv s t y ∨
        (⟨(e, η), r⟩ : RowPoint s t) = TL.vertexArc s t (rowPointEquiv s t y) := by
  have hslab := bandCoord_mem_closedSlab hc hcw h1 h2 (rowSize s t e)
  -- what every arc does
  have main : ∀ {b : Γ.Edge → ℕ} {ν : ℝ}, (ν = 1 ∨ ν = -1) → ∀ (G : Γ.Diagram b) (x : Γ.StrandEnd b)
      {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 →
      Γ.planeMap c (rowSize s t e) e p = (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj →
      1 < |p.2| ∧ 0 < ν * p.1 := by
    intro b ν hν G x τ hτ he
    constructor
    · have := (isPillowPoint_arcPiece hc hν G (Γ.rowPlace x) hτ).lt_abs_fst hc hslab he.symm
      simp [bandCoord] at this
      by_contra hle
      obtain ⟨l, u⟩ := abs_le.1 (not_lt.1 hle)
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    · obtain ⟨v, q, hq, hn, hs⟩ := arcPiece_side hc hν G (Γ.rowPlace x) hτ
      obtain ⟨-, -, -, -, -, hq2⟩ := coord_of_ball_eq_tube hn hslab (hq.symm.trans he.symm)
      have hw := Γ.width_pos
      rw [hq2, show Γ.width * bandCoord Γ.width c (rowSize s t e) !₂[p.1, p.2, 0] 2 - c / 2 =
          8 * c * p.1 by simp [bandCoord]; field_simp; ring,
        show ν * (8 * c * p.1) = 8 * c * (ν * p.1) by ring] at hs
      exact pos_of_mul_pos_right hs (by linarith [hc.pos])
  rcases y with y | y <;> obtain ⟨τ, hτ, he⟩ := h
  · obtain ⟨h3, h4⟩ := main (.inr rfl) _ y hτ he.symm
    refine ⟨h3, fun η r hr hη => ?_⟩
    obtain ⟨k | k, hk⟩ := (TL.rowPlace η (t.1 e : ℕ) (s.1 e : ℕ)).surjective r <;> subst hk
    · rw [(rowPos_rowPlace η _ _).1] at hr
      have := arc_meets_line hc (.inr rfl) (Γ.stateDiagram t) ⟨(e, η), k⟩ y
        (n := rowSize s t e) (Nat.le_add_right _ _) hη hτ (by rw [← hr]; exact he.symm)
      rw [show (⟨(e, η), TL.rowPlace η _ _ (.inl k)⟩ : RowPoint s t) =
          rowPointEquiv s t (.inl ⟨(e, η), k⟩) from rfl,
        TL.vertexArc_rowPointEquiv, Sum.map_inl, stateArc_eq_matchEnd]
      exact this.imp (fun h => by rw [h]) fun h => by rw [h]
    · rw [(rowPos_rowPlace η _ _).2] at hr
      linarith [(sidePos_mem (le_refl (s.1 e : ℕ)) (if η then k.rev else k)).1]
  · obtain ⟨h3, h4⟩ := main (.inl rfl) _ y hτ he.symm
    refine ⟨h3, fun η r hr hη => ?_⟩
    obtain ⟨k | k, hk⟩ := (TL.rowPlace η (t.1 e : ℕ) (s.1 e : ℕ)).surjective r <;> subst hk
    · rw [(rowPos_rowPlace η _ _).1] at hr
      linarith [(sidePos_mem (le_refl (t.1 e : ℕ)) (if η then k.rev else k)).1]
    · rw [(rowPos_rowPlace η _ _).2] at hr
      have := arc_meets_line hc (.inl rfl) (Γ.stateDiagram s) ⟨(e, η), k⟩ y
        (n := rowSize s t e) (Nat.le_add_left _ _) hη hτ (by rw [← hr]; exact he.symm)
      rw [show (⟨(e, η), TL.rowPlace η _ _ (.inr k)⟩ : RowPoint s t) =
          rowPointEquiv s t (.inr ⟨(e, η), k⟩) from rfl,
        TL.vertexArc_rowPointEquiv, Sum.map_inr, stateArc_eq_matchEnd]
      exact this.imp (fun h => by rw [h]) fun h => by rw [h]

/-- An arc starts on the half line at its end. -/
theorem exists_start_mem_stateArcImage (hc : Γ.IsNarrow c)
    (s t : GraphState Γ.endPoint Γ.portOrder N) (z : RowPoint s t) :
    ∃ τ ∈ halfRange z.1.2, Γ.planeMap c (rowSize s t z.1.1) z.1.1
      (rowPos (t.1 z.1.1) (s.1 z.1.1) z.2, τ) ∈
        stateArcImage c s t ((rowPointEquiv s t).symm z) := by
  have hstart : ∀ {b : Γ.Edge → ℕ} {ν : ℝ}, (ν = 1 ∨ ν = -1) → ∀ (G : Γ.Diagram b)
      (x : Γ.StrandEnd b), b x.1.1 ≤ rowSize s t x.1.1 →
      4 * (-(endSign x.1.2 * slabProgress 0) - 3 / 4) ∈ halfRange x.1.2 ∧
      Γ.planeMap c (rowSize s t x.1.1) x.1.1
        (ν * sidePos (b x.1.1) (if x.1.2 then x.2.rev else x.2),
        4 * (-(endSign x.1.2 * slabProgress 0) - 3 / 4)) ∈
        (fun τ => (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj) '' Icc 0 1 := by
    intro b ν hν G x hm
    have hν1 : |ν| ≤ 1 := by rcases hν with rfl | rfl <;> simp
    refine ⟨?_, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    · rw [slabProgress_spec.2.2 0 (by norm_num)]
      cases x.1.2 <;> simp [endSign, halfRange] <;> norm_num
    · rw [← strandPiece_proj hc hν x hm]
      have h := Γ.strandPiece_join hc hν1 ⟨zero_le_one, le_rfl⟩ G (Γ.otherEnd x) (τ := 0)
        (by norm_num)
      rw [Γ.otherEnd_involutive, add_zero] at h
      have h' := Γ.strandPiece_reverse c ν 1 x 0
      rw [sub_zero] at h'
      exact congrArg (·.proj) (h.symm.trans h')
  obtain ⟨y, rfl⟩ := (rowPointEquiv s t).surjective z
  rw [Equiv.symm_apply_apply]
  rcases y with y | y
  · obtain ⟨h1, h2⟩ := hstart (.inr rfl) (Γ.stateDiagram t) y (Nat.le_add_right _ _)
    refine ⟨_, h1, ?_⟩
    rw [← (rowPos_rowPlace _ _ _).1] at h2
    exact h2
  · obtain ⟨h1, h2⟩ := hstart (.inl rfl) (Γ.stateDiagram s) y (Nat.le_add_left _ _)
    refine ⟨_, h1, ?_⟩
    rw [← (rowPos_rowPlace _ _ _).2] at h2
    exact h2

/-- The boxes of the bands avoid the half lines of the rows. -/
theorem rowChart_ne_planeMap (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {e : Γ.Edge} {n : ℕ}
    {η : Bool} {x τ : ℝ} (hx : |x| ≤ 1) (hτ : τ ∈ halfRange η) (n' : ℕ) (e' : Γ.Edge) {q : Space}
    (hq : q ∈ modelBox) : Γ.rowChart c n' e' q ≠ Γ.planeMap c n e (x, τ) := by
  intro he
  obtain ⟨hτ', hτ1, -⟩ := Encircling.halfRange_spec hτ
  obtain ⟨p, ⟨hp0, -, -⟩, hpe⟩ :=
    (Γ.rowChart_image_modelBox hc.pos (by linarith [hc.le_one]) n' e').subset
      (mem_image_of_mem _ hq)
  obtain ⟨p', hp', hpe'⟩ := Γ.range_rowChart_subset hc.pos hcw n' e' ⟨q, rfl⟩
  obtain rfl := (Γ.isPositiveEmbedding_tube e').1.injective (hpe'.trans hpe.symm)
  have hsl := bandCoord_mem_closedSlab hc hcw (p := (x, τ)) hx hτ' n
  obtain rfl : e' = e := by
    by_contra hne
    exact (Γ.disjoint_tube e' e hne).le_bot
      ⟨⟨p', ⟨hp'.1.le, hp'.2.1.le, hp'.2.2.le⟩, hpe'⟩, _, hsl, he.symm⟩
  obtain rfl := (Γ.isPositiveEmbedding_tube e').1.injective (hpe'.trans he)
  simp [bandCoord] at hp0
  obtain ⟨l, u⟩ := abs_lt.1 hp0
  cases η <;> simp [endSign] at hτ1 <;> linarith

/-- The boxes of the bands avoid the arcs of a diagram at the vertices. -/
theorem rowChart_ne_arcPiece (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) (hν : ν = 1 ∨ ν = -1)
    (G : Γ.Diagram a) (p : Σ v, Fin (∑ j, Γ.portSizes a v j)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (e : Γ.Edge) {q : Space} (hq : q ∈ modelBox) :
    Γ.rowChart c n e q ≠ (Γ.arcPiece c ν 1 G p τ).proj := by
  intro he
  obtain ⟨p', ⟨h0, -, -⟩, hpe⟩ :=
    (Γ.rowChart_image_modelBox hc.pos (by linarith [hc.le_one]) n e).subset (mem_image_of_mem _ hq)
  obtain ⟨p'', hp'', hpe''⟩ := Γ.range_rowChart_subset hc.pos hcw n e ⟨q, rfl⟩
  obtain rfl := (Γ.isPositiveEmbedding_tube e).1.injective (hpe''.trans hpe.symm)
  have := (isPillowPoint_arcPiece hc hν G p hτ).lt_abs_fst hc
    ⟨hp''.1.le, hp''.2.1.le, hp''.2.2.le⟩ (he.symm.trans hpe''.symm)
  obtain ⟨l, u⟩ := abs_lt.1 h0
  rw [abs_of_pos (by linarith)] at this
  linarith

/-- The half lines of the rows are made of framed points of the two states outside the boxes. -/
theorem planeMap_halfRange_mem_outerSupport (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width)
    (s t : GraphState Γ.endPoint Γ.portOrder N) {e : Γ.Edge} {η : Bool}
    (r : Fin (rowSize s t e)) {τ : ℝ} (hτ : τ ∈ halfRange η) :
    Γ.planeMap c (rowSize s t e) e (rowPos (t.1 e : ℕ) (s.1 e : ℕ) r, τ) ∈
      TotalSpace.proj '' Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s) := by
  have hb := fun e' q (hq : q ∈ modelBox) => rowChart_ne_planeMap hc hcw (e := e)
    (n := rowSize s t e) (x := rowPos (t.1 e : ℕ) (s.1 e : ℕ) r)
    (by linarith [abs_rowPos_lt r, (rowBound_mem ((t.1 e : ℕ) + s.1 e)).2]) hτ (rowSize s t e') e'
    hq
  obtain ⟨k | k, hk⟩ := (TL.rowPlace η (t.1 e : ℕ) (s.1 e : ℕ)).surjective r <;> subst hk
  all_goals obtain ⟨σ, hσ, hστ⟩ := exists_slabProgress_eq η hτ
  · have hp := strandPiece_proj hc (.inr rfl) (a := fun e => (t.1 e : ℕ)) ⟨(e, η), k⟩
      (n := rowSize s t e) (Nat.le_add_right _ _) σ
    rw [hστ, ← (rowPos_rowPlace _ _ _).1] at hp
    rw [← hp] at hb ⊢
    exact mem_image_of_mem _ ⟨.inl (.inl (mem_iUnion.2 ⟨_, σ, Ico_subset_Icc_self hσ, rfl⟩)),
      fun e' ⟨q, hq, hqe⟩ => hb e' q hq hqe⟩
  · have hp := strandPiece_proj hc (.inl rfl) (a := fun e => (s.1 e : ℕ)) ⟨(e, η), k⟩
      (n := rowSize s t e) (Nat.le_add_left _ _) σ
    rw [hστ, ← (rowPos_rowPlace _ _ _).2] at hp
    rw [← hp] at hb ⊢
    exact mem_image_of_mem _ ⟨.inr (.inl (mem_iUnion.2 ⟨_, σ, Ico_subset_Icc_self hσ, rfl⟩)),
      fun e' ⟨q, hq, hqe⟩ => hb e' q hq hqe⟩

/-- The arcs of the two states are made of framed points outside the boxes. -/
theorem stateArcImage_subset_outerSupport (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width)
    (s t : GraphState Γ.endPoint Γ.portOrder N) (y) :
    stateArcImage c s t y ⊆
      TotalSpace.proj '' Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s) := by
  rcases y with y | y <;> rintro _ ⟨τ, hτ, rfl⟩
  · exact mem_image_of_mem _ ⟨.inl (.inr (mem_iUnion.2 ⟨_, τ, hτ, rfl⟩)),
      fun e ⟨q, hq, hqe⟩ => rowChart_ne_arcPiece hc hcw (.inr rfl) _ _ hτ _ e hq hqe⟩
  · exact mem_image_of_mem _ ⟨.inr (.inr (mem_iUnion.2 ⟨_, τ, hτ, rfl⟩)),
      fun e ⟨q, hq, hqe⟩ => rowChart_ne_arcPiece hc hcw (.inl rfl) _ _ hτ _ e hq hqe⟩

/-- A framed point of the two states outside the boxes lies on a half line of a row or on an
arc. -/
theorem exists_mem_halfLine_or_stateArcImage (hc : Γ.IsNarrow c)
    (s t : GraphState Γ.endPoint Γ.portOrder N) {ζ : TangentBundle I M}
    (hζ : ζ ∈ Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s)) :
    ∃ z : RowPoint s t,
      ζ.proj ∈ Γ.planeMap c (rowSize s t z.1.1) z.1.1 ''
          ({rowPos (t.1 z.1.1 : ℕ) (s.1 z.1.1 : ℕ) z.2} ×ˢ halfRange z.1.2) ∨
        ζ.proj ∈ stateArcImage c s t ((rowPointEquiv s t).symm z) := by
  have key : ∀ {b : Γ.Edge → ℕ} {ν : ℝ} (G : Γ.Diagram b) (hν : ν = 1 ∨ ν = -1)
      (hb : ∀ e, b e ≤ rowSize s t e) (r : ∀ x : Γ.StrandEnd b, Fin (rowSize s t x.1.1))
      (hr : ∀ x, rowPos (t.1 x.1.1 : ℕ) (s.1 x.1.1 : ℕ) (r x) =
        ν * sidePos (b x.1.1) (if x.1.2 then x.2.rev else x.2))
      (j : Γ.StrandEnd b → RowPoint s t)
      (hj : ∀ x, stateArcImage c s t ((rowPointEquiv s t).symm (j x)) =
        (fun τ => (Γ.arcPiece c ν 1 G (Γ.rowPlace x) τ).proj) '' Icc 0 1),
      ζ ∈ Γ.diagramSupport c ν 1 G → ∃ z : RowPoint s t,
        ζ.proj ∈ Γ.planeMap c (rowSize s t z.1.1) z.1.1 ''
            ({rowPos (t.1 z.1.1 : ℕ) (s.1 z.1.1 : ℕ) z.2} ×ˢ halfRange z.1.2) ∨
          ζ.proj ∈ stateArcImage c s t ((rowPointEquiv s t).symm z) := by
    intro b ν G hν hb r hr j hj hmem
    rcases hmem with hmem | hmem
    · obtain ⟨x, σ, hσ, rfl⟩ := mem_iUnion.1 hmem
      rw [strandPiece_proj hc hν x (hb _), ← hr]
      set τ := 4 * (-(endSign x.1.2 * slabProgress σ) - 3 / 4) with hτ
      have hτr := progress_mem x.1.2 hσ
      obtain ⟨η, hη⟩ : ∃ η, τ ∈ halfRange η := by
        rcases le_or_gt τ (-1) with h | h
        · exact ⟨false, hτr.1, h⟩
        rcases le_or_gt 1 τ with h' | h'
        · exact ⟨true, h', hτr.2⟩
        refine absurd ?_ (hζ.2 x.1.1)
        have hq : (!₂[rowPos (t.1 x.1.1 : ℕ) (s.1 x.1.1 : ℕ) (r x), τ, 0] : Space) ∈
            modelBox := fun i => by
          fin_cases i
          · simp
            linarith [abs_rowPos_lt (r x), (rowBound_mem ((t.1 x.1.1 : ℕ) + s.1 x.1.1)).2]
          · simpa using abs_lt.2 ⟨h, h'⟩
          · simp
        refine ⟨_, hq, ?_⟩
        rw [strandPiece_proj hc hν x (hb _), ← hr, rowChart_middle _ _ _ hq (by simp)]
        simp [hτ]
      exact ⟨⟨(x.1.1, η), r x⟩, .inl ⟨_, ⟨mem_singleton _, hη⟩, rfl⟩⟩
    · obtain ⟨⟨v, i⟩, σ, hσ, rfl⟩ := mem_iUnion.1 hmem
      refine ⟨j (Γ.endAt v i), .inr ?_⟩
      rw [hj, Γ.rowPlace_endAt]
      exact ⟨σ, hσ, rfl⟩
  rcases hζ.1 with h | h
  · exact key (Γ.stateDiagram t) (.inr rfl) (fun e => Nat.le_add_right _ _)
      (fun x => TL.rowPlace x.1.2 _ _ (.inl x.2)) (fun x => (rowPos_rowPlace _ _ _).1 x.2)
      (fun x => rowPointEquiv s t (.inl x))
      (fun x => by simp only [Equiv.symm_apply_apply]; rfl) h
  · exact key (Γ.stateDiagram s) (.inl rfl) (fun e => Nat.le_add_left _ _)
      (fun x => TL.rowPlace x.1.2 _ _ (.inr x.2)) (fun x => (rowPos_rowPlace _ _ _).2 x.2)
      (fun x => rowPointEquiv s t (.inr x))
      (fun x => by simp only [Equiv.symm_apply_apply]; rfl) h

/-- A point of a split tangle inside the outer levels is seen in the box. -/
theorem planeMap_mem_framed_inBox {m : ℕ} {x : Fin m → ℝ} (T : SplitTangle x) (c : ℝ) (n : ℕ)
    (e : Γ.Edge) {p : ℝ × ℝ} (hp : p ∈ T.lower ∪ T.upper) (hp2 : |p.2| < 1) :
    Γ.planeMap c n e p ∈
      TotalSpace.proj '' (framed I (Γ.rowChart c n e) '' inBox T.framedPoints) := by
  have hq : (!₂[p.1, p.2, 0] : Space) ∈ modelBox := fun i => by
    fin_cases i
    · simp; linarith [T.abs_fst_le p hp]
    · simpa using hp2
    · simp
  refine ⟨_, mem_image_of_mem _ (show ((!₂[p.1, p.2, 0] : Space), vertical) ∈ inBox T.framedPoints
    from ⟨⟨by simpa using hp, by simp, rfl⟩, hq⟩), ?_⟩
  rw [LineKink.proj_framed, rowChart_middle _ _ _ hq (by simp)]
  simp

variable [T2Space M]

/-- **The components.** Two states joined by split tangles have the circles of the tangles and the
cycles of the states and the matchings as components. -/
theorem numComponents_eq_circles_add_probeCycles (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width)
    (s t : GraphState Γ.endPoint Γ.portOrder N)
    (T : ∀ e, SplitTangle (rowPos (t.1 e : ℕ) (s.1 e : ℕ))) (L : FramedLink I Γ.regionOpens)
    (hL : HoldsInBoxes (fun e => Γ.rowChart c (rowSize s t e) e)
      (Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s))
      (fun e => (T e).framedPoints) (pieceLink L)) :
    L.numComponents = (∑ e, (T e).circles) +
      TL.probeCycles s t (fun e => (T e).lowerMatching) fun e => (T e).upperMatching := by
  classical
  choose K O hTset hK hO hKK hKO hOO using fun e =>
    (T e).exists_planePieces (rowPos_strictMono (t.1 e : ℕ) (s.1 e : ℕ)).injective
  -- the sets in the planes of the boxes
  set line : RowPoint s t → Set (ℝ × ℝ) := fun z =>
    K z.1.1 z.1.2 z.2 ∪ {rowPos (t.1 z.1.1 : ℕ) (s.1 z.1.1 : ℕ) z.2} ×ˢ halfRange z.1.2 with hline
  have hPK : ∀ e η r, K e η r ⊆ (T e).lower ∪ (T e).upper := fun e η r p hp =>
    (hTset e).symm.subset (.inl (mem_iUnion₂.2 ⟨η, r, hp⟩))
  have hPO : ∀ e i, O e i ⊆ (T e).lower ∪ (T e).upper := fun e i p hp =>
    (hTset e).symm.subset (.inr (mem_iUnion.2 ⟨i, hp⟩))
  have hTb : ∀ e, ∀ p ∈ (T e).lower ∪ (T e).upper,
      |p.1| ≤ 1 ∧ p.2 ∈ Icc (-9 : ℝ) 3 ∧ |p.2| ≤ 1 := by
    intro e p hp
    have h2 : |p.2| ≤ 1 := by
      rcases (hTset e).subset hp with h | h
      · obtain ⟨η, r, hr⟩ := mem_iUnion₂.1 h
        exact ((hK e η r).2.2.2.2 p hr).1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact ((hO e i).2.2 p hi).le
    obtain ⟨l, u⟩ := abs_le.1 h2
    exact ⟨((T e).abs_fst_le p hp).trans (by norm_num), ⟨by linarith, by linarith⟩, h2⟩
  have hlineb : ∀ z, ∀ p ∈ line z, |p.1| ≤ 1 ∧ p.2 ∈ Icc (-9 : ℝ) 3 := by
    rintro ⟨⟨e, η⟩, r⟩ p (hp | hp)
    · exact ⟨(hTb e p (hPK e η r hp)).1, (hTb e p (hPK e η r hp)).2.1⟩
    · exact ⟨by rw [hp.1]; linarith [abs_rowPos_lt r, (rowBound_mem ((t.1 e : ℕ) + s.1 e)).2],
        (Encircling.halfRange_spec hp.2).1⟩
  set f := fun e => Γ.planeMap c (rowSize s t e) e
  have hf : ∀ e, Continuous (f e) := fun e =>
    (Γ.isPositiveEmbedding_tube e).2.1.continuous.comp ((contDiff_bandCoord _ _ _).continuous.comp
      (by fun_prop))
  have hfeq : ∀ {e e' p p'}, |p.1| ≤ 1 → p.2 ∈ Icc (-9 : ℝ) 3 → |p'.1| ≤ 1 →
      p'.2 ∈ Icc (-9 : ℝ) 3 → f e p = f e' p' → e = e' ∧ p = p' :=
    fun {e e' p p'} h1 h2 h1' h2' h => by
      obtain ⟨rfl, hp⟩ := eq_of_planeMap_eq hc hcw h1 h2 h1' h2' h
      exact ⟨rfl, hp rfl⟩
  set arc := fun z => stateArcImage c s t ((rowPointEquiv s t).symm z)
  set S : RowPoint s t ⊕ (Σ e, Fin (T e).lowerCircles ⊕ Fin (T e).upperCircles) → Set M :=
    Sum.elim (fun z => f z.1.1 '' line z ∪ arc z) fun i => f i.1 '' O i.1 i.2 with hS
  -- which sets meet
  have hline_line : ∀ z z', (f z.1.1 '' line z ∩ f z'.1.1 '' line z').Nonempty →
      z' = z ∨
        z' = bandArc s t (fun e => (T e).lowerMatching) (fun e => (T e).upperMatching) z := by
    rintro ⟨⟨e, η⟩, r⟩ ⟨⟨e', η'⟩, r'⟩ ⟨_, ⟨p, hp, rfl⟩, p', hp', he⟩
    obtain ⟨b1, b2⟩ := hlineb _ p hp
    obtain ⟨b1', b2'⟩ := hlineb _ p' hp'
    obtain ⟨rfl, rfl⟩ := hfeq b1' b2' b1 b2 he
    obtain ⟨rfl, h⟩ := hKK e' η r η' r' ⟨p', hp, hp'⟩
    exact h.imp (fun h => by rw [h]) fun h => by rw [h]; rfl
  have harc_line : ∀ z z', (f z.1.1 '' line z ∩ arc z').Nonempty →
      z = z' ∨ z = TL.vertexArc s t z' := by
    rintro ⟨⟨e, η⟩, r⟩ z' ⟨_, ⟨p, hp, rfl⟩, ha⟩
    obtain ⟨b1, b2⟩ := hlineb _ p hp
    obtain ⟨h1, h⟩ := eq_or_of_stateArcImage_planeMap hc hcw s t b1 b2 ha
    rcases hp with hp | hp
    · linarith [((hK e η r).2.2.2.2 p hp).1]
    · simpa using h η r hp.1 hp.2
  have harc_circle : ∀ z (i : Σ e, Fin (T e).lowerCircles ⊕ Fin (T e).upperCircles),
      Disjoint (arc z) (f i.1 '' O i.1 i.2) := fun z i =>
    Set.disjoint_left.2 fun x hx ⟨p, hp, hpx⟩ => by
    obtain ⟨b1, b2, -⟩ := hTb i.1 p (hPO _ _ hp)
    obtain ⟨h1, -⟩ := eq_or_of_stateArcImage_planeMap hc hcw s t b1 b2 (hpx ▸ hx)
    linarith [(hO i.1 i.2).2.2 p hp]
  have hline_circle : ∀ z (i : Σ e, Fin (T e).lowerCircles ⊕ Fin (T e).upperCircles),
      Disjoint (f z.1.1 '' line z) (f i.1 '' O i.1 i.2) := fun z i =>
    Set.disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨p', hp', hpx'⟩ => by
      obtain ⟨b1, b2⟩ := hlineb _ p hp
      obtain ⟨b1', b2', -⟩ := hTb i.1 p' (hPO _ _ hp')
      obtain ⟨he, rfl⟩ := hfeq b1 b2 b1' b2' (hpx.trans hpx'.symm)
      obtain ⟨⟨e, η⟩, r⟩ := z
      obtain ⟨e', j⟩ := i
      obtain rfl : e = e' := he
      exact (hKO e η r j).notMem_of_mem_left hp hp'
  have harc_arc : ∀ z z', (arc z ∩ arc z').Nonempty → z' = z ∨ z' = TL.vertexArc s t z := by
    intro z z' h
    obtain ⟨y, rfl⟩ := (rowPointEquiv s t).surjective z
    obtain ⟨y', rfl⟩ := (rowPointEquiv s t).surjective z'
    simp only [arc, Equiv.symm_apply_apply] at h
    rw [TL.vertexArc_rowPointEquiv]
    exact (eq_or_of_stateArcImage_inter hc s t h).imp (fun h => by rw [h]) fun h => by rw [h]
  have harc_step : ∀ z, arc (TL.vertexArc s t z) = arc z := fun z => by
    obtain ⟨y, rfl⟩ := (rowPointEquiv s t).surjective z
    simp only [arc, TL.vertexArc_rowPointEquiv, Equiv.symm_apply_apply]
    exact (stateArcImage_spec hc s t y).1
  -- the sets are pieces of the link
  have hcover : (pieceLink L).image = ⋃ k, S k := by
    rw [FramedLink.image, hL.2]
    apply subset_antisymm
    · rintro _ ⟨ζ, hζ | hζ, rfl⟩
      · obtain ⟨z, h | h⟩ := exists_mem_halfLine_or_stateArcImage hc s t hζ
        exacts [mem_iUnion.2 ⟨.inl z, .inl (image_mono subset_union_right h)⟩,
          mem_iUnion.2 ⟨.inl z, .inr h⟩]
      · obtain ⟨e, ⟨q, v⟩, ⟨⟨hq, hq2, -⟩, hqb⟩, rfl⟩ := mem_iUnion.1 hζ
        simp only [LineKink.proj_framed]
        rw [rowChart_middle _ _ _ hqb hq2]
        rcases (hTset e).subset hq with h | h
        · obtain ⟨η, r, hr⟩ := mem_iUnion₂.1 h
          exact mem_iUnion.2 ⟨.inl ⟨(e, η), r⟩, .inl ⟨_, .inl hr, rfl⟩⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨.inr ⟨e, i⟩, _, hi, rfl⟩
    · refine iUnion_subset fun k => ?_
      rw [image_union, image_iUnion]
      set A := TotalSpace.proj '' Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s)
      set B := fun e => TotalSpace.proj ''
        (framed I (Γ.rowChart c (rowSize s t e) e) '' inBox (T e).framedPoints)
      have hin : ∀ e p, p ∈ (T e).lower ∪ (T e).upper → |p.2| < 1 → f e p ∈ A ∪ ⋃ e, B e :=
        fun e p hp hp2 => subset_union_right
          (mem_iUnion.2 ⟨e, planeMap_mem_framed_inBox (T e) c _ e hp hp2⟩)
      have hhalf : ∀ e η r τ, τ ∈ halfRange η →
          f e (rowPos (t.1 e : ℕ) (s.1 e : ℕ) r, τ) ∈ A ∪ ⋃ e, B e := fun e η r τ hτ =>
        subset_union_left (planeMap_halfRange_mem_outerSupport hc hcw s t r hτ)
      rcases k with ⟨⟨e, η⟩, r⟩ | ⟨e, i⟩
      · rintro x (⟨p, hp | hp, rfl⟩ | hx)
        · obtain ⟨h1, h1'⟩ := (hK e η r).2.2.2.2 p hp
          rcases h1.lt_or_eq with h | h
          · exact hin e p (hPK e η r hp) h
          · obtain ⟨h2, h3 | h3⟩ := h1' h
            · rw [← Prod.mk.eta (p := p), h2, h3]
              exact hhalf e η r _ (by cases η <;> simp [halfRange, endSign])
            · rw [← Prod.mk.eta (p := p), h2, h3]
              exact hhalf e η _ _ (by cases η <;> simp [halfRange, endSign])
        · rw [← Prod.mk.eta (p := p), hp.1]
          exact hhalf e η r _ hp.2
        · exact subset_union_left (stateArcImage_subset_outerSupport hc hcw s t _ hx)
      · rintro x ⟨p, hp, rfl⟩
        exact hin e p (hPO e i hp) ((hO e i).2.2 p hp)
  -- the count
  have hne : ∀ z, (f z.1.1 '' line z ∩ arc z).Nonempty := fun z => by
    obtain ⟨τ, hτ, h⟩ := exists_start_mem_stateArcImage hc s t z
    exact ⟨_, ⟨_, .inr ⟨mem_singleton _, hτ⟩, rfl⟩, h⟩
  have hconn : ∀ k, IsClosed (S k) ∧ IsConnected (S k) := by
    rintro (z | i)
    · obtain ⟨-, h1, h2⟩ := stateArcImage_spec hc s t ((rowPointEquiv s t).symm z)
      obtain ⟨hcp, hcn, -⟩ := hK z.1.1 z.1.2 z.2
      exact ⟨(hcp.image (hf _)).isClosed.union h1,
        (hcn.image _ (hf _).continuousOn).union (hne z) h2⟩
    · obtain ⟨hcp, hcn, -⟩ := hO i.1 i.2
      exact ⟨(hcp.image (hf _)).isClosed, hcn.image _ (hf _).continuousOn⟩
  show (pieceLink L).numComponents = _
  rw [(pieceLink L).numComponents_eq_card_quot (fun k => (hconn k).1)
    (fun k => (hconn k).2.isPreconnected) (fun k => (hconn k).2.nonempty) hcover,
    Gluing.card_quot_eq_loops_add (p := TL.vertexArc s t)
      (q := bandArc s t (fun e => (T e).lowerMatching) fun e => (T e).upperMatching)]
  · rw [Nat.card_sigma, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by simp [SplitTangle.circles]
  · intro z
    obtain ⟨x, -, hx⟩ := hne z
    exact ⟨x, .inr hx, .inr (harc_step z ▸ hx)⟩
  · rintro ⟨⟨e, η⟩, r⟩
    obtain ⟨-, -, hKr, hmem, -⟩ := hK e η r
    refine ⟨f e (rowPos (t.1 e : ℕ) (s.1 e : ℕ) r, endSign η),
      .inl ⟨_, .inl hmem, rfl⟩, .inl ⟨_, .inl ?_, rfl⟩⟩
    show _ ∈ K e η _
    exact hKr.symm ▸ hmem
  · intro z z' h
    obtain ⟨x, hx | hx, hx' | hx'⟩ := h
    · rcases hline_line z z' ⟨x, hx, hx'⟩ with rfl | rfl
      exacts [.refl _, .rel _ _ (.inr rfl)]
    · rcases harc_line z z' ⟨x, hx, hx'⟩ with rfl | rfl
      exacts [.refl _, .symm _ _ (.rel _ _ (.inl rfl))]
    · rcases harc_line z' z ⟨x, hx', hx⟩ with rfl | rfl
      exacts [.refl _, .rel _ _ (.inl rfl)]
    · rcases harc_arc z z' ⟨x, hx, hx'⟩ with rfl | rfl
      exacts [.refl _, .rel _ _ (.inl rfl)]
  · intro z i
    constructor <;> rintro ⟨x, h1, h2⟩
    · rcases h1 with h1 | h1
      exacts [(hline_circle z i).notMem_of_mem_left h1 h2,
        (harc_circle z i).notMem_of_mem_left h1 h2]
    · rcases h2 with h2 | h2
      exacts [(hline_circle z i).notMem_of_mem_left h2 h1,
        (harc_circle z i).notMem_of_mem_left h2 h1]
  · rintro ⟨e, i⟩ ⟨e', i'⟩ ⟨_, ⟨p, hp, rfl⟩, p', hp', he⟩
    obtain ⟨b1, b2, -⟩ := hTb e p (hPO _ _ hp)
    obtain ⟨b1', b2', -⟩ := hTb e' p' (hPO _ _ hp')
    obtain ⟨rfl, rfl⟩ := hfeq b1' b2' b1 b2 he
    by_contra hne'
    exact (hOO e' fun h => hne' (Sigma.ext rfl (heq_of_eq h))).notMem_of_mem_left hp hp'

end GraphModel

end Skein

end Canon

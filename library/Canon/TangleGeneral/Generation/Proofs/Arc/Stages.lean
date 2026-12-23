import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.TangleGeneral.StepTime
import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.Generation.Proofs.Arc.Framed
import Canon.TangleGeneral.Generation.Proofs.Arc.Segment
import Canon.TangleGeneral.Generation.Proofs.Arc.Zoom
import Canon.TangleGeneral.Generation.Proofs.SmoothParameters

/-!
# Straightening framed arcs

A framed arc deforms in three stages to the straight arc of its turn: its vectors wait at their
start, it is zoomed at its extremum while the segment carries its velocity to the old one, and the
straight arc moves to standard intervals with the direction of the turn. Each stage is given by
values at the vertices and commutes with maps of vertex sets.

## Main definitions

* `TangleGeneral.Generation.FramedArc.waitStage`, `zoomStage`, `straightStage`: the stages.
* `TangleGeneral.Generation.FramedArc.model`: the standard straight arc of a family of turns.

## Main results

* `waitStage_one_eq`, `zoomStage_one_eq`, `straightStage_one_eq`: each stage ends where the next
  begins, and the last at the standard arc.
-/

open Metric Set Function HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool}

namespace Arc

/-- The horizontal vectors along two arcs have the same signs when the velocities of their
coordinates have. -/
theorem velocity_mul_nonneg (A B : Arc K c up l) (s : ExtSimplex l) {v w : ℝ} (hvw : 0 ≤ v * w)
    (h : ∀ i, 0 ≤ _root_.deriv (A.pos s) v i * _root_.deriv (B.pos s) w i) (i : Fin (k + 1)) :
    0 ≤ A.velocity s v i * B.velocity s w i := by
  induction i using Fin.lastCases with
  | last =>
    have he : 0 ≤ (A.edge s - A.centre s) * (B.edge s - B.centre s) := by
      have hA := A.gap_subset_span (Fin.last k) s (Ioo_subset_Icc_self (A.centre_mem s))
      have hB := B.gap_subset_span (Fin.last k) s (Ioo_subset_Icc_self (B.centre_mem s))
      cases up
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hA.1.le) (sub_nonpos.2 hB.1.le)
      · exact mul_nonneg (sub_nonneg.2 hA.2.le) (sub_nonneg.2 hB.2.le)
    rw [A.velocity_last, B.velocity_last, mul_mul_mul_comm, div_mul_div_comm]
    exact mul_nonneg he (div_nonneg (by nlinarith) (by positivity))
  | cast i =>
    rw [A.velocity_castSucc, B.velocity_castSucc, mul_mul_mul_comm]
    have hA := sub_pos.2 (A.gap_lt i.castSucc s)
    have hB := sub_pos.2 (B.gap_lt i.castSucc s)
    have := deriv_squash_pos (A.pos s v i)
    have := deriv_squash_pos (B.pos s w i)
    exact mul_nonneg (by positivity) (h i)

/-- The velocities of an arc are continuous in parameter and point. -/
theorem continuous_velocity (A : Arc K c up l) :
    Continuous fun q : ℝ × ExtSimplex l => A.velocity q.2 q.1 :=
  A.smooth_coord.deriv.continuous.comp continuous_swap

/-- **A straight arc**, from intervals, a height, a starting point and a direction. -/
def line (I : ∀ i, IntSimplex (K i) l)
    (hI : ∀ i s, (I i).b (c i).castSucc s < (I i).a (c i).succ s)
    (h : ExtSimplex l → ℝ) (hh : ExtSimplex.IsSmooth h) (p u : ExtSimplex l → Fin k → ℝ)
    (hp : ExtSimplex.IsSmooth p) (hu : ExtSimplex.IsSmooth u) (hu0 : ∀ s, u s ≠ 0) :
    Arc K c up l where
  I := I
  gap_lt := hI
  height := h
  smooth_height := hh
  pos s v := p s + v • u s
  smooth_pos := by
    obtain ⟨P, hP, hP'⟩ := hp
    obtain ⟨U, hU, hU'⟩ := hu
    exact ⟨fun q => P q.1 + q.2 • U q.1,
      (hP.comp contDiff_fst).add (contDiff_snd.smul (hU.comp contDiff_fst)),
      fun s v => by simp only [hP', hU']⟩
  pos_ne s v hv e := by
    rw [add_right_inj, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
    exact hv (by linarith [e.resolve_right (hu0 s)])
  deriv_pos_ne s := by
    have hd : HasDerivAt (fun v : ℝ => p s + v • u s) (u s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u s)).const_add (p s)
    rw [hd.deriv]
    exact hu0 s

/-- The velocity of the coordinates of a straight arc. -/
theorem deriv_line_pos (I : ∀ i, IntSimplex (K i) l)
    (hI : ∀ i s, (I i).b (c i).castSucc s < (I i).a (c i).succ s)
    (h : ExtSimplex l → ℝ) (hh : ExtSimplex.IsSmooth h) (p u : ExtSimplex l → Fin k → ℝ)
    (hp : ExtSimplex.IsSmooth p) (hu : ExtSimplex.IsSmooth u) (hu0 : ∀ s, u s ≠ 0)
    (s : ExtSimplex l) (v : ℝ) :
    _root_.deriv ((line (up := up) I hI h hh p u hp hu hu0).pos s) v = u s := by
  refine (((hasDerivAt_id v).smul_const (u s)).const_add (p s)).deriv.trans ?_
  rw [one_smul]

end Arc

/-- The gaps of standard intervals are open. -/
theorem standardIntervals_gap_lt (i : Fin (k + 1)) (s : ExtSimplex l) :
    (standardIntervals (K i) l).b (c i).castSucc s <
      (standardIntervals (K i) l).a (c i).succ s := by
  simp only [standardIntervals, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  linarith

/-- Convex combinations of intervals keep a gap open. -/
theorem conv_gap_lt {a : ℕ} (j : Fin a) (w : Fin (l + 1) → ℝ) {I J : IntSimplex a l}
    (hI : ∀ s, I.b j.castSucc s < I.a j.succ s) (hJ : ∀ s, J.b j.castSucc s < J.a j.succ s)
    (s : ExtSimplex l) :
    (IntSimplex.conv w I J).b j.castSucc s < (IntSimplex.conv w I J).a j.succ s :=
  (convex_Ioi (0 : ℝ)) (sub_pos.2 (hI s)) (sub_pos.2 (hJ s))
    (sub_nonneg.2 (stepTime_mem w s).2) (stepTime_mem w s).1
    (sub_add_cancel _ _) |>
      fun h => by
    simp only [mem_Ioi, smul_eq_mul, ExtSimplex.stepTime] at h
    simp only [IntSimplex.conv]
    linarith

namespace FramedArc

/-- A framed arc from an arc and vectors whose starts have in no coordinate the opposite sign to
the velocity: the segment from the velocity comes first. -/
def ofPath (A : Arc K c up l)
    (L : C((ℝ × ExtSimplex l) × unitInterval,
      sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1))
    (hL : ∀ q i, 0 ≤ A.velocity q.2 q.1 i *
      (L (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))
    (hone : ∀ q, L (q, 1) = upward 0 k) (μ : C(ℝ × ExtSimplex l, Fin (k + 1) → ℝ)) :
    FramedArc K c up l where
  arc := A
  lift := segmentPath (w := fun q : ℝ × ExtSimplex l => A.velocity q.2 q.1) L
    (fun q => A.velocity_ne_zero q.2 q.1) hL A.continuous_velocity
  lift_zero v s := norm_smul_segmentPath_zero (w := fun q : ℝ × ExtSimplex l => A.velocity q.2 q.1)
    L (fun q => A.velocity_ne_zero q.2 q.1) hL A.continuous_velocity (v, s)
  lift_one v s := (segmentPath_one _ _ _ _ _).trans (hone (v, s))
  mark := μ

/-- Framed arcs from equal data are equal. -/
theorem ofPath_congr {A A' : Arc K c up l}
    {L L' : C((ℝ × ExtSimplex l) × unitInterval,
      sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1)}
    {μ μ' : C(ℝ × ExtSimplex l, Fin (k + 1) → ℝ)} {hL hL' hone hone'}
    (hA : A = A') (hLL : ∀ p, L p = L' p) (hμ : ∀ q, μ q = μ' q) :
    ofPath A L hL hone μ = ofPath A' L' hL' hone' μ' := by
  obtain rfl := hA
  obtain rfl : L = L' := ContinuousMap.ext hLL
  obtain rfl : μ = μ' := ContinuousMap.ext hμ
  rfl

/-- Framed arcs from data commute with maps of vertex sets. -/
theorem spatial_ofPath (φ : Fin (m + 1) → Fin (l + 1)) (A : Arc K c up l)
    {L : C((ℝ × ExtSimplex l) × unitInterval,
      sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1)}
    {μ : C(ℝ × ExtSimplex l, Fin (k + 1) → ℝ)} {hL hone}
    {A' : Arc K c up m}
    {L' : C((ℝ × ExtSimplex m) × unitInterval,
      sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1)}
    {μ' : C(ℝ × ExtSimplex m, Fin (k + 1) → ℝ)} {hL' hone'}
    (hA : A.spatial φ = A')
    (hLL : ∀ v s t, L ((v, ExtSimplex.map φ s), t) = L' ((v, s), t))
    (hμ : ∀ v s, μ (v, ExtSimplex.map φ s) = μ' (v, s)) :
    (ofPath A L hL hone μ).spatial φ = ofPath A' L' hL' hone' μ' := by
  subst hA
  refine ext rfl (fun q => Subtype.ext ?_) fun q => hμ q.1 q.2
  change ‖segmentVector _ L _‖⁻¹ • segmentVector _ L _ =
    ‖segmentVector _ L' _‖⁻¹ • segmentVector _ L' _
  suffices e : segmentVector (fun p : ℝ × ExtSimplex l => A.velocity p.2 p.1) L
      ((q.1.1, ExtSimplex.map φ q.1.2), q.2) =
        segmentVector (fun p : ℝ × ExtSimplex m => (A.spatial φ).velocity p.2 p.1) L' q by
    exact congrArg (fun x => ‖x‖⁻¹ • x) e
  simp only [segmentVector, Arc.velocity_spatial, hLL]

variable (w : Fin (l + 1) → ℝ) (A : FramedArc K c up l)

/-- **The first stage**: the vectors wait at their start. -/
def waitStage : FramedArc K c up l where
  arc := A.arc
  lift := waitPath ⟨fun q => ExtSimplex.stepTime w q.2,
    (isSmooth_stepTime w).continuous.comp continuous_snd⟩ A.lift
  lift_zero v s := by
    simp only [waitPath_apply, ContinuousMap.coe_mk, Set.Icc.coe_zero,
      waitTime_zero (stepTime_mem w s).1]
    exact A.lift_zero v s
  lift_one v s := by
    simp only [waitPath_apply, ContinuousMap.coe_mk, Set.Icc.coe_one, waitTime_one]
    exact A.lift_one v s
  mark := A.mark

/-- The scaling of the parameter by a smooth factor. -/
def scalePoint {σ : ExtSimplex l → ℝ} (hσ : ExtSimplex.IsSmooth σ) :
    C(ℝ × ExtSimplex l, ℝ × ExtSimplex l) :=
  ⟨fun q => (σ q.2 * q.1, q.2),
    ((hσ.continuous.comp continuous_snd).mul continuous_fst).prodMk continuous_snd⟩

/-- The vectors start with the signs of the velocity. -/
theorem velocity_mul_lift_nonneg (B : Arc K c up l) {s : ExtSimplex l} {v x : ℝ} (hvx : 0 ≤ v * x)
    (h : ∀ i, 0 ≤ _root_.deriv (B.pos s) v i * _root_.deriv (A.arc.pos s) x i)
    (i : Fin (k + 1)) : 0 ≤ B.velocity s v i *
      (A.lift ((x, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) := by
  have h1 := Arc.velocity_mul_nonneg B A.arc s hvx h i
  rw [show A.arc.velocity s x i = ‖boxVector (A.arc.velocity s x)‖ *
    (A.lift ((x, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) from
      congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) => u (Sum.inr i)) (A.lift_zero x s),
    mul_left_comm] at h1
  refine nonneg_of_mul_nonneg_right h1 (norm_pos_iff.2 fun e => ?_)
  exact A.arc.velocity_ne_zero s x (funext fun i => congrArg (fun u => u (Sum.inr i)) e)

/-- The factor of the second stage. -/
theorem isSmooth_one_sub_stepTime : ExtSimplex.IsSmooth fun s => 1 - ExtSimplex.stepTime w s :=
  (ExtSimplex.isSmooth_const 1).sub (isSmooth_stepTime w)

/-- **The second stage**: the arc is zoomed at the extremum. -/
def zoomStage : FramedArc K c up l :=
  ofPath (A.arc.zoom (isSmooth_one_sub_stepTime w))
    (A.lift.comp ((scalePoint (isSmooth_one_sub_stepTime w)).prodMap (ContinuousMap.id _)))
    (fun q i => A.velocity_mul_lift_nonneg _
      (by nlinarith [(stepTime_mem w q.2).2, mul_self_nonneg q.1])
      (fun j => le_of_le_of_eq (mul_self_nonneg _) (congrArg (fun u : Fin k → ℝ => u j * _)
        (A.arc.hasDerivAt_zoomPos (fun s => 1 - ExtSimplex.stepTime w s) q.2 q.1).deriv).symm) i)
    (fun q => A.lift_one _ _)
    (A.mark.comp (scalePoint (isSmooth_one_sub_stepTime w)))

/-- The horizontal coordinates of the starting directions of turns. -/
def startVec (γ : ExtSimplex l → Turn 0 k) (s : ExtSimplex l) (i : Fin k) : ℝ :=
  startVector (γ s) (Sum.inr i.castSucc)

/-- They do not vanish. -/
theorem startVec_ne_zero (γ : ExtSimplex l → Turn 0 k) (s : ExtSimplex l) : startVec γ s ≠ 0 :=
  fun e => ne_of_mem_sphere (Turn.start (γ s)).1.2 one_ne_zero (by
    ext (i | i)
    · exact i.elim0
    · induction i using Fin.lastCases with
      | last => exact (Turn.start (γ s)).2
      | cast i => exact congrFun e i)

/-- They are smooth when the starting directions are. -/
theorem isSmooth_startVec {γ : ExtSimplex l → Turn 0 k}
    (h : ExtSimplex.IsSmooth fun s => startVector (γ s)) : ExtSimplex.IsSmooth (startVec γ) := by
  obtain ⟨G, hG, hG'⟩ := h
  exact ⟨fun y i => G y (Sum.inr i.castSucc), contDiff_pi.2 fun i => contDiff_euclidean.1 hG _,
    fun s => funext fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) =>
      v (Sum.inr i.castSucc)) (hG' s)⟩

/-- The starting direction of the turn of a framed arc is smooth. -/
theorem isSmooth_startVector_turn : ExtSimplex.IsSmooth fun s => startVector (A.turn s) := by
  obtain ⟨V, hV, hV'⟩ := A.arc.smooth_coord.deriv
  obtain ⟨π, hπ, hπs, hπr⟩ :=
    ExtSimplex.IsSmooth.exists_extension_mem_range
      (g := fun s : ExtSimplex l => s.1) ⟨id, contDiff_id, fun _ => rfl⟩
  have hb : ContDiff ℝ ∞ fun y => boxVector (V (π y, 0)) :=
    (boxVectorL k).contDiff.comp (hV.comp (hπ.prodMk contDiff_const))
  have hne : ∀ y, boxVector (V (π y, 0)) ≠ 0 := fun y e => by
    obtain ⟨s, hs⟩ := hπr y
    refine A.arc.velocity_ne_zero s 0 (funext fun i => ?_)
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) => u (Sum.inr i)) e
    rw [hs, hV'] at h1
    exact h1
  refine ⟨fun y => ‖boxVector (V (π y, 0))‖⁻¹ • boxVector (V (π y, 0)),
    ((hb.norm ℝ hne).inv fun y => norm_ne_zero_iff.2 (hne y)).smul hb, fun s => ?_⟩
  have hs : V (π s.1, 0) = A.arc.velocity s 0 := by rw [hπs, hV']; rfl
  have h0 := hne s.1
  change ‖boxVector (V (π s.1, 0))‖⁻¹ • boxVector (V (π s.1, 0)) = _
  rw [hs] at h0 ⊢
  conv_lhs => enter [2]; rw [A.lift_zero 0 s]
  rw [inv_smul_smul₀ (norm_ne_zero_iff.2 h0)]
  rfl

/-- The velocity at the extremum and the direction of the turn have the same signs. -/
theorem deriv_mul_startVec_nonneg (s : ExtSimplex l) (i : Fin k) :
    0 ≤ _root_.deriv (A.arc.pos s) 0 i * startVec A.turn s i := by
  have h := congrArg
    (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) => u (Sum.inr i.castSucc)) (A.lift_zero 0 s)
  simp only [boxVector_inr, PiLp.smul_apply, smul_eq_mul, A.arc.velocity_castSucc] at h
  change 0 ≤ _ * (A.lift ((0, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))
    (Sum.inr i.castSucc)
  generalize (A.lift ((0, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))
    (Sum.inr i.castSucc) = u at h ⊢
  have hD : 0 < ((A.arc.I i.castSucc).a (c i.castSucc).succ s -
      (A.arc.I i.castSucc).b (c i.castSucc).castSucc s) / 2 * deriv squash (A.arc.pos s 0 i) :=
    mul_pos (div_pos (sub_pos.2 (A.arc.gap_lt _ s)) two_pos) (deriv_squash_pos _)
  refine nonneg_of_mul_nonneg_right ?_ hD
  rw [← mul_assoc, h, mul_assoc]
  exact mul_nonneg (norm_nonneg _) (mul_self_nonneg u)

/-- The direction of the third stage. -/
def straightDir (s : ExtSimplex l) : Fin k → ℝ :=
  (1 - ExtSimplex.stepTime w s) • _root_.deriv (A.arc.pos s) 0 +
    ExtSimplex.stepTime w s • startVec A.turn s

/-- The direction of the third stage does not vanish. -/
theorem straightDir_ne_zero (s : ExtSimplex l) : A.straightDir w s ≠ 0 := by
  intro e
  rcases (stepTime_mem w s).1.eq_or_lt with h | h
  · simp only [straightDir, ← h, sub_zero, one_smul, zero_smul, add_zero] at e
    exact A.arc.deriv_pos_ne s e
  · refine startVec_ne_zero A.turn s (funext fun i => ?_)
    have h1 := congrArg (fun u : Fin k → ℝ => u i * startVec A.turn s i) e
    simp only [straightDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul]
      at h1
    have h2 := mul_nonneg (sub_nonneg.2 (stepTime_mem w s).2)
      (A.deriv_mul_startVec_nonneg s i)
    exact mul_self_eq_zero.1 (le_antisymm (by nlinarith) (mul_self_nonneg _))

/-- The straight arc of the third stage. -/
def straightArc : Arc K c up l :=
  Arc.line (fun i => IntSimplex.conv w (A.arc.I i) (standardIntervals (K i) l))
    (fun i => conv_gap_lt (c i) w (A.arc.gap_lt i) (standardIntervals_gap_lt i))
    (fun s => (1 - ExtSimplex.stepTime w s) * A.arc.height s)
    ((isSmooth_one_sub_stepTime w).mul A.arc.smooth_height)
    (fun s => (1 - ExtSimplex.stepTime w s) • A.arc.pos s 0) (A.straightDir w)
    ((isSmooth_one_sub_stepTime w).smul (by
      obtain ⟨G, hG, h⟩ := A.arc.smooth_pos
      exact ⟨fun y => G (y, 0), hG.comp (contDiff_id.prodMk contDiff_const), fun s => h s 0⟩))
    (((isSmooth_one_sub_stepTime w).smul (by
      obtain ⟨G, hG, h⟩ := A.arc.smooth_pos.deriv
      exact ⟨fun y => G (y, 0), hG.comp (contDiff_id.prodMk contDiff_const), fun s => h s 0⟩)).add
      ((isSmooth_stepTime w).smul (isSmooth_startVec A.isSmooth_startVector_turn)))
    (A.straightDir_ne_zero w)

/-- The vectors of a family of turns, at every parameter. -/
def turnPath (γ : C(ExtSimplex l, Turn 0 k)) :
    C((ℝ × ExtSimplex l) × unitInterval,
      sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :=
  ⟨fun p => (γ p.1.2).1 p.2, ((continuous_subtype_val.comp γ.continuous).comp
    (continuous_snd.comp continuous_fst)).eval continuous_snd⟩

/-- Vectors which are horizontal have the signs of a velocity with their signs. -/
theorem velocity_mul_turnPath_nonneg (B : Arc K c up l) (γ : C(ExtSimplex l, Turn 0 k))
    (h : ∀ s v i, 0 ≤ _root_.deriv (B.pos s) v i * startVec γ s i) (q : ℝ × ExtSimplex l)
    (i : Fin (k + 1)) : 0 ≤ B.velocity q.2 q.1 i *
      (turnPath γ (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) := by
  induction i using Fin.lastCases with
  | last => exact le_of_le_of_eq le_rfl (mul_eq_zero_of_right _ (γ q.2).2.1).symm
  | cast i =>
    rw [B.velocity_castSucc, mul_assoc]
    exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.2 (B.gap_lt _ _).le) zero_le_two)
      (deriv_squash_pos _).le) (h q.2 q.1 i)

/-- The mark of the third stage. -/
def straightMark : C(ℝ × ExtSimplex l, Fin (k + 1) → ℝ) :=
  ⟨fun q => (1 - ExtSimplex.stepTime w q.2) • A.mark (0, q.2),
    ((isSmooth_one_sub_stepTime w).continuous.comp continuous_snd).smul
      (A.mark.continuous.comp (continuous_const.prodMk continuous_snd))⟩

/-- **The third stage**: the straight arc moves to the standard one. -/
def straightStage : FramedArc K c up l :=
  ofPath (A.straightArc w) (turnPath A.turn)
    (velocity_mul_turnPath_nonneg _ A.turn fun s v i => by
      have e : _root_.deriv ((A.straightArc w).pos s) v = A.straightDir w s :=
        Arc.deriv_line_pos _ _ _ _ _ _ _ _ _ s v
      rw [e, straightDir, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc, mul_assoc]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.2 (stepTime_mem w s).2)
          (A.deriv_mul_startVec_nonneg s i))
        (mul_nonneg (stepTime_mem w s).1 (mul_self_nonneg _)))
    (fun q => (A.turn q.2).2.2) (A.straightMark w)

/-- **The standard straight arc** of a family of turns with smooth directions. -/
def model (γ : C(ExtSimplex l, Turn 0 k)) (hγ : ExtSimplex.IsSmooth (startVec γ)) :
    FramedArc K c up l :=
  ofPath (Arc.line (fun i => standardIntervals (K i) l) (fun i => standardIntervals_gap_lt i)
      (fun _ => 0) (ExtSimplex.isSmooth_const 0) (fun _ => 0) (startVec γ)
      (ExtSimplex.isSmooth_const 0) hγ (startVec_ne_zero γ))
    (turnPath γ)
    (velocity_mul_turnPath_nonneg _ γ fun s v i => by
      rw [Arc.deriv_line_pos]
      exact mul_self_nonneg _)
    (fun q => (γ q.2).2.2) 0

/-- Without waiting nothing changes. -/
theorem waitStage_zero : A.waitStage (fun _ => 0) = A :=
  ext rfl (fun p => by
    change A.lift (p.1, waitTime (ExtSimplex.stepTime (fun _ => 0) p.1.2) p.2) = _
    rw [ExtSimplex.stepTime_zero, waitTime_of_zero]) fun _ => rfl

/-- Without zooming the arc stays. -/
theorem zoom_zero : A.arc.zoom (isSmooth_one_sub_stepTime (fun _ : Fin (l + 1) => (0 : ℝ))) =
    A.arc :=
  Arc.ext rfl rfl (funext fun s => funext fun v => A.arc.zoomPos_of_one
    (σ := fun s => 1 - ExtSimplex.stepTime (fun _ => 0) s) (by simp [ExtSimplex.stepTime_zero]) v)

/-- The first stage ends where the second begins. -/
theorem waitStage_one_eq : A.waitStage (fun _ => 1) = A.zoomStage (fun _ => 0) := by
  refine ext A.zoom_zero.symm (fun p => ?_) fun q => ?_
  · obtain ⟨q, t⟩ := p
    symm
    simp only [zoomStage, ofPath]
    refine (segmentPath_eq_waitPath (q := q)
      (r := ‖boxVector (A.arc.velocity q.2 q.1)‖) _ _ _ _ ?_ ?_ t).trans ?_
    · exact norm_pos_iff.2 fun e => A.arc.velocity_ne_zero q.2 q.1
        (funext fun i => congrArg (fun u => u (Sum.inr i)) e)
    · rw [show (A.arc.zoom _).velocity q.2 q.1 = A.arc.velocity q.2 q.1 from
        congrArg (fun B : Arc K c up l => B.velocity q.2 q.1) A.zoom_zero]
      simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
        ContinuousMap.id_apply, scalePoint, ContinuousMap.coe_mk, Prod.map_apply,
        ExtSimplex.stepTime_zero,
        sub_zero, one_mul, Prod.mk.eta]
      exact A.lift_zero q.1 q.2
    · simp [waitStage, scalePoint, ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one]
  · simp [waitStage, zoomStage, ofPath, scalePoint, ExtSimplex.stepTime_zero]

/-- The second stage ends where the third begins. -/
theorem zoomStage_one_eq : A.zoomStage (fun _ => 1) = A.straightStage (fun _ => 0) := by
  refine ofPath_congr (Arc.ext (funext fun i => ?_) (funext fun s => ?_)
    (funext fun s => funext fun v => ?_)) (fun p => ?_) fun q => ?_
  · exact (IntSimplex.conv_eq_left (fun _ => rfl) _ _).symm
  · simp [Arc.zoom, straightArc, Arc.line, ExtSimplex.stepTime_zero]
  · refine (A.arc.zoomPos_of_zero (σ := fun s => 1 - ExtSimplex.stepTime (fun _ => 1) s)
      (by simp [ExtSimplex.stepTime_one]) v).trans ?_
    simp [straightArc, Arc.line, straightDir, ExtSimplex.stepTime_zero]
  · simp [scalePoint, turnPath, ExtSimplex.stepTime_one, Prod.map]
  · simp [scalePoint, straightMark, ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one]

/-- **The last stage ends at the standard arc of the turn.** -/
theorem straightStage_one_eq :
    A.straightStage (fun _ => 1) =
      model A.turn (isSmooth_startVec A.isSmooth_startVector_turn) := by
  refine ofPath_congr (Arc.ext (funext fun i => IntSimplex.conv_eq_right (fun _ => rfl) _ _)
    (funext fun s => ?_) (funext fun s => funext fun v => ?_)) (fun _ => rfl) fun q => ?_
  · simp [straightArc, Arc.line, ExtSimplex.stepTime_one]
  · simp [straightArc, Arc.line, straightDir, ExtSimplex.stepTime_one]
  · simp [straightMark, ExtSimplex.stepTime_one]

variable (φ : Fin (m + 1) → Fin (l + 1))

/-- The first stage commutes with maps of vertex sets. -/
theorem spatial_waitStage : (A.waitStage w).spatial φ = (A.spatial φ).waitStage (w ∘ φ) :=
  ext rfl (fun p => by
    change A.lift ((p.1.1, _), waitTime (ExtSimplex.stepTime w (ExtSimplex.map φ p.1.2)) p.2) = _
    rw [ExtSimplex.stepTime_map]
    rfl) fun _ => rfl

/-- The second stage commutes with maps of vertex sets. -/
theorem spatial_zoomStage : (A.zoomStage w).spatial φ = (A.spatial φ).zoomStage (w ∘ φ) := by
  refine spatial_ofPath φ _ (Arc.ext rfl rfl (funext fun s => funext fun v => ?_))
    (fun v s t => ?_) fun v s => ?_
  · simp only [Arc.spatial, Arc.zoom, Arc.zoomPos, ExtSimplex.stepTime_map]
    rfl
  · simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, scalePoint,
      ContinuousMap.coe_mk, ExtSimplex.stepTime_map, Prod.map_apply, ContinuousMap.id_apply]
    rfl
  · simp only [ContinuousMap.comp_apply, scalePoint, ContinuousMap.coe_mk, ExtSimplex.stepTime_map]
    rfl

/-- The third stage commutes with maps of vertex sets. -/
theorem spatial_straightStage :
    (A.straightStage w).spatial φ = (A.spatial φ).straightStage (w ∘ φ) := by
  refine spatial_ofPath φ _ (Arc.ext (funext fun i => ?_) (funext fun s => ?_)
    (funext fun s => funext fun v => ?_)) (fun _ _ _ => rfl) fun v s => ?_
  · exact IntSimplex.conv_spatial φ w (A.arc.I i) (standardIntervals (K i) l)
  · simp only [Arc.spatial, straightArc, Arc.line, ExtSimplex.stepTime_map]
    rfl
  · simp only [Arc.spatial, straightArc, Arc.line, straightDir, ExtSimplex.stepTime_map]
    rfl
  · simp only [straightMark, ContinuousMap.coe_mk, ExtSimplex.stepTime_map]
    rfl

/-- The standard arcs commute with maps of vertex sets. -/
theorem spatial_model (γ : C(ExtSimplex l, Turn 0 k)) (hγ : ExtSimplex.IsSmooth (startVec γ))
    {γ' : C(ExtSimplex m, Turn 0 k)} {hγ' : ExtSimplex.IsSmooth (startVec γ')}
    (h : ∀ s, γ (ExtSimplex.map φ s) = γ' s) :
    (model γ hγ : FramedArc K c up l).spatial φ = model γ' hγ' := by
  refine spatial_ofPath φ _ (Arc.ext rfl rfl (funext fun s => funext fun v => funext fun i => ?_))
    (fun v s t => ?_) fun _ _ => rfl
  · change (0 + v • startVec γ (ExtSimplex.map φ s)) i = (0 + v • startVec γ' s) i
    simp only [Pi.add_apply, Pi.smul_apply, startVec, h]
  · simp only [turnPath, ContinuousMap.coe_mk, h]

end FramedArc

end TangleGeneral.Generation

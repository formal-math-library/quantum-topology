import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.TangleGeneral.PairCrossing
import Canon.TangleGeneral.Generation.Proofs.OpenCurve
import Canon.TangleGeneral.Generation.Proofs.Pair.Form
import Canon.TangleGeneral.Generation.Proofs.Pair.Shear

/-!
# Pair arcs with turns and marks

A pair arc of horizontal speed one in a cell, a sign, turns from the horizontal velocities with
that sign to the upward vector, and marks positive on the velocities give a marked family of
curves of the form of a pair: the turns are sheared by the slope into framings, and the sign says
whether the framed orientation runs with the arc or against it.

## Main definitions

* `TangleGeneral.Generation.PairData`: the data.
* `TangleGeneral.Generation.PairData.toMarked`: the marked family of curves.
* `TangleGeneral.Generation.PairData.Agree`: equality inside the boxes, the turns up to positive
  factors.

## Main results

* `TangleGeneral.Generation.PairData.isFormOf_toMarked`: the family has the form.
* `TangleGeneral.Generation.PairData.Agree.toMarked_eq`: agreeing data give one family.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

/-- The orientation of a sign. -/
def orientation (b : Bool) : ℝ :=
  cond b 1 (-1)

/-- An orientation is its own inverse. -/
@[simp]
theorem orientation_mul_self (b : Bool) : orientation b * orientation b = 1 := by
  cases b <;> simp [orientation]

/-- An orientation undoes itself. -/
@[simp]
theorem orientation_mul_mul (b : Bool) (x : ℝ) : orientation b * (orientation b * x) = x := by
  rw [← mul_assoc, orientation_mul_self, one_mul]

/-- An orientation is not zero. -/
theorem orientation_ne_zero (b : Bool) : orientation b ≠ 0 := by
  cases b <;> simp [orientation]

namespace PairArc

variable (A : PairArc k l)

/-- The velocity is the derivative in the time. -/
theorem velocity_eq_fderiv {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    A.velocity s v = fderiv ℝ A.path (v, s.1) (1, 0) :=
  ((((A.smooth.contDiffAt (A.isOpen_domain.mem_nhds hv)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_id v).prodMk (hasDerivAt_const v s.1)))).deriv

/-- The velocity is continuous in the time and the parameter. -/
theorem continuousOn_velocity :
    ContinuousOn (fun p : ℝ × ExtSimplex l ↦ A.velocity p.2 p.1) {p | p.1 ∈ A.times p.2} := by
  have hd : ContinuousOn (fun q ↦ fderiv ℝ A.path q (1, 0)) A.domain :=
    (A.smooth.fderiv_of_isOpen (m := ∞) A.isOpen_domain le_rfl).continuousOn.clm_apply
      continuousOn_const
  exact (hd.comp (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd)).continuousOn fun p hp ↦ hp).congr fun p hp ↦ A.velocity_eq_fderiv hp

/-- The horizontal velocity. -/
def dir (s : ExtSimplex l) (v : ℝ) : Fin k → ℝ :=
  fun i ↦ A.velocity s v i.castSucc

/-- The vertical velocity. -/
def rise (s : ExtSimplex l) (v : ℝ) : ℝ :=
  A.velocity s v (Fin.last k)

/-- The velocity has these two parts. -/
theorem snoc_dir_rise (s : ExtSimplex l) (v : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) (A.dir s v) (A.rise s v) = A.velocity s v := by
  funext i
  cases i using Fin.lastCases <;> simp [dir, rise]

/-- The vertical velocity is the derivative of the height. -/
theorem deriv_height {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    deriv (A.height s) v = A.rise s v :=
  (A.hasDerivAt_path hv (Fin.last k)).deriv

/-- The horizontal velocities of one curve have one length. -/
theorem dir_dotProduct_self {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    A.dir s v ⬝ᵥ A.dir s v = A.dir s 0 ⬝ᵥ A.dir s 0 := by
  have h := A.speed s v hv
  simp only [(A.hasDerivAt_path hv _).deriv,
    (A.hasDerivAt_path (show (0 : ℝ) ∈ A.times s from A.zero_mem s) _).deriv] at h
  simpa only [dotProduct, dir, ← pow_two] using h

end PairArc

/-- **Pair arcs of unit horizontal speed in a cell, with a sign, turns and marks.** -/
structure PairData (kk : Fin (k + 1) → ℕ) (c : ∀ i, Fin (kk i)) (l : ℕ) where
  /-- The intervals. -/
  I : ∀ i, IntSimplex (kk i) l
  /-- The arc. -/
  arc : PairArc k l
  /-- The arc stays over the cell in the first directions. -/
  cell : ∀ (s : ExtSimplex l), ∀ v ∈ arc.times s, ∀ i : Fin k,
    arc.path (v, s.1) i.castSucc ∈
      Ioo ((I i.castSucc).b (c i.castSucc).castSucc s) ((I i.castSucc).a (c i.castSucc).succ s)
  /-- The height is a pair profile in the gap of the last direction. -/
  profile : ∀ s : ExtSimplex l, IsPairProfile (arc.times s) ((I (Fin.last k)).a 0 s)
    ((I (Fin.last k)).b (c (Fin.last k)).castSucc s)
    ((I (Fin.last k)).a (c (Fin.last k)).succ s)
    ((I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s) (arc.height s)
  /-- The horizontal speed is one. -/
  unit : ∀ s : ExtSimplex l, arc.dir s 0 ⬝ᵥ arc.dir s 0 = 1
  /-- The sign of the framing against the arc. -/
  up : Bool
  /-- The turns along the arc. -/
  turn : ℝ × ExtSimplex l × unitInterval → Fin (k + 1) → ℝ
  /-- They are continuous. -/
  continuousOn_turn : ContinuousOn turn {q | q.1 ∈ arc.times q.2.1}
  /-- They do not vanish. -/
  turn_ne_zero : ∀ q, q.1 ∈ arc.times q.2.1 → turn q ≠ 0
  /-- They start at the signed horizontal velocities. -/
  turn_zero : ∀ (s : ExtSimplex l), ∀ v ∈ arc.times s,
    turn (v, s, 0) = orientation up • Fin.snoc (α := fun _ ↦ ℝ) (arc.dir s v) 0
  /-- They end at the upward vector. -/
  turn_one : ∀ (s : ExtSimplex l), ∀ v ∈ arc.times s, turn (v, s, 1) = Pi.single (Fin.last k) 1
  /-- The marks along the arc. -/
  mark : ℝ × ExtSimplex l → Fin (k + 1) → ℝ
  /-- They are continuous. -/
  continuousOn_mark : ContinuousOn mark {p | p.1 ∈ arc.times p.2}
  /-- They are positive on the velocities. -/
  mark_pos : ∀ (s : ExtSimplex l), ∀ v ∈ arc.times s, 0 < mark (v, s) ⬝ᵥ arc.velocity s v

namespace PairData

variable (D : PairData kk c l)

/-- The horizontal velocities are unit vectors. -/
theorem dir_unit {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.arc.times s) :
    D.arc.dir s v ⬝ᵥ D.arc.dir s v = 1 :=
  (D.arc.dir_dotProduct_self hv).trans (D.unit s)

/-- The times at which the arc is in the boxes. -/
def boxedTimes (s : ExtSimplex l) : Set ℝ :=
  {v | v ∈ D.arc.times s ∧ (D.arc.path (v, s.1), s) ∈ boxFamily D.I}

/-- They form an open set. -/
theorem isOpen_boxedTimes (s : ExtSimplex l) : IsOpen (D.boxedTimes s) :=
  (D.arc.contDiffOn_slice s).continuousOn.isOpen_inter_preimage (D.arc.isOpen_times s)
    (((isOpen_boxes D.I).preimage (Continuous.prodMk_left s)))

/-- A curve is in the boxes exactly while its height is between the outer levels. -/
theorem mem_boxedTimes_iff {s : ExtSimplex l} {v : ℝ} :
    v ∈ D.boxedTimes s ↔ v ∈ D.arc.times s ∧
      (D.I (Fin.last k)).a 0 s < D.arc.height s v ∧
        D.arc.height s v < (D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s := by
  refine ⟨fun h ↦ ⟨h.1, h.2 (Fin.last k)⟩, fun h ↦ ⟨h.1, fun i ↦ ?_⟩⟩
  cases i using Fin.lastCases with
  | last => exact h.2
  | cast i =>
    exact ⟨(((D.I i.castSucc).a_mono 0 _ (Fin.zero_le _) s).trans_lt
      ((D.I i.castSucc).lt _ s)).trans (D.cell s v h.1 i).1,
      (D.cell s v h.1 i).2.trans (((D.I i.castSucc).lt _ s).trans_le
        ((D.I i.castSucc).b_mono _ _ (Fin.le_last _) s))⟩

/-- The bottom level is below the gap. -/
theorem bot_lt (s : ExtSimplex l) :
    (D.I (Fin.last k)).a 0 s < (D.I (Fin.last k)).b (c (Fin.last k)).castSucc s :=
  ((D.I _).a_mono 0 _ (Fin.zero_le _) s).trans_lt ((D.I _).lt _ s)

/-- The top level is above the gap. -/
theorem lt_top (s : ExtSimplex l) :
    (D.I (Fin.last k)).a (c (Fin.last k)).succ s <
      (D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s :=
  ((D.I _).lt _ s).trans_le ((D.I _).b_mono _ _ (Fin.le_last _) s)

/-- The least slope is taken in the boxes. -/
theorem zero_mem_boxedTimes (s : ExtSimplex l) : (0 : ℝ) ∈ D.boxedTimes s := by
  have h0 : (0 : ℝ) ∈ D.arc.times s := D.arc.zero_mem s
  exact D.mem_boxedTimes_iff.2 ⟨h0, (D.bot_lt s).trans ((D.profile s).above 0 h0 le_rfl),
    ((D.profile s).below 0 h0 le_rfl).trans (D.lt_top s)⟩

/-- The parameters of the curves framed forwards. -/
def framedDomain : Set (ℝ × (Fin (l + 1) → ℝ)) :=
  {q | (orientation D.up * q.1, q.2) ∈ D.arc.domain}

/-- The framed curves are proper over compact parts of the boxes. -/
theorem isCompact_over {Q : Set ((Fin (k + 1) → ℝ) × ExtSimplex l)} (hQ : Q ⊆ boxFamily D.I)
    (hQc : IsCompact Q) :
    IsCompact {p : ℝ × ExtSimplex l | p.1 ∈ D.arc.times p.2 ∧
      ((D.arc.path (p.1, p.2.1), p.2) : _ × _) ∈ Q} := by
  set P := {p : ℝ × ExtSimplex l | p.1 ∈ D.arc.times p.2 ∧
    ((D.arc.path (p.1, p.2.1), p.2) : _ × _) ∈ Q}
  have hval : Continuous fun p : ℝ × ExtSimplex l ↦ ((p.1, p.2.1) : ℝ × (Fin (l + 1) → ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hdom : IsOpen {p : ℝ × ExtSimplex l | p.1 ∈ D.arc.times p.2} :=
    D.arc.isOpen_domain.preimage hval
  have hh : ContinuousOn (fun p : ℝ × ExtSimplex l ↦ D.arc.path (p.1, p.2.1))
      {p | p.1 ∈ D.arc.times p.2} :=
    D.arc.smooth.continuousOn.comp hval.continuousOn fun p hp ↦ hp
  -- near a time past an end the curves are outside `Q`
  have hout : ∀ p ∈ closure P, p.1 ∈ D.arc.times p.2 := by
    intro ⟨v, s⟩ hp
    by_contra hv
    simp only at hv
    let L := fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦
      min (q.1 (Fin.last k) - (D.I (Fin.last k)).a 0 q.2)
        ((D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) q.2 - q.1 (Fin.last k))
    obtain ⟨δ, hδ, hQδ⟩ := hQc.exists_forall_le' (f := L)
      ((((continuous_apply _).comp continuous_fst).sub (((D.I _).continuous_a _).comp
        continuous_snd)).min ((((D.I _).continuous_b _).comp continuous_snd).sub
          ((continuous_apply _).comp continuous_fst))).continuousOn
      (a := 0) fun q hq ↦ lt_min (sub_pos.2 (hQ hq _).1) (sub_pos.2 (hQ hq _).2)
    have h0 : (0 : ℝ) ∈ D.arc.times s := D.arc.zero_mem s
    have hc := D.arc.ordConnected s
    rcases lt_trichotomy v 0 with hneg | rfl | hpos
    · obtain ⟨a, ha, hlt⟩ := (D.profile s).exit_bot
        (min ((D.I (Fin.last k)).b (c (Fin.last k)).castSucc s) ((D.I (Fin.last k)).a 0 s + δ))
        (lt_min (D.bot_lt s) (lt_add_of_pos_right _ hδ))
      have hva : v < a := lt_of_not_ge fun h ↦ hv (hc.out ha h0 ⟨h, hneg.le⟩)
      obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (hlt a ha le_rfl)
      have hnear : ∀ᶠ p in 𝓝 (v, s), a ∈ D.arc.times p.2 ∧ p.1 < a ∧
          D.arc.path (a, p.2.1) (Fin.last k) < (D.I (Fin.last k)).b (c (Fin.last k)).castSucc p.2 ∧
          D.arc.path (a, p.2.1) (Fin.last k) < (D.I (Fin.last k)).a 0 p.2 + δ := by
        have ht : Tendsto (fun p : ℝ × ExtSimplex l ↦ ((a, p.2) : ℝ × ExtSimplex l)) (𝓝 (v, s))
            (𝓝 (a, s)) := (continuous_const.prodMk continuous_snd).tendsto _
        have ha' := ht.eventually (hdom.mem_nhds (show a ∈ D.arc.times s from ha))
        have hpath : ContinuousAt (fun p : ℝ × ExtSimplex l ↦ D.arc.path (a, p.2.1) (Fin.last k))
            (v, s) := ((continuous_apply (Fin.last k)).continuousAt.comp
              (hh.continuousAt (hdom.mem_nhds ha))).tendsto.comp ht
        exact ha'.and (((continuous_fst.tendsto (v, s)).eventually_lt_const hva).and
          ((hpath.eventually_lt (((D.I _).continuous_b _).comp continuous_snd).continuousAt h₁).and
            (hpath.eventually_lt ((((D.I _).continuous_a _).comp continuous_snd).add
              continuous_const).continuousAt h₂)))
      obtain ⟨p, ⟨hpa, hlt', h₁', h₂'⟩, hp₁, hpQ⟩ :=
        mem_closure_iff_nhds.1 hp _ hnear
      have := ((D.profile p.2).lt_iff_lt_of_le (D.arc.isOpen_times p.2) (D.arc.ordConnected p.2)
        (D.arc.zero_mem p.2) hpa h₁'.le hp₁).2 hlt'
      have hle : δ ≤ D.arc.height p.2 p.1 - (D.I (Fin.last k)).a 0 p.2 :=
        (hQδ _ hpQ).trans (min_le_left _ _)
      simp only [PairArc.height] at this hle
      linarith
    · exact hv h0
    · obtain ⟨b, hb, hlt⟩ := (D.profile s).exit_top
        (max ((D.I (Fin.last k)).a (c (Fin.last k)).succ s)
          ((D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s - δ))
        (max_lt (D.lt_top s) (sub_lt_self _ hδ))
      have hvb : b < v := lt_of_not_ge fun h ↦ hv (hc.out h0 hb ⟨hpos.le, h⟩)
      obtain ⟨h₁, h₂⟩ := max_lt_iff.1 (hlt b hb le_rfl)
      have hnear : ∀ᶠ p in 𝓝 (v, s), b ∈ D.arc.times p.2 ∧ b < p.1 ∧
          (D.I (Fin.last k)).a (c (Fin.last k)).succ p.2 < D.arc.path (b, p.2.1) (Fin.last k) ∧
          (D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) p.2 - δ <
            D.arc.path (b, p.2.1) (Fin.last k) := by
        have ht : Tendsto (fun p : ℝ × ExtSimplex l ↦ ((b, p.2) : ℝ × ExtSimplex l)) (𝓝 (v, s))
            (𝓝 (b, s)) := (continuous_const.prodMk continuous_snd).tendsto _
        have hb' := ht.eventually (hdom.mem_nhds (show b ∈ D.arc.times s from hb))
        have hpath : ContinuousAt (fun p : ℝ × ExtSimplex l ↦ D.arc.path (b, p.2.1) (Fin.last k))
            (v, s) := ((continuous_apply (Fin.last k)).continuousAt.comp
              (hh.continuousAt (hdom.mem_nhds hb))).tendsto.comp ht
        exact hb'.and (((continuous_fst.tendsto (v, s)).eventually_const_lt hvb).and
          (((((D.I _).continuous_a _).comp continuous_snd).continuousAt.eventually_lt hpath h₁).and
            (((((D.I _).continuous_b _).comp continuous_snd).sub
              continuous_const).continuousAt.eventually_lt hpath h₂)))
      obtain ⟨p, ⟨hpb, hlt', h₁', h₂'⟩, hp₁, hpQ⟩ :=
        mem_closure_iff_nhds.1 hp _ hnear
      have := ((D.profile p.2).lt_iff_lt_of_ge (D.arc.isOpen_times p.2) (D.arc.ordConnected p.2)
        (D.arc.zero_mem p.2) hpb h₁'.le hp₁).2 hlt'
      have hle : δ ≤ (D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) p.2 -
          D.arc.height p.2 p.1 := (hQδ _ hpQ).trans (min_le_right _ _)
      simp only [PairArc.height] at this hle
      linarith
  have hclosed : IsClosed P := isClosed_of_closure_subset fun p hp ↦ by
    refine ⟨hout p hp, ?_⟩
    have hc := (hh.continuousAt (hdom.mem_nhds (hout p hp))).prodMk
      (continuous_snd.continuousAt (x := p))
    have := mem_closure_image hc hp
    exact hQc.isClosed.closure_subset (closure_mono (by rintro _ ⟨p', hp', rfl⟩; exact hp'.2) this)
  have hB : Bornology.IsBounded (Prod.fst '' P) := by
    refine (hQc.image continuous_snd).induction_on
      (p := fun S ↦ Bornology.IsBounded (Prod.fst '' (P ∩ Prod.snd ⁻¹' S))) (by simp)
      (fun S S' hS h ↦ h.subset (image_mono (inter_subset_inter_right _ (preimage_mono hS))))
      (fun S S' h h' ↦ by
        rw [preimage_union, inter_union_distrib_left, image_union]
        exact h.union h') (fun s _ ↦ ?_) |>.subset ?_
    · obtain ⟨R, hR⟩ := D.arc.bounded s
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hR,
        (Metric.isBounded_closedBall (x := 0) (r := R)).subset ?_⟩
      rintro _ ⟨p, ⟨hp, hs⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hs p.1 hp.1
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp, _, hp.2, rfl⟩, rfl⟩
  refine (hB.isCompact_closure.prod (hQc.image continuous_snd)).of_isClosed_subset hclosed ?_
  exact fun p hp ↦ ⟨subset_closure ⟨p, hp, rfl⟩, _, hp.2, rfl⟩

/-- The framed curves. -/
def openCurve : OpenCurve D.I where
  dom := D.framedDomain
  isOpen_dom := D.arc.isOpen_domain.preimage
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  path q := D.arc.path (orientation D.up * q.1, q.2)
  smooth_path := D.arc.smooth.comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h ↦ h
  injective s v w hv hw e := mul_left_cancel₀ (orientation_ne_zero D.up)
    (D.arc.injOn_path s hv hw e)
  proper Q hQ hQc := by
    have hc : Continuous fun p : ℝ × ExtSimplex l ↦ (orientation D.up * p.1, p.2) := by fun_prop
    convert (D.isCompact_over hQ hQc).image hc using 1
    ext p
    refine ⟨fun h ↦ ⟨(orientation D.up * p.1, p.2), h, by simp⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    simpa [framedDomain, PairArc.times] using hq
  line q := shear (D.arc.dir q.2.1 (orientation D.up * q.1))
    (D.arc.rise q.2.1 (orientation D.up * q.1)) q.2.2
    (D.turn (orientation D.up * q.1, q.2))
  continuousOn_line := by
    have hc : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦
        ((orientation D.up * q.1, q.2.1) : ℝ × ExtSimplex l) :=
      (continuous_const.mul continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    have hv : ContinuousOn (fun q : ℝ × ExtSimplex l × unitInterval ↦
        D.arc.velocity q.2.1 (orientation D.up * q.1)) {q | (q.1, q.2.1.1) ∈ D.framedDomain} :=
      D.arc.continuousOn_velocity.comp hc.continuousOn fun q hq ↦ hq
    refine continuousOn_shear (continuousOn_pi.2 fun i ↦ continuousOn_pi.1 hv i.castSucc)
      (continuousOn_pi.1 hv (Fin.last k))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousOn
      (D.continuousOn_turn.comp ((continuous_const.mul continuous_fst).prodMk
        continuous_snd).continuousOn fun q hq ↦ hq)
  line_ne_zero q hq := shear_ne_zero _ _ _ (D.turn_ne_zero _ hq)
  line_zero v s hv := by
    simp only [D.turn_zero s _ hv, shear_smul, Icc.coe_zero, shear_snoc _ _ (D.dir_unit hv),
      PairArc.snoc_dir_rise]
    have hP := ((D.arc.smooth.contDiffAt (D.arc.isOpen_domain.mem_nhds hv)).differentiableAt
      (by simp)).hasFDerivAt
    have hm : HasFDerivAt (fun q : ℝ × (Fin (l + 1) → ℝ) ↦ (orientation D.up * q.1, q.2))
        ((orientation D.up • ContinuousLinearMap.fst ℝ ℝ (Fin (l + 1) → ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ (Fin (l + 1) → ℝ))) (v, s.1) :=
      (hasFDerivAt_fst.const_mul _).prodMk hasFDerivAt_snd
    rw [HasFDerivAt.fderiv (f := fun q ↦ D.arc.path (orientation D.up * q.1, q.2))
      (hP.comp (v, s.1) hm), D.arc.velocity_eq_fderiv hv, ← map_smul]
    simp
  line_one v s hv := by simp [D.turn_one s _ hv]

/-- The curves are placed. -/
theorem isPlaced_openCurve : D.openCurve.IsPlaced where
  avoid v s hv _ i j hle := by
    obtain ⟨h₁, h₂⟩ := D.cell s _ hv i
    refine ((D.I i.castSucc).b_mono j (c i.castSucc).castSucc ?_ s).trans_lt h₁
    by_contra hj
    have hj' : (c i.castSucc).succ ≤ j := by
      rw [Fin.le_def]
      rw [not_le, Fin.lt_def] at hj
      simp only [Fin.val_castSucc, Fin.val_succ] at hj ⊢
      omega
    exact absurd ((((D.I i.castSucc).a_mono _ _ hj' s).trans hle)) (not_le.2 h₂)
  transverse v s hv _ j h h' := by
    have hv' : orientation D.up * v ∈ D.arc.times s := hv
    have hvel : D.openCurve.velocity (v, s.1) (Fin.last k) =
        orientation D.up * D.arc.rise s (orientation D.up * v) := by
      rw [OpenCurve.velocity, ← D.openCurve.line_zero v s hv]
      simp only [openCurve, D.turn_zero s _ hv', shear_smul, Icc.coe_zero,
        shear_snoc _ _ (D.dir_unit hv'), Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
    rw [hvel, ← D.arc.deriv_height hv']
    refine mul_ne_zero (orientation_ne_zero _) (ne_of_gt ?_)
    rcases le_or_gt j (c (Fin.last k)).castSucc with hj | hj
    · exact (D.profile s).deriv_pos_of_le (D.arc.isOpen_times s) (D.arc.ordConnected s)
        (D.arc.zero_mem s) hv' (h'.trans ((D.I _).b_mono _ _ hj s))
    · refine (D.profile s).deriv_pos_of_ge (D.arc.isOpen_times s) (D.arc.ordConnected s)
        (D.arc.zero_mem s) hv' (((D.I _).a_mono _ _ ?_ s).trans h)
      rw [Fin.le_def]
      rw [Fin.lt_def] at hj
      simp only [Fin.val_castSucc, Fin.val_succ] at hj ⊢
      omega

/-- The points of the family lie on the arc. -/
theorem mem_carrier_iff (x : Total 0 (k + 1) l) : x ∈ D.openCurve.carrier ↔
    x.2 ∈ boxFamily D.I ∧ ∃ v ∈ D.arc.times x.2.2, D.arc.path (v, x.2.2.1) = x.2.1 := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw, e⟩
    exact ⟨orientation D.up * w, hw, e.symm⟩
  · rintro ⟨v, hv, e⟩
    exact ⟨orientation D.up * v, show (_, _) ∈ D.arc.domain by
      rw [orientation_mul_mul]; exact hv, by simpa [openCurve] using e.symm⟩

/-- The time of the arc at a position. -/
def time (q : (Fin (k + 1) → ℝ) × ExtSimplex l) : ℝ :=
  orientation D.up * D.openCurve.coord q

/-- The time of a point of the arc. -/
theorem time_path {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.arc.times s) :
    D.time (D.arc.path (v, s.1), s) = v := by
  have h : (orientation D.up * v, s.1) ∈ D.openCurve.dom := show (_, _) ∈ D.arc.domain by
    rw [orientation_mul_mul]; exact hv
  have e := D.openCurve.coord_path h
  simp only [openCurve, orientation_mul_mul] at e
  rw [time]
  exact (congrArg (orientation D.up * ·) e).trans (orientation_mul_mul _ _)

/-- **The marked family of curves of the data.** -/
def toMarked : MarkedSimplex kk l where
  toTangSimplex := D.openCurve.tangle D.isPlaced_openCurve
  mark := ⟨fun q ↦ D.mark (D.time (fun i ↦ q.1.1 (Sum.inr i), q.1.2), q.1.2), by
    have h₁ : Continuous fun q : Labels.points D.openCurve.carrier ↦
        ((fun i ↦ q.1.1 (Sum.inr i), q.1.2) : (Fin (k + 1) → ℝ) × ExtSimplex l) := by fun_prop
    refine D.continuousOn_mark.comp_continuous
      ((continuous_const.mul (D.openCurve.continuousOn_coord.comp_continuous h₁ fun q ↦
        ⟨q.2.1, q.2.2⟩)).prodMk (continuous_snd.comp continuous_subtype_val)) fun q ↦ ?_
    exact D.openCurve.lineAt_mem (q := q.1) q.2⟩

/-- **The family has the form of a pair.** -/
theorem isFormOf_toMarked : D.arc.IsFormOf D.toMarked c where
  carrier := D.mem_carrier_iff
  cell := D.cell
  profile := D.profile
  mark s v hv hx := by
    refine (D.mark_pos s v hv).trans_eq (congrArg (· ⬝ᵥ _) ?_)
    change _ = D.mark (D.time (D.arc.path (v, s.1), s), s)
    rw [D.time_path hv]

/-- Two data agree when they have the same intervals and sign and, in the boxes, the same times,
curves and marks and turns of the same directions. -/
structure Agree (D D' : PairData kk c l) : Prop where
  /-- The intervals agree. -/
  I_eq : D.I = D'.I
  /-- The signs agree. -/
  up_eq : D.up = D'.up
  /-- The times in the boxes agree. -/
  times_eq : ∀ s, D.boxedTimes s = D'.boxedTimes s
  /-- The curves agree. -/
  path_eq : ∀ s, ∀ v ∈ D.boxedTimes s, D.arc.path (v, s.1) = D'.arc.path (v, s.1)
  /-- The marks agree. -/
  mark_eq : ∀ s, ∀ v ∈ D.boxedTimes s, D.mark (v, s) = D'.mark (v, s)
  /-- The turns have the same directions. -/
  turn_eq : ∀ s, ∀ v ∈ D.boxedTimes s, ∀ t : unitInterval,
    ∃ a : ℝ, 0 < a ∧ D'.turn (v, s, t) = a • D.turn (v, s, t)

/-- Agreeing data have the same velocities in the boxes. -/
theorem Agree.velocity_eq {D D' : PairData kk c l} (h : Agree D D') {s : ExtSimplex l} {v : ℝ}
    (hv : v ∈ D.boxedTimes s) : D.arc.velocity s v = D'.arc.velocity s v :=
  (eventuallyEq_of_mem ((D.isOpen_boxedTimes s).mem_nhds hv) (h.path_eq s)).deriv_eq

/-- **Agreeing data give one family.** -/
theorem Agree.toMarked_eq {D D' : PairData kk c l} (h : Agree D D') :
    D.toMarked = D'.toMarked := by
  obtain ⟨I, A, h₁, h₂, h₃, b, T, h₄, h₅, h₆, h₇, μ, h₈, h₉⟩ := D
  obtain ⟨I', A', g₁, g₂, g₃, b', T', g₄, g₅, g₆, g₇, μ', g₈, g₉⟩ := D'
  obtain rfl : I = I' := h.I_eq
  obtain rfl : b = b' := h.up_eq
  set D : PairData kk c l := ⟨I, A, h₁, h₂, h₃, b, T, h₄, h₅, h₆, h₇, μ, h₈, h₉⟩
  set D' : PairData kk c l := ⟨I, A', g₁, g₂, g₃, b, T', g₄, g₅, g₆, g₇, μ', g₈, g₉⟩
  have hM : D.openCurve.carrier = D'.openCurve.carrier := Set.ext fun x ↦ by
    rw [D.mem_carrier_iff, D'.mem_carrier_iff]
    refine and_congr_right fun hbox ↦ ⟨?_, ?_⟩
    · rintro ⟨v, hv, e⟩
      have hv' : v ∈ D.boxedTimes x.2.2 := ⟨hv, e.symm ▸ hbox⟩
      exact ⟨v, ((h.times_eq _).subset hv').1, (h.path_eq _ v hv').symm.trans e⟩
    · rintro ⟨v, hv, e⟩
      have hv' : v ∈ D.boxedTimes x.2.2 := (h.times_eq _).superset ⟨hv, e.symm ▸ hbox⟩
      exact ⟨v, hv'.1, (h.path_eq _ v hv').trans e⟩
  have htime : ∀ x ∈ D.openCurve.carrier,
      D.time x.2 ∈ D.boxedTimes x.2.2 ∧ D.time x.2 = D'.time x.2 := fun x hx ↦ by
    obtain ⟨hbox, v, hv, e⟩ := (D.mem_carrier_iff x).1 hx
    have hq : ((D.arc.path (v, x.2.2.1), x.2.2) : _ × _) = x.2 := Prod.ext e rfl
    have ht : D.time x.2 = v := by rw [← hq]; exact D.time_path hv
    have hv' : v ∈ D.boxedTimes x.2.2 := ⟨hv, e.symm ▸ hbox⟩
    refine ⟨ht ▸ hv', ht.trans ?_⟩
    rw [← hq, h.path_eq _ v hv']
    exact (D'.time_path ((h.times_eq _).subset hv').1).symm
  refine MarkedSimplex.ext_mark (D.openCurve.tangle_congr D.isPlaced_openCurve D'.openCurve
    D'.isPlaced_openCurve hM fun x hx t ↦ ?_) fun q hq hq' ↦ ?_
  · obtain ⟨hv, he⟩ := htime x hx
    have hd : D.arc.velocity x.2.2 (D.time x.2) = D'.arc.velocity x.2.2 (D.time x.2) :=
      h.velocity_eq hv
    obtain ⟨a, ha, hT⟩ := h.turn_eq _ _ hv t
    change (ℝ ∙ shear (D.arc.dir x.2.2 (D.time x.2)) (D.arc.rise x.2.2 (D.time x.2)) t
        (D.turn (D.time x.2, x.2.2, t))) =
      ℝ ∙ shear (D'.arc.dir x.2.2 (D'.time x.2)) (D'.arc.rise x.2.2 (D'.time x.2)) t
        (D'.turn (D'.time x.2, x.2.2, t))
    rw [← he, hT, shear_smul, Submodule.span_singleton_smul_eq (Ne.isUnit ha.ne'),
      show D'.arc.dir x.2.2 (D.time x.2) = D.arc.dir x.2.2 (D.time x.2) from
        funext fun i ↦ (congrFun hd i.castSucc).symm,
      show D'.arc.rise x.2.2 (D.time x.2) = D.arc.rise x.2.2 (D.time x.2) from
        (congrFun hd (Fin.last k)).symm]
  · obtain ⟨hv, he⟩ := htime (fun i ↦ q.1 (Sum.inl i), fun i ↦ q.1 (Sum.inr i), q.2) hq
    change D.mark (D.time _, q.2) = D'.mark (D'.time _, q.2)
    rw [← he]
    exact h.mark_eq _ _ hv

end PairData

end TangleGeneral.Generation

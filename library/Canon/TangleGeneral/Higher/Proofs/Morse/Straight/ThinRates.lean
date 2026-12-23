import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinSaddle
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinStaged

/-!
# Rates at which every stage of straightening a saddle is thin

About the centre of a saddle in given intervals the room is the least gap, cut at one, and the
reach the total of the lengths.  A rate of the rows, then one of the window, is allowed when it is
a margin of the saddle functions at every frozen stage and small against the room.  Such rates
form open sets, with a rate allow the smaller ones, exist at every parameter, and squeezed by them
the intervals are small for all stages.

## Main definitions

* `TangleGeneral.Higher.saddleRoom`, `saddleReach`: the room and the reach.
* `TangleGeneral.Higher.SaddleGraph.IsThinRows`, `IsThinRate`: the rates.

## Main results

* `TangleGeneral.Higher.SaddleGraph.isOpen_setOf_isThinRows`, `isOpen_setOf_isThinRate`.
* `TangleGeneral.Higher.SaddleGraph.exists_isThinRows`, `exists_isThinRate`.
* `TangleGeneral.Higher.SaddleGraph.IsThinRate.isThinStage`: **they make every stage thin.**
-/

open Set Filter Function Metric HigherBord
open scoped Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Sizes

variable {d l m : ℕ} {K : Fin (d + 1) → ℕ}

/-- **The room** at a moving point: its least gap, at most one. -/
def saddleRoom (I : ∀ i, IntSimplex (K i) l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (s : ExtSimplex l) : ℝ :=
  min 1 (Finset.univ.inf' Finset.univ_nonempty (rowGap I c s))

/-- **The reach** of intervals: the total of their lengths. -/
def saddleReach (I : ∀ i, IntSimplex (K i) l) (s : ExtSimplex l) : ℝ :=
  ∑ i, ((I i).b (Fin.last _) s - (I i).a 0 s)

variable {I : ∀ i, IntSimplex (K i) l} {c : ExtSimplex l → Fin (d + 1) → ℝ}

/-- The room is at most each gap. -/
theorem saddleRoom_le (s : ExtSimplex l) (i : Fin (d + 1)) :
    saddleRoom I c s ≤ rowGap I c s i :=
  (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- The room is positive at points off the intervals. -/
theorem saddleRoom_pos {s : ExtSimplex l}
    (h : ∀ i a, ¬ ((I i).a a s ≤ c s i ∧ c s i ≤ (I i).b a s)) : 0 < saddleRoom I c s :=
  lt_min one_pos ((Finset.lt_inf'_iff _).2 fun i _ ↦ rowGap_pos I c (h i))

/-- It moves continuously. -/
theorem continuous_saddleRoom (hc : Continuous c) : Continuous (saddleRoom I c) :=
  continuous_const.min (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    (continuous_apply i).comp (continuous_rowGap I c hc))

/-- An interval runs from below to above. -/
theorem intSimplex_first_lt_last (i : Fin (d + 1)) (s : ExtSimplex l) :
    (I i).a 0 s < (I i).b (Fin.last _) s :=
  ((I i).lt 0 s).trans_le ((I i).b_mono _ _ (Fin.zero_le _) s)

/-- The reach is at least each length. -/
theorem length_le_saddleReach (s : ExtSimplex l) (i : Fin (d + 1)) :
    (I i).b (Fin.last _) s - (I i).a 0 s ≤ saddleReach I s :=
  Finset.single_le_sum (f := fun i ↦ (I i).b (Fin.last _) s - (I i).a 0 s)
    (fun i _ ↦ (sub_pos.2 (intSimplex_first_lt_last i s)).le) (Finset.mem_univ i)

/-- It is positive. -/
theorem saddleReach_pos (s : ExtSimplex l) : 0 < saddleReach I s :=
  Finset.sum_pos (fun i _ ↦ sub_pos.2 (intSimplex_first_lt_last i s)) Finset.univ_nonempty

/-- It moves continuously. -/
theorem continuous_saddleReach : Continuous (saddleReach I) :=
  continuous_finsetSum _ fun i _ ↦ ((I i).continuous_b _).sub ((I i).continuous_a _)

end Sizes

/-- What small positive numbers satisfy at each of compactly many points, openly, they satisfy
at all of them at once. -/
theorem eventually_nhdsGT_forall_of_open {W : Type*} [TopologicalSpace W] [CompactSpace W]
    {U : Set (W × ℝ)} (hU : IsOpen U)
    (hmono : ∀ w a a', (w, a) ∈ U → 0 < a' → a' ≤ a → (w, a') ∈ U)
    (hex : ∀ w, ∃ a, 0 < a ∧ (w, a) ∈ U) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ w, (w, a) ∈ U := by
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ w ∈ (univ : Set W), (w, a) ∈ U := by
    refine isCompact_univ.induction_on
      (p := fun S ↦ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ w ∈ S, (w, a) ∈ U) (Eventually.of_forall fun a ↦ by simp)
      (fun S T hST hT ↦ hT.mono fun a ha w hw ↦ ha w (hST hw))
      (fun S T hS hT ↦ (hS.and hT).mono fun a ha w hw ↦ hw.elim (ha.1 w) (ha.2 w))
      fun w _ ↦ ?_
    obtain ⟨a, ha, haU⟩ := hex w
    refine ⟨{w' | (w', a) ∈ U}, mem_nhdsWithin_of_mem_nhds
      ((hU.preimage (Continuous.prodMk_left a)).mem_nhds haU), ?_⟩
    filter_upwards [Ioc_mem_nhdsGT ha] with a' ha' w' hw'
    exact hmono w' a a' hw' ha'.1 ha'.2
  exact h.mono fun a ha w ↦ ha w (mem_univ w)

namespace SaddleGraph

variable {k n j l m : ℕ} {K : Fin (k + (n + 1)) → ℕ} (Γ : SaddleGraph k n j l)
  (P : Γ.StraightPath) (hj : j ≤ n) (ρ : ExtSimplex l → ℝ) (I : ∀ i, IntSimplex (K i) l)

/-- The moving centres are continuous. -/
theorem continuous_centre : Continuous Γ.centre :=
  continuous_pi fun i ↦ ExtSimplex.IsSmooth.continuous (Γ.smooth_centre i)

/-- The reach of intervals at the parameters of the stages. -/
abbrev stageReach : ExtSimplex l × stagePairs → ℝ := fun z ↦ saddleReach (d := k + n) I z.1

/-- The room of a saddle at the parameters of the stages. -/
abbrev stageRoom : ExtSimplex l × stagePairs → ℝ :=
  fun z ↦ saddleRoom (d := k + n) I Γ.centre z.1

variable {I} in
/-- The reach is positive there. -/
theorem stageReach_pos (z : ExtSimplex l × stagePairs) : 0 < stageReach I z :=
  saddleReach_pos z.1

variable {Γ I} in
/-- So is the room off the intervals. -/
theorem stageRoom_pos
    (hc : ∀ s i a, ¬ ((I i).a a s ≤ Γ.centre s i ∧ Γ.centre s i ≤ (I i).b a s))
    (z : ExtSimplex l × stagePairs) : 0 < stageRoom Γ I z :=
  saddleRoom_pos (hc z.1)

/-- The points of the frozen stages over the ball with their other coordinates in the room. -/
def thinRegion : Set ((ExtSimplex l × stagePairs) × (Fin j → ℝ) × (Fin (n + 1) → ℝ)) :=
  {x | ‖Γ.negLift P hj x.1 x.2.1 + Γ.othersPart hj x.1.1 x.2.2‖ < ρ x.1.1 ∧
    ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
      |Γ.frame x.1.1 (Γ.negLift P hj x.1 x.2.1 + Γ.othersPart hj x.1.1 x.2.2) r.castSucc +
        (Γ.stageSaddle P x.1.2).rest
          (Γ.negLift P hj x.1 x.2.1 + Γ.othersPart hj x.1.1 x.2.2) x.1.1 r.castSucc| <
        saddleRoom (d := k + n) I Γ.centre x.1.1}

/-- **A rate of the rows**: small against the room and a row margin at every frozen stage. -/
def IsThinRows (s : ExtSimplex l) (α : ℝ) : Prop :=
  α ∈ Ioo (0 : ℝ) 1 ∧
    α * saddleReach (d := k + n) I s < 3 * saddleRoom (d := k + n) I Γ.centre s ∧
    ∀ w : stagePairs, IsRowMargin (Γ.saddleFun P hj) (fun _ ↦ 0) (Γ.thinRegion P hj ρ I)
      (stageReach I) (stageReach I) (s, w) α

/-- **A rate of the window after one of the rows**: small against the room and a window margin at
every frozen stage. -/
def IsThinRate (s : ExtSimplex l) (α β : ℝ) : Prop :=
  (α ∈ Ioo (0 : ℝ) 1 ∧
    α * saddleReach (d := k + n) I s < 3 * saddleRoom (d := k + n) I Γ.centre s) ∧
  β ∈ Ioo (0 : ℝ) 1 ∧
    β * saddleReach (d := k + n) I s < 3 * (α * saddleRoom (d := k + n) I Γ.centre s) ^ 2 ∧
    ∀ w : stagePairs, IsWindowMargin (Γ.saddleFun P hj) (fun _ ↦ 0) (Γ.thinRegion P hj ρ I)
      (stageReach I) (stageRoom Γ I)
      (-stageReach I) (stageReach I)
      (s, w) α β

variable {Γ P hj ρ I} {s : ExtSimplex l} {α α' β β' : ℝ}

/-- The saddle functions vanish at the centre. -/
theorem saddleFun_zero (z : ExtSimplex l × stagePairs) : Γ.saddleFun P hj (z, 0) = 0 := by
  simp [saddleFun, height_zero, sqLength]

/-- **With a rate of the rows the smaller ones are allowed.** -/
theorem IsThinRows.mono (h : Γ.IsThinRows P hj ρ I s α) (h₀ : 0 < α') (hle : α' ≤ α) :
    Γ.IsThinRows P hj ρ I s α' := by
  have hL := saddleReach_pos (d := k + n) (I := I) s
  exact ⟨⟨h₀, hle.trans_lt h.1.2⟩, (mul_le_mul_of_nonneg_right hle hL.le).trans_lt h.2.1, fun w ↦
    ⟨⟨h₀, hle.trans_lt h.1.2⟩, (h.2.2 w).2.mono hle hL.le le_rfl
      (by simpa only [saddleFun_zero] using hL.le)⟩⟩

/-- The allowed rates of the rows form an interval. -/
theorem ordConnected_setOf_isThinRows : OrdConnected {α | Γ.IsThinRows P hj ρ I s α} :=
  ⟨fun _ hx _ hy _ hz ↦ IsThinRows.mono hy (hx.1.1.trans_le hz.1) hz.2⟩

/-- **With a rate of the window the smaller ones are allowed.** -/
theorem IsThinRate.mono (h : Γ.IsThinRate P hj ρ I s α β) (h₀ : 0 < β') (hle : β' ≤ β) :
    Γ.IsThinRate P hj ρ I s α β' := by
  have hL := saddleReach_pos (d := k + n) (I := I) s
  refine ⟨h.1, ⟨h₀, hle.trans_lt h.2.1.2⟩,
    (mul_le_mul_of_nonneg_right hle hL.le).trans_lt h.2.2.1, fun w ↦ ⟨⟨h₀, hle.trans_lt h.2.1.2⟩,
      (h.2.2.2 w).2.1.mono le_rfl hL.le hle (by simpa only [saddleFun_zero] using hL.le),
      fun p hp ↦ ((h.2.2.2 w).2.2 p hp).trans_le ((add_le_add_iff_left _).2
        (mul_le_mul_of_nonpos_right hle (by simp [saddleFun_zero, hL.le])))⟩⟩

/-- The allowed rates of the window form an interval. -/
theorem ordConnected_setOf_isThinRate : OrdConnected {β | Γ.IsThinRate P hj ρ I s α β} :=
  ⟨fun _ hx _ hy _ hz ↦ IsThinRate.mono hy (hx.2.1.1.trans_le hz.1) hz.2⟩

section Open

variable (hρ : Continuous ρ)
  (hc : ∀ s i a, ¬ ((I i).a a s ≤ Γ.centre s i ∧ Γ.centre s i ≤ (I i).b a s))
include hρ

/-- The region is open. -/
theorem isOpen_thinRegion : IsOpen (Γ.thinRegion P hj ρ I) := by
  let X := (ExtSimplex l × stagePairs) × (Fin j → ℝ) × (Fin (n + 1) → ℝ)
  have hs : Continuous fun x : X ↦ x.1.1 := continuous_fst.comp continuous_fst
  have hw : Continuous fun x : X ↦ x.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hv : Continuous fun x : X ↦
      Γ.negLift P hj x.1 x.2.1 + Γ.othersPart hj x.1.1 x.2.2 :=
    (((Γ.continuous_negLift P hj).comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).add
        (((Γ.continuous_othersPart hj).comp hs).clm_apply (continuous_snd.comp continuous_snd))
  have hrest : Continuous fun x : (Fin (n + 1) → ℝ) × ExtSimplex l ↦ Γ.rest x.1 x.2 :=
    (Γ.contDiff_rest.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).congr fun x ↦ by
        simp only [Function.comp_apply]; rw [toSimplex_val x.2]
  have htilt : Continuous fun x : X ↦ P.tilt x.1.2.1.2 x.1.1 :=
    (P.contDiff_tilt.continuous.comp
      ((continuous_snd.comp hw).prodMk (continuous_subtype_val.comp hs))).congr fun x ↦ by
        simp only [Function.comp_apply]; rw [toSimplex_val x.1.1]
  simp only [thinRegion, ofPred_and, ofPred_forall]
  refine (isOpen_lt hv.norm (hρ.comp hs)).inter (isOpen_iInter_of_finite fun r ↦ ?_)
  refine isOpen_iInter_of_finite fun _ ↦ isOpen_lt (Continuous.abs ?_)
    ((continuous_saddleRoom (d := k + n) Γ.continuous_centre).comp hs)
  simp only [stageSaddle, staged, stagedRest, Pi.add_apply, Pi.smul_apply, lastUnit, smul_eq_mul,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last r), mul_zero, add_zero]
  refine ((continuous_apply _).comp ((Γ.continuous_frame.comp hs).clm_apply hv)).add ?_
  simp only [Progress.frozen, Fin.val_zero, if_true]
  exact ((continuous_const.sub (continuous_fst.comp hw)).mul
    ((continuous_apply _).comp (hrest.comp (hv.prodMk hs)))).add
      ((continuous_fst.comp hw).mul ((continuous_apply _).comp (htilt.clm_apply hv)))

/-- **The rates of the rows form an open set.** -/
theorem isOpen_setOf_isThinRows :
    IsOpen {q : ExtSimplex l × ℝ | Γ.IsThinRows P hj ρ I q.1 q.2} := by
  have hL := continuous_saddleReach (d := k + n) (I := I)
  have hO := (Γ.isSaddleFamily_saddleFun P hj).isOpen_setOf_isRowMargin
    (R := stageReach I) (b := stageReach I)
    (isOpen_thinRegion (Γ := Γ) (P := P) (hj := hj) (I := I) hρ) (hL.comp continuous_fst)
    stageReach_pos
    (hL.comp continuous_fst)
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  have hev := (isCompact_univ (X := stagePairs)).eventually_forall_of_forall_eventually
    (x₀ := q) (P := fun q w ↦ IsRowMargin (Γ.saddleFun P hj) (fun _ ↦ 0) (Γ.thinRegion P hj ρ I)
      (stageReach I) (stageReach I)
      (q.1, w) q.2) fun w _ ↦
        (Continuous.continuousAt (f := fun x : (ExtSimplex l × ℝ) × stagePairs ↦
          ((x.1.1, x.2), x.1.2)) (x := (q, w)) (by fun_prop)).eventually
            (hO.mem_nhds (x := ((q.1, w), q.2)) (hq.2.2 w))
  filter_upwards [hev, continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hq.1),
    (isOpen_lt (continuous_snd.mul (hL.comp continuous_fst))
      (continuous_const.mul ((continuous_saddleRoom (d := k + n) (I := I)
        Γ.continuous_centre).comp continuous_fst))).mem_nhds hq.2.1] with x h₁ h₂ h₃
  exact ⟨h₂, h₃, fun w ↦ h₁ w trivial⟩

include hc

/-- **The rates of the window form an open set.** -/
theorem isOpen_setOf_isThinRate :
    IsOpen {q : ExtSimplex l × ℝ × ℝ | Γ.IsThinRate P hj ρ I q.1 q.2.1 q.2.2} := by
  have hL := continuous_saddleReach (d := k + n) (I := I)
  have hg := continuous_saddleRoom (d := k + n) (I := I) Γ.continuous_centre
  have hO := (Γ.isSaddleFamily_saddleFun P hj).isOpen_setOf_isWindowMargin
    (R := stageReach I)
    (g := stageRoom Γ I)
    (a := -stageReach I) (b := stageReach I)
    (isOpen_thinRegion (Γ := Γ) (P := P) (hj := hj) (I := I) hρ) (hL.comp continuous_fst)
    stageReach_pos
    (hg.comp continuous_fst) (stageRoom_pos hc) (hL.comp continuous_fst).neg
    (hL.comp continuous_fst)
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  have hev := (isCompact_univ (X := stagePairs)).eventually_forall_of_forall_eventually
    (x₀ := q) (P := fun q w ↦ 0 < q.2.1 ∧ IsWindowMargin (Γ.saddleFun P hj) (fun _ ↦ 0)
      (Γ.thinRegion P hj ρ I) (stageReach I)
      (stageRoom Γ I)
      (-stageReach I) (stageReach I)
      (q.1, w) q.2.1 q.2.2) fun w _ ↦
        (Continuous.continuousAt (f := fun x : (ExtSimplex l × ℝ × ℝ) × stagePairs ↦
          ((x.1.1, x.2), x.1.2)) (x := (q, w)) (by fun_prop)).eventually
            (hO.mem_nhds (x := ((q.1, w), q.2)) ⟨hq.1.1.1, hq.2.2.2 w⟩)
  have hα : Continuous fun x : ExtSimplex l × ℝ × ℝ ↦ x.2.1 := continuous_fst.comp continuous_snd
  filter_upwards [hev, hα.continuousAt.eventually (isOpen_Ioo.mem_nhds hq.1.1),
    (continuous_snd.comp continuous_snd).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hq.2.1),
    (isOpen_lt (hα.mul (hL.comp continuous_fst))
      (continuous_const.mul (hg.comp continuous_fst))).mem_nhds hq.1.2,
    (isOpen_lt ((continuous_snd.comp continuous_snd).mul (hL.comp continuous_fst))
      (continuous_const.mul ((hα.mul (hg.comp continuous_fst)).pow 2))).mem_nhds hq.2.2.1]
    with x h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨h₂, h₄⟩, h₃, h₅, fun w ↦ (h₁ w trivial).2⟩

variable (P hj) in
/-- **Each parameter has a rate of the rows.** -/
theorem exists_isThinRows (hρ₀ : ∀ s, 0 < ρ s) (s : ExtSimplex l) :
    ∃ α, Γ.IsThinRows P hj ρ I s α := by
  have hL := saddleReach_pos (d := k + n) (I := I) s
  have hF := Γ.isSaddleFamily_saddleFun P hj
  have hzero : ∀ z, (z, (0 : (Fin j → ℝ) × (Fin (n + 1) → ℝ))) ∈ Γ.thinRegion P hj ρ I :=
    fun z ↦ ⟨by simpa using hρ₀ z.1, fun r _ ↦ by
      simpa [(Γ.stageSaddle P z.2).rest_zero] using saddleRoom_pos (hc z.1)⟩
  have hall := eventually_nhdsGT_forall_of_open
    ((hF.isOpen_setOf_isRowMargin (R := stageReach I)
      (b := stageReach I) (isOpen_thinRegion (Γ := Γ) (P := P) (hj := hj) (I := I) hρ)
      ((continuous_saddleReach (d := k + n)).comp continuous_fst)
      stageReach_pos
      ((continuous_saddleReach (d := k + n)).comp continuous_fst)).preimage
        (f := fun x : stagePairs × ℝ ↦ ((s, x.1), x.2)) (by fun_prop))
    (fun w a a' h h₀ hle ↦ ⟨⟨h₀, hle.trans_lt h.1.2⟩, h.2.mono hle hL.le le_rfl
      (by simpa only [saddleFun_zero] using hL.le)⟩)
    fun w ↦ (hF.exists_isRowMargin (R := stageReach I)
      (b := stageReach I) (isOpen_thinRegion (Γ := Γ) (P := P) (hj := hj) (I := I) hρ)
      stageReach_pos hzero (s, w)).imp fun a ha ↦ ⟨ha.1.1, ha⟩
  have hsmall : ∀ᶠ α : ℝ in 𝓝[>] 0,
      α * saddleReach (d := k + n) I s < 3 * saddleRoom (d := k + n) I Γ.centre s :=
    ((continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds
      (by simpa using saddleRoom_pos (hc s)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨α, ⟨h₁, h₂⟩, h₃⟩ := ((hall.and hsmall).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨α, h₃, h₂, h₁⟩

/-- **Each rate of the rows has one of the window.** -/
theorem exists_isThinRate (h : Γ.IsThinRows P hj ρ I s α) :
    ∃ β, Γ.IsThinRate P hj ρ I s α β := by
  have hL := saddleReach_pos (d := k + n) (I := I) s
  have hF := Γ.isSaddleFamily_saddleFun P hj
  have hL' := continuous_saddleReach (d := k + n) (I := I)
  have hg := continuous_saddleRoom (d := k + n) (I := I) Γ.continuous_centre
  have hall := eventually_nhdsGT_forall_of_open
    ((hF.isOpen_setOf_isWindowMargin (R := stageReach I)
      (g := stageRoom Γ I)
      (a := -stageReach I)
      (b := stageReach I)
      (isOpen_thinRegion (Γ := Γ) (P := P) (hj := hj) (I := I) hρ) (hL'.comp continuous_fst)
      stageReach_pos
      (hg.comp continuous_fst) (stageRoom_pos hc) (hL'.comp continuous_fst).neg
      (hL'.comp continuous_fst)).preimage
        (f := fun x : stagePairs × ℝ ↦ ((s, x.1), α, x.2)) (by fun_prop))
    (fun w a a' ⟨hα, ha, hM, hM'⟩ h₀ hle ↦ ⟨hα, ⟨h₀, hle.trans_lt ha.2⟩,
      hM.mono le_rfl hL.le hle (by simpa only [saddleFun_zero] using hL.le),
      fun p hp ↦ (hM' p hp).trans_le ((add_le_add_iff_left _).2
        (mul_le_mul_of_nonpos_right hle (by simp [saddleFun_zero, hL.le])))⟩)
    fun w ↦ (hF.exists_isWindowMargin (R := stageReach I)
      (g := stageRoom Γ I)
      (a := -stageReach I)
      (isOpen_thinRegion (Γ := Γ) (P := P) (hj := hj) (I := I) hρ) (hL'.comp continuous_fst)
      stageReach_pos
      (hL'.comp continuous_fst) (stageRoom_pos hc) (h.2.2 w)).imp
        fun a ha ↦ ⟨ha.1.1, h.1.1, ha⟩
  have hsmall : ∀ᶠ β : ℝ in 𝓝[>] 0, β * saddleReach (d := k + n) I s <
      3 * (α * saddleRoom (d := k + n) I Γ.centre s) ^ 2 :=
    ((continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds
      (by simpa using pow_pos (mul_pos h.1.1 (saddleRoom_pos (hc s))) 2))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨β, ⟨h₁, h₂⟩, h₃⟩ := ((hall.and hsmall).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨β, ⟨h.1, h.2.1⟩, h₃, h₂, fun w ↦ (h₁ w).2⟩

end Open

/-- The rates of the rows pull back. -/
theorem isThinRows_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) (t : ExtSimplex m) (α : ℝ) :
    (Γ.spatial f).IsThinRows (P.spatial f) hj (ρ ∘ ExtSimplex.map f) (fun i ↦ (I i).spatial f) t
        α ↔ Γ.IsThinRows P hj ρ I (ExtSimplex.map f t) α :=
  Iff.rfl

/-- The rates of the window pull back. -/
theorem isThinRate_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) (t : ExtSimplex m) (α β : ℝ) :
    (Γ.spatial f).IsThinRate (P.spatial f) hj (ρ ∘ ExtSimplex.map f) (fun i ↦ (I i).spatial f) t
        α β ↔ Γ.IsThinRate P hj ρ I (ExtSimplex.map f t) α β :=
  Iff.rfl

/-- **Before the last stage the low points over narrow rows lie over the ball**, with their other
coordinates in the room. -/
theorem IsThinRate.low (h : Γ.IsThinRate P hj ρ I s α β) (ξ : Progress l)
    {v : Fin (n + 1) → ℝ}
    (hrows : ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j →
      |Γ.frame s v r.castSucc| ≤ α * saddleReach (d := k + n) I s)
    (hv : (Γ.staged P ξ).height s v ≤ β * saddleReach (d := k + n) I s) :
    ‖v‖ < ρ s ∧ ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
      |Γ.frame s v r.castSucc + (Γ.staged P ξ).rest v s r.castSucc| <
        saddleRoom (d := k + n) I Γ.centre s := by
  rw [Γ.height_staged_eq_frozen P ξ s] at hv
  rw [Γ.rest_staged_eq_frozen P ξ v s]
  set w := ξ.pairAt s
  have hfix : Γ.othersPart hj s (v - Γ.negLift P hj (s, w) (Γ.rowValues hj s v)) =
      v - Γ.negLift P hj (s, w) (Γ.rowValues hj s v) :=
    Γ.othersPart_of_mem hj ((Γ.rowValues_eq_zero_iff hj s _).1 (by
      rw [map_sub, Γ.rowValues_negLift P hj (s, w), sub_self]))
  have hmem := (Γ.isSaddleFamily_saddleFun P hj).mem_of_le (s := (s, w)) (h.2.2.2 w).2.1
    (p := Γ.rowValues hj s v) (q := v - Γ.negLift P hj (s, w) (Γ.rowValues hj s v))
    (by
      rw [Prod.fst_zero, mem_closedBall_zero_iff,
        pi_norm_le_iff_of_nonneg (mul_nonneg h.1.1.1.le (saddleReach_pos s).le)]
      exact fun i ↦ hrows (rowIndex hj i) (by simp [rowIndex]; omega))
    (by
      rw [Γ.saddleFun_coords P hj (s, w) v, saddleFun_zero]
      simpa using hv)
  simpa only [thinRegion, mem_ofPred_eq, hfix, add_sub_cancel, stageSaddle] using hmem

/-- **Its folds above the lower end have their rows in the room.** -/
theorem IsThinRate.abs_row_lt
    (hc : ∀ i a, ¬ ((I i).a a s ≤ Γ.centre s i ∧ Γ.centre s i ≤ (I i).b a s))
    (h : Γ.IsThinRate P hj ρ I s α β) (ξ : Progress l) {v : Fin (n + 1) → ℝ}
    (hfold : ∀ z ∈ Γ.others s, fderiv ℝ ((Γ.staged P ξ).height s) v z = 0)
    (hv : -(β * saddleReach (d := k + n) I s) ≤ (Γ.staged P ξ).height s v) {r : Fin (k + n)}
    (hr : k + n ≤ (r : ℕ) + j) :
    |Γ.frame s v r.castSucc| < α * saddleRoom (d := k + n) I Γ.centre s := by
  rw [Γ.height_staged_eq_frozen P ξ s] at hfold hv
  set w := ξ.pairAt s
  have hz : Γ.negLift P hj (s, w) (Γ.rowValues hj s v) - v ∈ Γ.others s :=
    (Γ.rowValues_eq_zero_iff hj s _).1 (by
      rw [map_sub, Γ.rowValues_negLift P hj (s, w), sub_self])
  have hlt := (Γ.isSaddleFamily_saddleFun P hj).dist_lt_of_isMin (s := (s, w)) (h.2.2.2 w)
    (mul_pos h.1.1.1 (saddleRoom_pos hc))
    (by
      simp only [saddleFun_zero, Pi.neg_apply, stageReach, Left.neg_nonpos_iff]
      exact (saddleReach_pos s).le)
    (p := Γ.rowValues hj s v) (q := v - Γ.negLift P hj (s, w) (Γ.rowValues hj s v))
    (by
      rw [Γ.saddleFun_coords P hj (s, w) v]
      have := (Γ.stageSaddle P w).height_le_of_critical (s := s) hfold hz
      rw [add_sub_cancel] at this
      simpa [saddleFun, sqLength] using this)
    (by
      rw [Γ.saddleFun_coords P hj (s, w) v, saddleFun_zero]
      simpa using hv)
  obtain ⟨i, rfl⟩ := exists_rowIndex_eq hj hr
  rw [Prod.fst_zero, dist_zero_right] at hlt
  exact (norm_le_pi_norm (Γ.rowValues hj s v) i).trans_lt hlt

/-- **Squeezed by such rates the intervals are small at every stage.** -/
theorem IsThinRate.isThinStage {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    (hσ : IsCentredFamily (d := k + n) σ Γ.centre) (R : SqueezeRates l)
    (h : Γ.IsThinRate P hj ρ σ.I s (R.rows s) (R.last s)) (ξ : Progress l) :
    Γ.IsThinStage P ξ (squeezedTimes (d := k + n) σ.I j Γ.centre hσ.smooth R) (ρ s) s
      (R.rows s * saddleReach (d := k + n) σ.I s) (saddleRoom (d := k + n) σ.I Γ.centre s)
      (R.rows s * saddleRoom (d := k + n) σ.I Γ.centre s)
      (R.last s * saddleReach (d := k + n) σ.I s) where
  box := isThinBox_squeezedTimes (d := k + n) hσ R (saddleRoom_le s) (length_le_saddleReach s)
  pos := ⟨saddleRoom_pos (hσ.notMem_interval s),
    mul_pos h.1.1.1 (saddleRoom_pos (hσ.notMem_interval s))⟩
  rows_narrow := by
    rw [min_eq_right (show saddleRoom (d := k + n) σ.I Γ.centre s ≤ 1 from min_le_left _ _)]
    exact h.1.2.le
  window_narrow := by
    have hm₀ := saddleRoom_pos (hσ.notMem_interval s)
    have hm : saddleRoom (d := k + n) σ.I Γ.centre s ≤ 1 := min_le_left _ _
    have hX := mul_le_of_le_one_left hm₀.le h.1.1.2.le
    rw [min_eq_right hm, min_eq_right (hX.trans hm)]
    exact ⟨h.2.2.1.le.trans
      (by nlinarith [pow_le_pow_left₀ (mul_nonneg h.1.1.1.le hm₀.le) hX 2]), h.2.2.1.le⟩
  low _ _ hrows hv := h.low ξ hrows hv
  fold _ _ hfold hv _ hr := h.abs_row_lt (hσ.notMem_interval s) ξ hfold hv hr

end SaddleGraph

end TangleGeneral.Higher

end

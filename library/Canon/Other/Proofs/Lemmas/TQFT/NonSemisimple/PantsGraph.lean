import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.BallArc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsArcs
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere
import Canon.Other.Proofs.TQFT.NonSemisimple.LineFusion

/-!
# The graph of the round pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_(k+l)`

The square and those arcs of `Canon.RoundPants` that meet marked points as a ribbon graph: three
arcs coloured `V₀`, and, where the degree is not zero, arcs coloured by `σ^(k+l)`, `σ^k` and `σ^l`
that the coupon joins, all framed parallel to the plane. Where an arc is straight along a radius
its field is the distance from the centre times the signed vector of the marked point. The upper
ports of the coupon carry `σ^l`
and `σ^k` in this order, evenly spaced on its side.

## Main definitions

* `Canon.RoundPants.graph r k l`, `Canon.RoundPants.endEquiv r k l`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open SphereCurves (sphere₂)
open DecoratedSurface (gradingSphere gradingPoint coe_gradingPoint)

/-- The length of the field of an arc by that of its velocity. -/
def bandScale : Fin 6 → ℝ → ℝ :=
  ![fun t ↦ 16 / 5 * (4 - t / 2 - 5 / 2 * step t), fun t ↦ 8 / 15 * (1 + 3 * bend t),
    fun t ↦ 16 / 5 * (1 + t / 2 + 5 / 2 * step t),
    fun t ↦ 2 * coreZ 3 t / (3 / 2 - squareHalf), fun t ↦ 2 * coreZ 4 t / (3 / 2 - squareHalf),
    fun t ↦ 2 * coreZ 5 t / (3 / 2 - squareHalf)]

theorem contDiff_bandScale (i : Fin 6) : ContDiff ℝ ∞ (bandScale i) := by
  have := contDiff_step
  have := contDiff_bend
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> simp [bandScale, coreZ] <;> fun_prop

theorem bandScale_pos (i : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < bandScale i t := by
  obtain ⟨hs0, hs1⟩ := step_mem t
  obtain ⟨hb0, -⟩ := bend_mem ht
  obtain ⟨-, -, -, -, h3, -⟩ := core_bounds 0 ht
  obtain ⟨-, -, h5, ⟨h4, -⟩, -⟩ := leg_bounds (δ := 0) ⟨le_rfl, portOffset_pos.le⟩ ht
  have := squareHalf_le
  have := squareHalf_pos
  obtain ⟨h0, h1⟩ := ht
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> simp [bandScale]
  · linarith
  · linarith
  · linarith
  all_goals exact div_pos (by linarith) (by linarith)

/-- The field of an arc in space. -/
def field (δ : ℝ) (i : Fin 6) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  bandScale i t • planeFraming (speed δ i t)

theorem contDiff_field (δ : ℝ) (i : Fin 6) : ContDiff ℝ ∞ (field δ i) :=
  (contDiff_bandScale i).smul (contDiff_framing δ i)

/-- An arc with its field parallel to the plane. -/
def band (δ : ℝ) (i : Fin 6) (t : ℝ) : TangentBundle (collarModel 2) domain.Space :=
  domain.lift (core δ i t) (field δ i t)

variable {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset)

include hδ in
theorem val_band {i : Fin 6} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    domain.val (band δ i t).proj = core δ i t :=
  domain.val_lift_proj (core_mem_region hδ i ht) _

include hδ in
theorem differential_val_band {i : Fin 6} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) domain.val (band δ i t).proj (band δ i t).2 =
      field δ i t :=
  domain.differential_val_lift (core_mem_region hδ i ht) _

include hδ in
theorem differential_val_velocity {i : Fin 6} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) domain.val (band δ i t).proj
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band δ i s).proj) (Icc 0 1) t (1 : ℝ)) =
        speed δ i t :=
  (domain.differential_val_mfderivWithin (contDiff_core δ i).contDiffOn
    (fun _ ↦ core_mem_region hδ i) (uniqueDiffOn_Icc one_pos) ht).trans
    ((hasDerivAt_core δ i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht))

include hδ in
theorem linearIndependent_band {i : Fin 6} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band δ i s).proj) (Icc 0 1)
      t
      (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)), (band δ i t).2] := by
  refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
  have h := congrArg (differential (collarModel 2) (𝓡 3) domain.val (band δ i t).proj) hab
  suffices e : a • speed δ i t + b • field δ i t = 0 by
    rw [field, smul_smul] at e
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (linearIndependent_framing δ i t) a _ e
    exact ⟨ha, (mul_eq_zero.1 hb).resolve_right (bandScale_pos i ht).ne'⟩
  rw [← differential_val_band hδ ht, ← differential_val_velocity hδ ht]
  refine Eq.trans ?_ (h.trans (map_zero _))
  erw [map_add, map_smul, map_smul]

/-- The square in the pants. -/
def coupon (q : ℝ × ℝ) : domain.Space :=
  domain.retract (couponPoint q)

theorem val_coupon (q : ℝ × ℝ) : domain.val (coupon q) = couponPoint q :=
  domain.val_retract (couponPoint_mem_region q)

theorem contMDiff_coupon : ContMDiff 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞ coupon :=
  domain.contMDiffOn_retract.comp_contMDiff contDiff_couponPoint.contMDiff couponPoint_mem_region

theorem differential_val_coupon {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (p : ℝ × ℝ) :
    differential (collarModel 2) (𝓡 3) domain.val (coupon q)
      (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q p) =
        planePoint (-(p.1 / 2)) (-(p.2 / 2)) := by
  have h := mfderiv_comp q ((domain.contMDiff_val (coupon q)).mdifferentiableAt (by simp))
    ((contMDiff_coupon q).mdifferentiableAt (by simp))
  rw [show domain.val ∘ coupon = couponPoint from funext val_coupon, mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h p).symm.trans ?_
  have hd : HasDerivAt (fun s : ℝ ↦ couponPoint (q + s • p))
      (planePoint (-(p.1 / 2)) (-(p.2 / 2))) 0 := by
    have key : ∀ c d a : ℝ, d ∈ Icc (0 : ℝ) 1 →
        HasDerivAt (fun s : ℝ ↦ c - squash (d + s * a - 1 / 2) / 2) (-(a / 2)) 0 := fun c d a hd ↦
          by
      have e : (fun s : ℝ ↦ c - squash (d + s * a - 1 / 2) / 2) =ᶠ[𝓝 0]
          fun s ↦ c - (d + s * a - 1 / 2) / 2 := by
        have ho : IsOpen {s : ℝ | |d + s * a - 1 / 2| < 7 / 10} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds (show |d + 0 * a - 1 / 2| < 7 / 10 by
          rw [abs_lt]; constructor <;> linarith [hd.1, hd.2])] with s hs
        rw [squash_of_abs_le hs.le]
      exact (((((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add d).sub_const (1 / 2)).div_const
        2 |>.const_sub c |>.congr_deriv (by simp)).congr_of_eventuallyEq e
    exact hasDerivAt_planePoint ((key 0 q.1 p.1 ⟨hq.1.1, hq.2.1⟩).congr_of_eventuallyEq
      (.of_forall fun s ↦ (zero_sub _).symm)) (key _ _ _ ⟨hq.1.2, hq.2.2⟩)
  exact ((contDiff_couponPoint.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt p).unique hd

theorem injective_differential_coupon {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    Function.Injective (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q) := by
  intro a b hab
  have h := congrArg (differential (collarModel 2) (𝓡 3) domain.val (coupon q)) hab
  rw [differential_val_coupon hq, differential_val_coupon hq, planePoint_inj] at h
  exact Prod.ext (by linarith [h.1]) (by linarith [h.2])

include hδ in
/-- An end on the coupon has velocity and field along the axes of the square. -/
theorem attached_of_speed {i : Fin 6} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (hproj : core δ i t = couponPoint q) {a e : ℝ}
    (hv : speed δ i t = a • planePoint 0 (-(1 / 2)))
    (hn : planeFraming (speed δ i t) = e • planePoint (-(1 / 2)) 0) :
    (band δ i t).proj = coupon q ∧
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band δ i s).proj) (Icc 0 1) t (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (0, 1) ∧
      ((band δ i t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        (bandScale i t * e) • differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (1, 0) := by
  have hp : (band δ i t).proj = coupon q :=
    domain.val_injective ((val_band hδ ht).trans (hproj.trans (val_coupon q).symm))
  refine ⟨hp, (domain.bijective_differential_val (coupon q)).1 ?_,
    (domain.bijective_differential_val (coupon q)).1 ?_⟩
  · refine Eq.trans ?_ (map_smul (differential (collarModel 2) (𝓡 3) domain.val (coupon q)) a
      (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (0, 1))).symm
    refine ((congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) domain.val z _) hp).symm.trans
      ((differential_val_velocity hδ ht).trans hv)).trans (congrArg (a • ·) ?_)
    rw [differential_val_coupon hq]
    simp
  · refine Eq.trans ?_ (map_smul (differential (collarModel 2) (𝓡 3) domain.val (coupon q))
      (bandScale i t * e) (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (1, 0))).symm
    refine ((congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) domain.val z _) hp).symm.trans
      ((differential_val_band hδ ht).trans (((congrArg (bandScale i t • ·) hn)).trans
        (smul_smul _ _ _)))).trans (congrArg ((bandScale i t * e) • ·) ?_)
    rw [differential_val_coupon hq]
    simp

include hδ in
theorem attached_lower {q : ℝ × ℝ} (hq : q = (1 / 2, 0)) :
    (band δ 3 1).proj = coupon q ∧ ∃ a e : ℝ, 0 < a ∧ a * e < 0 ∧
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band δ 3 s).proj) (Icc 0 1) 1 (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (0, 1) ∧
      ((band δ 3 1).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        e • differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (1, 0) := by
  subst hq
  have hk : 0 < 3 / 2 - squareHalf := by linarith [squareHalf_le]
  have hq : ((1 / 2, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  obtain ⟨hp, hv, hn⟩ := attached_of_speed hδ (i := 3) (q := (1 / 2, 0))
    (a := 2 * (3 / 2 - squareHalf)) (e := -(2 * (3 / 2 - squareHalf)))
    (right_mem_Icc.2 zero_le_one) hq
    (by rw [couponPoint_eq hq]; simp [core, coreX, coreZ, planePoint_inj, squareHalf]; norm_num)
    (by ext j; fin_cases j <;> simp [speed, speedX, speedZ, planePoint]; ring)
    (by ext j; fin_cases j <;> simp [speed, speedX, speedZ, planePoint, planeFraming]; ring)
  exact ⟨hp, _, _, by positivity,
    mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg
      (bandScale_pos 3 (right_mem_Icc.2 zero_le_one)) (by linarith)), hv, hn⟩

include hδ in
theorem attached_upper {i : Fin 6} (hi : i = 4 ∨ i = 5) {q : ℝ × ℝ} (hq : q.2 = 1)
    (hq1 : q.1 ∈ Icc (0 : ℝ) 1) (hx : coreX δ i 0 = 1 / 4 - q.1 / 2) :
    (band δ i 0).proj = coupon q ∧ ∃ a e : ℝ, 0 < a ∧ a * e < 0 ∧
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band δ i s).proj) (Icc 0 1) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (0, 1) ∧
      ((band δ i 0).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        e • differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) coupon q (1, 0) := by
  have hk : 0 < 3 / 2 - squareHalf := by linarith [squareHalf_le]
  have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨hq1.1, show (0 : ℝ) ≤ q.2 by rw [hq]; norm_num⟩, hq1.2, hq.le⟩
  have h2 : coreZ i 0 = 11 / 4 - q.2 / 2 := by
    rcases hi with rfl | rfl <;> rw [hq] <;> simp [coreZ, squareHalf] <;> norm_num
  have h3 : speedX δ i 0 = 0 := by rcases hi with rfl | rfl <;> simp [speedX]
  have h4 : speedZ i 0 = -(3 / 2 - squareHalf) := by rcases hi with rfl | rfl <;> simp [speedZ]
  obtain ⟨hp, hv, hn⟩ := attached_of_speed hδ (i := i) (q := q)
    (a := 2 * (3 / 2 - squareHalf)) (e := -(2 * (3 / 2 - squareHalf)))
    (left_mem_Icc.2 zero_le_one) hq'
    (by rw [couponPoint_eq hq', core, hx, h2])
    (by ext j; fin_cases j <;> simp [speed, h3, h4, planePoint]; ring)
    (by ext j; fin_cases j <;> simp [speed, h3, h4, planePoint, planeFraming]; ring)
  exact ⟨hp, _, _, by positivity,
    mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg
      (bandScale_pos i (left_mem_Icc.2 zero_le_one)) (by linarith)), hv, hn⟩

/-! ### The arcs that are present -/

variable (k l : ℤ)

/-- The distance of the upper ports from the axis. -/
def offset : ℝ := if k = 0 ∨ l = 0 then 0 else portOffset

theorem offset_mem : offset k l ∈ Icc 0 portOffset := by
  have := portOffset_pos.le
  unfold offset
  split <;> constructor <;> linarith

/-- The exponents of the colours of the last three arcs, one for the first three. -/
def legDegree : Fin 6 → ℤ := ![1, 1, 1, k + l, k, l]

/-- The arcs that are present: all but those of degree zero. -/
def slots : List (Fin 6) := [0, 1, 2, 3, 4, 5].filter fun i ↦ legDegree k l i ≠ 0

theorem mem_slots {i : Fin 6} : i ∈ slots k l ↔ legDegree k l i ≠ 0 := by
  fin_cases i <;> simp [slots]

theorem nodup_slots : (slots k l).Nodup := List.Nodup.filter _ (by decide)

theorem length_slots :
    (slots k l).length = 3 + ([k, l, k + l].filter (· ≠ 0)).length := by
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> by_cases hn : k + l = 0 <;>
    simp_all [slots, legDegree]

/-- The arc at a place of the list of those present. -/
abbrev slot (i : Fin (slots k l).length) : Fin 6 := (slots k l).get i

theorem slot_mem (i : Fin (slots k l).length) : slot k l i ∈ slots k l := List.get_mem _ _

theorem offset_pos (h₄ : 4 ∈ slots k l) (h₅ : 5 ∈ slots k l) : 0 < offset k l := by
  rw [mem_slots] at h₄ h₅
  exact lt_of_lt_of_eq portOffset_pos (if_neg (not_or.2 ⟨h₄, h₅⟩)).symm

/-- The arc of an upper port. -/
def upperLeg (j : ℕ) : Fin 6 := if l ≠ 0 ∧ j = 0 then 5 else 4

variable (r : ℕ) [r.AtLeastTwo]

/-- The colours of the arcs. -/
def colour : Fin 6 → UnrolledWeightModule r :=
  ![UnrolledWeightModule.highestWeightModule r 0, UnrolledWeightModule.highestWeightModule r 0,
    UnrolledWeightModule.highestWeightModule r 0, (UnrolledWeightModule.periodicity r).obj ⟨k + l⟩,
    (UnrolledWeightModule.periodicity r).obj ⟨k⟩, (UnrolledWeightModule.periodicity r).obj ⟨l⟩]

omit [r.AtLeastTwo] in
theorem sum_line_indices :
    (([k + l].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j).sum =
      (([l, k].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j).sum := by
  have key : ∀ L : List ℤ, ((L.filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j).sum =
      (L.map fun j ↦ if Even r then j else 2 * j).sum := fun L ↦ by
    induction L with
    | nil => rfl
    | cons a L ih => by_cases ha : a = 0 <;> simp [ha] at ih ⊢ <;> exact ih
  rw [key, key]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split <;> ring

/-- The coupon from the line of the sum to the lines of the two summands. -/
abbrev label : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  UnrolledWeightModule.lineFusionLabel r
    (([k + l].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j)
    (([l, k].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j) (sum_line_indices k l r)

theorem label_bottom :
    (label k l r).bottom = if k + l = 0 then [] else [(colour k l r 3, true)] := by
  by_cases hn : k + l = 0 <;>
    simp [UnrolledWeightModule.lineFusionLabel, UnrolledWeightModule.lineEnds, hn]
  rfl

theorem label_top :
    (label k l r).top = (if l = 0 then [] else [(colour k l r 5, true)]) ++
      if k = 0 then [] else [(colour k l r 4, true)] := by
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
    simp [UnrolledWeightModule.lineFusionLabel, UnrolledWeightModule.lineEnds, hk, hl]
  all_goals first | rfl | exact ⟨rfl, rfl⟩

theorem label_lower (j : Fin (label k l r).bottom.length) :
    k + l ≠ 0 ∧ (label k l r).portEnd (.inl j) = (colour k l r 3, true) ∧
      (label k l r).portPoint (.inl j) = (1 / 2, 0) := by
  have h := label_bottom k l r
  have hn : k + l ≠ 0 := fun e ↦ by
    have := congrArg List.length (h.trans (if_pos e))
    exact absurd j.isLt (by simp [this])
  rw [if_neg hn] at h
  have hlen : (label k l r).bottom.length = 1 := congrArg List.length h
  refine ⟨hn, ?_, ?_⟩
  · refine List.mem_singleton.1 ?_
    rw [← h]
    exact List.get_mem _ j
  · have hj : j.val = 0 := by have := j.isLt; omega
    simp only [CouponLabel.portPoint, Sum.elim_inl, hj, hlen]
    norm_num

theorem label_upper (j : Fin (label k l r).top.length) :
    legDegree k l (upperLeg l j.val) ≠ 0 ∧
      (label k l r).portEnd (.inr j) = (colour k l r (upperLeg l j.val), true) ∧
      ((label k l r).portPoint (.inr j)).2 = 1 ∧
      ((label k l r).portPoint (.inr j)).1 ∈ Icc (0 : ℝ) 1 ∧
      coreX (offset k l) (upperLeg l j.val) 0 =
        1 / 4 - ((label k l r).portPoint (.inr j)).1 / 2 := by
  have h := label_top k l r
  have hj := j.isLt
  have key : ((label k l r).top)[j.val]? = some (colour k l r (upperLeg l j.val), true) ∧
      legDegree k l (upperLeg l j.val) ≠ 0 ∧
      coreX (offset k l) (upperLeg l j.val) 0 =
        1 / 4 - ((j.val : ℝ) + 1) / ((label k l r).top.length + 1) / 2 := by
    generalize j.val = n at hj
    rw [h] at hj ⊢
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> rcases n with _ | _ | n <;>
      simp [hk, hl] at hj ⊢ <;>
      simp [hk, hl, upperLeg, legDegree, offset, coreX, portOffset] <;>
      norm_num
  refine ⟨key.2.1, Option.some.inj ?_, rfl, ⟨?_, ?_⟩, key.2.2⟩
  · exact (List.getElem?_eq_getElem hj).symm.trans key.1
  · exact div_nonneg (by positivity) (by positivity)
  · refine (div_le_one (by positivity)).2 ?_
    have : (j.val : ℝ) + 1 ≤ (label k l r).top.length := by exact_mod_cast hj
    linarith

/-- The first surface: the left sphere of degree `k` and the right one of degree `l`. -/
abbrev source : DecoratedSurface r := (gradingSphere r k).disjointUnion (gradingSphere r l)

/-- The second surface: the large sphere of the sum of the degrees. -/
abbrev target : DecoratedSurface r := gradingSphere r (k + l)

/-- The free ends as the marked points of the three spheres. -/
def endEquiv : Fin ((source k l r).numPoints + (target k l r).numPoints) ≃
    Fin (source k l r).numPoints ⊕ Fin (target k l r).numPoints :=
  finSumFinEquiv.symm

/-- The sphere and the place of a marked point. -/
def pointSite :
    Fin (source k l r).numPoints ⊕ Fin (target k l r).numPoints → Fin 3 × Fin 3 :=
  Sum.elim
    (Sum.elim (fun q ↦ (0, (DecoratedSurface.gradingSlots k).get q))
      (fun q ↦ (1, (DecoratedSurface.gradingSlots l).get q)) ∘ finSumFinEquiv.symm)
    fun q ↦ (2, (DecoratedSurface.gradingSlots (k + l)).get q)

theorem pointSite_inl (z) :
    pointSite k l r (.inl (finSumFinEquiv z)) =
      Sum.elim (fun q ↦ (0, (DecoratedSurface.gradingSlots k).get q))
        (fun q ↦ (1, (DecoratedSurface.gradingSlots l).get q)) z :=
  congrArg (Sum.elim (fun q ↦ ((0 : Fin 3), (DecoratedSurface.gradingSlots k).get q))
    fun q ↦ (1, (DecoratedSurface.gradingSlots l).get q)) (Equiv.symm_apply_apply _ z)

/-- The end of an arc at a place of a sphere, the spheres in the order left, right, large. -/
def sphereEnd (p : Fin 3 × Fin 3) : Fin 6 × Fin 2 :=
  ![![(0, 1), (4, 1), (1, 0)], ![(1, 1), (5, 1), (2, 0)], ![(0, 0), (3, 0), (2, 1)]] p.1 p.2

/-- The end of an arc at a port. -/
def portLeg (c : Σ _ : Fin 1, (label k l r).Port) : Fin 6 × Fin 2 :=
  Sum.elim (fun _ ↦ (3, 1)) (fun j ↦ (upperLeg l j.val, 0)) c.2

/-- The end of an arc at a port or at a marked point. -/
def endOf : (Σ _ : Fin 1, (label k l r).Port) ⊕
      Fin ((source k l r).numPoints + (target k l r).numPoints) → Fin 6 × Fin 2 :=
  Sum.elim (portLeg k l r) fun e ↦ sphereEnd (pointSite k l r (endEquiv k l r e))

theorem mem_gradingSlots {d : ℤ} {j : Fin 3} :
    j ∈ DecoratedSurface.gradingSlots d ↔ j = 1 → d ≠ 0 := by
  by_cases h : d = 0 <;> fin_cases j <;> simp [DecoratedSurface.gradingSlots, h]

theorem pointSite_mem (x) :
    (pointSite k l r x).2 ∈
      DecoratedSurface.gradingSlots (![k, l, k + l] (pointSite k l r x).1) := by
  rcases x with q | q
  · obtain ⟨q | q, rfl⟩ := finSumFinEquiv.surjective q <;> rw [pointSite_inl]
    · exact List.get_mem (DecoratedSurface.gradingSlots k) q
    · exact List.get_mem (DecoratedSurface.gradingSlots l) q
  · exact List.get_mem (DecoratedSurface.gradingSlots (k + l)) q

theorem endOf_mem (x) : (endOf k l r x).1 ∈ slots k l := by
  rw [mem_slots]
  rcases x with ⟨c, j | j⟩ | e
  · exact (label_lower k l r j).1
  · exact (label_upper k l r j).1
  · simp only [endOf, Sum.elim_inr]
    have key : ∀ (s : Fin 3) (j : Fin 3), (j ∈ DecoratedSurface.gradingSlots (![k, l, k + l] s)) →
        legDegree k l (sphereEnd (s, j)).1 ≠ 0 := fun s j h ↦ by
      rw [mem_gradingSlots] at h
      fin_cases s <;> fin_cases j <;> simp [sphereEnd, legDegree] at h ⊢ <;> exact h
    exact key _ _ (pointSite_mem k l r _)

theorem injective_pointSite : Function.Injective (pointSite k l r) := by
  have h : ∀ d, Function.Injective (DecoratedSurface.gradingSlots d).get := fun d ↦
    (DecoratedSurface.nodup_gradingSlots d).injective_get
  refine Function.Injective.sumElim (Function.Injective.comp
    (Function.Injective.sumElim ?_ ?_ ?_) (Equiv.injective _)) ?_ ?_
  · exact fun a b e ↦ h k (congrArg Prod.snd e)
  · exact fun a b e ↦ h l (congrArg Prod.snd e)
  · exact fun a b e ↦ absurd (congrArg Prod.fst e) (show ((0 : Fin 3) ≠ 1) by decide)
  · exact fun a b e ↦ h (k + l) (congrArg Prod.snd e)
  · intro a b e
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective a
    · exact absurd (congrArg Prod.fst ((pointSite_inl k l r _).symm.trans e))
        (show (0 : Fin 3) ≠ 2 by decide)
    · exact absurd (congrArg Prod.fst ((pointSite_inl k l r _).symm.trans e))
        (show (1 : Fin 3) ≠ 2 by decide)

theorem injective_endOf : Function.Injective (endOf k l r) := by
  have hs : Function.Injective sphereEnd := by decide
  have hp : ∀ p, sphereEnd p ≠ (3, 1) ∧ sphereEnd p ≠ (4, 0) ∧ sphereEnd p ≠ (5, 0) := by decide
  have hup : ∀ j, upperLeg l j = 4 ∨ upperLeg l j = 5 := fun j ↦ by
    unfold upperLeg; split <;> simp
  refine Function.Injective.sumElim ?_
    (hs.comp ((injective_pointSite k l r).comp (Equiv.injective _))) ?_
  · rintro ⟨c, a | a⟩ ⟨c', b | b⟩ h <;> obtain rfl : c = c' := Subsingleton.elim _ _
    · have ha := a.isLt
      have hb := b.isLt
      have hlen : (label k l r).bottom.length ≤ 1 := by
        rw [label_bottom]; split <;> simp
      obtain rfl : a = b := Fin.ext (by omega)
      rfl
    · exact absurd (congrArg Prod.snd h) (by simp [portLeg])
    · exact absurd (congrArg Prod.snd h) (by simp [portLeg])
    · have e : upperLeg l a.val = upperLeg l b.val := congrArg Prod.fst h
      have ha := a.isLt
      have hb := b.isLt
      refine congrArg (fun z ↦ (⟨c, .inr z⟩ : Σ _ : Fin 1, (label k l r).Port)) (Fin.ext ?_)
      generalize a.val = x at ha e
      generalize b.val = y at hb e
      rw [label_top] at ha hb
      by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> rcases x with _ | _ | x <;>
        rcases y with _ | _ | y <;> simp [hk, hl] at ha hb <;>
        simp [upperLeg, hl] at e ⊢
  · rintro ⟨c, a | a⟩ e h
    · exact (hp _).1 h.symm
    · rcases hup a.val with u | u
      · exact (hp _).2.1 (h.symm.trans (by simp [portLeg, u]))
      · exact (hp _).2.2 (h.symm.trans (by simp [portLeg, u]))

theorem exists_endOf_eq {p : Fin 6 × Fin 2} (h : p.1 ∈ slots k l) : ∃ x, endOf k l r x = p := by
  rw [mem_slots] at h
  have key : ∀ (s j : Fin 3), (j ∈ DecoratedSurface.gradingSlots (![k, l, k + l] s)) →
      ∃ x, endOf k l r x = sphereEnd (s, j) := fun s j hj ↦ by
    obtain ⟨q, hq⟩ := List.mem_iff_get.1 hj
    obtain ⟨e, he⟩ : ∃ e, pointSite k l r e = (s, j) := by
      fin_cases s
      · exact ⟨.inl (finSumFinEquiv (.inl q)), (pointSite_inl k l r _).trans (Prod.ext rfl hq)⟩
      · exact ⟨.inl (finSumFinEquiv (.inr q)), (pointSite_inl k l r _).trans (Prod.ext rfl hq)⟩
      · exact ⟨.inr q, Prod.ext rfl hq⟩
    exact ⟨.inr ((endEquiv k l r).symm e), by simp [endOf, he]⟩
  have hb := label_bottom k l r
  have ht := label_top k l r
  obtain ⟨i, b⟩ := p
  fin_cases i <;> fin_cases b <;> first
    | exact key 2 0 (by simp [mem_gradingSlots])
    | exact key 0 0 (by simp [mem_gradingSlots])
    | exact key 0 2 (by simp [mem_gradingSlots])
    | exact key 1 0 (by simp [mem_gradingSlots])
    | exact key 1 2 (by simp [mem_gradingSlots])
    | exact key 2 2 (by simp [mem_gradingSlots])
    | exact key 2 1 (by simpa [mem_gradingSlots, legDegree] using h)
    | exact key 0 1 (by simpa [mem_gradingSlots, legDegree] using h)
    | exact key 1 1 (by simpa [mem_gradingSlots, legDegree] using h)
    | skip
  all_goals simp [legDegree] at h
  · exact ⟨.inl ⟨0, .inl ⟨0, by rw [hb, if_neg h]; simp⟩⟩, rfl⟩
  · rcases eq_or_ne l 0 with hl | hl
    · exact ⟨.inl ⟨0, .inr ⟨0, by rw [ht]; simp [hl, h]⟩⟩,
        by simp [endOf, portLeg, upperLeg, hl]⟩
    · exact ⟨.inl ⟨0, .inr ⟨1, by rw [ht]; simp [hl, h]⟩⟩, by simp [endOf, portLeg, upperLeg]⟩
  · exact ⟨.inl ⟨0, .inr ⟨0, by rw [ht]; simp [h]⟩⟩, by simp [endOf, portLeg, upperLeg, h]⟩

/-- The end of a present arc as an end of an arc of the list. -/
def edgeEnd (x : (Σ _ : Fin 1, (label k l r).Port) ⊕
      Fin ((source k l r).numPoints + (target k l r).numPoints)) :
    Fin (slots k l).length × Fin 2 :=
  (((nodup_slots k l).getEquiv (slots k l)).symm ⟨_, endOf_mem k l r x⟩, (endOf k l r x).2)

theorem slot_edgeEnd (x) :
    (slot k l (edgeEnd k l r x).1, (edgeEnd k l r x).2) = endOf k l r x :=
  Prod.ext (congrArg Subtype.val
    (((nodup_slots k l).getEquiv (slots k l)).apply_symm_apply ⟨_, endOf_mem k l r x⟩)) rfl

theorem bijective_edgeEnd : Bijective (edgeEnd k l r) := by
  refine ⟨fun x y h ↦ injective_endOf k l r ?_, fun p ↦ ?_⟩
  · rw [← slot_edgeEnd, ← slot_edgeEnd, h]
  · obtain ⟨x, hx⟩ := exists_endOf_eq k l r (p := (slot k l p.1, p.2)) (slot_mem k l p.1)
    refine ⟨x, ?_⟩
    have hx' := (slot_edgeEnd k l r x).trans hx
    exact Prod.ext ((nodup_slots k l).injective_get (congrArg Prod.fst hx'))
      (congrArg (·.2) hx')

/-- Where the ends of the arcs are: at ports or free, in the order of the left, right and large
sphere. -/
def endpoint : Fin (slots k l).length × Fin 2 ≃
    (Σ _ : Fin 1, (label k l r).Port) ⊕
      Fin ((source k l r).numPoints + (target k l r).numPoints) :=
  (Equiv.ofBijective _ (bijective_edgeEnd k l r)).symm

theorem endpoint_eq_iff {i : Fin (slots k l).length} {b : Fin 2} {x} :
    endpoint k l r (i, b) = x ↔ endOf k l r x = (slot k l i, b) := by
  rw [endpoint, Equiv.symm_apply_eq, ← slot_edgeEnd]
  refine ⟨fun h ↦ by rw [show edgeEnd k l r x = (i, b) from h.symm], fun h ↦ ?_⟩
  exact (Prod.ext ((nodup_slots k l).injective_get (congrArg Prod.fst h))
    (congrArg Prod.snd h :)).symm

/-- The ends on the coupon: the fourth arc's end on the lower port, the starts of the fifth and the
sixth on the upper ones. -/
theorem endpoint_eq_inl {i : Fin (slots k l).length} {b : Fin 2}
    {c : Σ _ : Fin 1, (label k l r).Port} (h : endpoint k l r (i, b) = Sum.inl c) :
    slot k l i = 3 ∧ b = 1 ∨ (slot k l i = 4 ∨ slot k l i = 5) ∧ b = 0 := by
  rw [endpoint_eq_iff] at h
  obtain ⟨c, j | j⟩ := c <;> obtain ⟨hi, rfl⟩ := Prod.ext_iff.1 h <;> dsimp only at hi <;>
    rw [← hi]
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨?_, rfl⟩
    simp only [endOf, Sum.elim_inl, portLeg, Sum.elim_inr, upperLeg]
    split <;> simp

/-- An end on the coupon is the end of an arc whose other end is free. -/
theorem exists_endpoint_swap {i : Fin (slots k l).length} {b : Fin 2}
    {c : Σ _ : Fin 1, (label k l r).Port} (h : endpoint k l r (i, b) = Sum.inl c) :
    ∃ e, endpoint k l r (i, Equiv.swap 0 1 b) = Sum.inr e := by
  cases h' : endpoint k l r (i, Equiv.swap 0 1 b) with
  | inr e => exact ⟨e, rfl⟩
  | inl c' =>
    rcases endpoint_eq_inl k l r h with ⟨hi, rfl⟩ | ⟨hi | hi, rfl⟩ <;>
      rcases endpoint_eq_inl k l r h' with ⟨hj, hb⟩ | ⟨hj, hb⟩ <;> simp_all

/-- The ribbon graph of the round pants. -/
@[reducible]
def graph : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) domain.Space where
  numLoops := 0
  numEdges := (slots k l).length
  numCoupons := 1
  numEnds := (source k l r).numPoints + (target k l r).numPoints
  loop := Fin.elim0
  edge i := band (offset k l) (slot k l i)
  coupon := fun _ ↦ coupon
  loopColour := Fin.elim0
  edgeColour i := colour k l r (slot k l i)
  label := fun _ ↦ label k l r
  endpoint := endpoint k l r
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i ↦ i.elim0 }
  smooth_edge i := domain.contMDiffOn_lift (contDiff_core _ _).contDiffOn
    (contDiff_field _ _).contDiffOn fun _ ↦ core_mem_region (offset_mem k l) _
  independent_edge _ _ ht := linearIndependent_band (offset_mem k l) ht
  smooth_coupon _ := contMDiff_coupon
  immersed_coupon _ _ hq := injective_differential_coupon hq
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    have e := injective_core (offset_mem k l) (s := {i | i ∈ slots k l}) (offset_pos k l)
      (x₁ := (slot k l i, s)) ⟨slot_mem k l i, hs⟩ (x₂ := (slot k l j, t)) ⟨slot_mem k l j, ht⟩
      ((val_band (offset_mem k l) hs).symm.trans
        ((congrArg domain.val h).trans (val_band (offset_mem k l) ht)))
    exact Prod.ext ((nodup_slots k l).injective_get (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  injOn_coupon := by
    rintro ⟨c, p⟩ hp ⟨c', q⟩ hq h
    exact Prod.ext (Subsingleton.elim c c') (injOn_couponPoint hp hq
      ((val_coupon p).symm.trans ((congrArg domain.val h).trans (val_coupon q))))
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i t ht := by
    rintro c ⟨q, hq, h⟩
    exact core_notMem_coupon (offset_mem k l) _ (Ioo_subset_Icc_self ht)
      ⟨fun _ ↦ ht.2.ne, fun _ ↦ ht.1.ne'⟩ hq
      ((val_band (offset_mem k l) (Ioo_subset_Icc_self ht)).symm.trans
        ((congrArg domain.val h.symm).trans (val_coupon q)))
  end_notMem_coupon i b e he := by
    rintro c ⟨q, hq, h⟩
    rw [endpoint_eq_iff] at he
    have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    refine core_notMem_coupon (offset_mem k l) _ ht ?_ hq
      ((val_band (offset_mem k l) ht).symm.trans
        ((congrArg domain.val h.symm).trans (val_coupon q)))
    have key : ∀ p, ((sphereEnd p).1 = 3 → (sphereEnd p).2 ≠ 1) ∧
        ((sphereEnd p).1 = 4 ∨ (sphereEnd p).1 = 5 → (sphereEnd p).2 ≠ 0) := by decide
    have hp : sphereEnd (pointSite k l r (endEquiv k l r e)) = (slot k l i, b) := he
    obtain ⟨h₁, h₂⟩ := key (pointSite k l r (endEquiv k l r e))
    rw [hp] at h₁ h₂
    exact ⟨fun e' hb ↦ h₁ e' (Fin.ext (show (b : ℕ) = 1 by exact_mod_cast hb)),
      fun e' hb ↦ h₂ e' (Fin.ext (show (b : ℕ) = 0 by exact_mod_cast hb))⟩
  attached i b c p h := by
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [endpoint_eq_iff] at h
    obtain ⟨hi, rfl⟩ := Prod.ext_iff.1 h.symm
    dsimp only at hi
    rcases p with j | j
    · obtain ⟨-, hpe, hpp⟩ := label_lower k l r j
      obtain ⟨hp, a, e, ha, hae, hv, hn⟩ := attached_lower (offset_mem k l) hpp
      have hb : ((((endOf k l r (.inl ⟨0, .inl j⟩)).2 : Fin 2) : ℕ) : ℝ) = 1 := Nat.cast_one
      rw [hi]
      refine ⟨(congrArg Prod.fst hpe).symm, ?_, ?_, a, e, ?_, hae, ?_, ?_⟩
      · exact (congrArg Prod.snd hpe).symm
      all_goals first
        | exact lt_of_lt_of_eq ha (if_pos (congrArg Prod.snd hpe)).symm
        | (rw [hb]; assumption)
    · obtain ⟨-, hpe, hpp, hpm, hx⟩ := label_upper k l r j
      obtain ⟨hp, a, e, ha, hae, hv, hn⟩ := attached_upper (offset_mem k l)
        (i := upperLeg l j.val) (by unfold upperLeg; split <;> simp) hpp hpm hx
      have hb : ((((endOf k l r (.inl ⟨0, .inr j⟩)).2 : Fin 2) : ℕ) : ℝ) = 0 := Nat.cast_zero
      rw [hi]
      refine ⟨(congrArg Prod.fst hpe).symm, ?_, ?_, a, e, ?_, hae, ?_, ?_⟩
      · exact (congrArg not (congrArg Prod.snd hpe)).symm
      all_goals first
        | exact lt_of_lt_of_eq ha (if_pos (congrArg Prod.snd hpe)).symm
        | (rw [hb]; assumption)

end Canon.RoundPants

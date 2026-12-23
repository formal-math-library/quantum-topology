import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Far walls of paths of straight members

Along a compact path of straight members, continuous in a further parameter, the forms are
uniformly steep in the rows where they are stationary off them, uniformly confine the other
coordinates, and axis and profile are bounded over a window.  So walls far enough, those of the
coordinates which are not read beyond the square of those of the rows, hold every member of the
path.  Far enough is an open condition, closed upwards and met at each parameter, so it can be
chosen smoothly and naturally.

## Main definitions

* `TangleGeneral.Higher.SaddlePath`: paths of straight members over a parameter space.
* `TangleGeneral.Higher.AxisWindow`: bounds of the intervals of the two last directions.
* `TangleGeneral.Higher.IsFar`: numbers beyond which walls hold the members at a parameter.

## Main results

* `TangleGeneral.Higher.SaddlePath.IsSaddle.exists_isFar`: **some number is far enough.**
* `TangleGeneral.Higher.isOpen_setOf_isFar`, `IsFar.mono`: the condition.
* `TangleGeneral.Higher.IsFar.exists_isWalled`: **the members are between walls.**
* `TangleGeneral.Higher.IsFar.exists_isWalled_wide`: so they are between wider ones.
-/

open Set Function Filter HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- **A path of straight members**, continuous in the parameter and the time. -/
structure SaddlePath (k n : ℕ) (S T : Type) [TopologicalSpace S] [TopologicalSpace T] where
  /-- The point of the axis over zero. -/
  centre : C(S × T, Fin (k + n) → ℝ)
  /-- The velocity along the axis. -/
  speed : C(S × T, Fin (k + n) → ℝ)
  /-- A map onto the vectors across the axis, fixing them. -/
  acrossProj : C(S × T, (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  /-- A map onto those which vanish at the rows, fixing them. -/
  restProj : C(S × T, (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  /-- The form across the axis. -/
  form : C(S × T, (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) →L[ℝ] ℝ)
  /-- The profile. -/
  profile : C(ℝ × (S × T), ℝ)

/-- The member of a path at a parameter and a time over given intervals. -/
def SaddlePath.member (Q : SaddlePath k n S T) (q : S × T) {K : Fin (k + (n + 1)) → ℕ}
    (lo hi : ∀ i, Fin (K i + 1) → ℝ) : BoxMember k n K where
  lo := lo
  hi := hi
  centre := Q.centre q
  speed := Q.speed q
  across := LinearMap.eqLocus (Q.acrossProj q).toLinearMap LinearMap.id
  form := Q.form q
  profile X := Q.profile (X, q)

/-- Bounds of the intervals of the axis and of the last time over the parameters. -/
structure AxisWindow (S : Type) [TopologicalSpace S] where
  /-- The least value of the axis. -/
  left : C(S, ℝ)
  /-- The greatest. -/
  right : C(S, ℝ)
  /-- The least value of the last time. -/
  low : C(S, ℝ)
  /-- The greatest. -/
  high : C(S, ℝ)

variable (p : Fin (n + 1)) (σ : ℝ)

/-- The sum of the squares at the rows. -/
def rowSum (z : Fin (k + n) → ℝ) : ℝ :=
  ∑ r, if IsLowerRow p r then z r ^ 2 else 0

/-- The sum of the squares at the coordinates which are not read. -/
def unreadSum (z : Fin (k + n) → ℝ) : ℝ :=
  ∑ r, if IsUnread p r then z r ^ 2 else 0

/-- **The members are saddles**: across the axis the rows take all values, the form is negative
where it is stationary off the rows and has the given sign on the vectors which vanish there. -/
structure SaddlePath.IsSaddle (Q : SaddlePath k n S T) : Prop where
  /-- There is a time before the last. -/
  pos : 0 < n
  /-- The sign is at most one. -/
  abs_sign : |σ| ≤ 1
  /-- The point over zero has no axis coordinate. -/
  centre_axis : ∀ q (r : Fin (k + n)), (r : ℕ) + 1 = k + n → Q.centre q r = 0
  /-- The velocity has unit axis coordinate. -/
  speed_axis : ∀ q (r : Fin (k + n)), (r : ℕ) + 1 = k + n → Q.speed q r = 1
  /-- Vectors across have none. -/
  across_axis : ∀ q z, Q.acrossProj q z = z → ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → z r = 0
  /-- They have all values at the rows. -/
  onto : ∀ q (v : Fin (k + n) → ℝ), ∃ z, Q.acrossProj q z = z ∧ ∀ r, IsLowerRow p r → z r = v r
  /-- The form is symmetrical. -/
  symm : ∀ q z z', Q.form q z z' = Q.form q z' z
  /-- The vectors off the rows are across and vanish at the rows. -/
  rest_mem : ∀ q z, Q.acrossProj q (Q.restProj q z) = Q.restProj q z ∧
    ∀ r, IsLowerRow p r → Q.restProj q z r = 0
  /-- All these are values of the map onto them. -/
  rest_fix : ∀ q z, Q.acrossProj q z = z → (∀ r, IsLowerRow p r → z r = 0) → Q.restProj q z = z
  /-- The form has the sign on them. -/
  rest_pos : ∀ q z, Q.restProj q z = z → z ≠ 0 → 0 < σ * Q.form q z z
  /-- Where it is stationary off the rows it is negative. -/
  neg : ∀ q z, Q.acrossProj q z = z → (∀ w, Q.form q z (Q.restProj q w) = 0) → z ≠ 0 →
    Q.form q z z < 0

/-- **The bounds of far walls at a parameter**, strict. -/
structure IsFarBound (Q : SaddlePath k n S T) (W : AxisWindow S) (ε a C D b H : ℝ) (s : S)
    (N : ℝ) : Prop where
  /-- The form is steep by a positive number. -/
  steep_pos : 0 < ε
  /-- It confines by a positive number. -/
  rest_pos : 0 < a
  /-- The share of the rows is not negative. -/
  share_nonneg : 0 ≤ C
  /-- The room is not negative. -/
  room_nonneg : 0 ≤ D
  /-- The bound of the axis is not negative. -/
  base_nonneg : 0 ≤ b
  /-- That of the profile is not negative. -/
  height_nonneg : 0 ≤ H
  /-- Where it is stationary the form is steep. -/
  neg : ∀ q ∈ (univ ×ˢ Metric.sphere 0 1 : Set (T × (Fin (k + n) → ℝ))),
    (Q.acrossProj (s, q.1) q.2 = q.2 ∧ ∀ w, Q.form (s, q.1) q.2 (Q.restProj (s, q.1) w) = 0) →
      Q.form (s, q.1) q.2 q.2 + ε * rowSum p q.2 < 0
  /-- It confines the coordinates which are not read. -/
  confined : ∀ q ∈ (univ ×ˢ Metric.sphere 0 1 : Set (T × (Fin (k + n) → ℝ))),
    Q.acrossProj (s, q.1) q.2 = q.2 →
      a * unreadSum p q.2 < σ * Q.form (s, q.1) q.2 q.2 + C * rowSum p q.2
  /-- The axis over the window is bounded. -/
  base : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (T × ℝ)), ∀ r,
    |Q.centre (s, q.1) r + ((1 - q.2) * W.left s + q.2 * W.right s) * Q.speed (s, q.1) r| < b
  /-- The window is within the bound about the profile. -/
  value : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (T × ℝ)),
    W.high s - Q.profile ((1 - q.2) * W.left s + q.2 * W.right s, (s, q.1)) < H ∧
      Q.profile ((1 - q.2) * W.left s + q.2 * W.right s, (s, q.1)) - W.low s < H
  /-- The room suffices. -/
  room : H + C * (((k + n : ℕ) : ℝ) * (2 + b) ^ 2) < a * D ^ 2
  /-- The rows are beyond the gap. -/
  gap : 1 + b + H / ε < N
  /-- The others are beyond the room. -/
  far : 1 + D + b < N

/-- **A number is far enough** at a parameter. -/
def IsFar (Q : SaddlePath k n S T) (W : AxisWindow S) (s : S) (N : ℝ) : Prop :=
  ∃ ε a C D b H, IsFarBound p σ Q W ε a C D b H s N

variable {p σ} {Q : SaddlePath k n S T} {W : AxisWindow S}

/-- Larger numbers are far enough too. -/
theorem IsFar.mono {s : S} {N N' : ℝ} (h : IsFar p σ Q W s N) (hN : N ≤ N') :
    IsFar p σ Q W s N' := by
  obtain ⟨ε, a, C, D, b, H, h⟩ := h
  exact ⟨ε, a, C, D, b, H, { h with gap := h.gap.trans_le hN, far := h.far.trans_le hN }⟩

omit [TopologicalSpace S] [TopologicalSpace T] in
/-- A closed condition implying an open one, for all points of a compact set, is open in the
parameters. -/
theorem isOpen_setOf_forall_imp {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {K : Set B} (hK : IsCompact K) {C U : A → B → Prop}
    (hC : IsClosed {q : A × B | C q.1 q.2}) (hU : IsOpen {q : A × B | U q.1 q.2}) :
    IsOpen {x | ∀ y ∈ K, C x y → U x y} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ hK.eventually_forall_of_forall_eventually
    (x₀ := x) (P := fun x y ↦ C x y → U x y) fun y hy ↦ ?_
  by_cases h : C x y
  · exact (hU.eventually_mem (show (x, y) ∈ _ from hx y hy h)).mono fun _ h' _ ↦ h'
  · exact (hC.isOpen_compl.eventually_mem (show (x, y) ∈ _ from h)).mono fun _ h' h'' ↦
      absurd h'' h'

/-- The sums are continuous. -/
theorem continuous_rowSum : Continuous (rowSum (k := k) p) :=
  continuous_finsetSum _ fun r _ ↦ continuous_if_const _ (fun _ ↦ (continuous_apply r).pow 2)
    fun _ ↦ continuous_const

/-- The sums are continuous. -/
theorem continuous_unreadSum : Continuous (unreadSum (k := k) p) :=
  continuous_finsetSum _ fun r _ ↦ continuous_if_const _ (fun _ ↦ (continuous_apply r).pow 2)
    fun _ ↦ continuous_const

variable [CompactSpace T]

/-- **Far enough is open.** -/
theorem isOpen_setOf_isFar : IsOpen {x : S × ℝ | IsFar p σ Q W x.1 x.2} := by
  have key : ∀ ε a C D b H, IsOpen {x : S × ℝ | IsFarBound p σ Q W ε a C D b H x.1 x.2} := by
    intro ε a C D b H
    have hK : IsCompact (univ ×ˢ Metric.sphere 0 1 : Set (T × (Fin (k + n) → ℝ))) :=
      isCompact_univ.prod (isCompact_sphere _ _)
    have hK' : IsCompact (univ ×ˢ Icc 0 1 : Set (T × ℝ)) := isCompact_univ.prod isCompact_Icc
    have hst : Continuous fun q : (S × ℝ) × (T × (Fin (k + n) → ℝ)) ↦ (q.1.1, q.2.1) := by
      fun_prop
    have hX : Continuous fun q : (S × ℝ) × (T × ℝ) ↦
        ((1 - q.2.2) * W.left q.1.1 + q.2.2 * W.right q.1.1, ((q.1.1, q.2.1) : S × T)) := by
      fun_prop
    have hz : Continuous fun q : (S × ℝ) × (T × (Fin (k + n) → ℝ)) ↦ q.2.2 := by fun_prop
    have hq := (Q.form.continuous.comp hst).clm_apply hz
    have e : {x : S × ℝ | IsFarBound p σ Q W ε a C D b H x.1 x.2} =
        {x | ∀ q ∈ (univ ×ˢ Metric.sphere 0 1 : Set (T × (Fin (k + n) → ℝ))),
          (Q.acrossProj (x.1, q.1) q.2 = q.2 ∧
            ∀ w, Q.form (x.1, q.1) q.2 (Q.restProj (x.1, q.1) w) = 0) →
            Q.form (x.1, q.1) q.2 q.2 + ε * rowSum p q.2 < 0} ∩
        {x | ∀ q ∈ (univ ×ˢ Metric.sphere 0 1 : Set (T × (Fin (k + n) → ℝ))),
          Q.acrossProj (x.1, q.1) q.2 = q.2 →
            a * unreadSum p q.2 < σ * Q.form (x.1, q.1) q.2 q.2 + C * rowSum p q.2} ∩
        {x | ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (T × ℝ)), True → ∀ r,
          |Q.centre (x.1, q.1) r +
            ((1 - q.2) * W.left x.1 + q.2 * W.right x.1) * Q.speed (x.1, q.1) r| < b} ∩
        {x | ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (T × ℝ)), True →
          W.high x.1 - Q.profile ((1 - q.2) * W.left x.1 + q.2 * W.right x.1, (x.1, q.1)) < H ∧
            Q.profile ((1 - q.2) * W.left x.1 + q.2 * W.right x.1, (x.1, q.1)) - W.low x.1 < H} ∩
        {x | (0 < ε ∧ 0 < a ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ b ∧ 0 ≤ H) ∧
          H + C * (((k + n : ℕ) : ℝ) * (2 + b) ^ 2) < a * D ^ 2 ∧
          1 + b + H / ε < x.2 ∧ 1 + D + b < x.2} :=
      Set.ext fun x ↦
        ⟨fun h ↦ ⟨⟨⟨⟨h.neg, h.confined⟩, fun q hq _ ↦ h.base q hq⟩, fun q hq _ ↦ h.value q hq⟩,
          ⟨h.steep_pos, h.rest_pos, h.share_nonneg, h.room_nonneg, h.base_nonneg,
            h.height_nonneg⟩, h.room, h.gap, h.far⟩,
        fun ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, h₅, h₆, h₇⟩ ↦
          ⟨a₁, a₂, a₃, a₄, a₅, a₆, h₁, h₂, fun q hq ↦ h₃ q hq trivial,
            fun q hq ↦ h₄ q hq trivial, h₅, h₆, h₇⟩⟩
    rw [e]
    refine ((((isOpen_setOf_forall_imp hK ?_ ?_).inter (isOpen_setOf_forall_imp hK ?_ ?_)).inter
      (isOpen_setOf_forall_imp hK' ?_ ?_)).inter (isOpen_setOf_forall_imp hK' ?_ ?_)).inter ?_
    · simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_eq ((Q.acrossProj.continuous.comp hst).clm_apply hz) hz).inter
        (isClosed_iInter fun w ↦ isClosed_eq (hq.clm_apply
          ((Q.restProj.continuous.comp hst).clm_apply continuous_const)) continuous_const)
    · exact isOpen_lt ((hq.clm_apply hz).add
        (continuous_const.mul (continuous_rowSum.comp hz))) continuous_const
    · exact isClosed_eq ((Q.acrossProj.continuous.comp hst).clm_apply hz) hz
    · exact isOpen_lt (continuous_const.mul (continuous_unreadSum.comp hz))
        ((continuous_const.mul (hq.clm_apply hz)).add
          (continuous_const.mul (continuous_rowSum.comp hz)))
    · simp
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun r ↦ isOpen_lt (by fun_prop) continuous_const
    · simp
    · exact (isOpen_lt ((W.high.continuous.comp (continuous_fst.comp continuous_fst)).sub
        (Q.profile.continuous.comp hX)) continuous_const).inter
          (isOpen_lt ((Q.profile.continuous.comp hX).sub
            (W.low.continuous.comp (continuous_fst.comp continuous_fst))) continuous_const)
    · by_cases h : (0 < ε ∧ 0 < a ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ b ∧ 0 ≤ H) ∧
          H + C * (((k + n : ℕ) : ℝ) * (2 + b) ^ 2) < a * D ^ 2
      · convert (isOpen_lt (continuous_const (y := 1 + b + H / ε)) continuous_snd).inter
          (isOpen_lt (continuous_const (y := 1 + D + b)) (continuous_snd (X := S)))
        exact Set.ext fun x ↦ ⟨fun hx ↦ hx.2.2, fun hx ↦ ⟨h.1, h.2, hx⟩⟩
      · convert isOpen_empty
        exact eq_empty_iff_forall_notMem.2 fun x hx ↦ h ⟨hx.1, hx.2.1⟩
  simp only [IsFar, Set.ofPred_exists]
  exact isOpen_iUnion fun ε ↦ isOpen_iUnion fun a ↦ isOpen_iUnion fun C ↦ isOpen_iUnion fun D ↦
    isOpen_iUnion fun b ↦ isOpen_iUnion fun H ↦ key ε a C D b H

/-- **Some number is far enough.** -/
theorem SaddlePath.IsSaddle.exists_isFar (h : Q.IsSaddle p σ) (W : AxisWindow S) (s : S) :
    ∃ N, IsFar p σ Q W s N := by
  set K : Set (T × (Fin (k + n) → ℝ)) := univ ×ˢ Metric.sphere 0 1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  have hK' : IsCompact (univ ×ˢ Icc 0 1 : Set (T × ℝ)) := isCompact_univ.prod isCompact_Icc
  have hst : Continuous fun q : T × (Fin (k + n) → ℝ) ↦ ((s, q.1) : S × T) := by fun_prop
  have hform : Continuous fun q : T × (Fin (k + n) → ℝ) ↦ Q.form (s, q.1) q.2 q.2 :=
    ((Q.form.continuous.comp hst).clm_apply continuous_snd).clm_apply continuous_snd
  have hacr : IsClosed {q : T × (Fin (k + n) → ℝ) | Q.acrossProj (s, q.1) q.2 = q.2} :=
    isClosed_eq ((Q.acrossProj.continuous.comp hst).clm_apply continuous_snd) continuous_snd
  have hrow : ∀ z : Fin (k + n) → ℝ, 0 ≤ rowSum p z := fun z ↦
    Finset.sum_nonneg fun r _ ↦ by split_ifs <;> positivity
  have hne : ∀ q ∈ K, q.2 ≠ 0 := fun q hq ↦ ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩
  -- steep: on the compact set of stationary unit vectors the form is negative
  obtain ⟨ε, hε, hneg⟩ : ∃ ε > 0, ∀ q ∈ K, (Q.acrossProj (s, q.1) q.2 = q.2 ∧
      ∀ w, Q.form (s, q.1) q.2 (Q.restProj (s, q.1) w) = 0) →
        Q.form (s, q.1) q.2 q.2 + ε * rowSum p q.2 < 0 := by
    have hop : IsOpen {ε : ℝ | ∀ q ∈ K, (Q.acrossProj (s, q.1) q.2 = q.2 ∧
        ∀ w, Q.form (s, q.1) q.2 (Q.restProj (s, q.1) w) = 0) →
          Q.form (s, q.1) q.2 q.2 + ε * rowSum p q.2 < 0} := by
      refine isOpen_setOf_forall_imp hK ?_ (isOpen_lt ((hform.comp continuous_snd).add
        (continuous_fst.mul (continuous_rowSum.comp (continuous_snd.comp continuous_snd))))
          continuous_const)
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (hacr.preimage continuous_snd).inter (isClosed_iInter fun w ↦ isClosed_eq
        ((((Q.form.continuous.comp hst).clm_apply continuous_snd).clm_apply
          ((Q.restProj.continuous.comp hst).clm_apply continuous_const)).comp continuous_snd)
            continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hop 0 fun q hq hc ↦ by
      simpa using h.neg _ _ hc.1 hc.2 (hne q hq)
    exact ⟨δ / 2, half_pos hδ, hball (by simp [abs_of_pos hδ, hδ])⟩
  -- the share: off the rows the form has the sign
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ q ∈ K, Q.acrossProj (s, q.1) q.2 = q.2 →
      0 < σ * Q.form (s, q.1) q.2 q.2 + C * rowSum p q.2 := by
    have hcov : K ∩ {q | Q.acrossProj (s, q.1) q.2 = q.2} ⊆
        ⋃ C : ℕ, {q | 0 < σ * Q.form (s, q.1) q.2 q.2 + C * rowSum p q.2} := fun q hq ↦ by
      refine mem_iUnion.2 ?_
      rcases (hrow q.2).eq_or_lt with h0 | h0
      · refine ⟨0, ?_⟩
        have hz : ∀ r, IsLowerRow p r → q.2 r = 0 := fun r hr ↦ by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by split_ifs <;> positivity).1 h0.symm
            r (Finset.mem_univ r)
          simpa [hr] using this
        simpa using h.rest_pos _ _ (h.rest_fix _ _ hq.2 hz) (hne q hq.1)
      · obtain ⟨C, hC⟩ := exists_nat_gt (-(σ * Q.form (s, q.1) q.2 q.2) / rowSum p q.2)
        exact ⟨C, by simpa [mem_ofPred_eq, neg_lt_iff_pos_add'] using (div_lt_iff₀ h0).1 hC⟩
    obtain ⟨C, hC⟩ := (hK.inter_right hacr).elim_directed_cover _
      (fun C : ℕ ↦ isOpen_lt continuous_const ((continuous_const.mul hform).add
        (continuous_const.mul (continuous_rowSum.comp continuous_snd)))) hcov
      (Monotone.directed_le fun C C' hCC q hq ↦ hq.trans_le (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCC) (hrow q.2))))
    exact ⟨C, fun q hq hq' ↦ hC ⟨hq, hq'⟩⟩
  obtain ⟨a, ha, hconf⟩ : ∃ a > 0, ∀ q ∈ K, Q.acrossProj (s, q.1) q.2 = q.2 →
      a * unreadSum p q.2 < σ * Q.form (s, q.1) q.2 q.2 + C * rowSum p q.2 := by
    have hop : IsOpen {a : ℝ | ∀ q ∈ K, Q.acrossProj (s, q.1) q.2 = q.2 →
        a * unreadSum p q.2 < σ * Q.form (s, q.1) q.2 q.2 + C * rowSum p q.2} :=
      isOpen_setOf_forall_imp hK (hacr.preimage continuous_snd) (isOpen_lt
        (continuous_fst.mul (continuous_unreadSum.comp (continuous_snd.comp continuous_snd)))
        (((continuous_const.mul hform).add (continuous_const.mul
          (continuous_rowSum.comp continuous_snd))).comp continuous_snd))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hop 0 fun q hq hc ↦ by simpa using hC q hq hc
    exact ⟨δ / 2, half_pos hδ, hball (by simp [abs_of_pos hδ, hδ])⟩
  obtain ⟨b, hb⟩ := hK'.exists_bound_of_continuousOn (f := fun q : T × ℝ ↦
    fun r ↦ Q.centre (s, q.1) r + ((1 - q.2) * W.left s + q.2 * W.right s) * Q.speed (s, q.1) r)
    (by fun_prop)
  obtain ⟨H, hH⟩ := hK'.exists_bound_of_continuousOn (f := fun q : T × ℝ ↦
    (W.high s - Q.profile ((1 - q.2) * W.left s + q.2 * W.right s, (s, q.1)),
      Q.profile ((1 - q.2) * W.left s + q.2 * W.right s, (s, q.1)) - W.low s)) (by fun_prop)
  set b' := |b| + 1
  set H' := |H| + 1
  set D := (H' + C * (((k + n : ℕ) : ℝ) * (2 + b') ^ 2) + 1) / a + 1
  have hnum : 0 ≤ H' + C * (((k + n : ℕ) : ℝ) * (2 + b') ^ 2) := by positivity
  refine ⟨max (1 + b' + H' / ε) (1 + D + b') + 1, ε, a, C, D, b', H', hε, ha, C.cast_nonneg,
    by positivity, by positivity, by positivity, hneg, hconf, fun q hq r ↦ ?_, fun q hq ↦ ?_, ?_,
    (le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  · exact ((norm_le_pi_norm (f := fun r ↦ Q.centre (s, q.1) r +
      ((1 - q.2) * W.left s + q.2 * W.right s) * Q.speed (s, q.1) r) r).trans (hb q hq)).trans_lt
      ((le_abs_self b).trans_lt (lt_add_one _))
  · have := (Prod.norm_def _).symm.trans_le (hH q hq)
    simp only [Real.norm_eq_abs, max_le_iff, abs_le] at this
    constructor <;> linarith [this.1.2, this.2.2, le_abs_self H]
  · have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
    have h₁ : H' + C * (((k + n : ℕ) : ℝ) * (2 + b') ^ 2) + 1 ≤ a * D := by
      simp only [D, mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hD (mul_nonneg ha.le (zero_le_one.trans hD))]

omit [CompactSpace T] in
/-- **Between wide far walls the members are walled**: the intervals of the rows beyond the number
and within a multiple of one more, those which are not read beyond that multiple of its square. -/
theorem IsFar.exists_isWalled_wide (hQ : Q.IsSaddle p σ) {s : S} {N : ℝ} (h : IsFar p σ Q W s N)
    (τ : T) {c : ℝ} (hc : 1 ≤ c) {K : Fin (k + (n + 1)) → ℕ} {side : ∀ i, Fin (K i + 1) → Bool}
    (lo hi : ∀ i, Fin (K i + 1) → ℝ)
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      W.left s ≤ lo r.castSucc 0 ∧ hi r.castSucc (Fin.last _) ≤ W.right s)
    (hlast : W.low s ≤ lo (Fin.last (k + n)) 0 ∧ hi (Fin.last (k + n)) (Fin.last _) ≤ W.high s)
    (hrow : ∀ r, IsLowerRow p r → (-(c * (N + 1)) ≤ lo r.castSucc 0 ∧
      hi r.castSucc (Fin.last _) ≤ c * (N + 1)) ∧ ∀ j,
        (side r.castSucc j = true → N ≤ lo r.castSucc j) ∧
        (side r.castSucc j = false → hi r.castSucc j ≤ -N))
    (hunread : ∀ r, IsUnread p r → ∀ j, (side r.castSucc j = true →
        c * N ^ 2 ≤ lo r.castSucc j) ∧
      (side r.castSucc j = false → hi r.castSucc j ≤ -(c * N ^ 2))) :
    ∃ B, IsWalled p side B (Q.member (s, τ) lo hi) ∧ B.left = W.left s ∧ B.right = W.right s := by
  obtain ⟨ε, a, C, D, b, H, h⟩ := h
  have hN : 1 < N := by linarith [h.far, h.room_nonneg, h.base_nonneg]
  have hwin : ∀ X ∈ Icc (W.left s) (W.right s), ∃ θ ∈ Icc (0 : ℝ) 1,
      X = (1 - θ) * W.left s + θ * W.right s := fun X hX ↦ by
    rw [← segment_eq_Icc (hX.1.trans hX.2), segment_eq_image] at hX
    obtain ⟨θ, hθ, rfl⟩ := hX
    exact ⟨θ, hθ, rfl⟩
  have hbase : ∀ X ∈ Icc (W.left s) (W.right s), ∀ r,
      |Q.centre (s, τ) r + X * Q.speed (s, τ) r| < b := fun X hX r ↦ by
    obtain ⟨θ, hθ, rfl⟩ := hwin X hX
    exact h.base (τ, θ) ⟨trivial, hθ⟩ r
  have hval : ∀ X ∈ Icc (W.left s) (W.right s), W.high s - Q.profile (X, (s, τ)) < H ∧
      Q.profile (X, (s, τ)) - W.low s < H := fun X hX ↦ by
    obtain ⟨θ, hθ, rfl⟩ := hwin X hX
    exact h.value (τ, θ) ⟨trivial, hθ⟩
  -- the bounds on unit vectors are those on all
  have hscale : ∀ z : Fin (k + n) → ℝ, z ≠ 0 → ∃ (c : ℝ) (u : Fin (k + n) → ℝ),
      0 < c ∧ ‖u‖ = 1 ∧ z = c • u := fun z hz ↦
    ⟨‖z‖, ‖z‖⁻¹ • z, norm_pos_iff.2 hz, by simp [norm_smul, hz], by simp [hz]⟩
  have hsum : ∀ (P : Fin (k + n) → Prop) [DecidablePred P] (c : ℝ) (u : Fin (k + n) → ℝ),
      (∑ r, if P r then (c • u) r ^ 2 else 0) = c ^ 2 * ∑ r, if P r then u r ^ 2 else 0 :=
    fun P _ c u ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp [mul_pow]
  refine ⟨⟨W.left s, W.right s, c * (N + 1) + b, H, ε, N - b, c * (N * D)⟩,
    { pos := hQ.pos
      centre_axis := hQ.centre_axis _
      speed_axis := hQ.speed_axis _
      across_axis := fun z hz ↦ hQ.across_axis _ z hz
      onto := fun v ↦ hQ.onto _ v
      symm := hQ.symm _
      steep_pos := h.steep_pos
      gap_nonneg := by linarith [h.gap, div_nonneg h.height_nonneg h.steep_pos.le]
      axis_span := haxis
      row_span := fun r hr X hX ↦ ?_
      high := fun X hX ↦ ?_
      rise := fun X hX ↦ ?_
      row := fun r hr j X hX ↦ ?_
      avoid := fun r hr j X hX ↦ ?_
      neg := fun z hz hst r hr ↦ ?_
      confined := fun z hz hrows hform r hr ↦ ?_ }, rfl, rfl⟩
  · obtain ⟨l₁, l₂⟩ := abs_lt.1 (hbase X hX r)
    simp only [BoxMember.base, SaddlePath.member]
    constructor <;> linarith [(hrow r hr).1.1, (hrow r hr).1.2]
  · obtain ⟨v₁, v₂⟩ := hval X hX
    simp only [SaddlePath.member]
    constructor <;> linarith [hlast.1, hlast.2]
  · have hg : H / ε ≤ N - b := by linarith [h.gap]
    have hg' : H ≤ ε * (N - b) := by rwa [div_le_iff₀' h.steep_pos] at hg
    have h1 : 1 ≤ N - b := by linarith [h.gap, div_nonneg h.height_nonneg h.steep_pos.le]
    simp only [SaddlePath.member]
    nlinarith [(hval X hX).2, hlast.1, mul_le_mul_of_nonneg_left h1
      (mul_nonneg h.steep_pos.le (zero_le_one.trans h1))]
  · obtain ⟨l₁, l₂⟩ := abs_lt.1 (hbase X hX r)
    simp only [BoxMember.base, SaddlePath.member]
    constructor <;> intro hs <;> [have := ((hrow r hr).2 j).1 hs; have := ((hrow r hr).2 j).2 hs]
      <;> linarith
  · obtain ⟨l₁, l₂⟩ := abs_lt.1 (hbase X hX r)
    have hND : c * (N * D) < c * N ^ 2 - b := by
      have h₀ : N * D + b < N ^ 2 := by nlinarith [h.far, h.base_nonneg]
      nlinarith [mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.2 hc), h.base_nonneg]
    simp only [BoxMember.base, SaddlePath.member]
    constructor <;> intro hs <;> [have := (hunread r hr j).1 hs; have := (hunread r hr j).2 hs]
      <;> linarith
  · replace hz : Q.acrossProj (s, τ) z = z := hz
    have hst' : ∀ w, Q.form (s, τ) z (Q.restProj (s, τ) w) = 0 := fun w ↦
      hst _ (hQ.rest_mem _ w).1 (hQ.rest_mem _ w).2
    show Q.form (s, τ) z z ≤ -(ε * z r ^ 2)
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    obtain ⟨c, u, hc, hu, rfl⟩ := hscale z hz0
    have hu' := h.neg (τ, u) ⟨trivial, by simpa using hu⟩
      ⟨smul_right_injective _ hc.ne' (by simpa [map_smul] using hz), fun w ↦ by
        simpa [hc.ne'] using hst' w⟩
    have hr' : u r ^ 2 ≤ rowSum p u := le_of_eq_of_le (if_pos hr).symm (Finset.single_le_sum
      (f := fun r ↦ if IsLowerRow p r then u r ^ 2 else 0)
      (fun a _ ↦ by split_ifs <;> positivity) (Finset.mem_univ r))
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, Pi.smul_apply, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hr' (mul_nonneg h.steep_pos.le (sq_nonneg c)),
      mul_le_mul_of_nonneg_left hu'.le (sq_nonneg c)]
  · replace hz : Q.acrossProj (s, τ) z = z := hz
    dsimp only [SaddlePath.member] at hrows hform ⊢
    replace hform : σ * Q.form (s, τ) z z ≤ H := (le_abs_self _).trans
      (((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) hQ.abs_sign)).trans hform)
    have hc₀ : 0 ≤ c := zero_le_one.trans hc
    have hND : 0 ≤ c * (N * D) :=
      mul_nonneg hc₀ (mul_nonneg (zero_le_one.trans hN.le) h.room_nonneg)
    -- the form and the rows bound the coordinates which are not read
    have hq : a * unreadSum p z ≤ σ * Q.form (s, τ) z z + C * rowSum p z := by
      rw [unreadSum, rowSum]
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      obtain ⟨c, u, hc, hu, rfl⟩ := hscale z hz0
      have hu' := h.confined (τ, u) ⟨trivial, by simpa using hu⟩
        (smul_right_injective _ hc.ne' (by simpa [map_smul] using hz))
      rw [rowSum, unreadSum] at hu'
      rw [hsum, hsum]
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hu'.le (sq_nonneg c)]
    have hsq : rowSum p z ≤ ((k + n : ℕ) : ℝ) * (c * (N + 1 + b)) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ ((c * (N + 1 + b)) ^ 2) fun r _ ↦ ?_).trans (by simp)
      split_ifs with hlr
      · have hb := mul_le_mul_of_nonneg_right hc h.base_nonneg
        exact sq_le_sq' (by linarith [(abs_le.1 (hrows r hlr)).1])
          (by linarith [(abs_le.1 (hrows r hlr)).2])
      · positivity
    have hone : z r ^ 2 ≤ unreadSum p z := le_of_eq_of_le (if_pos hr).symm
      (Finset.single_le_sum (f := fun r ↦ if IsUnread p r then z r ^ 2 else 0)
        (fun a _ ↦ by split_ifs <;> positivity) (Finset.mem_univ r))
    refine abs_le_of_sq_le_sq ?_ hND
    refine le_of_mul_le_mul_left ?_ h.rest_pos
    have hm : (c * (N + 1 + b)) ^ 2 ≤ (c * N) ^ 2 * (2 + b) ^ 2 := by
      rw [← mul_pow, mul_assoc]
      exact pow_le_pow_left₀ (mul_nonneg hc₀ (by linarith [h.base_nonneg]))
        (mul_le_mul_of_nonneg_left (by nlinarith [h.base_nonneg]) hc₀) 2
    have h₁ := mul_le_mul_of_nonneg_left h.room.le (sq_nonneg (c * N))
    have h₂ := mul_le_mul_of_nonneg_left (hsq.trans
      (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (k + n) : (0 : ℝ) ≤ (k + n : ℕ))))
      h.share_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hone h.rest_pos.le,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) (one_le_mul_of_one_le_of_one_le hc hN.le))
        h.height_nonneg]

omit [CompactSpace T] in
/-- **Between far walls the members are walled**: the intervals of the rows beyond the number and
within one more, those which are not read beyond its square. -/
theorem IsFar.exists_isWalled (hQ : Q.IsSaddle p σ) {s : S} {N : ℝ} (h : IsFar p σ Q W s N)
    (τ : T) {K : Fin (k + (n + 1)) → ℕ} {side : ∀ i, Fin (K i + 1) → Bool}
    (lo hi : ∀ i, Fin (K i + 1) → ℝ)
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      W.left s ≤ lo r.castSucc 0 ∧ hi r.castSucc (Fin.last _) ≤ W.right s)
    (hlast : W.low s ≤ lo (Fin.last (k + n)) 0 ∧ hi (Fin.last (k + n)) (Fin.last _) ≤ W.high s)
    (hrow : ∀ r, IsLowerRow p r → (-(N + 1) ≤ lo r.castSucc 0 ∧
      hi r.castSucc (Fin.last _) ≤ N + 1) ∧ ∀ j, (side r.castSucc j = true → N ≤ lo r.castSucc j) ∧
        (side r.castSucc j = false → hi r.castSucc j ≤ -N))
    (hunread : ∀ r, IsUnread p r → ∀ j, (side r.castSucc j = true → N ^ 2 ≤ lo r.castSucc j) ∧
      (side r.castSucc j = false → hi r.castSucc j ≤ -N ^ 2)) :
    ∃ B, IsWalled p side B (Q.member (s, τ) lo hi) ∧ B.left = W.left s ∧ B.right = W.right s :=
  h.exists_isWalled_wide hQ τ le_rfl lo hi haxis hlast
    (fun r hr ↦ by simpa using hrow r hr) fun r hr ↦ by simpa using hunread r hr

end TangleGeneral.Higher

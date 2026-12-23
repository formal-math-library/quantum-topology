import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Switching a crossing

The model of a crossing with the first strand lowered becomes, after a vertical isotopy supported
in the cube and a quarter turn about the vertical axis, the model of a crossing; the quarter turn
exchanges the two smoothings. So at a parameter equal to its inverse switching a crossing does not
change the skein class.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The crossing with the first strand lowered under the origin. -/
def loweredModel : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = -bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0}

/-- The quarter turn about the vertical axis. -/
def quarterTurn : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[-p 1, p 0, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun p => !₂[p 1, -p 0, p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

lemma quarterTurn_zero (p : EuclideanSpace ℝ (Fin 3)) : quarterTurn p 0 = -p 1 := rfl

lemma quarterTurn_one (p : EuclideanSpace ℝ (Fin 3)) : quarterTurn p 1 = p 0 := rfl

lemma quarterTurn_two (p : EuclideanSpace ℝ (Fin 3)) : quarterTurn p 2 = p 2 := rfl

lemma quarterTurn_mem_modelBox {p : EuclideanSpace ℝ (Fin 3)} :
    quarterTurn p ∈ modelBox ↔ p ∈ modelBox := by
  constructor <;> intro h i <;> fin_cases i
  · simpa [quarterTurn_one] using h 1
  · simpa [quarterTurn_zero] using h 0
  · simpa [quarterTurn_two] using h 2
  · simpa [quarterTurn_zero] using h 1
  · simpa [quarterTurn_one] using h 0
  · simpa [quarterTurn_two] using h 2

lemma image_quarterTurn_inter_modelBox (S : Set (EuclideanSpace ℝ (Fin 3))) :
    quarterTurn '' (S ∩ modelBox) = (quarterTurn '' S) ∩ modelBox := by
  ext p
  simp only [mem_image, mem_inter_iff]
  exact ⟨fun ⟨q, ⟨h1, h2⟩, e⟩ => ⟨⟨q, h1, e⟩, e ▸ quarterTurn_mem_modelBox.2 h2⟩,
    fun ⟨⟨q, h1, e⟩, h2⟩ => ⟨q, ⟨h1, quarterTurn_mem_modelBox.1 (e ▸ h2)⟩, e⟩⟩

lemma exists_quarterTurn_eq (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ q, quarterTurn q = p ∧ p 0 = -q 1 ∧ p 1 = q 0 ∧ p 2 = q 2 :=
  ⟨quarterTurn.symm p, quarterTurn.apply_symm_apply p, by
    conv_lhs => rw [← quarterTurn.apply_symm_apply p]
    rfl, by
    conv_lhs => rw [← quarterTurn.apply_symm_apply p]
    rfl, by
    conv_lhs => rw [← quarterTurn.apply_symm_apply p]
    rfl⟩

lemma quarterTurn_image_smoothingModelA :
    quarterTurn '' smoothingModelA = smoothingModelB := by
  ext p
  obtain ⟨q, rfl, h0, h1, h2⟩ := exists_quarterTurn_eq p
  rw [quarterTurn.injective.mem_set_image]
  simp only [smoothingModelA, smoothingModelB, mem_ofPred_eq, h0, h1, h2]
  rw [show (-q 1 - q 0) ^ 2 = (q 0 + q 1) ^ 2 by ring, neg_mul, neg_eq_iff_eq_neg, mul_comm (q 1)]

lemma quarterTurn_image_smoothingModelB :
    quarterTurn '' smoothingModelB = smoothingModelA := by
  ext p
  obtain ⟨q, rfl, h0, h1, h2⟩ := exists_quarterTurn_eq p
  rw [quarterTurn.injective.mem_set_image]
  simp only [smoothingModelA, smoothingModelB, mem_ofPred_eq, h0, h1, h2]
  rw [show (-q 1 + q 0) ^ 2 = (q 0 - q 1) ^ 2 by ring, neg_mul, neg_inj, mul_comm (q 1)]

lemma isPositiveEmbedding_quarterTurn :
    IsPositiveEmbedding (standardOrientation 3) quarterTurn := by
  have hdet : 0 < Matrix.det (Matrix.of fun i j => quarterTurn (EuclideanSpace.single j 1) i) := by
    simp [Matrix.det_fin_three, quarterTurn_zero, quarterTurn_one, quarterTurn_two]
  refine ⟨quarterTurn.toHomeomorph.isOpenEmbedding, quarterTurn.contDiff.contMDiff,
    finrank_euclideanSpace_fin, fun p => ?_⟩
  have := Closure.isPositiveFrame_affine 0 quarterTurn hdet finrank_euclideanSpace_fin p
  simpa using this

lemma quarterTurn_vertical : quarterTurn vertical = vertical := by
  ext i
  fin_cases i <;> simp [vertical, quarterTurn_zero, quarterTurn_one, quarterTurn_two]

/-- The vertical cut-off of the lift. -/
def liftCutoff : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

/-- The vertical displacement lifting the origin. -/
def liftAmount (p : EuclideanSpace ℝ (Fin 3)) : ℝ := bend (p 0 ^ 2 + p 1 ^ 2) * liftCutoff (p 2)

/-- Moves the point by the multiple `c` of the displacement. -/
def liftBy (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + (c * liftAmount p) • vertical

lemma contDiff_liftBy : ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 3) => liftBy r.1 r.2 := by
  have hb : ContDiff ℝ ∞ bend := (Real.smoothTransition.contDiff.comp (by fun_prop)).div_const _
  have hl : ContDiff ℝ ∞ liftAmount :=
    (hb.comp (by fun_prop)).mul (liftCutoff.contDiff.comp (by fun_prop))
  exact contDiff_snd.add ((contDiff_fst.mul (hl.comp contDiff_snd)).smul contDiff_const)

lemma liftBy_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    liftBy c p = !₂[p 0, p 1, p 2 + c * liftAmount p] := by
  ext i; fin_cases i <;> simp [liftBy, vertical]

/-- A bound on the slope of the vertical cut-off. -/
lemma exists_slope_bound : ∃ N : ℕ, 0 < N ∧ ∀ z, |deriv liftCutoff z| < N := by
  obtain ⟨C, hC⟩ := ((liftCutoff.contDiff (n := 1)).continuous_deriv (le_refl _)
    ).bounded_above_of_compact_support liftCutoff.hasCompactSupport.deriv
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  exact ⟨N, Nat.cast_pos.1 ((le_max_right _ _).trans_lt hN),
    fun z => ((hC z).trans (le_max_left _ _)).trans_lt hN⟩

/-- A fixed number of steps in which the origin is lifted. -/
def liftSteps : ℕ := exists_slope_bound.choose

lemma liftSteps_pos : 0 < liftSteps := exists_slope_bound.choose_spec.1

lemma hasDerivAt_liftCoord (c b z : ℝ) : HasDerivAt (fun z => z + c * (b * liftCutoff z))
    (1 + c * (b * deriv liftCutoff z)) z :=
  (hasDerivAt_id z).add ((((liftCutoff.contDiff (n := 1)).differentiable (by simp) z
    ).hasDerivAt.const_mul b).const_mul c)

lemma liftCoord_deriv_pos {c : ℝ} (hc : c ∈ Icc 0 (1 / (liftSteps : ℝ))) {b : ℝ}
    (hb : b ∈ Icc 0 (1 / 2 : ℝ)) (z : ℝ) : 0 < 1 + c * (b * deriv liftCutoff z) := by
  have hN : (0 : ℝ) < liftSteps := Nat.cast_pos.2 liftSteps_pos
  have h0 : |deriv liftCutoff z| < liftSteps := exists_slope_bound.choose_spec.2 z
  have h1 := abs_lt.1 h0
  have hcN : c * liftSteps ≤ 1 := (le_div_iff₀ hN).1 hc.2
  have h2 := mul_le_mul_of_nonneg_left h1.1.le (mul_nonneg hc.1 hb.1)
  have h3 := mul_le_mul hcN hb.2 hb.1 zero_le_one
  nlinarith

lemma bend_sq_mem (p : EuclideanSpace ℝ (Fin 3)) :
    bend (p 0 ^ 2 + p 1 ^ 2) ∈ Icc 0 (1 / 2 : ℝ) :=
  ⟨bend_nonneg _, (bend_le _).trans (by norm_num)⟩

lemma strictMono_liftBy_coord {c : ℝ} (hc : c ∈ Icc 0 (1 / (liftSteps : ℝ))) {b : ℝ}
    (hb : b ∈ Icc 0 (1 / 2 : ℝ)) : StrictMono fun z => z + c * (b * liftCutoff z) :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_liftCoord c b z).deriv]; exact liftCoord_deriv_pos hc hb z

lemma injective_liftBy {c : ℝ} (hc : c ∈ Icc 0 (1 / (liftSteps : ℝ))) : Injective (liftBy c) := by
  intro p q h
  have e : ∀ i, liftBy c p i = liftBy c q i := fun i => by rw [h]
  have e0 : p 0 = q 0 := by simpa [liftBy_apply] using e 0
  have e1 : p 1 = q 1 := by simpa [liftBy_apply] using e 1
  have e2 : p 2 = q 2 := (strictMono_liftBy_coord hc (bend_sq_mem p)).injective
    (by simpa [liftBy_apply, liftAmount, e0, e1] using e 2)
  ext i; fin_cases i <;> assumption

lemma injective_fderiv_liftBy {c : ℝ} (hc : c ∈ Icc 0 (1 / (liftSteps : ℝ)))
    (p : EuclideanSpace ℝ (Fin 3)) : Injective (fderiv ℝ (liftBy c) p) := by
  have hsm : ContDiff ℝ ∞ (liftBy c) := contDiff_liftBy.comp (contDiff_const.prodMk contDiff_id)
  have hd := (hsm.differentiable (by simp) p).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun q => liftBy c q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (liftBy c) p)) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd
  have h01 : ∀ i : Fin 3, i ≠ 2 → v i = 0 := fun i hi => by
    have h := DFunLike.congr_fun ((hcoord i).unique (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      ).congr_of_eventuallyEq (.of_forall fun q => by fin_cases i <;> simp_all [liftBy_apply]))) v
    exact h.symm.trans (by simp [hv])
  have h2 : v 2 = 0 := by
    -- along the vertical line the third coordinate is increasing
    have hv2 : v = v 2 • vertical := by
      ext i; fin_cases i <;> simp [vertical, h01]
    have hline : HasDerivAt (fun s : ℝ => p + s • vertical) vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
    have h3 : HasDerivAt (fun s : ℝ => liftBy c (p + s • vertical) 2)
        (fderiv ℝ (liftBy c) p vertical 2) 0 :=
      (hcoord 2).comp_hasDerivAt_of_eq 0 hline (by simp)
    have hpos : 0 < deriv (fun s : ℝ => liftBy c (p + s • vertical) 2) 0 := by
      have hf : (fun s : ℝ => liftBy c (p + s • vertical) 2) =
          fun s => (p 2 + s) + c * (bend (p 0 ^ 2 + p 1 ^ 2) * liftCutoff (p 2 + s)) := by
        funext s; simp [liftBy_apply, liftAmount, vertical]
      rw [hf, deriv_comp_const_add (f := fun z => z + c *
          (bend (p 0 ^ 2 + p 1 ^ 2) * liftCutoff z)),
        add_zero]
      rw [(hasDerivAt_liftCoord _ _ _).deriv]
      exact liftCoord_deriv_pos hc (bend_sq_mem p) _
    rw [h3.deriv] at hpos
    have : v 2 * fderiv ℝ (liftBy c) p vertical 2 = 0 := by
      rw [← smul_eq_mul, ← PiLp.smul_apply, ← map_smul, ← hv2, hv]; rfl
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  ext i; fin_cases i
  exacts [h01 0 (by decide), h01 1 (by decide), h2]

/-- The isotopy lifting the origin, in small steps. -/
def liftIsotopy (s : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  (liftBy (Real.smoothTransition s / liftSteps))^[liftSteps]

lemma liftStep_mem (s : ℝ) :
    Real.smoothTransition s / liftSteps ∈ Icc (0 : ℝ) (1 / (liftSteps : ℝ)) :=
  ⟨div_nonneg (Real.smoothTransition.nonneg _) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) (Nat.cast_nonneg _)⟩

lemma contDiff_liftIsotopy :
    ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 3) => liftIsotopy r.1 r.2 := by
  suffices ∀ (N : ℝ) (k : ℕ), ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (liftBy (Real.smoothTransition r.1 / N))^[k] r.2 from this _ _
  intro N k
  induction k with
  | zero => exact contDiff_snd
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    exact contDiff_liftBy.comp
      (((Real.smoothTransition.contDiff.comp contDiff_fst).div_const N).prodMk ih)

lemma injective_liftIsotopy (s : ℝ) : Injective (liftIsotopy s) :=
  (injective_liftBy (liftStep_mem s)).iterate _

/-- The compact set outside which the lift is the identity. -/
def liftSupport : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 1 / 2 ∧ |p 1| ≤ 1 / 2 ∧ |p 2| ≤ 3 / 4}

lemma liftBy_eq_self {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ liftSupport) :
    liftBy c p = p := by
  have h0 : liftAmount p = 0 := by
    simp only [liftSupport, mem_ofPred_eq, not_and_or, not_le] at hp
    rcases hp with h | h | h
    · rw [liftAmount, bend_eq_zero (by nlinarith [sq_abs (p 0), sq_nonneg (p 1)]), zero_mul]
    · rw [liftAmount, bend_eq_zero (by nlinarith [sq_abs (p 1), sq_nonneg (p 0)]), zero_mul]
    · rw [liftAmount, liftCutoff.zero_of_le_dist (by simpa [liftCutoff] using h.le), mul_zero]
  simp [liftBy, h0]

lemma liftIsotopy_eq_self (s : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ liftSupport) :
    liftIsotopy s p = p := iterate_fixed (liftBy_eq_self hp) _

/-- Near the horizontal plane the lift is a vertical translation by the bump. -/
lemma liftIsotopy_one_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : |p 2| < 1 / 8) :
    liftIsotopy 1 p = p + bend (p 0 ^ 2 + p 1 ^ 2) • vertical := by
  have hN : (0 : ℝ) < liftSteps := Nat.cast_pos.2 liftSteps_pos
  set c : ℝ := 1 / (liftSteps : ℝ)
  set b := bend (p 0 ^ 2 + p 1 ^ 2)
  have key : ∀ k : ℕ, k ≤ liftSteps → (liftBy c)^[k] p = p + (k * c * b) • vertical := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Function.comp_apply, ih (by omega)]
      have hkc : (k : ℝ) * c ≤ 1 := by
        rw [mul_one_div, div_le_one hN]; exact_mod_cast (by omega : k ≤ liftSteps)
      have hkb : |(k : ℝ) * c * b| ≤ 1 / 16 := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (bend_nonneg _))]
        exact (mul_le_of_le_one_left (bend_nonneg _) hkc).trans (bend_le _)
      set q := p + ((k : ℝ) * c * b) • vertical
      have e0 : q 0 = p 0 := by simp [q, vertical]
      have e1 : q 1 = p 1 := by simp [q, vertical]
      have e2 : q 2 = p 2 + k * c * b := by simp [q, vertical]
      have hcut : liftCutoff (q 2) = 1 := liftCutoff.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_0_eq_abs, e2]
        show _ ≤ (1 / 4 : ℝ)
        linarith [abs_add_le (p 2) (k * c * b)])
      rw [liftBy, liftAmount, hcut, e0, e1, mul_one, add_assoc, ← add_smul]
      congr 2
      push_cast; ring
  have h := key liftSteps le_rfl
  rw [show (liftSteps : ℝ) * c = 1 by simp [c, hN.ne'], one_mul] at h
  rw [liftIsotopy, Real.smoothTransition.one]
  exact h

lemma fderiv_liftIsotopy_one_vertical {p : EuclideanSpace ℝ (Fin 3)} (hp : |p 2| < 1 / 8) :
    fderiv ℝ (liftIsotopy 1) p vertical = vertical := by
  have hd := ((contDiff_liftIsotopy.comp (contDiff_const.prodMk contDiff_id)).differentiable
    (by simp) p).hasFDerivAt (f := liftIsotopy 1)
  have hline : HasDerivAt (fun s : ℝ => p + s • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
  refine (hd.comp_hasDerivAt_of_eq 0 hline (by simp)).unique ?_
  refine ((hline.add_const (bend (p 0 ^ 2 + p 1 ^ 2) • vertical))).congr_of_eventuallyEq ?_
  filter_upwards [(show ContinuousAt (fun s : ℝ => |p 2 + s|) 0 by fun_prop).eventually_lt_const
    (show |p 2 + 0| < 1 / 8 by simpa using hp)] with s hs
  show liftIsotopy 1 (p + s • vertical) = _
  rw [liftIsotopy_one_eq (by simpa [vertical] using hs)]
  simp [vertical]

lemma abs_apply_two_lt_of_mem_loweredModel {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ loweredModel) : |p 2| < 1 / 8 := by
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h, abs_neg, abs_of_nonneg (bend_nonneg _)]
    linarith [bend_le (p 0 ^ 2)]
  · rw [h]; norm_num

lemma liftIsotopy_image_loweredModel :
    liftIsotopy 1 '' (loweredModel ∩ modelBox) = quarterTurn '' (crossingModel ∩ modelBox) := by
  rw [image_quarterTurn_inter_modelBox]
  have hfix : ∀ q : EuclideanSpace ℝ (Fin 3),
      |q 2| < 1 / 8 → ∀ i : Fin 3, i ≠ 2 → liftIsotopy 1 q i = q i := fun q hq i hi => by
    rw [liftIsotopy_one_eq hq]; fin_cases i <;> simp_all [vertical]
  have h2 : ∀ q : EuclideanSpace ℝ (Fin 3), |q 2| < 1 / 8 →
      liftIsotopy 1 q 2 = q 2 + bend (q 0 ^ 2 + q 1 ^ 2) := fun q hq => by
    rw [liftIsotopy_one_eq hq]; simp [vertical]
  have hbox : ∀ q : EuclideanSpace ℝ (Fin 3), |q 2| < 1 / 8 →
      (liftIsotopy 1 q ∈ modelBox ↔ q ∈ modelBox) := fun q hq => by
    have := bend_le (q 0 ^ 2 + q 1 ^ 2)
    have := bend_nonneg (q 0 ^ 2 + q 1 ^ 2)
    constructor <;> intro h i <;> fin_cases i
    · simpa [hfix q hq 0 (by decide)] using h 0
    · simpa [hfix q hq 1 (by decide)] using h 1
    · show |q 2| < 1
      linarith
    · simpa [hfix q hq 0 (by decide)] using h 0
    · simpa [hfix q hq 1 (by decide)] using h 1
    · show |liftIsotopy 1 q 2| < 1
      rw [h2 q hq]
      linarith [abs_add_le (q 2) (bend (q 0 ^ 2 + q 1 ^ 2)), abs_of_nonneg this]
  ext p
  obtain ⟨r, rfl, r0, r1, r2⟩ := exists_quarterTurn_eq p
  constructor
  · rintro ⟨q, ⟨hq, hqb⟩, e⟩
    have hs := abs_apply_two_lt_of_mem_loweredModel hq
    refine ⟨⟨r, ?_, rfl⟩, e ▸ (hbox q hs).2 hqb⟩
    have e0 := hfix q hs 0 (by decide)
    have e1 := hfix q hs 1 (by decide)
    have e2 := h2 q hs
    rw [e] at e0 e1 e2
    rw [r0] at e0; rw [r1] at e1; rw [r2] at e2
    rcases hq with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at e2
    · exact .inr ⟨e1.trans a, by simpa [b] using e2⟩
    · refine .inl ⟨by linarith, ?_⟩
      rw [e2, b, ← e1, zero_add]
      norm_num
  · rintro ⟨⟨r', hr, he⟩, hb⟩
    obtain rfl := quarterTurn.injective he
    let q : EuclideanSpace ℝ (Fin 3) :=
      !₂[-r' 1, r' 0, r' 2 - bend (r' 1 ^ 2 + r' 0 ^ 2)]
    have q0 : q 0 = -r' 1 := by simp [q]
    have q1 : q 1 = r' 0 := by simp [q]
    have q2 : q 2 = r' 2 - bend (r' 1 ^ 2 + r' 0 ^ 2) := by simp [q]
    have hq : q ∈ loweredModel := by
      rcases hr with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inr ⟨by rw [q0, a, neg_zero], by rw [q2, a, b]; ring_nf⟩
      · exact .inl ⟨by rw [q1, a], by rw [q2, q0, a, b]; ring_nf⟩
    have hs := abs_apply_two_lt_of_mem_loweredModel hq
    have e : liftIsotopy 1 q = quarterTurn r' := by
      ext i; fin_cases i
      · exact (hfix q hs 0 (by decide)).trans (q0.trans r0.symm)
      · exact (hfix q hs 1 (by decide)).trans (q1.trans r1.symm)
      · show liftIsotopy 1 q 2 = quarterTurn r' 2
        rw [h2 q hs, q0, q1, q2, r2, neg_sq]; ring
    exact ⟨q, ⟨hq, (hbox q hs).1 (e ▸ hb)⟩, e⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The quarter turn of a positive embedding is positive. -/
lemma IsPositiveEmbedding.comp_quarterTurn (hφ : IsPositiveEmbedding o φ) :
    IsPositiveEmbedding o (φ ∘ quarterTurn) :=
  isPositiveEmbedding_quarterTurn.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving

omit [FiniteDimensional ℝ E] in
lemma AgreesWith.comp_quarterTurn (hφ : ContMDiff (𝓡 3) I ∞ φ) {K : Set (TangentBundle I M)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink I M}
    (h : AgreesWith φ K (quarterTurn '' S) L) : AgreesWith (φ ∘ quarterTurn) K S L := by
  have hbox : quarterTurn ⁻¹' modelBox = modelBox := Set.ext fun p => quarterTurn_mem_modelBox
  refine ⟨?_, (localPiece_comp hφ quarterTurn quarterTurn_vertical hbox).symm ▸ h.2⟩
  refine h.1.mono_right ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨quarterTurn p, quarterTurn_mem_modelBox.2 hp, rfl⟩

variable [T2Space M]

/-- A link with a lowered crossing is isotopic to one with a crossing in the turned chart. -/
lemma exists_isIsotopic_turned (hφ : IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)}
    {L : FramedLink I M} (h : AgreesWith φ K loweredModel L) :
    ∃ L', L.IsIsotopic L' ∧ AgreesWith (φ ∘ quarterTurn) K crossingModel L' := by
  have hC : IsCompact liftSupport := by
    refine (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset
      ?_ fun p hp => ?_
    · have hcl : ∀ (i : Fin 3) (c : ℝ), IsClosed {p : EuclideanSpace ℝ (Fin 3) | |p i| ≤ c} :=
        fun i c => isClosed_le (by fun_prop) continuous_const
      exact (hcl 0 _).inter ((hcl 1 _).inter (hcl 2 _))
    · obtain ⟨a, b, c⟩ := hp
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
  have himm : ∀ s q, Injective (fderiv ℝ (liftIsotopy s) q) := by
    intro s
    suffices ∀ k q, Injective
        (fderiv ℝ ((liftBy (Real.smoothTransition s / liftSteps))^[k]) q) from fun q => this _ q
    intro k
    induction k with
    | zero => intro q; simp [injective_id]
    | succ k ih =>
      intro q
      have hc : ContDiff ℝ ∞ (liftBy (Real.smoothTransition s / liftSteps)) :=
        contDiff_liftBy.comp (contDiff_const.prodMk contDiff_id)
      have hk : ∀ m, ContDiff ℝ ∞ ((liftBy (Real.smoothTransition s / liftSteps))^[m]) :=
          fun m => by
        induction m with
        | zero => exact contDiff_id
        | succ m ihm => rw [Function.iterate_succ]; exact ihm.comp hc
      rw [Function.iterate_succ, fderiv_comp q ((hk k).differentiable (by simp) _)
        (hc.differentiable (by simp) q)]
      exact (ih _).comp (injective_fderiv_liftBy (liftStep_mem s) q)
  have hK : ∀ p ∈ K, p.proj ∉ φ '' liftSupport := fun p hp hpC => by
    refine h.1.le_bot ⟨⟨p, hp, rfl⟩, image_mono ?_ hpC⟩
    rintro q ⟨a, b, c⟩ i
    fin_cases i
    exacts [a.trans_lt (by norm_num), b.trans_lt (by norm_num), c.trans_lt (by norm_num)]
  obtain ⟨L', hiso, hL'⟩ := FramedLink.exists_isIsotopic_extendById hφ.2.1 hφ.1
    hφ.bijective_mfderiv contDiff_liftIsotopy hC (fun s q hq => liftIsotopy_eq_self s hq)
    (fun q => by simp [liftIsotopy, Real.smoothTransition.zero, liftBy,
      Function.iterate_fixed (x := q)])
    injective_liftIsotopy himm L
    (P := (fun p => (⟨p, vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ''
      (loweredModel ∩ modelBox)) (K := K) hK
    (by rw [h.2, localPiece, image_image])
  refine ⟨L', hiso, AgreesWith.comp_quarterTurn hφ.2.1 ⟨h.1, hL'.trans (congrArg (K ∪ ·) ?_)⟩⟩
  rw [localPiece, ← image_quarterTurn_inter_modelBox, ← liftIsotopy_image_loweredModel]
  simp only [image_image]
  refine image_congr fun p hp => congrArg (tangentMap (𝓡 3) I φ) ?_
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) (liftIsotopy 1) p vertical = vertical
  rw [mfderiv_eq_fderiv]
  exact fderiv_liftIsotopy_one_vertical (abs_apply_two_lt_of_mem_loweredModel hp.1)

/-- At a parameter equal to its inverse, switching a crossing keeps the skein class. -/
theorem mk_eq_of_switched {R : Type*} [CommRing R] {A : Rˣ} (hA : (A : R) = ↑A⁻¹)
    (hφ : IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)} {L₁ L₂ : FramedLink I M}
    (h₁ : AgreesWith φ K crossingModel L₁) (h₂ : AgreesWith φ K loweredModel L₂) :
    SkeinModule.mk o R A L₁ = SkeinModule.mk o R A L₂ := by
  obtain ⟨L₃, hiso, h₃⟩ := exists_isIsotopic_turned hφ h₂
  obtain ⟨LA, LB, hA₁, hB₁⟩ := exists_kauffmanTriple hφ h₁
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso,
    SkeinModule.mk_kauffmanTriple ⟨φ, K, hφ, h₁, hA₁, hB₁⟩,
    SkeinModule.mk_kauffmanTriple ⟨_, K, hφ.comp_quarterTurn, h₃,
      AgreesWith.comp_quarterTurn hφ.2.1 (quarterTurn_image_smoothingModelA.symm ▸ hB₁),
      AgreesWith.comp_quarterTurn hφ.2.1 (quarterTurn_image_smoothingModelB.symm ▸ hA₁)⟩,
    hA, add_comm]

end Canon.Skein

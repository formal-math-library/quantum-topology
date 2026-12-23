import Canon.Topology.Knot.FiniteType.Discriminant.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
open Filter Topology
open scoped ContDiff

namespace LongCurve

/-- `t ↦ (t³ + c t) / (1 + t²)`. -/
def ratFun (c t : ℝ) : ℝ := (t ^ 3 + c * t) / (1 + t ^ 2)

/-- `ratFun c t - t = (c - 1) t / (1 + t²)`. -/
theorem ratFun_sub_self (c t : ℝ) : ratFun c t - t = (c - 1) * t / (1 + t ^ 2) := by
  have h0 : (1 + t ^ 2) ≠ 0 := by positivity
  rw [eq_div_iff h0, sub_mul, ratFun, div_mul_cancel₀ _ h0]
  ring

/-- `ratFun c t - t → 0` as `t → ±∞`. -/
theorem tendsto_ratFun_sub (c : ℝ) : Tendsto (fun t => ratFun c t - t) (cocompact ℝ) (𝓝 0) := by
  have hb : ∀ t : ℝ, ‖ratFun c t - t‖ ≤ 2 * |c - 1| / (1 + ‖t‖) := by
    intro t
    have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h1 : (0 : ℝ) < 1 + |t| := by positivity
    rw [ratFun_sub_self, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h0,
      div_le_div_iff₀ h0 h1]
    have ht : |t| * (1 + |t|) ≤ 2 * (1 + t ^ 2) := by
      nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    calc |c - 1| * |t| * (1 + |t|) = |c - 1| * (|t| * (1 + |t|)) := by ring
      _ ≤ |c - 1| * (2 * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      _ = 2 * |c - 1| * (1 + t ^ 2) := by ring
  have h2 : Tendsto (fun t : ℝ => 1 + ‖t‖) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℝ))
  have h3 : Tendsto (fun t : ℝ => 2 * |c - 1| / (1 + ‖t‖)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  exact squeeze_zero_norm hb h3

/-- The long curve `t ↦ ratFun c t • (1, 1, 1)`. -/
def ratCurve (c : ℝ) : LongCurve where
  toFun t := (ratFun c t, ratFun c t, ratFun c t)
  contDiff := by
    have h : ContDiff ℝ ∞ (ratFun c) := by
      unfold ratFun
      apply ContDiff.div
      · fun_prop
      · fun_prop
      · intro t; positivity
    exact h.prodMk (h.prodMk h)
  tendsto_diagonal := by
    have h := tendsto_ratFun_sub c
    exact h.prodMk_nhds (h.prodMk_nhds h)

/-- `ratCurve c t = (ratFun c t, ratFun c t, ratFun c t)`. -/
theorem ratCurve_apply (c t : ℝ) : ratCurve c t = (ratFun c t, ratFun c t, ratFun c t) := rfl

/-- `(ratFun c)'(0) = c`. -/
theorem hasDerivAt_ratFun_zero (c : ℝ) : HasDerivAt (ratFun c) c 0 := by
  have h := ((hasDerivAt_pow 3 (0 : ℝ)).add ((hasDerivAt_id' (x := (0 : ℝ))).const_mul c)).div
    ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1) (by norm_num)
  have e : ratFun c = ((fun x : ℝ => x ^ 3) + fun y => c * y) / fun x => 1 + x ^ 2 := by
    funext t; simp [ratFun]
  rw [e]
  exact h.congr_deriv (by norm_num)

/-- `(ratCurve c)'(0) = (c, c, c)`. -/
theorem deriv_ratCurve_zero (c : ℝ) : deriv (ratCurve c) 0 = (c, c, c) := by
  have h := hasDerivAt_ratFun_zero c
  exact (h.prodMk (h.prodMk h)).deriv

/-- The polynomial long curve `t ↦ ((t³ - t)/(1 + t²))(1, 1, 1)`, a point of `V_1` (CDM §15.1):
smooth, asymptotic to the diagonal, with the double point `f(1) = f(-1)`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-long-knot. -/
def polynomialLongCurve : LongCurve := ratCurve (-1)

/-- A long curve is smooth: `t ↦ (t, t, t + 1 / (1 + |t|))`, which tends to the diagonal but has a
corner at `0`, is not a long curve.
Catalogue: qt-def-long-knot. -/
theorem not_exists_coe_eq_corner :
    ¬ ∃ f : LongCurve, ⇑f = fun t => (t, t, t + 1 / (1 + |t|)) := by
  rintro ⟨f, hf⟩
  have hd : DifferentiableAt ℝ (fun t : ℝ => ((t, t, t + 1 / (1 + |t|)) : ℝ × ℝ × ℝ)) 0 := by
    rw [← hf]; exact (f.contDiff.differentiable (by simp)).differentiableAt
  have h3 := ((hd.snd.snd.sub differentiableAt_id).inv (by norm_num)).sub_const 1
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  show |t| = (t + 1 / (1 + |t|) - t)⁻¹ - 1
  rw [add_sub_cancel_left, one_div, inv_inv]
  ring

/-- A long curve tends to the diagonal itself, not to a parallel line: `t ↦ (t, t, t + 1)` is not
a long curve.
Catalogue: qt-def-long-knot. -/
theorem not_exists_coe_eq_shifted : ¬ ∃ f : LongCurve, ⇑f = fun t => (t, t, t + 1) := by
  rintro ⟨f, hf⟩
  have h := f.tendsto_diagonal
  have hc : (fun t => f.toFun t - (t, t, t)) = fun _ => ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    funext t
    change f t - (t, t, t) = _
    rw [hf]; simp
  rw [hc] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  simp [Prod.ext_iff] at this

/-- Pointwise distances are bounded by the C⁰ distance.
Catalogue: qt-def-space-of-long-curves-v-with-the-c-0-metric. -/
theorem dist_apply_le (f g : LongCurve) (t : ℝ) : dist (f t) (g t) ≤ dist f g := by
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := f.toZeroAtInfty.toBCF)
    (g := g.toZeroAtInfty.toBCF) t
  rw [ZeroAtInftyContinuousMap.dist_toBCF_eq_dist] at h
  calc dist (f t) (g t) = dist (f t - (t, t, t)) (g t - (t, t, t)) := (dist_sub_right _ _ _).symm
    _ ≤ dist f.toZeroAtInfty g.toZeroAtInfty := h
    _ = dist f g := rfl

/-- The C⁰ distance is the supremum of the pointwise distances:
`d(f, g) ≤ C ↔ ∀ t, |f t - g t| ≤ C`.
Catalogue: qt-def-space-of-long-curves-v-with-the-c-0-metric. -/
theorem dist_le_iff (f g : LongCurve) {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ t, dist (f t) (g t) ≤ C := by
  refine ⟨fun h t => (dist_apply_le f g t).trans h, fun h => ?_⟩
  change dist f.toZeroAtInfty g.toZeroAtInfty ≤ C
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine (BoundedContinuousFunction.dist_le hC).2 fun t => ?_
  change dist (f t - (t, t, t)) (g t - (t, t, t)) ≤ C
  rw [dist_sub_right]; exact h t

/-- `d(diagonal, t ↦ (t³/(1 + t²))(1, 1, 1)) = sup_t |t|/(1 + t²) = 1/2` (sup norm on `ℝ³`).
Catalogue: qt-def-space-of-long-curves-v-with-the-c-0-metric. -/
theorem dist_diagonal_ratCurve_zero : dist diagonal (ratCurve 0) = 1 / 2 := by
  have key : ∀ t : ℝ, dist (diagonal t) (ratCurve 0 t) = |t| / (1 + t ^ 2) := by
    intro t
    have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h : t - ratFun 0 t = t / (1 + t ^ 2) := by
      rw [← neg_sub, ratFun_sub_self]; ring
    simp only [diagonal_apply, ratCurve_apply, Prod.dist_eq, max_self, Real.dist_eq, h, abs_div,
      abs_of_pos h0]
  refine le_antisymm ((dist_le_iff _ _ (by norm_num)).2 fun t => ?_) ?_
  · rw [key, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  · have h := dist_apply_le diagonal (ratCurve 0) 1
    rw [key] at h
    norm_num at h
    linarith

/-- The diagonal (trivial long knot) is non-singular.
Catalogue: qt-def-space-of-knots. -/
theorem diagonal_isNonsingular : diagonal.IsNonsingular := by
  refine ⟨fun s t h => by simpa using congrArg Prod.fst h, fun t => ?_⟩
  have h : HasDerivAt (⇑diagonal) ((1 : ℝ), (1 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_id' (x := t)).prodMk ((hasDerivAt_id' (x := t)).prodMk (hasDerivAt_id' (x := t)))
  rw [h.deriv]
  simp [Prod.ext_iff]

/-- The injective long curve `t ↦ (t³/(1 + t²))(1, 1, 1)` has `f'(0) = 0`, so is not a knot.
Catalogue: qt-def-space-of-knots. -/
theorem not_isNonsingular_ratCurve_zero : ¬ (ratCurve 0).IsNonsingular := fun h =>
  h.2 0 (by simp [deriv_ratCurve_zero])

/-- The long curve `t ↦ ((t³ - t)/(1 + t²))(1, 1, 1)` has the double point `f(1) = f(-1)`, so is
not a knot.
Catalogue: qt-def-space-of-knots. -/
theorem not_isNonsingular_ratCurve_neg_one : ¬ (ratCurve (-1)).IsNonsingular := fun h => by
  have := h.1 (show ratCurve (-1) 1 = ratCurve (-1) (-1) by norm_num [ratCurve_apply, ratFun])
  norm_num at this

/-- A curve with a singular point (the cusp `t³/(1 + t²)` at `0`) lies in the discriminant.
Catalogue: qt-def-discriminant. -/
theorem ratCurve_zero_mem_discriminant : ratCurve 0 ∈ discriminant :=
  not_isNonsingular_ratCurve_zero

/-- A curve with a double point lies in the discriminant.
Catalogue: qt-def-discriminant. -/
theorem ratCurve_neg_one_mem_discriminant : ratCurve (-1) ∈ discriminant :=
  not_isNonsingular_ratCurve_neg_one

/-- The diagonal is not in the discriminant.
Catalogue: qt-def-discriminant. -/
theorem diagonal_not_mem_discriminant : diagonal ∉ discriminant := fun h =>
  h diagonal_isNonsingular

/-- `((t³ + c t)/(1 + t²))(1, 1, 1)` lies in `V_1` (`a_1 = (c, c, c)`, `a_0 = 0`).
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
theorem ratCurve_mem_polynomialCurves_one (c : ℝ) : ratCurve c ∈ polynomialCurves 1 := by
  show ∃ a : Fin 2 → ℝ × ℝ × ℝ, ∀ t : ℝ, ratCurve c t = ((1 + t ^ 2) ^ 1)⁻¹ •
    (t ^ (2 * 1 + 1) • ((1, 1, 1) : ℝ × ℝ × ℝ) + ∑ i : Fin 2, t ^ (i : ℕ) • a i)
  refine ⟨![0, (c, c, c)], fun t => ?_⟩
  ext <;> simp [Fin.sum_univ_two, ratCurve_apply, ratFun] <;> ring

/-- Degenerate case: `V_0 = {diagonal}`.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
theorem polynomialCurves_zero : polynomialCurves 0 = {diagonal} := by
  ext f
  change (∃ a : Fin 0 → ℝ × ℝ × ℝ, ∀ t : ℝ, f t = ((1 + t ^ 2) ^ 0)⁻¹ •
    (t ^ (2 * 0 + 1) • ((1, 1, 1) : ℝ × ℝ × ℝ) + ∑ i : Fin 0, t ^ (i : ℕ) • a i)) ↔ f = diagonal
  simp only [pow_zero, inv_one, one_smul, Fin.sum_univ_zero, add_zero]
  constructor
  · rintro ⟨-, ha⟩
    exact DFunLike.ext _ _ fun t => by rw [ha t]; simp
  · rintro rfl
    exact ⟨Fin.elim0, fun t => by simp⟩

/-- The weak topology: a set of `⋃ n, S n` is closed iff its trace on every `S n` is closed.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
theorem WeakUnion.isClosed_iff {S : ℕ → Set LongCurve} (s : Set (WeakUnion S)) :
    IsClosed s ↔ ∀ n, IsClosed (WeakUnion.incl S n ⁻¹' s) :=
  isClosed_iSup_iff.trans (forall_congr' fun _ => isClosed_coinduced)

/-- Each inclusion `S n → ⋃ n, S n` (e.g. `V_n → V_∞`) is continuous.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
theorem WeakUnion.continuous_incl (S : ℕ → Set LongCurve) (n : ℕ) :
    Continuous (WeakUnion.incl S n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

/-- The trivial long knot is a point of the space of long knots `K`.
Catalogue: qt-def-space-of-knots. -/
theorem _root_.LongKnot.exists_val_eq_diagonal : ∃ K : LongKnot, K.1 = diagonal :=
  ⟨⟨diagonal, diagonal_not_mem_discriminant⟩, rfl⟩

/-- The cusp `t³/(1 + t²)` is not a point of `K`.
Catalogue: qt-def-space-of-knots. -/
theorem _root_.LongKnot.val_ne_ratCurve_zero (K : LongKnot) : K.1 ≠ ratCurve 0 := by
  intro h
  apply K.2
  rw [h]
  exact ratCurve_zero_mem_discriminant

/-- The cusp `t³/(1 + t²)` lies in `V_1` but not in `K_1`.
Catalogue: qt-def-space-of-knots. -/
theorem ratCurve_zero_not_mem_polynomialKnots :
    ratCurve 0 ∈ polynomialCurves 1 ∧ ratCurve 0 ∉ polynomialKnots 1 := by
  refine ⟨ratCurve_mem_polynomialCurves_one 0, fun h => ?_⟩
  obtain ⟨-, h2⟩ := h
  exact h2 ratCurve_zero_mem_discriminant

/-- No point of `K_∞ ⊂ V_∞` is the cusp `t³/(1 + t²)`.
Catalogue: qt-def-space-of-knots. -/
theorem _root_.PolynomialLongKnot.val_ne_ratCurve_zero (x : PolynomialLongKnot) :
    WeakUnion.val x.1 ≠ ratCurve 0 := by
  intro h
  apply x.2
  rw [h]
  exact ratCurve_zero_mem_discriminant

/-- The footnote's gluing sends (trivial, trivial) to the trivial long knot exactly.
Catalogue: qt-con-connected-sum-of-long-knots. -/
theorem connectedSum_diagonal_diagonal : connectedSum diagonal diagonal = ⇑diagonal := by
  funext s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have e : Real.exp (Real.log (-s)) = -s := Real.exp_log (neg_pos.2 hs)
    simp only [connectedSum, if_pos hs, diagonal_apply, neg_neg, e]
  · simp [connectedSum]
    rfl
  · simp only [connectedSum, if_neg (not_lt.2 hs.le), if_neg hs.ne', diagonal_apply,
      Real.exp_log hs]

/-- For `s < 0` the sum lies in the open negative octant.
Catalogue: qt-con-connected-sum-of-long-knots. -/
theorem connectedSum_neg_octant (f g : LongCurve) {s : ℝ} (hs : s < 0) :
    (connectedSum f g s).1 < 0 ∧ (connectedSum f g s).2.1 < 0 ∧ (connectedSum f g s).2.2 < 0 := by
  simp [connectedSum, hs, Real.exp_pos]

/-- For `s > 0` the sum lies in the open positive octant.
Catalogue: qt-con-connected-sum-of-long-knots. -/
theorem connectedSum_pos_octant (f g : LongCurve) {s : ℝ} (hs : 0 < s) :
    0 < (connectedSum f g s).1 ∧ 0 < (connectedSum f g s).2.1 ∧ 0 < (connectedSum f g s).2.2 := by
  simp [connectedSum, not_lt.2 hs.le, hs.ne', Real.exp_pos]

/-- The first factor occupies `s < 0`: there the sum does not depend on the second factor.
Catalogue: qt-con-connected-sum-of-long-knots. -/
theorem connectedSum_congr_right (f g g' : LongCurve) {s : ℝ} (hs : s < 0) :
    connectedSum f g s = connectedSum f g' s := by
  simp [connectedSum, hs]

/-- The points of `V_∞` given by the cusp `t³/(1 + t²)` and the double-point curve
`(t³ - t)/(1 + t²)` (both in `V_1`) are distinct (their values at `t = 1` are `1/2` and `0`), so
`PolynomialLongCurve` is neither the empty nor the one-point type.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
theorem polynomialLongCurve_incl_ratCurve_ne :
    (WeakUnion.incl polynomialCurves 1 ⟨ratCurve 0, ratCurve_mem_polynomialCurves_one 0⟩ :
      PolynomialLongCurve) ≠
      WeakUnion.incl polynomialCurves 1
        ⟨ratCurve (-1), ratCurve_mem_polynomialCurves_one (-1)⟩ := by
  intro h
  have h1 := congrArg (fun x : PolynomialLongCurve => WeakUnion.val x 1) h
  change ratCurve 0 1 = ratCurve (-1) 1 at h1
  norm_num [ratCurve_apply, ratFun] at h1

end LongCurve

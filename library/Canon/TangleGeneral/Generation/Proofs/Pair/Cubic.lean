import Canon.TangleGeneral.Generation.Proofs.Members
import Canon.TangleGeneral.Generation.Proofs.Pair.Form

/-!
# Straight pair arcs and the cubic

A straight arc runs through a centre along a horizontal direction.  A cubic with a small linear
term which passes the outer levels before the times `-d` and `d` is a pair profile in every
interval containing these times.  Families of curves may be moved by smooth vectors.

## Main definitions

* `TangleGeneral.Generation.PairArc.straight`: the straight arcs.
* `TangleGeneral.Generation.Curve.translate`: moving a family of curves.

## Main results

* `TangleGeneral.Generation.isPairProfile_cubic`, `cubic_notMem_levels`: the cubic.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

section Cubic

variable {bot lo hi top h₀ K c d : ℝ}

/-- The derivative of a cubic. -/
theorem hasDerivAt_cubic (h₀ K c v : ℝ) :
    HasDerivAt (fun v ↦ h₀ + K * (v ^ 3 / 3 - c * v)) (K * (v ^ 2 - c)) v :=
  (((((hasDerivAt_pow 3 v).div_const 3).sub ((hasDerivAt_id v).const_mul c)).const_mul
    K).const_add h₀).congr_deriv (by push_cast; ring)

/-- A cubic is not above its value at `-d` before `-d`, nor below its value at `d` after `d`. -/
theorem cubic_le_of_le (hK : 0 < K) (hc : c < d ^ 2) (hd : 0 < d) {v : ℝ} :
    (v ≤ -d → K * (v ^ 3 / 3 - c * v) ≤ -(K * (d ^ 3 / 3 - c * d))) ∧
      (d ≤ v → K * (d ^ 3 / 3 - c * d) ≤ K * (v ^ 3 / 3 - c * v)) := by
  constructor <;> intro hv
  · have : v ^ 3 / 3 - c * v ≤ -(d ^ 3 / 3 - c * d) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hv) (sq_nonneg (v + d)),
        mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hc.le),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hv)) hd.le]
    nlinarith
  · have : d ^ 3 / 3 - c * d ≤ v ^ 3 / 3 - c * v := by
      nlinarith [mul_nonneg (sub_nonneg.2 hv) (sq_nonneg (v - d)),
        mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hc.le),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hv)) hd.le]
    nlinarith

variable (hK : 0 < K) (hc : c < d ^ 2) (hd : 0 < d)
  (hbot : h₀ - K * (d ^ 3 / 3 - c * d) ≤ bot) (htop : top ≤ h₀ + K * (d ^ 3 / 3 - c * d))
include hK hc hd hbot htop

/-- From `-d` and `d` on the cubic is outside the outer levels. -/
theorem cubic_notMem_levels {v : ℝ} (hv : d ≤ |v|) :
    h₀ + K * (v ^ 3 / 3 - c * v) ∉ Ioo bot top := by
  rcases le_abs'.1 hv with hv | hv
  · exact fun h ↦ by linarith [(cubic_le_of_le hK hc hd (v := v)).1 hv, h.1]
  · exact fun h ↦ by linarith [(cubic_le_of_le hK hc hd (v := v)).2 hv, h.2]

/-- **The cubic is a pair profile.** -/
theorem isPairProfile_cubic {D : Set ℝ} (hl : -d ∈ D) (hr : d ∈ D)
    (hlo : lo + K * |c| * d < h₀) (hhi : h₀ + K * |c| * d < hi) :
    IsPairProfile D bot lo hi top fun v ↦ h₀ + K * (v ^ 3 / 3 - c * v) := by
  have d₁ : deriv (fun v ↦ h₀ + K * (v ^ 3 / 3 - c * v)) = fun v ↦ K * (v ^ 2 - c) :=
    funext fun v ↦ (hasDerivAt_cubic h₀ K c v).deriv
  have d₂ : deriv (fun v ↦ K * (v ^ 2 - c)) = fun v ↦ K * (2 * v) := funext fun v ↦
    ((((hasDerivAt_pow 2 v).sub_const c).const_mul K).congr_deriv (by simp)).deriv
  have d₃ : deriv (fun v ↦ K * (2 * v)) 0 = K * 2 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul K).congr_deriv (by ring)).deriv
  have hd₃ : 0 < K * d ^ 3 := mul_pos hK (pow_pos hd 3)
  have hcd : c * (K * d) ≤ |c| * (K * d) := mul_le_mul_of_nonneg_right (le_abs_self c)
    (mul_pos hK hd).le
  refine ⟨by fun_prop, fun v _ hv ↦ ?_, fun v _ hv ↦ ?_, ?_, ⟨-d, hl, by linarith, ?_⟩,
    ⟨d, hr, hd, ?_⟩, fun v _ hv ↦ ?_, fun v _ hv ↦ ?_, fun y hy ↦ ⟨-d, hl, fun v _ hv ↦ ?_⟩,
    fun y hy ↦ ⟨d, hr, fun v _ hv ↦ ?_⟩⟩
  · rw [d₁, d₂]
    exact mul_neg_of_pos_of_neg hK (by linarith)
  · rw [d₁, d₂]
    exact mul_pos hK (by linarith)
  · rw [d₁, d₂, d₃]
    linarith
  · rw [d₁]
    exact mul_pos hK (by nlinarith)
  · rw [d₁]
    exact mul_pos hK (by linarith)
  · rcases le_or_gt v (-d) with h | h
    · linarith [(cubic_le_of_le hK hc hd (v := v)).1 h]
    · nlinarith [mul_nonneg hK.le (pow_nonneg (neg_nonneg.2 hv) 3),
        mul_le_mul_of_nonneg_left (show -(c * v) ≤ |c| * d from
          (neg_le_abs _).trans ((abs_mul c v).le.trans (mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨h.le, by linarith⟩) (abs_nonneg c)))) hK.le]
  · rcases le_or_gt d v with h | h
    · linarith [(cubic_le_of_le hK hc hd (v := v)).2 h]
    · nlinarith [mul_nonneg hK.le (pow_nonneg hv 3),
        mul_le_mul_of_nonneg_left (show c * v ≤ |c| * d from
          (le_abs_self _).trans ((abs_mul c v).le.trans (mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨by linarith, h.le⟩) (abs_nonneg c)))) hK.le]
  · linarith [(cubic_le_of_le hK hc hd (v := v)).1 hv]
  · linarith [(cubic_le_of_le hK hc hd (v := v)).2 hv]

end Cubic

variable {k l : ℕ}

namespace PairArc

variable (D : Set (ℝ × (Fin (l + 1) → ℝ))) (hD : IsOpen D)
  (h0 : ∀ s : ExtSimplex l, ((0, s.1) : ℝ × (Fin (l + 1) → ℝ)) ∈ D)
  (hord : ∀ s : ExtSimplex l, {v : ℝ | (v, s.1) ∈ D}.OrdConnected)
  (hbdd : ∀ s₀ : ExtSimplex l, ∃ R, ∀ᶠ s in 𝓝 s₀, ∀ v, (v, s.1) ∈ D → |v| ≤ R)
  (z u : (Fin (l + 1) → ℝ) → Fin k → ℝ) (hz : ContDiff ℝ ∞ z) (hu : ContDiff ℝ ∞ u)
  (hu0 : ∀ s : ExtSimplex l, u s.1 ≠ 0)
  (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (hh : ContDiffOn ℝ ∞ h D)

/-- **Straight arcs**: through a centre along a direction, with a height. -/
def straight : PairArc k l where
  domain := D
  path q := Fin.snoc (α := fun _ ↦ ℝ) (z q.2 + q.1 • u q.2) (h q)
  isOpen_domain := hD
  zero_mem := h0
  ordConnected := hord
  bounded := hbdd
  smooth := contDiffOn_pi.2 fun i ↦ by
    cases i using Fin.lastCases with
    | cast i => simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    | last => simpa using hh
  speed s v hv := by simp
  forward s := ⟨u s.1, fun v hv ↦ by
    have : 0 < ∑ i, u s.1 i * u s.1 i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u s.1 i))
        fun e ↦ hu0 s (dotProduct_self_eq_zero.1 e.symm)
    simpa [dotProduct] using this⟩

/-- The horizontal velocity of a straight arc is its direction. -/
theorem velocity_straight_castSucc {s : ExtSimplex l} {v : ℝ}
    (hv : v ∈ (straight D hD h0 hord hbdd z u hz hu hu0 h hh).times s) (i : Fin k) :
    (straight D hD h0 hord hbdd z u hz hu hu0 h hh).velocity s v i.castSucc = u s.1 i := by
  rw [← ((straight D hD h0 hord hbdd z u hz hu hu0 h hh).hasDerivAt_path hv i.castSucc).deriv]
  simp [straight]

end PairArc

/-- Moving a family of curves by smooth vectors. -/
def Curve.translate (C : Curve k l) (z : (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ)
    (hz : ContDiff ℝ ∞ z) : Curve k l where
  path q := C.path q + z q.2
  coord p := C.coord (p.1 - z p.2, p.2)
  velocity := C.velocity
  line := C.line
  smooth_path := C.smooth_path.add (hz.comp contDiff_snd)
  continuous_coord := C.continuous_coord.comp
    ((continuous_fst.sub (hz.continuous.comp continuous_snd)).prodMk continuous_snd)
  coord_path τ s := by simp [C.coord_path]
  fderiv_path τ s := by
    have h₁ := (C.smooth_path.differentiable (by simp) (τ, s.1)).hasFDerivAt
    have h₂ : HasFDerivAt (fun q : ℝ × (Fin (l + 1) → ℝ) ↦ z q.2)
        ((fderiv ℝ z s.1).comp (ContinuousLinearMap.snd ℝ ℝ _)) (τ, s.1) :=
      (hz.differentiable (by simp) s.1).hasFDerivAt.comp (τ, s.1) hasFDerivAt_snd
    rw [HasFDerivAt.fderiv (f := fun q ↦ C.path q + z q.2) (h₁.add h₂)]
    simp [C.fderiv_path]
  continuous_line := C.continuous_line
  line_ne_zero := C.line_ne_zero
  line_zero := C.line_zero
  line_one := C.line_one

end TangleGeneral.Generation

/-
The growth of the Turaev–Viro invariants from that of the sum over the colours of the components.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TuraevViro.LevelThreeFactor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Transfer
import Canon.TuraevViro.Invariant
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From the sum over the colours to the invariants

The invariant of a triangulation at an odd level is a positive constant of the triangulation
times its `SO(3)` state sum.  When this is a power of the vertex factor times a sum of exponential
growth `V`, the invariants have the growth `V` as well, since the vertex factor grows polynomially.

## Main results

* `TuraevViro.ShadowLink.tendsto_log_invariant_of_so3`
-/

noncomputable section

open Filter Topology Real

namespace TuraevViro

namespace ShadowLink

/-- The unit `exp (πi/r)`. -/
def levelRoot (r : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)

/-- The unit `exp (πi/r)` is a primitive root of order `2r`. -/
theorem isPrimitiveRoot_levelRoot {r : ℕ} (hr : 3 ≤ r) :
    IsPrimitiveRoot (levelRoot r) (2 * r) := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  convert Complex.isPrimitiveRoot_exp (2 * r) (by omega) using 1
  simp only [levelRoot, Units.val_mk0]
  push_cast
  congr 1
  field_simp

/-- The norm of the vertex factor at `exp (2πi/r)`. -/
theorem norm_vertexFactor (r : ℕ) :
    ‖vertexFactor (levelRoot r ^ 2) r‖ = r / (4 * Real.sin (2 * π / r) ^ 2) := by
  have hq : ((levelRoot r ^ 2 : ℂˣ) : ℂ) = Complex.exp ((2 * π / r : ℝ) * Complex.I) := by
    simp only [levelRoot, Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hsub : ((levelRoot r ^ 2 : ℂˣ) : ℂ) - (((levelRoot r ^ 2)⁻¹ : ℂˣ) : ℂ) =
      2 * (Real.sin (2 * π / r) : ℂ) * Complex.I := by
    rw [Units.val_inv_eq_inv_val, hq, ← Complex.exp_neg, Complex.ofReal_sin, Complex.two_sin]
    set x : ℂ := ((2 * π / r : ℝ) : ℂ)
    rw [show -(x * Complex.I) = -x * Complex.I by ring]
    linear_combination
      -(Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I)) * Complex.I_mul_I
  rw [vertexFactor, Canon.so3TuraevViroEta_sq_eq, hsub, inv_div, mul_pow,
    Complex.I_sq]
  rw [show -(((2 : ℂ) * (Real.sin (2 * π / r) : ℂ)) ^ 2 * -1) =
    ((4 * Real.sin (2 * π / r) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  rw [norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The vertex factor does not vanish and grows polynomially. -/
theorem abs_log_norm_vertexFactor_le {r : ℕ} (hr : 4 ≤ r) :
    0 < ‖vertexFactor (levelRoot r ^ 2) r‖ ∧
      |Real.log ‖vertexFactor (levelRoot r ^ 2) r‖| ≤ 3 * Real.log r := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  set h := 2 * π / (r : ℝ) with hh
  have hpos : 0 < h := by positivity
  have hle : h ≤ π / 2 := by
    rw [hh, div_le_iff₀ (by linarith)]
    nlinarith [pi_pos]
  have hs : 4 / (r : ℝ) ≤ Real.sin h := by
    have := Real.mul_le_sin hpos.le hle
    calc 4 / (r : ℝ) = 2 / π * h := by rw [hh]; field_simp; ring
      _ ≤ _ := this
  have hs0 : 0 < Real.sin h := lt_of_lt_of_le (by positivity) hs
  have hs1 : Real.sin h ≤ 1 := Real.sin_le_one h
  rw [norm_vertexFactor, ← hh]
  have hk : 0 < (r : ℝ) / (4 * Real.sin h ^ 2) := by positivity
  refine ⟨hk, abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 : 1 ≤ (r : ℝ) / (4 * Real.sin h ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith [Real.log_nonneg h1, Real.log_nonneg (by linarith : (1 : ℝ) ≤ r)]
  · have h2 : (r : ℝ) / (4 * Real.sin h ^ 2) ≤ (r : ℝ) ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : 4 ≤ (r : ℝ) * Real.sin h := by
        rw [div_le_iff₀ (by linarith)] at hs
        linarith
      nlinarith [mul_le_mul h4 h4 (by norm_num) (by positivity)]
    calc _ ≤ Real.log ((r : ℝ) ^ 3) := Real.log_le_log hk h2
      _ = 3 * Real.log r := by rw [Real.log_pow]; norm_num

variable {M : Type} [TopologicalSpace M]

/-- The all-zero colouring of level three is admissible. -/
theorem card_admissibleColourings_three_pos (T : GluedTetrahedra M) :
    0 < (T.admissibleColourings 3).card := by
  classical
  refine Finset.card_pos.2 ⟨fun _ => 0, ?_⟩
  simp [GluedTetrahedra.admissibleColourings, Fintype.mem_piFinset,
    GluedTetrahedra.sideColours, GluedTetrahedra.colour, Admissible]

/-- **The invariants grow as the sum does.** -/
theorem tendsto_log_invariant_of_so3 (T : GluedTetrahedra M) (g : ℕ) (V : ℝ) (S : ℕ → ℂ)
    (hT : ∀ r, Odd r → 3 ≤ r → T.turaevViroSO3 r (levelRoot r) =
      vertexFactor (levelRoot r ^ 2) r ^ g * S r)
    (hne : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, S r ≠ 0)
    (hS : Tendsto (fun r : ℕ => 2 * π / r * Real.log ‖S r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V)) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, T.invariant r (levelRoot r) ≠ 0) ∧
      Tendsto (fun r : ℕ => 2 * π / r * Real.log ‖T.invariant r (levelRoot r)‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := by
  set c : ℝ := (T.admissibleColourings 3).card / 2 ^ Nat.card T.Vertex
  have hc : 0 < c := div_pos (Nat.cast_pos.2 (card_admissibleColourings_three_pos T))
    (by positivity)
  have hev : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Odd r ∧ 4 ≤ r :=
    (eventually_inf_principal.2 (Eventually.of_forall fun r hr => hr)).and
      ((eventually_ge_atTop 4).filter_mono inf_le_left)
  have key : ∀ r, Odd r → 4 ≤ r → T.invariant r (levelRoot r) =
      (c : ℂ) * (vertexFactor (levelRoot r ^ 2) r ^ g * S r) := fun r ho h4 => by
    rw [show T.invariant r (levelRoot r) = T.turaevViro r (levelRoot r) from rfl,
      T.turaevViro_eq_card_mul_turaevViroSO3 ho (by omega)
        (isPrimitiveRoot_levelRoot (by omega)), hT r ho (by omega)]
    simp [c]
  refine ⟨(hev.and hne).mono fun r ⟨⟨ho, h4⟩, hn⟩ => ?_, ?_⟩
  · rw [key r ho h4]
    have := (abs_log_norm_vertexFactor_le h4).1
    exact mul_ne_zero (by exact_mod_cast hc.ne')
      (mul_ne_zero (pow_ne_zero _ (norm_pos_iff.1 this)) hn)
  have hlog : Tendsto (fun r : ℕ => Real.log r / r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hK : Tendsto (fun r : ℕ => 2 * π / r * (Real.log c +
      g * Real.log ‖vertexFactor (levelRoot r ^ 2) r‖)) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℕ =>
      2 * π * (|Real.log c| / r + 3 * g * (Real.log r / r))) (hev.mono fun r ⟨_, h4⟩ => ?_) ?_
    · have hb := (abs_log_norm_vertexFactor_le h4).2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ 2 * π / r * (|Real.log c| + g * (3 * Real.log r)) := by
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
            rw [abs_mul, Nat.abs_cast]
            gcongr
        _ = _ := by ring
    · refine Tendsto.mono_left ?_ inf_le_left
      simpa using (((tendsto_const_div_atTop_nhds_zero_nat |Real.log c|).add
        (hlog.const_mul (3 * (g : ℝ)))).const_mul (2 * π))
  have := hK.add hS
  rw [zero_add] at this
  refine this.congr' ((hev.and hne).mono fun r ⟨⟨ho, h4⟩, hn⟩ => ?_)
  have hk := (abs_log_norm_vertexFactor_le h4).1
  simp only
  rw [key r ho h4, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, Real.log_mul hc.ne' (mul_ne_zero (pow_ne_zero _ hk.ne') (norm_ne_zero_iff.2 hn)),
    Real.log_mul (pow_ne_zero _ hk.ne') (norm_ne_zero_iff.2 hn), Real.log_pow]
  ring

end ShadowLink

end TuraevViro

end

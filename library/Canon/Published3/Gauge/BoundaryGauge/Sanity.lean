/-
Tests for gauge transformations that are trivial at the boundary.
-/
import Canon.Published3.Gauge.BoundaryGauge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Quaternion

/-!
# Tests for `Published3.KapustinWitten.IsBoundaryGauge`

* The map `1` changes no fields, and the inverse of a transformation takes the fields back.
* The transformation `1 + y N` with `N² = 0`, and the transformation `1 + y` of real numbers.
* The constant `-1` is not trivial at the boundary, and a map that is not smooth is no
  transformation.
-/

namespace Published3.KapustinWitten
namespace BoundaryGaugeSanity

open _root_.KapustinWitten Filter Set
open scoped ContDiff Topology Quaternion

/-- Value: in `k Φ h` the inverse comes first: for `h = i`, `k = j` and `Φ = 1` it is `j i`. -/
theorem conjugate_value :
    conjugate (𝔸 := ℍ[ℝ]) (fun _ => ⟨0, 1, 0, 0⟩) (fun _ => ⟨0, 0, 1, 0⟩) (fun _ _ => 1) 0 0 =
      ⟨0, 0, 0, -1⟩ := by
  change (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * 1 * ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, -1⟩
  ext <;> simp

/-- Value: for `h = y` and `k = 3` the one-form `k dh` is `3 dy`. -/
theorem pureGauge_value : pureGauge (fun z => z 3) (fun _ => (3 : ℝ)) 0 3 = 3 := by
  have hd : fderiv ℝ (fun z : Coord => z 3) 0 = ContinuousLinearMap.proj 3 :=
    (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).fderiv
  simp [pureGauge, hd]

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {U : TopologicalSpace.Opens Coord} {A Φ A' Φ' : Coord → Fin 4 → 𝔸}

/-- Property: the map `1` changes no fields. -/
theorem isBoundaryGauge_one_iff : IsBoundaryGauge G U 1 1 A Φ A' Φ' ↔
    EqOn A' A (U ∩ {z | 0 < z 3}) ∧ EqOn Φ' Φ (U ∩ {z | 0 < z 3}) := by
  have h1 : ∀ Ψ : Coord → Fin 4 → 𝔸, conjugate 1 1 Ψ = Ψ := fun Ψ =>
    funext₂ fun z μ => by simp [conjugate]
  have h2 : pureGauge (1 : Coord → 𝔸) 1 = 0 := funext₂ fun z μ => by
    have h3 : fderiv ℝ (1 : Coord → 𝔸) z = 0 := fderiv_const_apply _
    simp [pureGauge, h3]
  simp only [IsBoundaryGauge, h1, h2, add_zero]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2.1⟩, fun h => ⟨contDiffOn_const, ⟨fun _ _ => G.one_mem,
    fun _ _ => G.one_mem, fun _ _ => mul_one _, fun _ _ => mul_one _⟩, h.1, h.2,
    fun _ _ _ => tendsto_const_nhds⟩⟩

/-- Property: the inverse of a transformation takes the fields back. -/
theorem IsBoundaryGauge.symm [CompleteSpace 𝔸] {h k : Coord → 𝔸}
    (H : IsBoundaryGauge G U h k A Φ A' Φ') : IsBoundaryGauge G U k h A' Φ' A Φ := by
  obtain ⟨hs, ⟨hG, kG, h3, h4⟩, h5, h6, hl⟩ := H
  have hO : IsOpen ((U : Set Coord) ∩ {z : Coord | 0 < z 3}) :=
    U.isOpen.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hk : EqOn k (Ring.inverse ∘ h) ((U : Set Coord) ∩ {z : Coord | 0 < z 3}) := fun z hz =>
    (Ring.inverse_unit ⟨h z, k z, h3 hz, h4 hz⟩).symm
  have hks : ContDiffOn ℝ ∞ k (U ∩ {z | 0 < z 3}) := ContDiffOn.congr (fun z hz =>
    (contDiffAt_ringInverse ℝ ⟨h z, k z, h3 hz, h4 hz⟩).comp_contDiffWithinAt z (hs z hz)) hk
  have hc : ∀ Ψ : Coord → Fin 4 → 𝔸, EqOn (conjugate k h (conjugate h k Ψ)) Ψ
      (U ∩ {z | 0 < z 3}) := fun Ψ z hz => funext fun μ => by
    have h7 : h z * k z = 1 := h3 hz
    rw [conjugate, conjugate, mul_assoc (k z), ← mul_assoc (h z), h7, one_mul, mul_assoc, h7,
      mul_one]
  refine ⟨hks, ⟨kG, hG, h4, h3⟩, fun z hz => ?_, fun z hz => ?_, fun z hz h0 => ?_⟩
  · have hn := hO.mem_nhds hz
    have h7 : h z * k z = 1 := h3 hz
    funext μ
    have hd : h z * fderiv ℝ k z (Pi.single μ 1) + fderiv ℝ h z (Pi.single μ 1) * k z = 0 := by
      have h8 := ((hs.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.mul'
        ((hks.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
      have h9 := (h8.congr_of_eventuallyEq (eventuallyEq_of_mem hn h3).symm).unique
        (hasFDerivAt_const 1 z)
      simpa using congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1)) h9
    have h10 : conjugate k h A' z μ = A z μ + fderiv ℝ h z (Pi.single μ 1) * k z := by
      rw [conjugate, h5 hz, ← congrFun (hc A hz) μ, conjugate, Pi.add_apply, Pi.add_apply,
        mul_add, add_mul, pureGauge, ← mul_assoc (h z) (k z), h7, one_mul]
    rw [Pi.add_apply, Pi.add_apply, h10, pureGauge, add_assoc, add_comm (_ * k z), hd, add_zero]
  · funext μ
    rw [conjugate, h6 hz, ← hc Φ hz, conjugate]
  · have h1 := ((NormedRing.inverse_continuousAt (1 : 𝔸ˣ)).tendsto).comp (hl z hz h0)
    rw [Units.val_one, Ring.inverse_one] at h1
    exact h1.congr' (eventuallyEq_of_mem self_mem_nhdsWithin hk).symm

/-- Example: the transformation `1 + y N` with `N² = 0` takes the connection zero to `N dy`. -/
theorem isBoundaryGauge_nilpotent {N : 𝔸} (hN : N * N = 0) (X : 𝔸) :
    IsBoundaryGauge ⊤ ⊤ (fun z => 1 + z 3 • N) (fun z => 1 - z 3 • N) 0 (fun _ => Pi.single 0 X)
      (fun _ => Pi.single 3 N)
      fun z => Pi.single 0 (X + z 3 • (X * N - N * X) - z 3 ^ 2 • (N * X * N)) := by
  have hd : ∀ (z v : Coord), fderiv ℝ (fun z : Coord => 1 + z 3 • N) z v = v 3 • N := fun z v => by
    have h1 : HasFDerivAt (fun z : Coord => 1 + z 3 • N)
        ((ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).smulRight N) z :=
      ((ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).smulRight N).hasFDerivAt.const_add 1
    rw [h1.fderiv]
    rfl
  refine ⟨(contDiff_const.add ((contDiff_apply ℝ ℝ (3 : Fin 4)).smul contDiff_const)).contDiffOn,
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun z _ => ?_, fun z _ => ?_⟩,
    fun z _ => funext fun μ => ?_, fun z _ => funext fun μ => ?_, fun z _ h0 => ?_⟩
  · simp [add_mul, mul_sub, hN]
  · simp [sub_mul, mul_add, hN]
  · rw [Pi.add_apply, Pi.add_apply, pureGauge, hd]
    rcases eq_or_ne μ 3 with rfl | hμ
    · simp [conjugate, sub_mul, hN]
    · simp [conjugate, hμ]
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp only [conjugate, Pi.single_eq_same, sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, sq]
      abel
    · simp [conjugate, hμ]
  · have h1 : Continuous fun w : Coord => 1 + w 3 • N := by fun_prop
    simpa [h0] using (h1.tendsto z).mono_left nhdsWithin_le_nhds

end General

/-- Example: for the multiplicative group of the reals the transformation `1 + y` takes the
connection zero to `dy / (1 + y)`. -/
theorem isBoundaryGauge_real :
    IsBoundaryGauge (⊤ : Submonoid ℝ) ⊤ (fun z => 1 + z 3) (fun z => (1 + z 3)⁻¹) 0 0
      (fun z => Pi.single 3 (1 + z 3)⁻¹) 0 := by
  have hd : ∀ z : Coord, fderiv ℝ (fun z : Coord => 1 + z 3) z = ContinuousLinearMap.proj 3 :=
    fun z => ((ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).hasFDerivAt.const_add 1).fderiv
  have hp : ∀ z ∈ ((⊤ : TopologicalSpace.Opens Coord) : Set Coord) ∩ {z : Coord | 0 < z 3},
      1 + z 3 ≠ 0 := fun z hz => (add_pos one_pos hz.2).ne'
  refine ⟨(contDiff_const.add (contDiff_apply ℝ ℝ (3 : Fin 4))).contDiffOn,
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun z hz => mul_inv_cancel₀ (hp z hz),
      fun z hz => inv_mul_cancel₀ (hp z hz)⟩,
    fun z _ => funext fun μ => ?_, fun z _ => funext fun μ => by simp [conjugate], fun z _ h0 => ?_⟩
  · rcases eq_or_ne μ 3 with rfl | hμ
    · simp [conjugate, pureGauge, hd]
    · simp [conjugate, pureGauge, hd, hμ]
  · have h1 : Continuous fun w : Coord => 1 + w 3 := by fun_prop
    simpa [h0] using (h1.tendsto z).mono_left nhdsWithin_le_nhds

/-- Non-example: the constant `-1` changes no fields, but it is not trivial at the boundary. -/
theorem not_isBoundaryGauge_neg_one :
    ¬ IsBoundaryGauge (⊤ : Submonoid ℝ) ⊤ (-1) (-1) 0 0 0 0 := by
  rintro ⟨-, -, -, -, h⟩
  have h1 : Tendsto (fun y : ℝ => (fun _ => y : Coord)) (𝓝[>] 0)
      (𝓝[((⊤ : TopologicalSpace.Opens Coord) : Set Coord) ∩ {w : Coord | 0 < w 3}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_pi fun _ => continuous_id).tendsto' _ _
      rfl).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using ⟨trivial, hy⟩
  have h2 : (1 : ℝ) = -1 := tendsto_nhds_unique ((h 0 trivial rfl).comp h1)
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (-1 : ℝ)) _ _)
  norm_num at h2

end BoundaryGaugeSanity
end Published3.KapustinWitten

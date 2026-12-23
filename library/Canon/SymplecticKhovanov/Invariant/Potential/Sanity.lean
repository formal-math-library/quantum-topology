import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.Lemmas.SymplecticKhovanov.Potential.Existence
import Canon.Lemmas.SymplecticKhovanov.Potential.Fibres
import Canon.Lemmas.SymplecticKhovanov.Potential.Homogeneous
import Canon.SymplecticKhovanov.Invariant.Potential

/-!
# Tests of the potentials on the slice

For every exponent above `n` there is an asymptotically homogeneous potential on the slice `S_n`,
and the exponent is unique.  It is a proper Kähler potential; its gradient and its critical points
on the fibres are bounded.  The flat potential is one for a single block only.
-/

namespace SymplecticKhovanov.PotentialSanity

open EmbeddedKahler Filter Set Topology KahlerPotential FurtherTheory.SymplecticKhovanov
open scoped ContDiff Laplacian

variable {n : ℕ} {α α' : ℝ} {φ : ℕ → ℂ → ℝ}

/-- With the flat functions of the entries one gets the flat potential. -/
theorem slicePotential_flat (y : Slice n) :
    slicePotential n (fun _ z => ‖z‖ ^ 2 / 4) y = ‖y‖ ^ 2 / 4 := by
  have h : ‖y‖ ^ 2 = ∑ p, ‖y.1 p‖ ^ 2 := EuclideanSpace.norm_sq_eq y.1
  rw [h, Finset.sum_div]
  rfl

/-- On the smaller slice, embedded by a zero block, the same functions give the potential of the
smaller slice, up to a constant. -/
theorem slicePotential_extendByZero (y : Slice n) :
    slicePotential (n + 1) φ (extendByZero n y) = slicePotential n φ y + 4 * φ n 0 :=
  SymplecticKhovanov.slicePotential_extendByZero φ y

/-- There is a potential for every exponent above `n`. -/
theorem exists_isSlicePotential (h : n < α) : ∃ φ, IsSlicePotential n α φ :=
  SymplecticKhovanov.exists_isSlicePotential h

/-- A function is far out at most one power of the modulus. -/
theorem eq_of_hasCompactSupport {a b : ℝ} {f : ℂ → ℝ}
    (ha : HasCompactSupport fun z => f z - ‖z‖ ^ a)
    (hb : HasCompactSupport fun z => f z - ‖z‖ ^ b) : a = b := by
  obtain ⟨R, hR⟩ := (ha.isCompact.isBounded.union hb.isCompact.isBounded).exists_norm_le
  let x : ℂ := ((max R 1 + 1 : ℝ) : ℂ)
  have h1 : ‖x‖ = max R 1 + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : x ∉ tsupport (fun z => f z - ‖z‖ ^ a) ∪ tsupport (fun z => f z - ‖z‖ ^ b) := fun h => by
    have := hR x h
    rw [h1] at this
    linarith [le_max_left R 1]
  have h3 := image_eq_zero_of_notMem_tsupport fun h => h2 (Or.inl h)
  have h4 := image_eq_zero_of_notMem_tsupport fun h => h2 (Or.inr h)
  have h5 : ‖x‖ ^ a = ‖x‖ ^ b := by linarith
  have h6 : 1 < ‖x‖ := by linarith [le_max_right R 1]
  exact (Real.rpow_right_inj (by linarith) h6.ne').1 h5

/-- The exponent of a potential is unique. -/
theorem exponent_unique (hn : 1 ≤ n) (h : IsSlicePotential n α φ) (h' : IsSlicePotential n α' φ) :
    α = α' := by
  simpa using eq_of_hasCompactSupport (h.hasCompactSupport 0 hn) (h'.hasCompactSupport 0 hn)

/-- The same functions serve for the smaller slices. -/
theorem isSlicePotential_of_succ (h : IsSlicePotential (n + 1) α φ) : IsSlicePotential n α φ :=
  ⟨(Nat.cast_lt.2 n.lt_succ_self).trans h.lt_exponent,
    fun i hi => h.contDiff i (hi.trans n.lt_succ_self),
    fun i hi => h.hasCompactSupport i (hi.trans n.lt_succ_self),
    fun i hi => h.laplacian_pos i (hi.trans n.lt_succ_self)⟩

/-- For one block the square of the norm is a potential, with the exponent `2`. -/
theorem isSlicePotential_sq : IsSlicePotential 1 2 fun _ z => ‖z‖ ^ 2 := by
  refine ⟨by norm_num, fun i _ => contDiff_norm_sq ℝ, fun i hi => ?_, fun i _ z => ?_⟩
  · obtain rfl : i = 0 := by omega
    have h : (fun z : ℂ => ‖z‖ ^ 2 - ‖z‖ ^ ((2 : ℝ) / ((0 : ℕ) + 1))) = 0 := funext fun z => by
      simp
    rw [h]
    exact HasCompactSupport.zero
  · have h := levi_eq_laplacian (contDiff_norm_sq ℝ (E := ℂ)) z 1
    rw [SeidelSmith.levi_norm_sq, norm_one] at h
    linarith

/-- For more blocks it is none: the contracting action has different weights on the blocks. -/
theorem not_isSlicePotential_sq (hn : 2 ≤ n) : ¬IsSlicePotential n α fun _ z => ‖z‖ ^ 2 := by
  intro h
  have h1 := eq_of_hasCompactSupport (h.hasCompactSupport 0 (by omega))
    (h.hasCompactSupport 1 (by omega))
  have h2 : 0 < α := (Nat.cast_nonneg n).trans_lt h.lt_exponent
  norm_num at h1
  linarith

/-- **The potential is a Kähler potential.** -/
theorem isKahlerPotential (h : IsSlicePotential n α φ) : IsKahlerPotential (slicePotential n φ) :=
  ⟨h.contDiff_slicePotential, fun y v hv => by
    rw [kahlerForm_self_smul_I (contDiff_infty.1 h.contDiff_slicePotential 2)]
    exact h.levi_pos y hv⟩

/-- The potential is proper. -/
theorem isCompact_sublevel (h : IsSlicePotential n α φ) (a : ℝ) :
    IsCompact {y | slicePotential n φ y ≤ a} :=
  h.isCompact_sublevel a

/-- The homogeneous part of the potential is continuously differentiable. -/
theorem contDiff_homogeneousPart (h : IsSlicePotential n α φ) :
    ContDiff ℝ 1 fun y : Slice n => ∑ p, ‖y.1 p‖ ^ (α / (p.1 + 1)) :=
  ContDiff.sum fun p _ => (contDiff_norm_rpow (h.isSummand p.1).one_lt).comp
    ((entry p).restrictScalars ℝ).contDiff

/-- **The potential is homogeneous up to a constant** for the contracting action, whose weights grow
with the blocks. -/
theorem exists_homogeneous (h : IsSlicePotential n α φ) : ∃ ξ : Slice n → ℝ,
    (∀ s > (0 : ℝ), ∀ y y' : Slice n, (∀ p, y'.1 p = s ^ (p.1.val + 1) * y.1 p) →
      ξ y' = s ^ α * ξ y) ∧ ∃ C, ∀ y, |slicePotential n φ y - ξ y| ≤ C := by
  refine ⟨homogeneousPart n α, fun s hs y y' hy => ?_, h.exists_abs_sub_le⟩
  obtain rfl : y' = weightScale s y := Subtype.ext (PiLp.ext hy)
  exact homogeneousPart_weightScale hs y

/-- **The potential is asymptotically homogeneous**: rescaled by the contracting action, it
converges uniformly with its differential to the sum of powers of the moduli of the entries. -/
theorem tendstoUniformly_rescaled (h : IsSlicePotential n α φ) :
    TendstoUniformly (fun (s : ℝ) y => slicePotential n φ (weightScale s y) / s ^ α)
        (homogeneousPart n α) atTop ∧
      TendstoUniformly
        (fun (s : ℝ) => fderiv ℝ fun y => slicePotential n φ (weightScale s y) / s ^ α)
        (fderiv ℝ (homogeneousPart n α)) atTop :=
  ⟨h.tendstoUniformly_rescaled, h.tendstoUniformly_fderiv_rescaled⟩

/-- **The critical points of the potential on the fibres** over a compact set of configurations are
bounded. -/
theorem exists_norm_le_of_critical (h : IsSlicePotential n α φ) (hn : 1 ≤ n)
    {K : Set (Fin (2 * n) → ℂ)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ μ ∈ K, Function.Injective μ → ∀ y ∈ fibre n μ,
      (∀ v ∈ tangent (fibre n μ) y, fderiv ℝ (slicePotential n φ) y v = 0) → ‖y‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.exists_norm_le_fibreEquation hn hK
  exact ⟨R, fun μ hμ hi y hy hc => hR μ hμ y
    ((FurtherProofs.SeidelSmith.mem_fibre_iff_fibreEquation hn μ y).1 hy)
    fun v hv => hc v (((isRegularFibre_fibre hn hi).mem_tangent_iff hy).2 hv)⟩

/-- **The gradient of the potential**: outside a compact set the square of its norm in the Kähler
metric is at most a multiple of the potential. -/
theorem exists_sq_fderiv_le (h : IsSlicePotential n α φ) : ∃ ρ R : ℝ, ∀ y, R ≤ ‖y‖ → ∀ v,
    fderiv ℝ (slicePotential n φ) y v ^ 2 ≤
      ρ * slicePotential n φ y * kahlerForm (slicePotential n φ) y v (Complex.I • v) := by
  obtain ⟨C, hC⟩ := h.exists_sq_fderiv_le
  obtain ⟨D, hD⟩ := h.exists_norm_le
  refine ⟨2, C + D, fun y hy v => ?_⟩
  rw [kahlerForm_self_smul_I (contDiff_infty.1 h.contDiff_slicePotential 2)]
  have h0 : 0 ≤ SeidelSmith.levi (slicePotential n φ) y v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [SeidelSmith.levi]
    · exact (h.levi_pos y hv).le
  exact (hC y v).2.trans (mul_le_mul_of_nonneg_right (by linarith [hD y]) h0)

end SymplecticKhovanov.PotentialSanity

/-
Tests for Weyl systems.
-/
import Canon.Analysis.UnitaryGroup.HeisenbergPair
import Canon.Lemmas.Analysis.UnitaryGroup.Basic
import Canon.Lemmas.Analysis.UnitaryGroup.PhaseTranslationProduct
import Canon.Published.Quantum.WeylSystem
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for Weyl systems

* `exists_schrodinger`: the Schrödinger representation on `L²(ℝ^I)`.
* `isHeisenbergPair_iff`: the Weyl systems over the plane are the Heisenberg pairs.
* `map_zero`, `star_eq`, `unitaryGroup_smul`, `mul_eq_smul_mul`: first properties.
* `eq_zero_of_finiteDimensional`, `isWeylSystem_one_iff`: the operators of a finite-dimensional
  space, and the identity operators, are Weyl systems for the form zero alone.
* `exists_not_isWeylSystem`: continuity does not follow from the relation of Weyl.
-/

namespace Published.Quantum.WeylSystemSanity

open MeasureTheory

section General

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On vectors with `ω (u, v) = 0` a Weyl system is multiplicative. -/
theorem map_add {W : V → unitary (H →L[ℂ] H)} (h : IsWeylSystem ω W) {u v : V} (h0 : ω u v = 0) :
    W (u + v) = W u * W v := by
  have h1 := h.mul_eq u v
  rw [h0] at h1
  exact Subtype.ext (by simpa using h1.symm)

/-- The operator of the vector zero is the identity. -/
theorem map_zero {W : V → unitary (H →L[ℂ] H)} (h : IsWeylSystem ω W) : W 0 = 1 := by
  have h1 := map_add h (u := 0) (v := 0) (h.isAlt 0)
  rw [add_zero] at h1
  exact mul_eq_left.1 h1.symm

/-- The adjoint of an operator is the operator of the opposite vector. -/
theorem star_eq {W : V → unitary (H →L[ℂ] H)} (h : IsWeylSystem ω W) (u : V) :
    star (W u) = W (-u) := by
  have h1 := map_add h (u := u) (v := -u) (by rw [_root_.map_neg, h.isAlt, neg_zero])
  rw [add_neg_cancel, map_zero h] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm).symm

/-- Along a line a Weyl system is a strongly continuous unitary group. -/
theorem unitaryGroup_smul {W : V → unitary (H →L[ℂ] H)} (h : IsWeylSystem ω W) (u : V) :
    UnitaryGroup fun t : ℝ => (W (t • u) : H →L[ℂ] H) where
  map_zero := by rw [zero_smul, map_zero h]; rfl
  map_add s t := by
    rw [add_smul, map_add h (by rw [map_smul, map_smul, LinearMap.smul_apply, h.isAlt]; simp)]
    rfl
  norm_map t x := ContinuousLinearMap.norm_map_of_mem_unitary (W (t • u)).2 x
  continuous := h.continuous u

/-- The commutation relation: exchanging two operators costs the phase `exp (-i ω (u, v))`. -/
theorem mul_eq_smul_mul {W : V → unitary (H →L[ℂ] H)} (h : IsWeylSystem ω W) (u v : V) :
    (W u * W v : H →L[ℂ] H) = Complex.exp (-(ω u v : ℝ) * Complex.I) • (W v * W u : H →L[ℂ] H) := by
  rw [h.mul_eq u v, h.mul_eq v u, smul_smul, ← Complex.exp_add, add_comm v u, ← h.isAlt.neg_eq]
  congr 2
  push_cast
  ring

/-- A form is zero if some power of all its phases is one. -/
theorem eq_zero_of_exp_pow {n : ℕ} (hn : n ≠ 0)
    (h : ∀ u v, Complex.exp (-(ω u v : ℝ) * Complex.I) ^ n = 1) : ω = 0 := by
  ext u v
  by_contra h0
  have h0' : ω u v ≠ 0 := h0
  have h1 := h ((-Real.pi / (n * ω u v)) • u) v
  have h2 : (n : ℂ) * (-((-Real.pi / (n * ω u v) * ω u v : ℝ) : ℂ) * Complex.I) =
      Real.pi * Complex.I := by
    have h3 : (-Real.pi / (n * ω u v) * ω u v : ℝ) = -Real.pi / n := by field_simp
    rw [h3]
    push_cast
    field_simp
  rw [← Complex.exp_nat_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, h2,
    Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- A nonzero form has no Weyl system on a nonzero space of finite dimension. -/
theorem eq_zero_of_finiteDimensional [Nontrivial H] [FiniteDimensional ℂ H]
    {W : V → unitary (H →L[ℂ] H)} (h : IsWeylSystem ω W) : ω = 0 := by
  have hu : ∀ u, LinearMap.det ((W u : H →L[ℂ] H) : H →ₗ[ℂ] H) ≠ 0 := fun u h0 => by
    have h1 := congrArg (fun T : H →L[ℂ] H => LinearMap.det (T : H →ₗ[ℂ] H))
      (Unitary.mul_star_self_of_mem (W u).2)
    simp only [ContinuousLinearMap.toLinearMap_mul, map_mul, h0, zero_mul] at h1
    exact zero_ne_one (h1.trans LinearMap.det_id)
  refine eq_zero_of_exp_pow (Module.finrank_pos (R := ℂ) (M := H)).ne' fun u v => ?_
  have h1 := congrArg (fun T : H →L[ℂ] H => LinearMap.det (T : H →ₗ[ℂ] H)) (mul_eq_smul_mul h u v)
  simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_mul,
    LinearMap.det_smul, map_mul] at h1
  rw [mul_comm (LinearMap.det ((W v : H →L[ℂ] H) : H →ₗ[ℂ] H))] at h1
  exact (mul_eq_right₀ (mul_ne_zero (hu u) (hu v))).1 h1.symm

/-- The identity operators of a space other than zero are a Weyl system for the form zero alone. -/
theorem isWeylSystem_one_iff [Nontrivial H] :
    IsWeylSystem ω (fun _ => (1 : unitary (H →L[ℂ] H))) ↔ ω = 0 := by
  refine ⟨fun h => eq_zero_of_exp_pow one_ne_zero fun u v => ?_, ?_⟩
  · have h1 := mul_eq_smul_mul h u v
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h2 := congrArg (fun T : H →L[ℂ] H => T x) h1
    rw [pow_one]
    exact smul_left_injective ℂ hx (by simpa using h2.symm)
  · rintro rfl
    exact ⟨fun _ => rfl, fun u v => by simp, fun u x => continuous_const⟩

/-- The members of a unitary group are unitary. -/
theorem mem_unitary {U : ℝ → H →L[ℂ] H} (h : UnitaryGroup U) (t : ℝ) :
    U t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, h.adjoint_map, ← h.map_add,
    ← h.map_add, neg_add_cancel, add_neg_cancel, h.map_zero]
  exact ⟨rfl, rfl⟩

/-- A unitary operator stays unitary when it is multiplied by a phase. -/
theorem exp_smul_mem_unitary (θ : ℝ) {U : H →L[ℂ] H} (h : U ∈ unitary (H →L[ℂ] H)) :
    Complex.exp (θ * Complex.I) • U ∈ unitary (H →L[ℂ] H) := by
  refine Unitary.smul_mem_of_mem ?_ h
  rw [Unitary.mem_iff, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  simp

/-- The Weyl systems over the plane, with `ω ((s, t), (s', t')) = (t s' - s t') / 2π`, are the
Heisenberg pairs. -/
theorem isHeisenbergPair_iff {P X : ℝ → H →L[ℂ] H} {ω : LinearMap.BilinForm ℝ (ℝ × ℝ)}
    (hω : ∀ p q, ω p q = (p.2 * q.1 - p.1 * q.2) / (2 * Real.pi)) :
    IsHeisenbergPair P X ↔ ∃ W : ℝ × ℝ → unitary (H →L[ℂ] H), IsWeylSystem ω W ∧
      (∀ s, (W (s, 0) : H →L[ℂ] H) = P s) ∧ ∀ t, (W (0, t) : H →L[ℂ] H) = X t := by
  constructor
  · intro h
    have hu : ∀ p : ℝ × ℝ, Complex.exp ((-(p.1 * p.2 / (4 * Real.pi)) : ℝ) * Complex.I) •
        (P p.1 * X p.2) ∈ unitary (H →L[ℂ] H) := fun p =>
      exp_smul_mem_unitary _ (mul_mem (mem_unitary h.fst _) (mem_unitary h.snd _))
    refine ⟨fun p => ⟨_, hu p⟩, ⟨fun p => ?_, fun p q => ?_, fun p x => ?_⟩, fun s => ?_,
      fun t => ?_⟩
    · rw [hω, mul_comm, sub_self, zero_div]
    · have h1 : P p.1 * X p.2 * (P q.1 * X q.2) =
          Complex.exp (-((q.1 * p.2 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) •
            (P (p.1 + q.1) * X (p.2 + q.2)) := by
        have h2 : X p.2 * P q.1 = Complex.exp (-((q.1 * p.2 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) •
            (P q.1 * X p.2) := by
          rw [h.weyl, smul_smul, ← Complex.exp_add]
          simp
        rw [h.fst.map_add, h.snd.map_add, mul_assoc, ← mul_assoc (X p.2), h2]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      change (_ • _) * (_ • _) = _ • (_ • _)
      rw [smul_mul_smul_comm, h1, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, hω]
      congr 2
      rw [Prod.fst_add, Prod.snd_add]
      push_cast
      field_simp
      ring
    · have h1 : Continuous fun t : ℝ => P (t * p.1) (X (t * p.2) x) := by
        refine continuous_iff_continuousAt.2 fun t₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
        have hX : Continuous fun t : ℝ => X (t * p.2) x :=
          (h.snd.continuous x).comp (continuous_mul_const p.2)
        have hP : Continuous fun t : ℝ => P (t * p.1) (X (t₀ * p.2) x) :=
          (h.fst.continuous _).comp (continuous_mul_const p.1)
        have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 (hX.tendsto t₀)).add
          (tendsto_iff_norm_sub_tendsto_zero.1 (hP.tendsto t₀))
        rw [add_zero] at h0
        refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h0
        rw [← h.fst.norm_map (t * p.1) (X (t * p.2) x - X (t₀ * p.2) x), _root_.map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 : Continuous fun t : ℝ =>
          Complex.exp ((-(t * p.1 * (t * p.2) / (4 * Real.pi)) : ℝ) * Complex.I) := by fun_prop
      exact h2.smul h1
    · simp [h.snd.map_zero]
    · simp [h.fst.map_zero]
  · rintro ⟨W, h, hP, hX⟩
    have h1 := unitaryGroup_smul h (1, 0)
    have h2 := unitaryGroup_smul h (0, 1)
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, hP, hX] at h1 h2
    refine ⟨h1, h2, fun s t => ?_⟩
    rw [← hP, ← hX, mul_eq_smul_mul h, hω]
    congr 3
    push_cast
    ring

end General

/-- A discontinuous character of the real line satisfies the relation of Weyl for the form zero, but
is no Weyl system. -/
theorem exists_not_isWeylSystem :
    ∃ W : ℝ → unitary (ℂ →L[ℂ] ℂ), (∀ s t, W (s + t) = W s * W t) ∧
      ¬ IsWeylSystem (0 : LinearMap.BilinForm ℝ ℝ) W := by
  have hne : (Submodule.span ℚ {(1 : ℝ)}).mkQ √2 ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by rw [← hq, Rat.smul_one_eq_cast]⟩
  obtain ⟨g, hg⟩ := not_forall.1 fun h => hne ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  let q : ℝ → ℝ := fun t => g ((Submodule.span ℚ {(1 : ℝ)}).mkQ t)
  have hq : ∀ s t, q (s + t) = q s + q t := fun s t => by simp [q]
  have hr : ∀ r : ℚ, q r = 0 := fun r => by
    have h : (Submodule.span ℚ {(1 : ℝ)}).mkQ r = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      exact ⟨r, Rat.smul_one_eq_cast ℝ r⟩
    exact (congrArg (fun x => (g x : ℝ)) h).trans (by simp)
  refine ⟨fun t => ⟨_, exp_smul_mem_unitary (q t / q √2 * Real.pi) (one_mem _)⟩, fun s t => ?_,
    fun h => ?_⟩
  · ext
    simp [hq, add_div, add_mul, Complex.exp_add]
  · have h1 : Continuous fun t : ℝ => Complex.exp ((q t / q √2 * Real.pi : ℝ) * Complex.I) := by
      simpa using h.continuous 1 1
    have h2 := congrFun (Rat.denseRange_cast.equalizer h1 (continuous_const (y := (1 : ℂ)))
      (funext fun r => by simp [hr])) √2
    have h3 : q √2 ≠ 0 := by simpa [q] using hg
    rw [div_self h3, one_mul, Complex.exp_pi_mul_I] at h2
    norm_num at h2

/-- The *Schrödinger representation*: the operators `f ↦ exp (i (b · x + a · b / 2)) f (x + a)` of
`L²(ℝ^I)` are a Weyl system over `ℝ^I × ℝ^I`. -/
theorem exists_schrodinger {I : Type*} [Fintype I]
    {ω : LinearMap.BilinForm ℝ ((I → ℝ) × (I → ℝ))}
    (hω : ∀ p q, ω p q = q.1 ⬝ᵥ p.2 - p.1 ⬝ᵥ q.2) :
    ∃ W : (I → ℝ) × (I → ℝ) → unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I),
      IsWeylSystem ω W ∧ ∀ p (f : Schrodinger.L2 I),
        ((W p : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) f : (I → ℝ) → ℂ) =ᵐ[volume]
          fun x => Complex.exp ((p.2 ⬝ᵥ x + p.1 ⬝ᵥ p.2 / 2 : ℝ) * Complex.I) * f (x + p.1) := by
  have hU : ∀ p : (I → ℝ) × (I → ℝ), UnitaryGroup fun t : ℝ =>
      Schrodinger.phase ⟨fun x => (t • p.2) ⬝ᵥ x + (t • p.1) ⬝ᵥ (t • p.2) / 2, by fun_prop⟩ *
        Schrodinger.translation (t • p.1) := fun p => by
    have h := Schrodinger.unitaryGroup_phase_translation
      (∑ i, p.2 i • ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ) p.1 (p.1 ⬝ᵥ p.2 / 2)
      (by simp [dotProduct, mul_comm]; ring)
    convert h using 6 with t x
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply]
    rw [← dotProduct]
    ring
  refine ⟨fun p => ⟨_, by simpa using mem_unitary (hU p) 1⟩,
    ⟨fun p => ?_, fun p q => ?_, fun p f => ?_⟩, fun p f => ?_⟩
  · rw [hω, dotProduct_comm, sub_self]
  · refine (Schrodinger.phase_translation_mul_phase_translation _ _ _ _).trans ?_
    change _ = _ • (Schrodinger.phase _ * Schrodinger.translation _)
    rw [← smul_mul_assoc, ← Complex.ofReal_neg, Schrodinger.smul_phase_eq_phase_add_const]
    congr 2
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.const_apply, Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct, hω,
      dotProduct_comm q.2 p.1]
    ring
  · exact (hU p).continuous f
  · filter_upwards [Schrodinger.coeFn_phase ⟨fun x => p.2 ⬝ᵥ x + p.1 ⬝ᵥ p.2 / 2, by fun_prop⟩
      (Schrodinger.translation p.1 f), Schrodinger.coeFn_translation p.1 f] with x h1 h2
    exact h1.trans (congrArg _ h2)

end Published.Quantum.WeylSystemSanity

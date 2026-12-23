/-
The Poincaré homology sphere and the radial limits of its false theta series: proof.
-/
import Canon.Bridge.Proofs.WRT.PoincareValue
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.PoincareRadial
import Canon.Lemmas.EichlerIntegral.PeriodicModular
import Canon.Lemmas.QuantumModular.Automorphy
import Canon.QuantumModular.Form.Statements
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The invariants of the Poincaré sphere as radial limits: proof
-/

open Filter Topology Complex MatrixGroups EichlerIntegral Finset
open scoped Manifold ContDiff

namespace QuantumModular

/-- The radial limits of the false theta series of the Poincaré sphere give its invariants and
form a quantum modular form of weight `1/2`.

Route: Habiro's cyclotomic expansion of the left trefoil
(`EichlerIntegral.hasExpansion_leftTrefoil`) gives the invariant of surgery with framing `-1` as a
finite sum at every root of unity
(`EichlerIntegral.isHomologySphereValue_leftTrefoil_iff`). The limit of a series of mean zero
against a Gaussian (`EichlerIntegral.tendsto_tsum_mul_exp_sq`) and a Gauss-sum identity
(`EichlerIntegral.mul_two_mul_one_sub_poincareSum`) give the radial limit
(`EichlerIntegral.tendsto_poincareFalseTheta`). The transformation of the theta series under the
modular group (`EichlerIntegral.exists_isTransform_isRegularAt`) gives the modularity
(`EichlerIntegral.exists_quantum_modular_odd`).
Departure: the formula of Lawrence and Zagier for the invariant at `exp (2πi/k)`, taken from Seifert
fibrations, and its Galois conjugates are not used; the cyclotomic expansion takes their place. -/
theorem lawrence_zagier_poincareSphere_proved :
    let χ : ℕ → ℂ := fun n =>
      if n % 60 = 1 ∨ n % 60 = 11 ∨ n % 60 = 19 ∨ n % 60 = 29 then 1
      else if n % 60 = 31 ∨ n % 60 = 41 ∨ n % 60 = 49 ∨ n % 60 = 59 then -1 else 0
    let A : ℂ → ℂ := fun q => ∑' n : ℕ, χ n * q ^ ((n ^ 2 - 1) / 120)
    let W : ℂ → ℂ := fun ζ =>
      -ζ * ∑ n ∈ Finset.range (orderOf ζ),
        ζ ^ n * ∏ j ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - ζ ^ j)
    let θ : ℂ → ℂ := fun τ => ∑' n : ℕ, χ n * exp (Real.pi * I * n ^ 2 * τ / 60)
    let f : ℚ → ℂ := fun x =>
      2 * exp (Real.pi * I * x / 60) * (1 - W (exp (2 * Real.pi * I * x)))
    (∀ n : ℕ, χ n ≠ 0 → n ^ 2 % 120 = 1) ∧
      (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => χ n * q ^ ((n ^ 2 - 1) / 120)) ∧
      DifferentiableOn ℂ A (Metric.ball 0 1) ∧
      (∀ ζ : ℂ, IsOfFinOrder ζ → ∀ n : ℕ, orderOf ζ ≤ n + 1 →
        ∏ j ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - ζ ^ j) = 0) ∧
      W 1 = 0 ∧
      (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
        Kirby.IsSurgery
            (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
              Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
          ∀ ζ : ℂ, IsOfFinOrder ζ → ζ ≠ 1 →
            ∀ τ : ℂ, WRT.IsHomologySphereValue ζ M o τ ↔ W ζ = ζ * (ζ - 1) * τ) ∧
      (∀ ζ : ℂ, IsOfFinOrder ζ →
        Tendsto (fun t : ℝ => A (ζ * exp (-(t : ℂ)))) (𝓝[>] 0) (𝓝 (2 * (1 - W ζ)))) ∧
      (∀ τ : ℂ, 0 < τ.im → θ τ = exp (Real.pi * I * τ / 60) * A (exp (2 * Real.pi * I * τ))) ∧
      (∀ x : ℚ, Tendsto (fun t : ℝ => θ ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 (f x))) ∧
      ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle), IsQuantumModularForm (1 / 2) Γ v f ∧
        ∀ γ : Γ, 0 < γ.1.1 1 0 → ∃ h : ℝ → ℂ,
          AnalyticOnNhd ℝ h {x : ℝ | 0 < (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1} ∧
            ∀ x : ℚ, 0 < (γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1 →
              h x = f x - (v γ : ℂ) * ((γ.1.1 1 0 : ℂ) * x + γ.1.1 1 1) ^ (-(1 / 2) : ℂ) *
                f (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)) := by
  intro χ A W θ f
  have hχ1 : ∀ n, ‖χ n‖ ≤ 1 := fun n => by
    simp only [χ]
    split_ifs <;> simp
  have hsq : ∀ n : ℕ, χ n ≠ 0 → n ^ 2 % 120 = 1 := fun n hn =>
    sq_mod_of_poincareSign_ne_zero (R := ℂ) hn
  have hterm : ∀ (τ : ℂ) (n : ℕ), χ n * exp (Real.pi * I * n ^ 2 * τ / 60) =
      exp (Real.pi * I * τ / 60) * (χ n * exp (2 * Real.pi * I * τ) ^ ((n ^ 2 - 1) / 120)) := by
    intro τ n
    by_cases hn : χ n = 0
    · simp [hn]
    have h : (n : ℂ) ^ 2 = 120 * (((n ^ 2 - 1) / 120 : ℕ) : ℂ) + 1 := by
      have := hsq n hn
      exact_mod_cast (show n ^ 2 = 120 * ((n ^ 2 - 1) / 120) + 1 by omega)
    rw [← exp_nat_mul, mul_left_comm, ← Complex.exp_add, h]
    congr 2
    ring
  have hθ : ∀ τ : ℂ, θ τ = exp (Real.pi * I * τ / 60) * A (exp (2 * Real.pi * I * τ)) := fun τ => by
    simp only [θ, A, ← tsum_mul_left]
    exact tsum_congr (hterm τ)
  have hA : ∀ ζ : ℂ, IsOfFinOrder ζ →
      Tendsto (fun t : ℝ => A (ζ * exp (-(t : ℂ)))) (𝓝[>] 0) (𝓝 (2 * (1 - W ζ))) :=
    fun ζ hζ => tendsto_poincareFalseTheta hζ
  have hlim : ∀ x : ℚ, Tendsto (fun t : ℝ => θ ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 (f x)) := by
    intro x
    have hpi : Tendsto (fun t : ℝ => 2 * Real.pi * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) =>
          show (0 : ℝ) < 2 * Real.pi * t by positivity⟩
    have hpre : Tendsto (fun t : ℝ => exp (Real.pi * I * ((x : ℂ) + t * I) / 60)) (𝓝[>] 0)
        (𝓝 (exp (Real.pi * I * (x : ℂ) / 60))) :=
      ((by fun_prop : Continuous fun t : ℝ =>
        exp (Real.pi * I * ((x : ℂ) + t * I) / 60)).tendsto' 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds
    have hfin : IsOfFinOrder (exp (2 * Real.pi * I * (x : ℂ))) :=
      isOfFinOrder_iff_pow_eq_one.2
        ⟨x.den, x.den_pos, (Complex.isPrimitiveRoot_exp_rat x).pow_eq_one⟩
    have h := hpre.mul ((hA _ hfin).comp hpi)
    rw [show exp (Real.pi * I * (x : ℂ) / 60) *
        (2 * (1 - W (exp (2 * Real.pi * I * (x : ℂ))))) = f x by simp only [f]; ring] at h
    refine h.congr fun t => ?_
    rw [hθ, Function.comp_apply]
    congr 2
    rw [← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(2 * Real.pi * t) : ℂ) * I_sq
  refine ⟨hsq, fun q hq => ?_, ?_, fun ζ hζ n hn => ?_, ?_, ?_, hA, fun τ _ => hθ τ, hlim, ?_⟩
  · exact summable_mul_pow_div hq (d := 120) (by norm_num) (C := 1) (e := 0) fun n => by
      simpa using hχ1 n
  · intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    obtain ⟨r, hr, hr1⟩ := exists_between hq
    have hr0 : 0 ≤ r := (norm_nonneg q).trans hr.le
    have hu : Summable fun n : ℕ => ‖χ n * (r : ℂ) ^ ((n ^ 2 - 1) / 120)‖ :=
      (summable_mul_pow_div (q := (r : ℂ)) (by simpa [abs_of_nonneg hr0] using hr1) (d := 120)
        (by norm_num) (C := 1) (e := 0) fun n => by simpa using hχ1 n).norm
    have hd : DifferentiableOn ℂ A (Metric.ball 0 r) :=
      differentiableOn_tsum_of_summable_norm hu
        (fun n => ((differentiable_id.pow _).const_mul _).differentiableOn) Metric.isOpen_ball
        fun n w hw => by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hr0]
          gcongr
          exact (mem_ball_zero_iff.1 hw).le
    exact ((hd.differentiableAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hr))).differentiableWithinAt)
  · have hk := hζ.orderOf_pos
    have hdiv := Nat.div_add_mod n (orderOf ζ)
    have hmod := Nat.mod_lt n hk
    refine prod_eq_zero (Finset.mem_Icc.2 (show n + 1 ≤ orderOf ζ * (n / orderOf ζ + 1) ∧
      orderOf ζ * (n / orderOf ζ + 1) ≤ 2 * n + 1 by rw [mul_add_one]; omega)) ?_
    rw [pow_mul, pow_orderOf_eq_one, one_pow, sub_self]
  · simp [W]
  · intro M _ _ _ o hs ζ hζ h1 τ
    rw [isHomologySphereValue_leftTrefoil_iff hs hζ h1 τ]
    exact eq_comm
  · set χ' : ℤ → ℂ := fun n => χ (n % 60).toNat with hχ'
    have hper : Function.Periodic χ' ((60 : ℕ) : ℤ) := fun n => by
      simp only [hχ', Nat.cast_ofNat, Int.add_emod_right]
    have hodd : ∀ n : ℤ, χ' (-n) = -χ' n := fun n => by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n % 60 = k := ⟨(n % 60).toNat, by omega⟩
      have hk60 : k < 60 := by omega
      have hneg : (-n) % 60 = (-(k : ℤ)) % 60 := by omega
      simp only [hχ', hk, hneg, Int.toNat_natCast]
      interval_cases k <;> simp (config := { decide := true }) [χ]
    have hval : ∀ n : ℕ, χ' n = χ n := fun n => by
      simp only [hχ', χ, show ((n : ℤ) % 60).toNat = n % 60 by omega, Nat.mod_mod]
    obtain ⟨ε, hε, hmod, hlaw⟩ := exists_quantum_modular_odd (M := 60) (by decide) hper hodd
      (f := f) fun x => by simpa [θ, hval, Nat.cast_ofNat] using hlim x
    obtain ⟨Γ, v, hv, -⟩ := exists_isQuantumModularForm (k := 1) (K := 2 * 60) hε
      (fun γ hγ => by simpa using hmod γ hγ)
      fun A hA B hB x hxB hxAB => by
        simpa using hlaw ⟨((1 : ℕ) : ℤ), by rw [hval]; simp [χ]⟩ A hA B hB x hxB hxAB
    have hv' : IsQuantumModularForm (1 / 2) Γ v f := by simpa using hv
    refine ⟨Γ, v, hv', fun γ _ => ?_⟩
    obtain ⟨h, hh, hhx⟩ := hv'.2.2 γ
    refine ⟨h, hh.mono fun x hx => ne_of_gt hx, fun x hx => ?_⟩
    have hxR : 0 < (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 := by exact_mod_cast Rat.cast_pos.2 hx
    rw [hhx x hx.ne', automorphyFactor_eq_cpow _ _ (Or.inr hxR)]
    simp

end QuantumModular

import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeExpansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.SaddleGaussian
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.TailBound

/-!
# The expansion of a sum with one saddle

A sequence that differs from `exp (N q) P N Nᵉ` times a lattice sum by an amount negligible
against `exp (N ς)`, `ς = q + f z₀`, where `P` has an expansion with non-zero leading coefficient
and the lattice sum satisfies the hypotheses of the saddle point method in `n = 2 (3/2 - e)`
variables, has the expansion `exp (N ς) N^(3/2) w (1 + ∑ κ i ħⁱ)`.

## Main results

* `VolumeConjecture.Expansion.exists_sum_expansion`: the expansion on a contour of constant
  height, with non-zero leading coefficient.
* `VolumeConjecture.Expansion.exists_hasExpansion_of_lattice`: the step from a lattice sum.
-/

noncomputable section

open Filter Topology Asymptotics MeasureTheory Finset
open scoped Real Matrix

namespace VolumeConjecture.Expansion

variable {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} {a : ℕ → (Fin n → ℂ) → ℂ}
  {h : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → Fin n → ℂ} {H : Matrix (Fin n) (Fin n) ℂ}
  {K : Set (Fin n → ℝ)} {x₀ v : Fin n → ℝ}
  {Y c : ℝ} {T : ℕ → Finset (Fin n → ℤ)}
  {u P p : ℕ → ℂ} {e : ℝ} {q : ℂ}

/-- From a lattice sum `L` with an expansion of leading coefficient `γ 0 ≠ 0` to a sequence that
differs negligibly from `exp (N q) P N Nᵉ` times it, `e + n / 2 = 3 / 2`. -/
theorem exists_hasExpansion_of_lattice {L : ℕ → ℂ} {γ : ℕ → ℂ} {z : ℂ} (hne : γ 0 ≠ 0)
    (hL : ∀ m : ℕ, (fun N : ℕ => L N / Complex.exp (N * z) / ((Real.sqrt N ^ n : ℝ) : ℂ) -
        ∑ i ∈ range (m + 1), γ i / (N : ℂ) ^ i) =O[atTop] fun N : ℕ => ((N : ℝ) ^ (m + 1))⁻¹)
    (hP : HasExpansion P p) (hp : p 0 ≠ 0) (he : e + (n : ℝ) / 2 = 3 / 2)
    (hu : IsNegligible fun N => (u N - Complex.exp (N * q) * P N * ((N : ℝ) ^ e : ℝ) * L N) /
      Complex.exp (N * (q + z))) :
    ∃ b : ℕ → ℂ, b 0 ≠ 0 ∧ b 0 = p 0 * γ 0 ∧
      HasExpansion (fun N => u N / (Complex.exp (N * (q + z)) *
        ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) b := by
  have hrest : IsNegligible fun N => (u N - Complex.exp (N * q) * P N * ((N : ℝ) ^ e : ℝ) * L N) /
      (Complex.exp (N * (q + z)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ)) := fun m => by
    refine (IsBigO.of_bound 1 ?_).trans (hu m)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.2 hN) (by norm_num)
    rw [one_mul, ← div_div, norm_div _ (_ : ℂ), Complex.norm_real, Real.norm_eq_abs]
    exact div_le_self (norm_nonneg _) (h1.trans (le_abs_self _))
  refine ⟨_, ?_, ?_, ((hP.mul (HasExpansion.of_succ (a := γ) hL)).add_negligible hrest).congr' ?_⟩
  · simpa using mul_ne_zero hp hne
  · simp
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have key : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ e * Real.sqrt N ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul hN'.le, ← Real.rpow_add hN']
    congr 1
    linarith
  have h1 : (((N : ℝ) ^ e : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hN' e).ne'
  have h2 : ((Real.sqrt N ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_pos.2 hN').ne')
  have h3 := Complex.exp_ne_zero ((N : ℂ) * z)
  have h4 := Complex.exp_ne_zero ((N : ℂ) * q)
  simp only [key, mul_add, Complex.exp_add, Complex.ofReal_mul]
  field_simp
  ring

/-- **The expansion of a sum with one saddle**, on a contour of constant height. Under the
hypotheses of `exists_affine_lattice_expansion_of_bound` for `E = Re f` and `A = 0`, with a
gradient `g` of `f` that vanishes and is differentiable at the saddle and a prefactor
`exp (N q) P N Nᵉ`, `e + n / 2 = 3 / 2`, the sequence `u N / (exp (N (q + f z₀)) N^(3/2))` has an
expansion with non-zero leading coefficient. -/
theorem exists_sum_expansion (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (ha : ∀ i, DifferentiableOn ℂ (a i) U) (hh : ∀ᶠ N in atTop, DifferentiableOn ℂ (h N) U)
    (hexp : HasExponentExpansion U h f a)
    (hK : IsCompact K) (hY : 0 < Y)
    (hmemY : ∀ x ∈ K, ∀ j y, |y| ≤ Y → complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ x ∈ K, ∀ s ∈ Set.Icc (0 : ℝ) 1, complexPoint x (s • v) ∈ U)
    (hgrad : g (complexPoint x₀ v) = 0) (hint : x₀ ∈ interior K)
    (hfront : ∀ x ∈ frontier K, (f (complexPoint x 0)).re < (f (complexPoint x₀ v)).re)
    (hline : ∀ x ∈ K, ∀ j y, |y| = Y →
      (f (complexPoint x (Pi.single j y))).re - 2 * π * Y < (f (complexPoint x₀ v)).re)
    (hside : ∀ x ∈ frontier K, ∀ j y, |y| ≤ Y →
      (f (complexPoint x (Pi.single j y))).re - 2 * π * |y| < (f (complexPoint x₀ v)).re)
    (hseg : ∀ x ∈ frontier K, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (f (complexPoint x (s • v))).re < (f (complexPoint x₀ v)).re)
    (hlt : ∀ x ∈ K, x ≠ x₀ → (f (complexPoint x v)).re < (f (complexPoint x₀ v)).re)
    (hc : 0 < c)
    (hnear : ∀ᶠ x in 𝓝 x₀,
      (f (complexPoint x v)).re ≤ (f (complexPoint x₀ v)).re - c * ‖x - x₀‖ ^ 2)
    (hT : ∀ᶠ N in atTop, ∀ k, k ∈ T N ↔ cellCenter N k ∈ K)
    (hfg : ∀ᶠ z in 𝓝 (complexPoint x₀ v), ∀ w,
      HasDerivAt (fun t : ℂ => f (z + t • w)) (∑ i, g z i * w i) 0)
    (hgH : ∀ w i, HasDerivAt (fun t : ℂ => g (complexPoint x₀ v + t • w) i) (∑ j, H i j * w j) 0)
    (hP : HasExpansion P p) (hp : p 0 ≠ 0) (he : e + (n : ℝ) / 2 = 3 / 2)
    (hu : IsNegligible fun N => (u N - Complex.exp (N * q) * P N * ((N : ℝ) ^ e : ℝ) *
      ∑ k ∈ T N, Complex.exp (h N (complexPoint (cellCenter N k) 0))) /
        Complex.exp (N * (q + f (complexPoint x₀ v)))) :
    ∃ b : ℕ → ℂ, b 0 ≠ 0 ∧
      b 0 = p 0 * (Complex.exp (a 0 (complexPoint x₀ v)) *
        ∫ w : Fin n → ℝ, Complex.exp (saddleForm f (complexPoint x₀ v) (realVec w))) ∧
      HasExpansion (fun N => u N / (Complex.exp (N * (q + f (complexPoint x₀ v))) *
        ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) b := by
  set z₀ := complexPoint x₀ v with hz₀
  have hz₀U : z₀ ∈ U := by simpa [hz₀] using hmemv x₀ (interior_subset hint) 1 (by simp)
  have hcrit := fderiv_eq_zero_of_gradient hU hz₀U hf hfg.self_of_nhds hgrad
  obtain ⟨γ, hγ0, hγ⟩ := exists_affine_lattice_expansion_of_bound
    (F := fun N z => Complex.exp (h N z)) (E := fun z => (f z).re) (Y := fun _ => Y)
    (A := (0 : Matrix (Fin n) (Fin n) ℝ)) hU
    (hh.mono fun N hN => hN.cexp) (Complex.continuous_re.comp_continuousOn hf.continuousOn)
    (fun Z hZU hZ ε hε => hexp.eventually_norm_exp_le (ha 0).continuousOn hZU hZ hε) hU
    hz₀U hf ha hh hexp (Eventually.of_forall fun N z _ => rfl) hK (fun _ => hY) hmemY
    (by simpa using hmemv) hcrit hint hfront hline hside (by simpa using hseg)
    (by simpa using hlt) hc (by simpa using hnear) hT
  have hS0 : {x : Fin n → ℝ | (f (z₀ + (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ realVec x)).re ≤
      (f z₀).re - c * ‖x‖ ^ 2} ∈ 𝓝 0 := by
    filter_upwards [((by fun_prop : Continuous fun x : Fin n → ℝ => x₀ + x).tendsto' 0 x₀
      (add_zero _)).eventually hnear] with x hx
    have h := add_mulVec_realVec x₀ v x 0
    simp only [Matrix.zero_mulVec, add_zero, Matrix.map_zero _ Complex.ofReal_zero, smul_zero,
      ← hz₀] at h
    rw [h]
    simpa using hx
  simp only [Matrix.map_zero _ Complex.ofReal_zero, smul_zero, add_zero, Matrix.det_one, one_mul,
    Matrix.one_mulVec] at hγ0
  have hne : γ 0 ≠ 0 := by
    rw [hγ0]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    simpa using
      integral_exp_saddleForm_mulVec_ne_zero hU hz₀U hf hcrit hS0 hc 1 (fun x hx => hx) hfg hgH
  obtain ⟨b, hb, hb0, hexpand⟩ := exists_hasExpansion_of_lattice (z := f z₀)
    (L := fun N => ∑ k ∈ T N, Complex.exp (h N (complexPoint (cellCenter N k) 0))) hne
    (by simpa only [← sum_div] using hγ) hP hp he hu
  exact ⟨b, hb, hb0.trans (congrArg _ hγ0), hexpand⟩

end VolumeConjecture.Expansion

end

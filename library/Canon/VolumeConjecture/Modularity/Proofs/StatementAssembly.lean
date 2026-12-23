import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Series
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly
import Canon.VolumeConjecture.Modularity.Proofs.CuspData

/-!
# From expansions at the cusps to modularity

If the values of a knot at the rational numbers have no zero and have an expansion at every cusp
with rate `r`, and the Kashaev invariant has an expansion whose rate is the complex volume over
`2π`, then the two rates agree modulo `2πi`, so `2π r = Vol + i c` for a representative `c` of
the Chern–Simons invariant, and the expansions at the cusps are the conclusion of the modularity
theorem, with one series for each first column of `γ`.

## Main definitions

* `VolumeConjecture.ModularityAux.jonesValue`: the value at a rational number.
* `VolumeConjecture.ModularityAux.HasModularValues`: no zero and expansions at every cusp.

## Main results

* `VolumeConjecture.ModularityAux.exp_rate_eq`: the rates agree modulo `2πi`.
* `VolumeConjecture.ModularityAux.HasModularValues.modularity`: the conclusion of the theorem.
-/

noncomputable section

open scoped Manifold MatrixGroups Real

open Complex Filter Asymptotics Topology Metric

namespace VolumeConjecture.ModularityAux

open Expansion (HasKashaevExpansion kashaevValue)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The value of the coloured Jones polynomial of `K` in colour `x.den` at `T = exp (2πix/4)`. -/
def jonesValue (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ℚ) : ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _)) (ColoredJones.ofLink K x.den)

/-- The values of `K` at the rational numbers have no zero and an expansion at every cusp. -/
def HasModularValues (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ r, HasCuspExpansion (jonesValue K) r ∧ ∀ x, jonesValue K x ≠ 0

/-- The values have period one. -/
theorem jonesValue_add_intCast (x : ℚ) (j : ℤ) : jonesValue K (x + j) = jonesValue K x := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨R, -, hR⟩ := exists_eval₂_ofLink_eq_mem_rootAlgebra (N := x.den) hK₀.symm x.den_pos
  have hd : (x + j).den = x.den := Rat.add_intCast_den x j
  rw [jonesValue, jonesValue, hd, hR, hR]
  congr 2
  simp only [Units.val_mk0, ← exp_nat_mul]
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨j, by push_cast; ring⟩

/-- The values at `-1/N` are those of the Kashaev invariant. -/
theorem jonesValue_neg_inv {N : ℕ} (hN : 1 ≤ N) :
    jonesValue K (-1 / N) = kashaevValue K N := by
  have hd : ((-1 : ℚ) / N).den = N := by
    have h : ((-1 : ℤ) : ℚ) / ((N : ℤ) : ℚ) = (-1 : ℚ) / N := by simp
    rw [← h]
    exact_mod_cast Rat.den_div_eq_of_coprime (a := -1) (b := (N : ℤ)) (by omega) (by simp)
  rw [jonesValue, kashaevValue, hd]
  congr 2
  refine Units.ext ?_
  simp only [Units.val_mk0]
  push_cast
  ring_nf

/-- Along the rationals of bounded denominator an expansion at a cusp holds uniformly. -/
theorem HasCuspExpansion.isBigO_atTop {J : ℚ → ℂ} {r : ℂ}
    (hper : ∀ (x : ℚ) (j : ℤ), J (x + j) = J x) {a b e : ℤ} {c : ℕ} {κ : ℕ → ℂ}
    (hκ : ∀ (ρ : ℚ) (m : ℕ),
      (fun k : ℕ => J ((a * (ρ + k) + b) / (c * (ρ + k) + e)) /
            (J ρ * exp (r * (((c * (ρ + k) + e : ℚ) : ℝ) : ℂ) / c) *
              ((((c * (ρ + k) + e : ℚ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
          ∑ i ∈ Finset.range m, κ i / (((c * (ρ + k) + e : ℚ) : ℝ) : ℂ) ^ i) =O[atTop]
        fun k : ℕ => ((((c * (ρ + k) + e : ℚ) : ℝ)) ^ m)⁻¹) (D m : ℕ) :
    (fun x : ℚ => J ((a * x + b) / (c * x + e)) /
          (J x * exp (r * (((c * x + e : ℚ) : ℝ) : ℂ) / c) *
            ((((c * x + e : ℚ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
        ∑ i ∈ Finset.range m, κ i / (((c * x + e : ℚ) : ℝ) : ℂ) ^ i) =O[atTop ⊓ 𝓟 {x | x.den ≤ D}]
      fun x : ℚ => ((((c * x + e : ℚ) : ℝ)) ^ m)⁻¹ := by
  classical
  choose C hC using fun ρ => (hκ ρ m).bound
  set S : Finset ℚ := (Finset.range D ×ˢ Finset.range D).image fun p => (p.1 : ℚ) / (p.2 + 1 : ℕ)
  set C' := ∑ ρ ∈ S, |C ρ|
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ ∈ S, _ :=
    eventually_atTop.1 ((Finset.eventually_all S).2 fun ρ _ => hC ρ)
  refine IsBigO.of_bound C' (eventually_inf_principal.2 ?_)
  filter_upwards [eventually_ge_atTop ((k₀ : ℚ) + 1)] with x hx hD
  have hx0 : (0 : ℚ) ≤ x := le_trans (by positivity) hx
  set ρ := Int.fract x with hρ
  set k := ⌊x⌋.toNat
  have hxk : x = ρ + k := by
    have h : ((k : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 hx0)
    rw [show (k : ℚ) = ((k : ℤ) : ℚ) by norm_cast, h, hρ, Int.fract_add_floor]
  have hρS : ρ ∈ S := by
    have hden : ρ.den ≤ D := by
      rw [hρ, Int.fract, sub_eq_add_neg, ← Int.cast_neg, Rat.add_intCast_den]
      exact hD
    have h1 : 0 ≤ ρ.num := Rat.num_nonneg.2 (Int.fract_nonneg x)
    have h2 : ρ.num < ρ.den := by
      have h : (ρ.num : ℚ) < ρ.den := by
        rw [← Rat.mul_den_eq_num ρ]
        exact mul_lt_of_lt_one_left (Nat.cast_pos.2 ρ.den_pos) (Int.fract_lt_one x)
      exact_mod_cast h
    refine Finset.mem_image.2 ⟨(ρ.num.toNat, ρ.den - 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · have e1 : ρ.den - 1 + 1 = ρ.den := by have := ρ.den_pos; omega
      simp only [e1]
      rw [show ((ρ.num.toNat : ℕ) : ℚ) = ((ρ.num : ℤ) : ℚ) by
        rw [← Int.toNat_of_nonneg h1]; push_cast; rfl, Rat.num_div_den]
  have hk : k₀ ≤ k := by
    have h : (k₀ : ℚ) ≤ k := by
      have := Int.fract_lt_one x
      rw [← hρ] at this
      linarith
    exact_mod_cast h
  have hJ : J x = J ρ := by
    rw [hxk]
    exact_mod_cast hper ρ k
  rw [hJ, hxk]
  refine (hk₀ k hk ρ hρS).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) hρS)

/-- **The rates agree modulo `2πi`.** -/
theorem exp_rate_eq {r ς w : ℂ} (hw : w ≠ 0) (hJ : jonesValue K 0 ≠ 0)
    (h : HasCuspExpansion (jonesValue K) r) {κ : ℕ → ℂ}
    (hK : (fun N : ℕ => kashaevValue K N / (exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
      (1 + ∑ i ∈ Finset.Icc 1 1, κ i * (2 * π * I / N) ^ i)) =O[atTop]
        fun N : ℕ => ((N : ℝ) ^ (1 + 1))⁻¹) :
    exp r = exp ς := by
  obtain ⟨μ, hμ0, hμ⟩ := h 0 (-1) 0 1 one_pos (by norm_num)
  have hlim : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- the expansion at the cusp
  set A : ℕ → ℂ := fun N =>
    kashaevValue K N / (jonesValue K 0 * exp (r * N) * (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ))
  have hA : Tendsto A atTop (𝓝 (μ 0)) := by
    have h0 : (fun N : ℕ => A N - μ 0) =O[atTop] fun N : ℕ => ((N : ℂ)⁻¹) ^ 1 := by
      refine Expansion.isBigO_inv_pow_iff.2 ((hμ 0 1).congr' ?_ ?_)
      · filter_upwards [eventually_ge_atTop 1] with N hN
        simp [A, ← jonesValue_neg_inv (K := K) hN]
      · exact Eventually.of_forall fun N => by simp
    simpa using (h0.trans_tendsto (by simpa using hlim)).add_const (μ 0)
  -- the expansion of the Kashaev invariant
  have hB : Tendsto (fun N : ℕ =>
      kashaevValue K N / (exp (N * ς) * (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * w)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 + ∑ i ∈ Finset.Icc 1 1, κ i * (2 * π * I / N) ^ i) atTop
        (𝓝 1) := by
      simpa [div_eq_mul_inv] using ((hlim.const_mul (2 * π * I)).const_mul (κ 1)).const_add 1
    have h2 := (Expansion.isBigO_inv_pow_iff.2 hK).trans_tendsto (by simpa using hlim.pow 2)
    simpa using h2.add h1
  have hg : Tendsto (fun N : ℕ => exp (N * (ς - r))) atTop (𝓝 (μ 0 * jonesValue K 0 / w)) := by
    have h1 := ((hA.div hB one_ne_zero).mul_const (jonesValue K 0)).div_const w
    simp only [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hB.eventually_ne one_ne_zero] with N hN
    obtain ⟨hk, hden⟩ := div_ne_zero_iff.1 hN
    have hpow := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hden).1).2
    simp only [A, Pi.div_apply, mul_sub, exp_sub, mul_comm r]
    have := exp_ne_zero ((N : ℂ) * r)
    field_simp
  have hL : μ 0 * jonesValue K 0 / w ≠ 0 := div_ne_zero (mul_ne_zero hμ0 hJ) hw
  have hquot := (hg.comp (tendsto_add_atTop_nat 1)).div hg hL
  rw [div_self hL] at hquot
  have := tendsto_nhds_unique hquot ((tendsto_const_nhds (x := exp (ς - r))).congr fun N => by
    simp [add_mul, exp_add])
  rwa [exp_sub, eq_comm, div_eq_one_iff_eq (exp_ne_zero _), eq_comm] at this

/-- The Chern–Simons invariant is a class modulo `π²`. -/
theorem isChernSimonsInvariant_add_int_mul {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    {c : ℝ} (h : Hyperbolic.IsChernSimonsInvariant oU c) (n : ℤ) :
    Hyperbolic.IsChernSimonsInvariant oU (c + n * π ^ 2) :=
  ⟨h.1, fun S g F h1 h2 h3 h4 => by
    rw [AddCircle.coe_add, show ((n : ℝ) * π ^ 2) = n • (π ^ 2) from (zsmul_eq_mul _ _).symm,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    exact h.2 S g F h1 h2 h3 h4⟩

/-- **Modularity from the expansions at the cusps and of the Kashaev invariant.** -/
theorem HasModularValues.modularity (hM : HasModularValues K)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement} (hK : HasKashaevExpansion K oU) :
    ∃ (V : ℂ) (c : ℝ) (φ : ℚ → ℕ → ℂ), Hyperbolic.IsChernSimonsInvariant oU c ∧
      V = I * ((Hyperbolic.volume ↥K.complement).toReal + I * c) ∧
      V.im = (Hyperbolic.volume ↥K.complement).toReal ∧ (∀ α, φ α 0 ≠ 0) ∧
      ∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (D m : ℕ), 1 ≤ D →
        ∃ E : ℚ → ℂ,
          (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
            (2 * π * I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ m) ∧
          ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
            jonesValue K (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
              jonesValue K x *
                  (2 * π / (2 * π * I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
                exp (V / ((γ 1 0 : ℂ) * (2 * π * I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
                ((∑ k ∈ Finset.range m, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                  (2 * π * I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x) := by
  obtain ⟨r, hr, hne⟩ := hM
  obtain ⟨ς, c₀, w, κ, hw, hc₀, hς, hd⟩ := hK
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_rate_eq hw (hne 0) hr (hd 1 le_rfl))
  set c : ℝ := c₀ + ((4 * n : ℤ) : ℝ) * π ^ 2
  have hrc : 2 * π * r = (Hyperbolic.volume ↥K.complement).toReal + I * c := by
    simp only [hn, c]
    push_cast
    linear_combination hς
  have hbez : ∀ α : ℚ, α.num * α.num.gcdA α.den - -(α.num.gcdB α.den) * (α.den : ℕ) = 1 := by
    intro α
    have h := Int.gcd_eq_gcd_ab α.num α.den
    have hg : Int.gcd α.num α.den = 1 := by simpa [Int.gcd] using α.reduced
    rw [hg] at h
    push_cast at h
    linear_combination -h
  choose ψ hψ0 hψ using fun α : ℚ =>
    hr α.num (-(α.num.gcdB α.den)) (α.num.gcdA α.den) α.den α.den_pos (hbez α)
  set w₀ : ℂ := (-I) ^ (3 / 2 : ℂ)
  have hw₀ : w₀ ≠ 0 := (cpow_ne_zero_iff).2 (.inl (neg_ne_zero.2 I_ne_zero))
  have h2π : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  refine ⟨I * ((Hyperbolic.volume ↥K.complement).toReal + I * c), c,
    fun α k => ψ α k / ((2 * π * I) ^ k * w₀), isChernSimonsInvariant_add_int_mul hc₀ (4 * n), rfl,
    by simp, fun α => by simpa [hw₀] using hψ0 α, fun γ hγ D m _ => ?_⟩
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  generalize (γ 0 0) = a at hdet ⊢
  generalize (γ 0 1) = b at hdet ⊢
  generalize (γ 1 1) = e at hdet ⊢
  generalize hc' : (γ 1 0) = c' at hγ hdet ⊢
  clear hc'
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, c' = q := ⟨c'.toNat, (Int.toNat_of_nonneg hγ.le).symm⟩
  have hq : 0 < q := by exact_mod_cast hγ
  set α : ℚ := (a : ℚ) / ((q : ℤ) : ℚ) with hα
  have hcop : Nat.Coprime a.natAbs (q : ℤ).natAbs :=
    Int.isCoprime_iff_nat_coprime.1 ⟨e, -b, by linear_combination hdet⟩
  have hnum : α.num = a := Rat.num_div_eq_of_coprime hγ hcop
  have hden : α.den = q := Nat.cast_injective (Rat.den_div_eq_of_coprime hγ hcop)
  have hb := hbez α
  have hexp := hψ α
  rw [hnum, hden] at hexp hb
  obtain ⟨j, hj⟩ : (q : ℤ) ∣ e - a.gcdA q := by
    refine (Int.isCoprime_iff_gcd_eq_one.2 ?_).dvd_of_dvd_mul_left (y := a)
      ⟨b + a.gcdB q, by linear_combination hdet - hb⟩
    rw [Int.gcd_comm]
    exact hcop
  have hjb : b + a.gcdB q = a * j := by
    refine mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) ?_
    linear_combination a * hj + hb - hdet
  have hO := HasCuspExpansion.isBigO_atTop jonesValue_add_intCast hexp D m
  have hT : Tendsto (fun x : ℚ => x + j) (atTop ⊓ 𝓟 {x | x.den ≤ D})
      (atTop ⊓ 𝓟 {x | x.den ≤ D}) :=
    tendsto_inf.2 ⟨(tendsto_atTop_add_const_right _ _ tendsto_id).mono_left inf_le_left,
      tendsto_principal.2 (eventually_inf_principal.2 (Eventually.of_forall fun x hx => by
        simpa [Rat.add_intCast_den] using hx))⟩
  set P : ℚ → ℂ := fun x => (2 * π / (2 * π * I / ((q : ℂ) * x + e))) ^ (3 / 2 : ℂ) *
    exp (I * ((Hyperbolic.volume ↥K.complement).toReal + I * c) /
      ((q : ℂ) * (2 * π * I / ((q : ℂ) * x + e))))
  refine ⟨fun x => jonesValue K ((a * x + b) / (q * x + e)) / (jonesValue K x * P x) -
    ∑ k ∈ Finset.range m, ψ α k / ((2 * π * I) ^ k * w₀) * (2 * π * I / ((q : ℂ) * x + e)) ^ k,
    ?_, ?_⟩
  · have h1 := (hO.comp_tendsto hT).const_mul_left w₀⁻¹
    refine (h1.congr' ?_ EventuallyEq.rfl).trans (IsBigO.of_bound 1 ?_)
    · have hev : ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x | x.den ≤ D}, (0 : ℚ) < q * x + e :=
        ((tendsto_atTop_add_const_right _ _
          (tendsto_id.const_mul_atTop (Nat.cast_pos.2 hq))).eventually_gt_atTop 0).filter_mono
            inf_le_left
      filter_upwards [hev] with x hx
      have hjQ : (e : ℚ) = (a.gcdA q : ℚ) + q * j := by
        have : ((e - a.gcdA q : ℤ) : ℚ) = ((q * j : ℤ) : ℚ) := by rw [hj]
        push_cast at this
        linarith
      have hbQ : (b : ℚ) = -(a.gcdB q : ℚ) + a * j := by
        have : ((b + a.gcdB q : ℤ) : ℚ) = ((a * j : ℤ) : ℚ) := by rw [hjb]
        push_cast at this
        linarith
      have hM : (q : ℚ) * (x + j) + (a.gcdA q : ℚ) = q * x + e := by rw [hjQ]; ring
      have hN : (a : ℚ) * (x + j) + ((-(a.gcdB q) : ℤ) : ℚ) = a * x + b := by
        rw [hbQ]; push_cast; ring
      simp only [Function.comp_apply, hM, hN, jonesValue_add_intCast]
      have hMR : (0 : ℝ) < ((q * x + e : ℚ) : ℝ) := Rat.cast_pos.2 hx
      have hMC : (q : ℂ) * x + e = (((q * x + e : ℚ) : ℝ) : ℂ) := by push_cast; rfl
      simp only [P, hMC]
      generalize ((q * x + e : ℚ) : ℝ) = M at hMR
      have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hMR.ne'
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
      have hbase : (2 * π / (2 * π * I / (M : ℂ)) : ℂ) = (M : ℂ) * -I := by
        field_simp
        simp
      have hlog : ((M : ℂ) * -I) ^ (3 / 2 : ℂ) = ((M ^ (3 / 2 : ℝ) : ℝ) : ℂ) * w₀ := by
        rw [cpow_def_of_ne_zero (mul_ne_zero hM0 (neg_ne_zero.2 I_ne_zero)),
          log_ofReal_mul hMR (neg_ne_zero.2 I_ne_zero), add_mul, exp_add,
          ← cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), ofReal_cpow hMR.le,
          cpow_def_of_ne_zero hM0, ofReal_log hMR.le]
        norm_num
        rfl
      have hexpo : I * ((Hyperbolic.volume ↥K.complement).toReal + I * c) /
          ((q : ℂ) * (2 * π * I / M)) = r * M / q := by
        rw [← hrc]
        field_simp
      rw [hbase, hlog, hexpo, mul_sub, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_pow]
        field_simp
    · have hpos : ∀ x : ℚ, ((q * (x + j) + a.gcdA q : ℚ) : ℝ) = ((q * x + e : ℚ) : ℝ) := fun x => by
        have h : ((e - a.gcdA q : ℤ) : ℚ) = ((q * j : ℤ) : ℚ) := by rw [hj]
        push_cast at h
        congr 1
        linear_combination -h
      refine Eventually.of_forall fun x => ?_
      simp only [Function.comp_apply, Int.cast_natCast, hpos, one_mul, Real.norm_eq_abs, norm_pow,
        norm_div, norm_mul, RCLike.norm_ofNat, norm_real, norm_I, mul_one]
      rw [show ((q : ℂ) * x + e) = (((q * x + e : ℚ) : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_eq_abs, abs_inv, abs_pow, div_pow, div_eq_mul_inv]
      refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
      rw [abs_of_pos Real.pi_pos]
      linarith [Real.two_le_pi]
  · have hev : ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x | x.den ≤ D}, (0 : ℚ) < q * x + e :=
      ((tendsto_atTop_add_const_right _ _
        (tendsto_id.const_mul_atTop (Nat.cast_pos.2 hq))).eventually_gt_atTop 0).filter_mono
          inf_le_left
    filter_upwards [hev] with x hx
    have hMC : (q : ℂ) * x + e ≠ 0 := by
      rw [show ((q : ℂ) * x + e) = (((q * x + e : ℚ) : ℂ)) by push_cast; rfl]
      exact Rat.cast_ne_zero.2 hx.ne'
    have hP : P x ≠ 0 := mul_ne_zero ((cpow_ne_zero_iff).2 (.inl (div_ne_zero
      (by simp [Real.pi_ne_zero]) (div_ne_zero h2π hMC)))) (exp_ne_zero _)
    push_cast
    rw [add_sub_cancel, mul_assoc _ ((2 * π / _) ^ _ : ℂ), mul_div_cancel₀]
    exact mul_ne_zero (hne x) hP

end VolumeConjecture.ModularityAux

end

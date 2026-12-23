import Canon.Algebra.Vertex.Virasoro.Conformal
import Canon.Algebra.Vertex.Virasoro.Conformal.Sanity
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.PowerSeries.Trunc

open VertexOperator
open scoped PowerSeries

noncomputable section

namespace RT.Witnesses.Algebra.Vertex.Virasoro.Conformal

/-- The jet algebra `ℂ[x₀, x₁, …]`. -/
abbrev Jet : Type := MvPolynomial ℕ ℂ

/-- `T x_n = (n + 1) x_{n+1}`. -/
def jetT : Derivation ℂ Jet Jet :=
  MvPolynomial.mkDerivation ℂ fun n => ((n : ℂ) + 1) • MvPolynomial.X (n + 1)

/-- The divided power `T^{(p)} = T^p / p!`. -/
def divPow (p : ℕ) : Module.End ℂ Jet := ((p.factorial : ℂ)⁻¹) • (jetT : Module.End ℂ Jet) ^ p

/-- The coefficient of `z^i` in `Y(a, z) = e^{zT} a ·`. -/
def jetCoeff (i : ℤ) : Jet →ₗ[ℂ] Module.End ℂ Jet :=
  if 0 ≤ i then LinearMap.mul ℂ Jet ∘ₗ divPow i.toNat else 0

theorem jetCoeff_of_nonneg {i : ℤ} (h : 0 ≤ i) (a : Jet) :
    jetCoeff i a = LinearMap.mul ℂ Jet (divPow i.toNat a) := by
  simp [jetCoeff, h]

theorem jetCoeff_of_neg {i : ℤ} (h : i < 0) (a : Jet) : jetCoeff i a = 0 := by
  simp [jetCoeff, show ¬ 0 ≤ i by omega]

/-- `Y(a, z) = e^{zT} a ·`. -/
def jetY : Jet →ₗ[ℂ] VertexOperator ℂ Jet where
  toFun a := VertexOperator.of_coeff (fun i => jetCoeff i a) fun _ => ⟨0, fun i hi => by
    by_contra h
    exact hi (by simp only [jetCoeff_of_neg (not_le.1 h), LinearMap.zero_apply])⟩
  map_add' a b := HVertexOperator.coeff_inj (funext fun i => (jetCoeff i).map_add a b)
  map_smul' c a := HVertexOperator.coeff_inj (funext fun i => (jetCoeff i).map_smul c a)

theorem ncoeff_jetY (a : Jet) (n : ℤ) : (jetY a)[[n]] = jetCoeff (-n - 1) a := by
  simp only [jetY, LinearMap.coe_mk, AddHom.coe_mk]
  exact ncoeff_of_coeff _ _ n

theorem ncoeff_jetY_of_neg {n : ℤ} (hn : n ≤ -1) (a : Jet) :
    (jetY a)[[n]] = LinearMap.mul ℂ Jet (divPow (-n - 1).toNat a) := by
  rw [ncoeff_jetY, jetCoeff_of_nonneg (by omega)]

theorem ncoeff_jetY_of_nonneg {n : ℤ} (hn : 0 ≤ n) (a : Jet) : (jetY a)[[n]] = 0 := by
  rw [ncoeff_jetY, jetCoeff_of_neg (by omega)]

theorem exists_ncoeff_jetY (a : Jet) (n : ℤ) : ∃ b, (jetY a)[[n]] = LinearMap.mul ℂ Jet b := by
  rcases le_or_gt n (-1) with hn | hn
  · exact ⟨_, ncoeff_jetY_of_neg hn a⟩
  · exact ⟨0, by rw [ncoeff_jetY_of_nonneg (by omega), map_zero]⟩

/-- For a derivation `δ`, `[δ, b ·] = δ(b) ·`. -/
theorem lie_derivation_mul (δ : Derivation ℂ Jet Jet) (b : Jet) :
    ⁅(δ : Module.End ℂ Jet), LinearMap.mul ℂ Jet b⁆ = LinearMap.mul ℂ Jet (δ b) := by
  refine LinearMap.ext fun v => ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mul_apply',
    Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

theorem lie_mul_mul (b c : Jet) : ⁅LinearMap.mul ℂ Jet b, LinearMap.mul ℂ Jet c⁆ = 0 := by
  refine LinearMap.ext fun v => ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mul_apply',
    LinearMap.zero_apply]
  ring

theorem jetT_pow_one (p : ℕ) (hp : 0 < p) : ((jetT : Module.End ℂ Jet) ^ p) 1 = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [pow_succ, Module.End.mul_apply]
  simp

theorem divPow_zero (a : Jet) : divPow 0 a = a := by simp [divPow]

theorem divPow_one_eq (p : ℕ) : divPow p 1 = if p = 0 then 1 else 0 := by
  split_ifs with hp
  · subst hp; exact divPow_zero 1
  · simp [divPow, jetT_pow_one p (Nat.pos_of_ne_zero hp)]

theorem jetT_divPow (p : ℕ) (a : Jet) :
    jetT (divPow p a) = ((p : ℂ) + 1) • divPow (p + 1) a := by
  have h : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h1 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast p.succ_ne_zero
  simp only [divPow, LinearMap.smul_apply, Derivation.map_smul, pow_succ', Module.End.mul_apply,
    smul_smul, Derivation.coeFn_coe]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- The commutative vertex algebra `ℂ[J_∞ 𝔸¹]`. -/
def jetVertexAlgebra : VertexAlgebra ℂ Jet where
  vacuum := 1
  translation := jetT
  Y := jetY
  Y_vacuum n := by
    rcases le_or_gt n (-1) with hn | hn
    · rw [ncoeff_jetY_of_neg hn, divPow_one_eq]
      rcases eq_or_ne n (-1) with rfl | hn'
      · simp only [if_true]
        exact LinearMap.ext fun v => by simp
      · rw [if_neg (by omega), if_neg hn', map_zero]
    · rw [ncoeff_jetY_of_nonneg (by omega), if_neg (by omega)]
  ncoeff_vacuum a n hn := by rw [ncoeff_jetY_of_nonneg hn, LinearMap.zero_apply]
  ncoeff_neg_one_vacuum a := by
    rw [ncoeff_jetY_of_neg le_rfl]
    simp [divPow_zero]
  translation_vacuum := jetT.map_one_eq_zero
  lie_translation a n := by
    rcases le_or_gt n (-1) with hn | hn
    · rw [ncoeff_jetY_of_neg hn, ncoeff_jetY_of_neg (by omega), lie_derivation_mul, jetT_divPow,
        map_smul]
      obtain ⟨p, hp⟩ : ∃ p : ℕ, -n - 1 = p := ⟨(-n - 1).toNat, by omega⟩
      rw [hp, show -(n - 1) - 1 = ((p + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast, Int.toNat_natCast,
        show -n = ((p + 1 : ℕ) : ℤ) by omega, natCast_zsmul]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      push_cast
      rfl
    · rcases eq_or_ne n 0 with rfl | hn'
      · rw [ncoeff_jetY_of_nonneg le_rfl, Ring.lie_def]
        simp
      · rw [ncoeff_jetY_of_nonneg (by omega), ncoeff_jetY_of_nonneg (by omega), Ring.lie_def]
        simp
  locality a b := ⟨0, fun m n => by
    obtain ⟨c, hc⟩ := exists_ncoeff_jetY a m
    obtain ⟨d, hd⟩ := exists_ncoeff_jetY b n
    simp [hc, hd, lie_mul_mul]⟩

/-- Every derivation of `ℂ⟦t⟧` is `D(t) ∂_t`. -/
theorem derivation_eq_mul_derivative (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) (g : ℂ⟦X⟧) :
    D g = D PowerSeries.X * PowerSeries.derivative ℂ g := by
  set E : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧ := D - D PowerSeries.X • PowerSeries.derivative ℂ with hE
  have hEapp : ∀ f, E f = D f - D PowerSeries.X * PowerSeries.derivative ℂ f := fun f => by
    simp [hE, smul_eq_mul]
  have hX : E PowerSeries.X = 0 := by rw [hEapp]; simp
  have hXpow : ∀ k : ℕ, E (PowerSeries.X ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, hX]; simp
  have hpoly : ∀ p : Polynomial ℂ, E (p : ℂ⟦X⟧) = 0 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, add_zero]
    | monomial k c =>
      have : ((Polynomial.monomial k c : Polynomial ℂ) : ℂ⟦X⟧) = c • PowerSeries.X ^ k := by
        ext m
        simp only [Polynomial.coeff_coe, Polynomial.coeff_monomial, map_smul,
          PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs <;> simp_all
      rw [this, E.map_smul, hXpow, smul_zero]
  have key : E g = 0 := by
    ext n
    obtain ⟨h, hh⟩ : PowerSeries.X ^ (n + 1) ∣ g - (PowerSeries.trunc (n + 1) g : ℂ⟦X⟧) :=
      PowerSeries.X_pow_dvd_iff.2 fun m hm => by
        simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hm]
    rw [sub_eq_iff_eq_add] at hh
    rw [hh, map_add, hpoly, add_zero, Derivation.leibniz, hXpow, smul_zero, add_zero, smul_eq_mul,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]
  rw [hEapp, sub_eq_zero] at key
  exact key

/-- `ρ(D) x_n = -(coefficient of tⁿ in D(t) x'(t))`, `x(t) = ∑ x_n tⁿ`. -/
def rhoX (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) (n : ℕ) : Jet :=
  -∑ j ∈ Finset.range (n + 1),
    (PowerSeries.coeff (n - j) (D PowerSeries.X) * ((j : ℂ) + 1)) • MvPolynomial.X (j + 1)

/-- The derivation `ρ(D)` of `ℂ[J_∞ 𝔸¹]`. -/
def rhoDer (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) : Derivation ℂ Jet Jet :=
  MvPolynomial.mkDerivation ℂ (rhoX D)

theorem rhoDer_X (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) (n : ℕ) :
    rhoDer D (MvPolynomial.X n) = rhoX D n :=
  MvPolynomial.mkDerivation_X ℂ _ n

/-- Evaluation of a jet polynomial at the jet of `g`: `x_n ↦ coeff n g`. -/
def ev (g : ℂ⟦X⟧) : Jet →ₐ[ℂ] ℂ := MvPolynomial.aeval fun n => PowerSeries.coeff n g

theorem ev_X (g : ℂ⟦X⟧) (n : ℕ) : ev g (MvPolynomial.X n) = PowerSeries.coeff n g :=
  MvPolynomial.aeval_X _ n

theorem ev_rhoX (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) (g : ℂ⟦X⟧) (n : ℕ) :
    ev g (rhoX D n) = -PowerSeries.coeff n (D g) := by
  rw [derivation_eq_mul_derivative D g, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [rhoX, map_neg, map_sum, map_smul, ev_X, smul_eq_mul, PowerSeries.coeff_derivative]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The linear jet polynomials `span {x_n}`. -/
abbrev linJet : Submodule ℂ Jet := Submodule.span ℂ (Set.range (MvPolynomial.X : ℕ → Jet))

theorem X_mem_linJet (n : ℕ) : (MvPolynomial.X n : Jet) ∈ linJet :=
  Submodule.subset_span ⟨n, rfl⟩

theorem rhoX_mem (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) (n : ℕ) : rhoX D n ∈ linJet :=
  neg_mem (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (X_mem_linJet _))

theorem rhoDer_mem (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) {p : Jet} (hp : p ∈ linJet) :
    rhoDer D p ∈ linJet := by
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; rw [rhoDer_X]; exact rhoX_mem D n
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hx

theorem ev_rhoDer (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) (g : ℂ⟦X⟧) {p : Jet} (hp : p ∈ linJet) :
    ev g (rhoDer D p) = -ev (D g) p := by
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; rw [rhoDer_X, ev_rhoX, ev_X]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, neg_add]
  | smul a x _ hx => rw [Derivation.map_smul, map_smul, hx, map_smul, smul_neg]

theorem eq_zero_of_mem {p : Jet} (hp : p ∈ linJet) (h : ∀ g, ev g p = 0) : p = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hp
  have hc : c = 0 := by
    ext j
    have := h (PowerSeries.X ^ j)
    simp only [Finsupp.sum, map_sum, map_smul, ev_X, PowerSeries.coeff_X_pow, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff] at this
    by_cases hj : c j = 0
    · exact hj
    · rwa [if_pos hj] at this
  simp [hc]

theorem rhoDer_X_eq (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) (n : ℕ) {q : Jet} (hq : q ∈ linJet)
    (h : ∀ g, ev g q = -PowerSeries.coeff n (D g)) : rhoDer D (MvPolynomial.X n) = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mem (sub_mem (by rw [rhoDer_X]; exact rhoX_mem D n) hq) fun g => ?_
  rw [map_sub, rhoDer_X, ev_rhoX, h, sub_self]

theorem rhoDer_lie (D₁ D₂ : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) :
    rhoDer ⁅D₁, D₂⁆ = ⁅rhoDer D₁, rhoDer D₂⁆ := by
  refine MvPolynomial.derivation_ext fun n => ?_
  rw [Derivation.commutator_apply]
  have h₁ := rhoDer_mem D₁ (rhoX_mem D₂ n)
  have h₂ := rhoDer_mem D₂ (rhoX_mem D₁ n)
  refine rhoDer_X_eq _ n (sub_mem (by rw [rhoDer_X]; exact h₁) (by rw [rhoDer_X]; exact h₂))
    fun g => ?_
  rw [map_sub, rhoDer_X, rhoDer_X, ev_rhoDer _ _ (rhoX_mem D₂ n), ev_rhoDer _ _ (rhoX_mem D₁ n),
    ev_rhoX, ev_rhoX, Derivation.commutator_apply, map_sub]
  ring

theorem rhoDer_add (D₁ D₂ : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) :
    rhoDer (D₁ + D₂) = rhoDer D₁ + rhoDer D₂ :=
  MvPolynomial.derivation_ext fun n => by
    simp only [rhoDer_X, Derivation.add_apply, rhoX, add_mul, add_smul, Finset.sum_add_distrib,
      neg_add, map_add]

theorem rhoDer_smul (c : ℂ) (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) : rhoDer (c • D) = c • rhoDer D :=
  MvPolynomial.derivation_ext fun n => by
    simp only [rhoDer_X, Derivation.smul_apply, rhoX, map_smul, smul_eq_mul, mul_assoc, mul_smul,
      Finset.smul_sum, smul_neg]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `ρ : Der O → End ℂ[J_∞ 𝔸¹]`, a Lie algebra map. -/
def rho : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧ →ₗ⁅ℂ⁆ Module.End ℂ Jet where
  toFun D := (rhoDer D : Module.End ℂ Jet)
  map_add' D₁ D₂ := by rw [rhoDer_add]; rfl
  map_smul' c D := by rw [rhoDer_smul]; rfl
  map_lie' {D₁ D₂} := by rw [rhoDer_lie, Derivation.commutator_coe_linear_map]

theorem wittDerivation_natCast_sub_one (m : ℕ) :
    PowerSeries.wittDerivation ℂ ((m : ℤ) - 1) =
      -((PowerSeries.X : ℂ⟦X⟧) ^ m • PowerSeries.derivative ℂ) := by
  simp [PowerSeries.wittDerivation]

/-- `[L_m, L_{-1}] = (m + 1) L_{m-1}`. -/
theorem lie_wittDerivation_succ (m : ℕ) :
    ⁅PowerSeries.wittDerivation ℂ (((m + 1 : ℕ) : ℤ) - 1),
        PowerSeries.wittDerivation ℂ (((0 : ℕ) : ℤ) - 1)⁆ =
      ((m : ℂ) + 1) • PowerSeries.wittDerivation ℂ ((m : ℤ) - 1) := by
  rw [wittDerivation_natCast_sub_one, wittDerivation_natCast_sub_one,
    wittDerivation_natCast_sub_one]
  refine Derivation.ext fun g => ?_
  simp only [Derivation.commutator_apply, Derivation.neg_apply, Derivation.smul_apply, smul_eq_mul,
    map_neg, Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_X, pow_zero,
    one_mul, neg_neg, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
  rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  push_cast
  ring

theorem descFactorial_succ_add (p s : ℕ) :
    p.descFactorial (s + 1) + (s + 1) * p.descFactorial s = (p + 1) * p.descFactorial s := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt s p with h | h
  · rw [← add_mul]; congr 1; omega
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

/-- `L_{m-1} T^p = ∑_j C(m, j) p(p-1)⋯(p-m+j+1) T^{p-m+j} L_{j-1}`, from `[L_j, T] = j L_{j-1}`. -/
theorem mul_pow_eq_sum (L : ℕ → Module.End ℂ Jet)
    (h : ∀ j : ℕ, L j * L 0 = L 0 * L j + (j : ℂ) • L (j - 1)) (p : ℕ) : ∀ m : ℕ,
    L m * L 0 ^ p = ∑ j ∈ Finset.range (m + 1),
      ((m.choose j * p.descFactorial (m - j) : ℕ) : ℂ) • (L 0 ^ (p - (m - j)) * L j) := by
  induction p with
  | zero =>
    intro m
    rw [Finset.sum_eq_single m]
    · simp
    · intro j hj hjm
      rw [Finset.mem_range] at hj
      obtain ⟨r, hr⟩ : ∃ r, m - j = r + 1 := ⟨m - j - 1, by omega⟩
      rw [hr, Nat.zero_descFactorial_succ]; simp
    · intro hm; exact absurd (Finset.self_mem_range_succ m) hm
  | succ p ih =>
    intro m
    have hj' : ∀ j k : ℕ, L 0 ^ k * L j * L 0 =
        L 0 ^ (k + 1) * L j + (j : ℂ) • (L 0 ^ k * L (j - 1)) := fun j k => by
      rw [mul_assoc, h j, mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ]
    calc L m * L 0 ^ (p + 1) = (L m * L 0 ^ p) * L 0 := by rw [pow_succ, mul_assoc]
      _ = ∑ j ∈ Finset.range (m + 1), ((m.choose j * p.descFactorial (m - j) : ℕ) : ℂ) •
            (L 0 ^ (p - (m - j) + 1) * L j) +
          ∑ j ∈ Finset.range (m + 1), ((m.choose j * p.descFactorial (m - j) * j : ℕ) : ℂ) •
            (L 0 ^ (p - (m - j)) * L (j - 1)) := by
        rw [ih m, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, hj', smul_add, smul_smul]
        congr 2
        push_cast
        ring
      _ = _ := by
        rw [Finset.sum_range_succ' (fun j => ((m.choose j * p.descFactorial (m - j) * j : ℕ) : ℂ) •
            (L 0 ^ (p - (m - j)) * L (j - 1))), Finset.sum_range_succ, Finset.sum_range_succ]
        rw [mul_zero, Nat.cast_zero, zero_smul, add_zero, add_right_comm,
          ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          obtain ⟨s, hs⟩ : ∃ s, m - i = s + 1 := ⟨m - i - 1, by omega⟩
          have hs' : m - (i + 1) = s := by omega
          have e1 := Nat.choose_succ_right_eq m i
          rw [hs] at e1
          have key : m.choose i * p.descFactorial (s + 1) + m.choose (i + 1) *
              p.descFactorial s * (i + 1) = m.choose i * (p + 1).descFactorial (s + 1) := by
            rw [Nat.succ_descFactorial_succ, ← descFactorial_succ_add p s,
              mul_right_comm (m.choose (i + 1)), e1]
            ring
          rw [hs, hs', Nat.add_sub_cancel]
          rcases le_or_gt (s + 1) p with hsp | hsp
          · rw [show p - (s + 1) + 1 = p - s by omega, show p + 1 - (s + 1) = p - s by omega,
              ← add_smul, ← Nat.cast_add, key]
          · have h0 : p.descFactorial (s + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hsp
            rw [show p + 1 - (s + 1) = p - s by omega, ← key, h0, mul_zero, Nat.cast_zero,
              zero_smul, zero_add, zero_add]
        · simp

/-- The divided-power form: `L_{m-1} T^{(p)} = ∑_j C(m, j) T^{(p-m+j)} L_{j-1}`. -/
theorem apply_divPow (L : ℕ → Module.End ℂ Jet)
    (h : ∀ j : ℕ, L j * L 0 = L 0 * L j + (j : ℂ) • L (j - 1)) (hT : L 0 = jetT)
    (p m : ℕ) (a : Jet) :
    L m (divPow p a) = ∑ j ∈ Finset.range (m + 1),
      if m - j ≤ p then (m.choose j : ℂ) • divPow (p - (m - j)) (L j a) else 0 := by
  have hp : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  rw [divPow, LinearMap.smul_apply, map_smul, ← hT, ← Module.End.mul_apply, mul_pow_eq_sum L h,
    LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · have hf := Nat.factorial_mul_descFactorial hj
    have hq : ((p - (m - j)).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (p - (m - j)).factorial_ne_zero
    rw [divPow, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply, smul_smul,
      smul_smul, ← hT]
    have hd : (p.descFactorial (m - j) : ℂ) ≠ 0 := by
      exact_mod_cast mt Nat.descFactorial_eq_zero_iff_lt.1 (by omega)
    congr 1
    rw [← hf]
    push_cast
    field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero, Nat.cast_zero, zero_smul,
      LinearMap.zero_apply, smul_zero]

theorem rhoDer_neg_one : rhoDer (PowerSeries.wittDerivation ℂ (-1)) = jetT := by
  refine MvPolynomial.derivation_ext fun n => ?_
  rw [jetT, MvPolynomial.mkDerivation_X]
  refine rhoDer_X_eq _ n (Submodule.smul_mem _ _ (X_mem_linJet _)) fun g => ?_
  rw [show (-1 : ℤ) = ((0 : ℕ) : ℤ) - 1 by norm_num, wittDerivation_natCast_sub_one]
  simp [ev_X, PowerSeries.coeff_derivative, mul_comm]

theorem rho_lie_succ (j : ℕ) :
    rho (PowerSeries.wittDerivation ℂ (((j + 1 : ℕ) : ℤ) - 1)) *
        rho (PowerSeries.wittDerivation ℂ (((0 : ℕ) : ℤ) - 1)) =
      rho (PowerSeries.wittDerivation ℂ (((0 : ℕ) : ℤ) - 1)) *
          rho (PowerSeries.wittDerivation ℂ (((j + 1 : ℕ) : ℤ) - 1)) +
        ((j + 1 : ℕ) : ℂ) • rho (PowerSeries.wittDerivation ℂ ((j : ℤ) - 1)) := by
  have := rho.map_lie (PowerSeries.wittDerivation ℂ (((j + 1 : ℕ) : ℤ) - 1))
    (PowerSeries.wittDerivation ℂ (((0 : ℕ) : ℤ) - 1))
  rw [lie_wittDerivation_succ, map_smul, Ring.lie_def] at this
  refine eq_add_of_sub_eq' ?_
  rw [← this]
  push_cast
  rfl

theorem rho_apply (D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧) : rho D = (rhoDer D : Module.End ℂ Jet) := rfl

/-- Formula (1) for `ℂ[J_∞ 𝔸¹]`. -/
theorem lie_rho_ncoeff (m : ℕ) (a : Jet) (k : ℤ) :
    ⁅rho (PowerSeries.wittDerivation ℂ ((m : ℤ) - 1)), (jetY a)[[k]]⁆ =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) •
        (jetY (rho (PowerSeries.wittDerivation ℂ ((j : ℤ) - 1)) a))[[(m : ℤ) - 1 + k - (j - 1)]] :=
    by
  have hL0 : rho (PowerSeries.wittDerivation ℂ (((0 : ℕ) : ℤ) - 1)) = jetT := by
    rw [rho_apply, Nat.cast_zero, zero_sub, rhoDer_neg_one]
  have h : ∀ j : ℕ, rho (PowerSeries.wittDerivation ℂ ((j : ℤ) - 1)) *
      rho (PowerSeries.wittDerivation ℂ (((0 : ℕ) : ℤ) - 1)) =
      rho (PowerSeries.wittDerivation ℂ (((0 : ℕ) : ℤ) - 1)) *
        rho (PowerSeries.wittDerivation ℂ ((j : ℤ) - 1)) +
      (j : ℂ) • rho (PowerSeries.wittDerivation ℂ (((j - 1 : ℕ) : ℤ) - 1)) := by
    rintro (_ | j)
    · simp
    · rw [Nat.add_sub_cancel]
      exact rho_lie_succ j
  rcases le_or_gt k (-1) with hk | hk
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, -k - 1 = p := ⟨(-k - 1).toNat, by omega⟩
    rw [ncoeff_jetY_of_neg hk, hp, Int.toNat_natCast]
    have hm := lie_derivation_mul (rhoDer (PowerSeries.wittDerivation ℂ ((m : ℤ) - 1)))
      (divPow p a)
    refine hm.trans ?_
    have e := apply_divPow (fun j => rho (PowerSeries.wittDerivation ℂ ((j : ℤ) - 1))) h hL0 p m a
    rw [show rhoDer (PowerSeries.wittDerivation ℂ ((m : ℤ) - 1)) (divPow p a) = _ from e, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    split_ifs with hjp
    · rw [ncoeff_jetY_of_neg (by omega), map_smul,
        show -((m : ℤ) - 1 + k - (j - 1)) - 1 = ((p - (m - j) : ℕ) : ℤ) by omega,
        Int.toNat_natCast]
    · rw [map_zero, ncoeff_jetY_of_nonneg (by omega), smul_zero]
  · rw [ncoeff_jetY_of_nonneg (by omega), Ring.lie_def, mul_zero, zero_mul, sub_zero]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    rw [Finset.mem_range] at hj
    rw [ncoeff_jetY_of_nonneg (by omega), smul_zero]

/-- The weight `∑ n s_n` of the jet monomial `∏ x_n^{s_n}`. -/
def wt (s : ℕ →₀ ℕ) : ℕ := Finsupp.weight (fun i : ℕ => i) s

theorem monomial_eq_smul (t : ℕ →₀ ℕ) (c : ℂ) :
    (MvPolynomial.monomial t c : Jet) = c • MvPolynomial.monomial t 1 := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem wt_sub_add {s : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ s.support) :
    wt s = wt (s - Finsupp.single i 1) + i := by
  have hle : Finsupp.single i 1 ≤ s :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  conv_lhs => rw [← tsub_add_cancel_of_le hle]
  simp [wt, map_add, Finsupp.weight_single]

theorem sub_add_single {s : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ s.support) :
    s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
  tsub_add_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))

theorem rhoDer_zero_X (n : ℕ) :
    rhoDer (PowerSeries.wittDerivation ℂ 0) (MvPolynomial.X n) = (n : ℂ) • MvPolynomial.X n := by
  refine rhoDer_X_eq _ n (Submodule.smul_mem _ _ (X_mem_linJet _)) fun g => ?_
  rw [show (0 : ℤ) = ((1 : ℕ) : ℤ) - 1 by norm_num, wittDerivation_natCast_sub_one]
  rcases n with _ | n
  · simp
  · simp [ev_X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

theorem rhoDer_zero_monomial (s : ℕ →₀ ℕ) :
    rhoDer (PowerSeries.wittDerivation ℂ 0) (MvPolynomial.monomial s 1) =
      ((wt s : ℕ) : ℂ) • MvPolynomial.monomial s 1 := by
  have e : rhoDer (PowerSeries.wittDerivation ℂ 0) =
      (MvPolynomial.mkDerivation ℂ (fun n : ℕ => (n : ℂ) • (MvPolynomial.X n : Jet)) :
        Derivation ℂ Jet Jet) :=
    MvPolynomial.derivation_ext fun n => by rw [rhoDer_zero_X, MvPolynomial.mkDerivation_X]
  rw [e, MvPolynomial.mkDerivation_monomial, one_smul, wt, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_eq_mul, mul_smul_comm, MvPolynomial.X, MvPolynomial.monomial_mul, sub_add_single hi,
    mul_one, monomial_eq_smul, smul_smul]
  congr 1
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

theorem iSup_eigenspace_rho :
    ⨆ n : ℤ, (rho (PowerSeries.wittDerivation ℂ 0)).eigenspace (n : ℂ) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  induction v using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [monomial_eq_smul]
    refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ((wt s : ℕ) : ℤ) ?_)
    rw [Module.End.mem_eigenspace_iff, Int.cast_natCast]
    exact rhoDer_zero_monomial s
  | add p q hp hq => exact Submodule.add_mem _ (hp Submodule.mem_top) (hq Submodule.mem_top)

theorem rho_annihilate (v : Jet) : ∃ N : ℕ, ∀ D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧,
    PowerSeries.X ^ N ∣ D PowerSeries.X → rho D v = 0 := by
  refine ⟨v.vars.sup id + 1, fun D hD => ?_⟩
  show rhoDer D v = 0
  refine MvPolynomial.derivation_eq_zero_of_forall_mem_vars fun i hi => ?_
  have hi' : i < v.vars.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [rhoDer_X, rhoX, neg_eq_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [PowerSeries.X_pow_dvd_iff.1 hD (i - j) (by omega), zero_mul, zero_smul]

theorem coeff_of_mem_two {D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧}
    (hD : D ∈ MvPowerSeries.derivationFiltration ℂ Unit 2) {r : ℕ} (hr : r < 2) :
    PowerSeries.coeff r (D PowerSeries.X) = 0 := by
  have h := hD PowerSeries.X PowerSeries.X_mem_ker
  rw [PowerSeries.ker_constantCoeff_eq_span, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h
  exact PowerSeries.X_pow_dvd_iff.1 h r hr

/-- The polynomials all of whose monomials have weight `< d`. -/
def wtSpan (d : ℕ) : Submodule ℂ Jet :=
  Submodule.span ℂ {q | ∃ t, wt t < d ∧ q = MvPolynomial.monomial t 1}

theorem wtSpan_mono {d d' : ℕ} (h : d ≤ d') : wtSpan d ≤ wtSpan d' :=
  Submodule.span_mono fun _ ⟨t, ht, e⟩ => ⟨t, lt_of_lt_of_le ht h, e⟩

/-- `Der₊ O` lowers the weight. -/
theorem rhoDer_monomial_mem {D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧}
    (hD : D ∈ MvPowerSeries.derivationFiltration ℂ Unit 2) (s : ℕ →₀ ℕ) :
    rhoDer D (MvPolynomial.monomial s 1) ∈ wtSpan (wt s) := by
  rw [rhoDer, MvPolynomial.mkDerivation_monomial, one_smul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hws := wt_sub_add hi
  dsimp only
  rw [rhoX, smul_neg, Finset.smul_sum]
  refine neg_mem (Submodule.sum_mem _ fun j hj => ?_)
  rw [Finset.mem_range] at hj
  by_cases hc : PowerSeries.coeff (i - j) (D PowerSeries.X) = 0
  · rw [hc, zero_mul, zero_smul, smul_zero]; exact zero_mem _
  · have hij : j + 1 < i := by
      by_contra hcon; exact hc (coeff_of_mem_two hD (by omega))
    rw [smul_eq_mul, mul_smul_comm, MvPolynomial.X, MvPolynomial.monomial_mul, monomial_eq_smul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
    simp only [wt, map_add, Finsupp.weight_single] at hws ⊢
    simp only [smul_eq_mul, one_mul]
    omega

theorem rhoDer_wtSpan {D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧}
    (hD : D ∈ MvPowerSeries.derivationFiltration ℂ Unit 2) {d : ℕ} {p : Jet}
    (hp : p ∈ wtSpan (d + 1)) : rhoDer D p ∈ wtSpan d := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact wtSpan_mono (by omega) (rhoDer_monomial_mem hD t)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hx

theorem mem_wtSpan (v : Jet) : v ∈ wtSpan (v.support.sup wt + 1) := by
  suffices h : ∑ s ∈ v.support, MvPolynomial.monomial s (MvPolynomial.coeff s v) ∈
      wtSpan (v.support.sup wt + 1) by rwa [← MvPolynomial.as_sum] at h
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [monomial_eq_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩)
  exact Nat.lt_succ_of_le (Finset.le_sup (f := wt) hs)

theorem prod_map_rho_mem (l : List (Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧))
    (hl : ∀ D ∈ l, D ∈ MvPowerSeries.derivationFiltration ℂ Unit 2) (d : ℕ) (p : Jet)
    (hp : p ∈ wtSpan (d + l.length)) : (l.map fun D => rho D).prod p ∈ wtSpan d := by
  induction l generalizing d p with
  | nil => simpa using hp
  | cons D l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    refine rhoDer_wtSpan (hl D List.mem_cons_self)
      (ih (fun D' h => hl D' (List.mem_cons_of_mem _ h)) (d + 1) p ?_)
    rw [List.length_cons] at hp
    rwa [show d + 1 + l.length = d + (l.length + 1) by omega]

/-- The jet algebra `ℂ[J_∞ 𝔸¹] = ℂ[x₀, x₁, …]` as a quasi-conformal vertex algebra: the commutative
vertex algebra `Y(a, z) = e^{zT} a ·`, `T x_n = (n + 1) x_{n+1}`, with `Der O` acting by changes of
coordinates on the universal jet `x(t) = ∑ x_n tⁿ`, `ρ(f ∂_t) x(t) = -f(t) x'(t)`: `L_{-1} = T`,
`L_0 x_n = n x_n`. -/
def jetQuasiConformal : QuasiConformalVertexAlgebra Jet where
  toVertexAlgebra := jetVertexAlgebra
  derAction := rho
  exists_annihilate := rho_annihilate
  lie_ncoeff := lie_rho_ncoeff
  derAction_neg_one := by rw [rho_apply, rhoDer_neg_one]; rfl
  iSup_eigenspace := iSup_eigenspace_rho
  locallyNilpotent v := ⟨v.support.sup wt + 1, fun l hl hD => by
    have := prod_map_rho_mem l hD 0 v (by rw [zero_add, hl]; exact mem_wtSpan v)
    rwa [show wtSpan 0 = ⊥ from Submodule.span_eq_bot.2 fun _ ⟨_, ht, _⟩ =>
      absurd ht (Nat.not_lt_zero _), Submodule.mem_bot] at this⟩

/-- The action is not trivial: `L_0 x₁ = x₁`. -/
theorem jetQuasiConformal_L0_X_one :
    jetQuasiConformal.derAction (PowerSeries.wittDerivation ℂ 0) (MvPolynomial.X 1) =
      MvPolynomial.X 1 := by
  show rhoDer _ _ = _
  rw [rhoDer_zero_X, Nat.cast_one, one_smul]

/-- The Heisenberg modes on `π_0 = ℂ[x₀, x₁, …]`: `b_{-j-1} = x_j ·`, `b_{j+1} = (j + 1) ∂/∂x_j`,
`b_0 = 0`. -/
def bMode (n : ℤ) : Module.End ℂ Jet :=
  if n < 0 then LinearMap.mul ℂ Jet (MvPolynomial.X (-n - 1).toNat)
  else (n : ℂ) • ((MvPolynomial.pderiv (n - 1).toNat : Derivation ℂ Jet Jet) : Module.End ℂ Jet)

theorem bMode_of_neg {n : ℤ} (hn : n < 0) :
    bMode n = LinearMap.mul ℂ Jet (MvPolynomial.X (-n - 1).toNat) := if_pos hn

theorem bMode_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    bMode n = (n : ℂ) •
      ((MvPolynomial.pderiv (n - 1).toNat : Derivation ℂ Jet Jet) : Module.End ℂ Jet) :=
  if_neg (by omega)

theorem lie_pderiv_pderiv (i j : ℕ) :
    ⁅((MvPolynomial.pderiv i : Derivation ℂ Jet Jet) : Module.End ℂ Jet),
      ((MvPolynomial.pderiv j : Derivation ℂ Jet Jet) : Module.End ℂ Jet)⁆ = 0 := by
  have h : ⁅(MvPolynomial.pderiv i : Derivation ℂ Jet Jet), MvPolynomial.pderiv j⁆ = 0 :=
    MvPolynomial.derivation_ext fun k => by
      rw [Derivation.commutator_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
        Derivation.zero_apply]
      by_cases hjk : j = k <;> by_cases hik : i = k <;>
        simp [hjk, hik]
  rw [← Derivation.commutator_coe_linear_map, h]
  rfl

theorem lie_smul_left' (c : ℂ) (A B : Module.End ℂ Jet) : ⁅c • A, B⁆ = c • ⁅A, B⁆ :=
  LinearMap.ext fun v => by simp [Ring.lie_def, smul_sub]

theorem lie_smul_right' (c : ℂ) (A B : Module.End ℂ Jet) : ⁅A, c • B⁆ = c • ⁅A, B⁆ :=
  LinearMap.ext fun v => by simp [Ring.lie_def, smul_sub]

theorem lie_bMode_nonneg_neg {m n : ℤ} (hm : 0 ≤ m) (hn : n < 0) :
    ⁅bMode m, bMode n⁆ = if m + n = 0 then (m : ℂ) • 1 else 0 := by
  rw [bMode_of_nonneg hm, bMode_of_neg hn, lie_smul_left', lie_derivation_mul,
    MvPolynomial.pderiv_X]
  by_cases h : m + n = 0
  · rw [if_pos h, Pi.single_apply, if_pos (by omega)]
    congr 1
    exact LinearMap.ext fun v => by simp
  · rw [if_neg h]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Int.cast_zero, zero_smul]
    · rw [Pi.single_apply, if_neg (by omega)]
      exact (smul_eq_zero_of_right _ (LinearMap.ext fun v => by simp))

/-- The Heisenberg relations `[b_m, b_n] = m δ_{m+n,0}`. -/
theorem lie_bMode (m n : ℤ) : ⁅bMode m, bMode n⁆ = if m + n = 0 then (m : ℂ) • 1 else 0 := by
  rcases lt_or_ge m 0 with hm | hm <;> rcases lt_or_ge n 0 with hn | hn
  · rw [bMode_of_neg hm, bMode_of_neg hn, lie_mul_mul, if_neg (by omega)]
  · rw [← lie_skew, lie_bMode_nonneg_neg hn hm]
    by_cases h : m + n = 0
    · rw [if_pos (by omega), if_pos h, show (n : ℂ) = -m by
        rw [show n = -m by omega, Int.cast_neg] ]
      exact LinearMap.ext fun v => by simp
    · rw [if_neg (by omega), if_neg h, neg_zero]
  · exact lie_bMode_nonneg_neg hm hn
  · rw [bMode_of_nonneg hm, bMode_of_nonneg hn, lie_smul_left', lie_smul_right',
      lie_pderiv_pderiv, smul_zero, smul_zero]
    by_cases h : m + n = 0
    · rw [if_pos h, show m = 0 by omega, Int.cast_zero, zero_smul]
    · rw [if_neg h]

theorem bMode_apply_eq_zero {n : ℤ} (v : Jet) (hn : ((v.vars.sup id : ℕ) : ℤ) + 1 < n) :
    bMode n v = 0 := by
  rw [bMode_of_nonneg (by omega), LinearMap.smul_apply, Derivation.coeFn_coe,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars, smul_zero]
  intro h
  have := Finset.le_sup (f := id) h
  simp only [id] at this
  omega

/-- The free boson `b(z) = ∑ b_n z^{-n-1}`. -/
def bField : VertexOperator ℂ Jet :=
  VertexOperator.of_coeff (fun k => bMode (-k - 1)) fun v =>
    show BddBelow _ from ⟨-((v.vars.sup id : ℕ) : ℤ) - 2, fun k hk => by
      by_contra h
      exact hk (bMode_apply_eq_zero v (by omega))⟩

theorem ncoeff_bField (n : ℤ) : bField[[n]] = bMode n := by
  rw [bField, ncoeff_of_coeff]
  congr 1
  ring

/-- `b(z)` is local with itself: `(z - w)² [b(z), b(w)] = 0`. -/
theorem bField_local (m n : ℤ) : ∑ i ∈ Finset.range (2 + 1),
    ((-1 : ℤ) ^ i * (2 : ℕ).choose i) • ⁅bField[[m + 2 - i]], bField[[n + i]]⁆ = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ncoeff_bField, lie_bMode]
  by_cases h : m + n + 2 = 0
  · rw [if_pos (by push_cast; omega), if_pos (by push_cast; omega), if_pos (by push_cast; omega)]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      LinearMap.zero_apply, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    rw [zero_add, ← add_smul, ← add_smul]
    exact smul_eq_zero_of_left (by simp [Nat.choose]; ring) v
  · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_neg (by push_cast; omega)]
    exact LinearMap.ext fun v => by simp

/-- The divided derivative `∂^{(j)} b(z) = ∑_k C(k + j, j) b_{-k-j-1} z^k`, the field of
`x_j = b_{-j-1}|0⟩`. -/
def dbField (j : ℕ) : VertexOperator ℂ Jet :=
  VertexOperator.of_coeff (fun k => ((Ring.choose (k + j) j : ℤ) : ℂ) • bMode (-k - j - 1))
    fun v => show BddBelow _ from ⟨-((v.vars.sup id : ℕ) : ℤ) - 2 - j, fun k hk => by
      by_contra h
      exact hk (show ((Ring.choose (k + j) j : ℤ) : ℂ) • bMode (-k - j - 1) v = 0 by
        rw [bMode_apply_eq_zero v (by omega), smul_zero])⟩

theorem coeff_dbField (j : ℕ) (k : ℤ) : HVertexOperator.coeff (dbField j) k =
    ((Ring.choose (k + j) j : ℤ) : ℂ) • bMode (-k - j - 1) := rfl

/-- The normally ordered monomial `:∂^{(j₁)} b(z) ⋯ ∂^{(j_r)} b(z):`, nested from the right;
the empty product is the identity field. -/
def monoField (l : List ℕ) : VertexOperator ℂ Jet :=
  l.foldr (fun j A => normalOrder (dbField j) A) (constField 1)

/-- The state-field map of `π_0`: `Y(x^s, z)` is the normally ordered monomial of the
`∂^{(j)} b(z)`, factors in increasing `j`. -/
def heisenbergY : Jet →ₗ[ℂ] VertexOperator ℂ Jet :=
  (MvPolynomial.basisMonomials ℕ ℂ).constr ℂ fun s =>
    monoField ((Finsupp.toMultiset s).sort (· ≤ ·))

theorem heisenbergY_monomial (s : ℕ →₀ ℕ) :
    heisenbergY (MvPolynomial.monomial s 1) =
      monoField ((Finsupp.toMultiset s).sort (· ≤ ·)) := by
  have h := (MvPolynomial.basisMonomials ℕ ℂ).constr_basis ℂ
    (fun s => monoField ((Finsupp.toMultiset s).sort (· ≤ ·))) s
  rw [MvPolynomial.coe_basisMonomials] at h
  exact h

theorem heisenbergY_one : heisenbergY 1 = constField 1 := by
  rw [MvPolynomial.one_def, heisenbergY_monomial]
  simp [monoField]

theorem bMode_nonneg_one {n : ℤ} (hn : 0 ≤ n) : bMode n 1 = 0 := by
  rw [bMode_of_nonneg hn, LinearMap.smul_apply, Derivation.coeFn_coe, Derivation.map_one_eq_zero,
    smul_zero]

theorem coeff_dbField_neg_one {k : ℤ} (hk : k < 0) (j : ℕ) :
    HVertexOperator.coeff (dbField j) k 1 = 0 := by
  rcases lt_or_ge (k + j) 0 with h | h
  · rw [coeff_dbField, LinearMap.smul_apply, bMode_nonneg_one (by omega), smul_zero]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k + j = n := ⟨(k + j).toNat, by omega⟩
    rw [coeff_dbField, hn, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Creation for the normally ordered monomials: no negative powers of `z` on `|0⟩`, and the
constant term is `x_{j₁} ⋯ x_{j_r}`. -/
theorem coeff_monoField_one (l : List ℕ) :
    (∀ k < 0, HVertexOperator.coeff (monoField l) k 1 = 0) ∧
      HVertexOperator.coeff (monoField l) 0 1 = (l.map MvPolynomial.X).prod := by
  induction l with
  | nil =>
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [show monoField [] = constField 1 from rfl, coeff_constField, if_neg (by omega),
        LinearMap.zero_apply]
    · rw [show monoField [] = constField 1 from rfl, coeff_constField, if_pos rfl]
      simp
  | cons j l ih =>
    have hterm : ∀ k i, normalOrderTerm (dbField j) (monoField l) k i 1 =
        if 0 ≤ i ∧ i ≤ k then HVertexOperator.coeff (dbField j) i
          (HVertexOperator.coeff (monoField l) (k - i) 1) else 0 := fun k i => by
      unfold normalOrderTerm
      split_ifs with h0 h1 h1
      · rfl
      · rw [Module.End.mul_apply, ih.1 _ (by omega), map_zero]
      · exact absurd h1.1 h0
      · rw [Module.End.mul_apply, coeff_dbField_neg_one (by omega), map_zero]
    have hc : ∀ k, HVertexOperator.coeff (monoField (j :: l)) k 1 =
        ∑ᶠ i, normalOrderTerm (dbField j) (monoField l) k i 1 := fun _ => rfl
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hc]
      simp_rw [hterm]
      exact finsum_eq_zero_of_forall_eq_zero fun i => if_neg (by omega)
    · rw [hc]
      simp_rw [hterm]
      rw [finsum_eq_single _ 0 fun i hi => if_neg (by omega), if_pos ⟨le_rfl, le_rfl⟩, sub_zero,
        ih.2, coeff_dbField, zero_add, Ring.choose_natCast, Nat.choose_self,
        bMode_of_neg (by omega)]
      simp [List.map_cons, List.prod_cons]

theorem sort_toMultiset_prod (s : ℕ →₀ ℕ) :
    (((Finsupp.toMultiset s).sort (· ≤ ·)).map (MvPolynomial.X : ℕ → Jet)).prod =
      MvPolynomial.monomial s 1 := by
  have h : (((Finsupp.toMultiset s).sort (· ≤ ·)).map (MvPolynomial.X : ℕ → Jet)).prod =
      ((Finsupp.toMultiset s).map (MvPolynomial.X : ℕ → Jet)).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]
  rw [h]
  clear h
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Multiset.map_add, Multiset.prod_add, hf, hg, MvPolynomial.monomial_mul, one_mul]
  | single a n =>
    rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.prod_nsmul, Multiset.prod_singleton, MvPolynomial.X_pow_eq_monomial]

theorem heisenbergY_coeff_one (a : Jet) :
    (∀ k < 0, HVertexOperator.coeff (heisenbergY a) k 1 = 0) ∧
      HVertexOperator.coeff (heisenbergY a) 0 1 = a := by
  induction a using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [← mul_one c, ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul,
      heisenbergY_monomial]
    obtain ⟨h1, h2⟩ := coeff_monoField_one ((Finsupp.toMultiset s).sort (· ≤ ·))
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, h1 k hk, smul_zero]
    · rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, h2, sort_toMultiset_prod]
  | add p q hp hq =>
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, hp.1 k hk, hq.1 k hk, add_zero]
    · rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, hp.2, hq.2]

theorem heisenbergY_ncoeff_vacuum (a : Jet) (n : ℤ) (hn : 0 ≤ n) :
    ((heisenbergY a)[[n]]) 1 = 0 :=
  (heisenbergY_coeff_one a).1 (-n - 1) (by omega)

theorem heisenbergY_ncoeff_neg_one_vacuum (a : Jet) : ((heisenbergY a)[[-1]]) 1 = a := by
  have h := (heisenbergY_coeff_one a).2
  rwa [show (0 : ℤ) = -(-1) - 1 by norm_num] at h

theorem heisenbergY_vacuum (n : ℤ) : (heisenbergY 1)[[n]] = if n = -1 then 1 else 0 := by
  rw [heisenbergY_one, ncoeff_constField]

theorem choose_absorb (r : ℤ) (j : ℕ) :
    (r + 1) * Ring.choose r j = (j + 1) * Ring.choose (r + 1) (j + 1) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (r + 1) (j + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r j
  rw [← Polynomial.eval_eq_smeval] at h1 h2
  rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_right, h2, nsmul_eq_mul,
    nsmul_eq_mul, Nat.factorial_succ] at h1
  have hf : ((j.factorial : ℕ) : ℤ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  apply mul_left_cancel₀ hf
  push_cast at h1
  linear_combination h1

theorem choose_sub (r : ℤ) (j : ℕ) :
    (r - j) * Ring.choose r j = (j + 1) * Ring.choose r (j + 1) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (j + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r j
  rw [← Polynomial.eval_eq_smeval] at h1 h2
  rw [descPochhammer_succ_eval, h2, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ] at h1
  have hf : ((j.factorial : ℕ) : ℤ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  apply mul_left_cancel₀ hf
  push_cast at h1
  linear_combination h1

theorem choose_shift (k : ℤ) (j : ℕ) :
    (k + j + 1) * Ring.choose (k + j) j = (k + 1) * Ring.choose (k + 1 + j) j := by
  have h1 := choose_absorb (k + j) j
  have h2 := choose_sub (k + 1 + j) j
  rw [show k + 1 + j = k + j + 1 by ring] at h2 ⊢
  linear_combination h1 - h2

theorem jetT_X (m : ℕ) : jetT (MvPolynomial.X m) = ((m : ℂ) + 1) • MvPolynomial.X (m + 1) :=
  MvPolynomial.mkDerivation_X ℂ _ m

theorem lie_jetT_pderiv (i : ℕ) :
    ⁅(jetT : Module.End ℂ Jet), ((MvPolynomial.pderiv i : Derivation ℂ Jet Jet) :
      Module.End ℂ Jet)⁆ = -(i : ℂ) •
        ((MvPolynomial.pderiv (i - 1) : Derivation ℂ Jet Jet) : Module.End ℂ Jet) := by
  have h : ⁅jetT, (MvPolynomial.pderiv i : Derivation ℂ Jet Jet)⁆ =
      -(i : ℂ) • MvPolynomial.pderiv (i - 1) :=
    MvPolynomial.derivation_ext fun k => by
      rw [Derivation.commutator_apply, MvPolynomial.pderiv_X, jetT_X, Derivation.map_smul,
        MvPolynomial.pderiv_X, Derivation.smul_apply, MvPolynomial.pderiv_X]
      by_cases hik : i = k
      · subst hik
        rcases i with _ | i <;> simp
      · rcases i with _ | i
        · simp [hik]
        · by_cases hik' : i = k
          · subst hik'
            simp
            rw [← neg_smul]
            congr 1
            ring
          · simp [hik, hik', Ne.symm hik]
  rw [← Derivation.commutator_coe_linear_map, h]
  rfl

/-- `[T, b_n] = -n b_{n-1}`. -/
theorem lie_jetT_bMode (n : ℤ) :
    ⁅(jetT : Module.End ℂ Jet), bMode n⁆ = ((-n : ℤ) : ℂ) • bMode (n - 1) := by
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, -n - 1 = p := ⟨(-n - 1).toNat, by omega⟩
    rw [bMode_of_neg hn, bMode_of_neg (by omega), lie_derivation_mul, hp, Int.toNat_natCast,
      jetT_X, show -(n - 1) - 1 = ((p + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast, map_smul,
      show -n = ((p + 1 : ℕ) : ℤ) by omega]
    push_cast; rfl
  · rcases eq_or_lt_of_le hn with h0 | hpos
    · subst h0
      rw [bMode_of_nonneg le_rfl, Int.cast_zero, zero_smul, neg_zero, Int.cast_zero, zero_smul,
        lie_zero]
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = p + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [bMode_of_nonneg hn, bMode_of_nonneg (by omega), lie_smul_right',
        show ((p : ℤ) + 1 - 1).toNat = p by omega, lie_jetT_pderiv,
        show ((p : ℤ) + 1 - 1 - 1).toNat = p - 1 by omega, smul_smul, smul_smul]
      congr 1
      push_cast
      ring

/-- Translation covariance in coefficients: `[T, A_k] = (k + 1) A_{k+1}` (`A_k` the `z^k`
coefficient), i.e. `[T, A(z)] = ∂_z A(z)`. -/
def TransCov (A : VertexOperator ℂ Jet) : Prop :=
  ∀ k : ℤ, ⁅(jetT : Module.End ℂ Jet), HVertexOperator.coeff A k⁆ =
    ((k + 1 : ℤ) : ℂ) • HVertexOperator.coeff A (k + 1)

theorem transCov_constField : TransCov (constField 1) := fun k => by
  rw [coeff_constField, coeff_constField]
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl, if_neg (by omega), smul_zero, Ring.lie_def]
    simp
  · rw [if_neg hk, lie_zero]
    by_cases hk' : k + 1 = 0
    · rw [hk', Int.cast_zero, zero_smul]
    · rw [if_neg hk', smul_zero]

theorem transCov_dbField (j : ℕ) : TransCov (dbField j) := fun k => by
  rw [coeff_dbField, coeff_dbField, lie_smul_right', lie_jetT_bMode, smul_smul, smul_smul]
  rw [show -(k + 1) - (j : ℤ) - 1 = -k - j - 1 - 1 by ring]
  congr 1
  have h := choose_shift k j
  rw [show k + 1 + (j : ℤ) = k + j + 1 by ring] at h ⊢
  have h' : (((k + j + 1) * Ring.choose (k + j) j : ℤ) : ℂ) =
      (((k + 1) * Ring.choose (k + j + 1) j : ℤ) : ℂ) := by rw [h]
  push_cast at h' ⊢
  linear_combination h'

theorem normalOrderTerm_support_finite (A B : VertexOperator ℂ Jet) (j : ℤ) (v : Jet) :
    (Function.support fun k => normalOrderTerm A B j k v).Finite := by
  have hA : ∀ (C : VertexOperator ℂ Jet) (k : ℤ) (v : Jet), HVertexOperator.coeff C k v ≠ 0 →
      HahnSeries.order ((HahnModule.of ℂ).symm (C v)) ≤ k := fun C k v h =>
    not_lt.1 fun hk => h (VertexOperator.coeff_eq_zero_of_lt_order C k v hk)
  refine (Set.finite_Icc (min (HahnSeries.order ((HahnModule.of ℂ).symm (A v))) 0)
    (max (j - HahnSeries.order ((HahnModule.of ℂ).symm (B v))) 0)).subset fun k hk => ?_
  simp only [Function.mem_support, normalOrderTerm] at hk
  split_ifs at hk with h0
  · have := hA B (j - k) v fun h => hk (by rw [Module.End.mul_apply, h, map_zero])
    exact Set.mem_Icc.2 ⟨by omega, by omega⟩
  · have := hA A k v fun h => hk (by rw [Module.End.mul_apply, h, map_zero])
    exact Set.mem_Icc.2 ⟨by omega, by omega⟩

theorem lie_mul_eq (T X Y : Module.End ℂ Jet) : ⁅T, X * Y⁆ = ⁅T, X⁆ * Y + X * ⁅T, Y⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

theorem lie_jetT_normalOrderTerm {A B : VertexOperator ℂ Jet} (hA : TransCov A)
    (hB : TransCov B) (j i : ℤ) :
    ⁅(jetT : Module.End ℂ Jet), normalOrderTerm A B j i⁆ =
      ((i + 1 : ℤ) : ℂ) • normalOrderTerm A B (j + 1) (i + 1) +
        ((j + 1 - i : ℤ) : ℂ) • normalOrderTerm A B (j + 1) i := by
  unfold normalOrderTerm
  have eB := hB (j - i)
  rw [show j - i + 1 = j + 1 - i by ring] at eB
  by_cases hi : 0 ≤ i
  · rw [if_pos hi, if_pos (by omega), if_pos hi, lie_mul_eq, hA i, eB,
      show j + 1 - (i + 1) = j - i by ring, smul_mul_assoc, mul_smul_comm]
  · rw [if_neg hi, if_neg hi, lie_mul_eq, hA i, eB, smul_mul_assoc, mul_smul_comm, add_comm]
    by_cases hi' : i = -1
    · subst hi'
      simp
    · rw [if_neg (by omega), show j + 1 - (i + 1) = j - i by ring]

theorem transCov_normalOrder {A B : VertexOperator ℂ Jet} (hA : TransCov A) (hB : TransCov B) :
    TransCov (normalOrder A B) := fun k => by
  refine LinearMap.ext fun v => ?_
  set F : ℤ → Jet := fun i => normalOrderTerm A B (k + 1) i v with hFdef
  have hF : (Function.support F).Finite := normalOrderTerm_support_finite A B (k + 1) v
  have hG := normalOrderTerm_support_finite A B k v
  have hG' := normalOrderTerm_support_finite A B k (jetT v)
  have hc : ∀ j w, HVertexOperator.coeff (normalOrder A B) j w =
      ∑ᶠ i, normalOrderTerm A B j i w := fun _ _ => rfl
  have hTG : (Function.support fun i => jetT (normalOrderTerm A B k i v)).Finite :=
    hG.subset fun i hi h => hi (by simp only at h ⊢; rw [h, map_zero])
  have h1 : (Function.support fun i => ((i + 1 : ℤ) : ℂ) • F (i + 1)).Finite :=
    (hF.preimage (add_left_injective 1).injOn).subset fun i hi h => hi (by
      show _ • F (i + 1) = 0
      rw [show F (i + 1) = 0 from h, smul_zero])
  have h2 : (Function.support fun i => ((k + 1 - i : ℤ) : ℂ) • F i).Finite :=
    hF.subset fun i hi h => hi (by simp only; rw [h, smul_zero])
  have h3 : (Function.support fun i => ((i : ℤ) : ℂ) • F i).Finite :=
    hF.subset fun i hi h => hi (by simp only; rw [h, smul_zero])
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.smul_apply, hc, hc, hc, Derivation.coeFn_coe, map_finsum _ hG,
    ← finsum_sub_distrib hTG hG']
  have hterm : ∀ i, jetT (normalOrderTerm A B k i v) - normalOrderTerm A B k i (jetT v) =
      ((i + 1 : ℤ) : ℂ) • F (i + 1) + ((k + 1 - i : ℤ) : ℂ) • F i := fun i => by
    have := congrArg (fun X => X v) (lie_jetT_normalOrderTerm hA hB k i)
    simpa only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Derivation.coeFn_coe, hFdef] using this
  rw [finsum_congr hterm, finsum_add_distrib h1 h2]
  have hshift : ∑ᶠ i, ((i + 1 : ℤ) : ℂ) • F (i + 1) = ∑ᶠ i, ((i : ℤ) : ℂ) • F i :=
    finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun i => ((i : ℤ) : ℂ) • F i)
  rw [hshift, ← finsum_add_distrib h3 h2]
  change _ = ((k + 1 : ℤ) : ℂ) • ∑ᶠ i, F i
  rw [smul_finsum' _ hF]
  refine finsum_congr fun i => ?_
  rw [← add_smul]
  congr 1
  push_cast
  ring

theorem transCov_monoField (l : List ℕ) : TransCov (monoField l) := by
  induction l with
  | nil => exact transCov_constField
  | cons j l ih => exact transCov_normalOrder (transCov_dbField j) ih

theorem transCov_heisenbergY (a : Jet) : TransCov (heisenbergY a) := by
  induction a using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [← mul_one c, ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul,
      heisenbergY_monomial]
    intro k
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, lie_smul_right', transCov_monoField _ k,
      smul_comm]
  | add p q hp hq =>
    intro k
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, lie_add, hp k, hq k, smul_add]

/-- Translation covariance `[T, Y(a)_n] = -n Y(a)_{n-1}` for every state of `π_0`. -/
theorem heisenbergY_lie_translation (a : Jet) (n : ℤ) :
    ⁅(jetT : Module.End ℂ Jet), (heisenbergY a)[[n]]⁆ = -n • (heisenbergY a)[[n - 1]] := by
  have h := transCov_heisenbergY a (-n - 1)
  rw [show -n - 1 + 1 = -(n - 1) - 1 by ring] at h
  change ⁅_, HVertexOperator.coeff _ (-n - 1)⁆ = -n • HVertexOperator.coeff _ (-(n - 1) - 1)
  rw [h, ← Int.cast_smul_eq_zsmul ℂ]
  congr 2
  ring

theorem apply_eq_mul_of_lie_bMode {D : Module.End ℂ Jet} (h : ∀ k : ℤ, ⁅D, bMode k⁆ = 0)
    (p : Jet) : D p = p * D 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show (MvPolynomial.C a : Jet) = a • 1 by simp [MvPolynomial.smul_eq_C_mul], map_smul,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, mul_one]
  | add p q hp hq => rw [map_add, hp, hq, add_mul]
  | mul_X p n hp =>
    have h1 := LinearMap.congr_fun (h (-(n : ℤ) - 1)) p
    rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero, Module.End.mul_apply,
      Module.End.mul_apply, bMode_of_neg (by omega),
      show (-(-(n : ℤ) - 1) - 1).toNat = n by omega] at h1
    simp only [LinearMap.mul_apply'] at h1
    rw [mul_comm p, h1, hp, ← mul_assoc]

theorem pderiv_apply_one_of_lie_bMode {D : Module.End ℂ Jet} (h : ∀ k : ℤ, ⁅D, bMode k⁆ = 0)
    (i : ℕ) : MvPolynomial.pderiv i (D 1) = 0 := by
  have h1 := LinearMap.congr_fun (h ((i : ℤ) + 1)) 1
  rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero, Module.End.mul_apply,
    Module.End.mul_apply,
    bMode_nonneg_one (by omega), map_zero, bMode_of_nonneg (by omega),
    show ((i : ℤ) + 1 - 1).toNat = i by omega, LinearMap.smul_apply, Derivation.coeFn_coe] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast (show (i : ℤ) + 1 ≠ 0 by omega))

theorem eq_C_of_pderiv_eq_zero {q : Jet} (h : ∀ i, MvPolynomial.pderiv i q = 0) :
    q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
  ext s
  rw [MvPolynomial.coeff_C]
  split_ifs with hs
  · rw [← hs, MvPolynomial.constantCoeff_eq]
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra! h0
      exact hs (Finsupp.ext fun i => by simp [h0 i])
    have h1 := MvPolynomial.coeff_pderiv (i := i) q (s - Finsupp.single i 1)
    rw [h i, MvPolynomial.coeff_zero, Finsupp.sub_add_single_one_cancel hi] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (Nat.cast_add_one_ne_zero _)

/-- An operator on `π_0` commuting with every `b_k` is the scalar `⟨0| D |0⟩`. -/
theorem eq_smul_one_of_lie_bMode {D : Module.End ℂ Jet} (h : ∀ k : ℤ, ⁅D, bMode k⁆ = 0) :
    D = MvPolynomial.constantCoeff (D 1) • 1 := by
  have hq := eq_C_of_pderiv_eq_zero (pderiv_apply_one_of_lie_bMode h)
  refine LinearMap.ext fun p => ?_
  rw [LinearMap.smul_apply, Module.End.one_apply, apply_eq_mul_of_lie_bMode h p,
    MvPolynomial.smul_eq_C_mul, mul_comm]
  exact congrArg (· * p) hq

end RT.Witnesses.Algebra.Vertex.Virasoro.Conformal

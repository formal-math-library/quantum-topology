import Canon.AlgebraicGeometry.DModule.TwistedFlag
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

open Algebra Polynomial

namespace RT.Witnesses.AlgebraicGeometry.DModule.TwistedFlag

/-- `End_ℚ(ℚ[X])`. -/
abbrev E := Module.End ℚ ℚ[X]

/-- Multiplication by `a`. -/
abbrev mul (a : ℚ[X]) : E := LinearMap.mulLeft ℚ a

/-- `ad_X P = [P, X] = P X - X P`, an `ℚ[X]`-linear endomorphism of `End_ℚ(ℚ[X])`. -/
def ad : E →ₗ[ℚ[X]] E where
  toFun P := P * mul X - mul X * P
  map_add' P Q := by simp only [mul_add, add_mul]; abel
  map_smul' a P := LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem ad_apply (P : E) : ad P = P * mul X - mul X * P := rfl

/-- Leibniz: `ad(PQ) = P ad(Q) + ad(P) Q`. -/
theorem ad_mul (P Q : E) : ad (P * Q) = P * ad Q + ad P * Q := by
  simp only [ad_apply, mul_sub, sub_mul, mul_assoc]; abel

/-- `ad_X^N (PQ) = ∑_{i+j=N} C(N,i) ad^i P ad^j Q`. -/
theorem ad_pow_mul (P Q : E) (N : ℕ) : (ad ^ N) (P * Q) =
    ∑ ij ∈ Finset.antidiagonal N, N.choose ij.1 • ((ad ^ ij.1) P * (ad ^ ij.2) Q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => (ad ^ i) P * (ad ^ j) Q), pow_succ', Module.End.mul_apply, ih, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [map_nsmul, ad_mul, Nat.choose_symm_of_eq_add hij.symm, ← Nat.choose_symm_of_eq_add
      hij.symm, nsmul_add, pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      add_comm]

/-- `ad_X P = 0` makes `P` multiplication by `P 1`. -/
theorem eq_mul_of_ad_eq_zero {P : E} (h : ad P = 0) : P = mul (P 1) := by
  have hX (q : ℚ[X]) : P (X * q) = X * P q := by
    have := LinearMap.congr_fun h q
    simpa [ad_apply, sub_eq_zero] using this
  have key (p : ℚ[X]) : ∀ q, P (p * q) = p * P q := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => intro q; rw [add_mul, map_add, hp, hr, add_mul]
    | monomial n c =>
      induction n with
      | zero =>
        intro q
        rw [← C_mul_X_pow_eq_monomial, pow_zero, mul_one, C_mul', map_smul, C_mul']
      | succ n ih =>
        intro q
        rw [← C_mul_X_pow_eq_monomial] at ih ⊢
        rw [pow_succ, show C c * (X ^ n * X) * q = C c * X ^ n * (X * q) by ring, ih, hX]
        ring
  exact LinearMap.ext fun p => by simpa [mul_comm] using key p 1

/-- `ad_X^m P = 0` gives `ad_X^n P = 0` for `m ≤ n`. -/
theorem ad_pow_eq_zero_of_le {m n : ℕ} (h : m ≤ n) {P : E} (hP : (ad ^ m) P = 0) :
    (ad ^ n) P = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_apply, hP, map_zero]

/-- An operator of order `< n` is killed by `ad_X^n`. -/
theorem ad_pow_eq_zero_of_mem : ∀ (n : ℕ) (P : E),
    P ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) n → (ad ^ n) P = 0
  | 0, P, hP => by rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP; rw [hP, map_zero]
  | n + 1, P, hP => by
    rw [pow_succ, Module.End.mul_apply]
    exact ad_pow_eq_zero_of_mem n _ (hP X)

/-- Every differential operator on `𝔸¹` is killed by a power of `ad_X`. -/
theorem exists_ad_pow_eq_zero {P : E} (hP : P ∈ diffOp ℚ ℚ[X]) : ∃ n, (ad ^ n) P = 0 :=
  Submodule.iSup_induction (motive := fun P => ∃ n, (ad ^ n) P = 0) _
    (show P ∈ diffOpAlong (AlgHom.id ℚ ℚ[X]) from hP)
    (fun n P h => ⟨n, ad_pow_eq_zero_of_mem n P h⟩) ⟨0, map_zero _⟩
    fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ => ⟨max m n, by
      rw [map_add, ad_pow_eq_zero_of_le (le_max_left _ _) hm,
        ad_pow_eq_zero_of_le (le_max_right _ _) hn, add_zero]⟩

/-- Multiplication by a function has order `0`. -/
theorem mul_mem_diffOpOrderLT_one (a : ℚ[X]) : mul a ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) 1 :=
  fun b => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
    ring_nf

/-- Multiplication by a function is a differential operator. -/
theorem mul_mem_diffOp (a : ℚ[X]) : mul a ∈ diffOp ℚ ℚ[X] :=
  Submodule.mem_iSup_of_mem 1 (mul_mem_diffOpOrderLT_one a)

/-- `d/dX` as an endomorphism. -/
abbrev dX : E := derivative

/-- `d/dX` has order `1`. -/
theorem dX_mem_diffOp : dX ∈ diffOp ℚ ℚ[X] :=
  Submodule.mem_iSup_of_mem 2 fun b => by
    convert mul_mem_diffOpOrderLT_one (derivative b) using 1
    ext x
    simp [diffOpCommutator, derivative_mul]

theorem ad_mul_eq_zero (a : ℚ[X]) : ad (mul a) = 0 :=
  LinearMap.ext fun x => by simp [ad_apply]; ring

theorem mul_mul_eq_smul (a : ℚ[X]) (P : E) : mul a * P = a • P := rfl

theorem ad_dX : ad dX = 1 :=
  LinearMap.ext fun x => by simp [ad_apply, dX, derivative_mul]

theorem ad_dX_pow (k : ℕ) : ad (dX ^ (k + 1)) = (k + 1) • dX ^ k := by
  induction k with
  | zero => simp [ad_dX]
  | succ k ih =>
    rw [pow_succ, ad_mul, ih, ad_dX, mul_one, smul_mul_assoc, ← pow_succ, succ_nsmul' _ (k + 1)]

theorem ad_pow_dX_pow (n : ℕ) : (ad ^ n) (dX ^ n) = Nat.factorial n • (1 : E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ad_dX_pow, map_nsmul, ih, smul_smul,
      Nat.factorial_succ]

/-- `D_X = Γ(𝔸¹, D_{𝔸¹})`, Grothendieck's differential operators on `ℚ[X]`. -/
abbrev DX := ↥(diffOp ℚ ℚ[X])

/-- `O_X → D_X`. -/
def ιDX : ℚ[X] →ₐ[ℚ] DX :=
  (Algebra.lmul ℚ ℚ[X]).codRestrict (diffOp ℚ ℚ[X]) mul_mem_diffOp

@[simp] theorem coe_ιDX (a : ℚ[X]) : (ιDX a : E) = mul a := rfl

/-- `∂ = d/dX ∈ D_X`. -/
def δ : DX := ⟨dX, dX_mem_diffOp⟩

@[simp] theorem coe_δ : (δ : E) = dX := rfl

/-- The order filtration: `F_n` = operators of order `≤ n` = the kernel of `ad_X^{n+1}`. -/
def orderF (n : ℕ) : AddSubgroup DX :=
  (LinearMap.ker (ad ^ (n + 1))).toAddSubgroup.comap (diffOp ℚ ℚ[X]).val.toAddMonoidHom

theorem mem_orderF {n : ℕ} {x : DX} : x ∈ orderF n ↔ (ad ^ (n + 1)) (x : E) = 0 := Iff.rfl

/-- An operator of order `≤ m` times one of order `≤ n` has `ad_X^{m+n}` equal to
`C(m+n, m) ad_X^m P ad_X^n Q`, evaluated at `1`. -/
theorem ad_pow_mul_apply_one {m n : ℕ} {P Q : E} (hP : (ad ^ (m + 1)) P = 0)
    (hQ : (ad ^ (n + 1)) Q = 0) :
    (ad ^ (m + n)) (P * Q) 1 = (m + n).choose m • ((ad ^ m) P 1 * (ad ^ n) Q 1) := by
  rw [ad_pow_mul, Finset.sum_eq_single (m, n)]
  · have h0 : ad ((ad ^ m) P) = 0 := by rw [← Module.End.mul_apply, ← pow_succ']; exact hP
    rw [LinearMap.smul_apply, Module.End.mul_apply, eq_mul_of_ad_eq_zero h0]
    simp [mul_comm]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases Nat.lt_or_ge m i with hi | hi
    · rw [ad_pow_eq_zero_of_le hi hP, zero_mul, smul_zero]
    · have hj : n + 1 ≤ j := by
        by_contra hj
        exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
      rw [ad_pow_eq_zero_of_le hj hQ, mul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.2 (rfl : m + n = m + n)) h

/-- `D_X` is a filtered ring: `F_i F_j ⊆ F_{i+j}`. -/
theorem mul_mem_orderF {i j : ℕ} {x y : DX} (hx : x ∈ orderF i) (hy : y ∈ orderF j) :
    x * y ∈ orderF (i + j) := by
  rw [mem_orderF] at *
  rw [Subalgebra.coe_mul, ad_pow_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
  rw [Finset.mem_antidiagonal] at hab
  rcases Nat.lt_or_ge i a with ha | ha
  · rw [ad_pow_eq_zero_of_le ha hx, zero_mul, smul_zero]
  · rw [ad_pow_eq_zero_of_le (show j + 1 ≤ b by simp only at hab; omega) hy, mul_zero,
      smul_zero]

/-- `Θ_{𝔸¹} = ℚ[X] ∂`: `D ↦ D(X)`. -/
def derEquiv : Derivation ℚ ℚ[X] ℚ[X] ≃ₗ[ℚ[X]] ℚ[X] where
  toFun D := D X
  invFun a := a • derivative'
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := derivation_ext (by simp)
  right_inv a := by simp

instance : Module.Finite ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) := Module.Finite.equiv derEquiv.symm

instance : Module.Projective ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  Module.Projective.of_equiv derEquiv.symm

/-- `Sym(Θ_{𝔸¹})`. -/
abbrev SymΘ := SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])

/-- `∂ ∈ Sym¹(Θ)`. -/
abbrev ξ₀ : SymΘ := SymmetricAlgebra.ι ℚ[X] _ derivative'

/-- `Sym(Θ) → ℚ[X][Y]`, `∂ ↦ Y`. -/
def symEval : SymΘ →ₐ[ℚ[X]] ℚ[X][X] :=
  SymmetricAlgebra.lift ((monomial 1 : ℚ[X] →ₗ[ℚ[X]] ℚ[X][X]) ∘ₗ derEquiv.toLinearMap)

theorem symEval_ι (D : Derivation ℚ ℚ[X] ℚ[X]) :
    symEval (SymmetricAlgebra.ι ℚ[X] _ D) = monomial 1 (D X) := by
  simp [symEval, SymmetricAlgebra.lift_ι_apply, derEquiv]

theorem symEval_term (c : ℚ[X]) (n : ℕ) :
    symEval (algebraMap ℚ[X] SymΘ c * ξ₀ ^ n) = monomial n c := by
  rw [map_mul, map_pow, AlgHom.commutes, symEval_ι, derivative'_apply, derivative_X,
    ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp

theorem ι_eq_term (D : Derivation ℚ ℚ[X] ℚ[X]) :
    SymmetricAlgebra.ι ℚ[X] _ D = algebraMap ℚ[X] SymΘ (D X) * ξ₀ := by
  conv_lhs => rw [← derEquiv.symm_apply_apply D]
  rw [← Algebra.smul_def, ← map_smul]
  rfl

/-- The symbol of an operator of order `≤ n`: `(ad_X^n P)(1)/n! · ∂^n`. -/
def symbolFun (n : ℕ) (P : E) : SymΘ :=
  algebraMap ℚ[X] SymΘ (C ((Nat.factorial n : ℚ)⁻¹) * (ad ^ n) P 1) * ξ₀ ^ n

theorem symbolFun_eq_zero_iff (n : ℕ) (P : E) : symbolFun n P = 0 ↔ (ad ^ n) P 1 = 0 := by
  constructor
  · intro h
    have h' := congrArg symEval h
    rw [symbolFun, symEval_term, map_zero, monomial_eq_zero_iff, mul_eq_zero] at h'
    refine h'.resolve_left ?_
    rw [C_eq_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  · intro h
    rw [symbolFun, h, mul_zero, map_zero, zero_mul]

theorem mem_range_pow_iff (n : ℕ) (s : SymΘ) :
    s ∈ LinearMap.range (SymmetricAlgebra.ι ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) ^ n ↔
      ∃ c, s = algebraMap ℚ[X] SymΘ c * ξ₀ ^ n := by
  constructor
  · induction n generalizing s with
    | zero =>
      rw [pow_zero, Submodule.mem_one]
      rintro ⟨c, rfl⟩
      exact ⟨c, by rw [pow_zero, mul_one]⟩
    | succ n ih =>
      rw [pow_succ]
      intro hs
      refine Submodule.mul_induction_on hs (fun y hy z hz => ?_) ?_
      · obtain ⟨c, rfl⟩ := ih y hy
        obtain ⟨D, rfl⟩ := hz
        refine ⟨c * D X, ?_⟩
        rw [ι_eq_term, map_mul, pow_succ]
        ring
      · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c + d, by rw [map_add, add_mul]⟩
  · rintro ⟨c, rfl⟩
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c (Submodule.pow_mem_pow _ (LinearMap.mem_range_self _ _) n)

/-- The symbol `σ_n : F_n → Sym^n(Θ)`. -/
def orderSymbol (n : ℕ) : orderF n →+ SymΘ :=
  AddMonoidHom.mk' (fun x => symbolFun n ((x : DX) : E)) fun x y => by
    simp only [symbolFun, AddSubgroup.coe_add, Subalgebra.coe_add, map_add, LinearMap.add_apply,
      mul_add, add_mul]

theorem orderSymbol_apply (n : ℕ) (x : orderF n) : orderSymbol n x = symbolFun n ((x : DX) : E) :=
  rfl

/-- `D_X` on `𝔸¹_ℚ` is almost polynomial with `Gr D_X ≅ Sym(Θ_{𝔸¹})`. -/
def diffOpAlmostPolynomial : AlmostPolynomial ℚ ℚ[X] DX (Derivation ℚ ℚ[X] ℚ[X]) where
  ι := ιDX
  F := orderF
  mono i j hij x hx := ad_pow_eq_zero_of_le (Nat.succ_le_succ hij) hx
  mul_mem := mul_mem_orderF
  exhaustive x := by
    obtain ⟨n, hn⟩ := exists_ad_pow_eq_zero x.2
    exact ⟨n, ad_pow_eq_zero_of_le (Nat.le_succ n) hn⟩
  mem_zero_iff x := by
    rw [mem_orderF, zero_add, pow_one]
    refine ⟨fun h => ⟨(x : E) 1, Subtype.ext (eq_mul_of_ad_eq_zero h).symm⟩, ?_⟩
    rintro ⟨a, rfl⟩
    exact ad_mul_eq_zero a
  symbol := orderSymbol
  symbol_ι a := by simp [orderSymbol, symbolFun]
  symbol_mul {m n} x y := by
    rw [orderSymbol_apply, orderSymbol_apply, orderSymbol_apply]
    simp only [symbolFun, Subalgebra.coe_mul]
    rw [ad_pow_mul_apply_one (mem_orderF.1 x.2) (mem_orderF.1 y.2), nsmul_eq_mul, pow_add]
    have hc : ((Nat.factorial (m + n) : ℚ)⁻¹) * ((m + n).choose m : ℚ) =
        (Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹ := by
      have h := Nat.add_choose_mul_factorial_mul_factorial n m
      rw [add_comm n m] at h
      have h' : ((m + n).choose m : ℚ) * (Nat.factorial n) * (Nat.factorial m) =
          Nat.factorial (m + n) := by exact_mod_cast h
      have h1 : (Nat.factorial (m + n) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h3 : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      field_simp
      linear_combination h'
    have hC : C ((Nat.factorial (m + n) : ℚ)⁻¹) * (((m + n).choose m : ℕ) : ℚ[X]) =
        C ((Nat.factorial m : ℚ)⁻¹) * C ((Nat.factorial n : ℚ)⁻¹) := by
      rw [← map_natCast C, ← map_mul, ← map_mul, hc]
    calc algebraMap ℚ[X] SymΘ (C ((Nat.factorial (m + n) : ℚ)⁻¹) *
          ((((m + n).choose m : ℕ) : ℚ[X]) * ((ad ^ m) (x : E) 1 * (ad ^ n) (y : E) 1))) *
          (ξ₀ ^ m * ξ₀ ^ n)
        = algebraMap ℚ[X] SymΘ ((C ((Nat.factorial (m + n) : ℚ)⁻¹) *
          (((m + n).choose m : ℕ) : ℚ[X])) * ((ad ^ m) (x : E) 1 * (ad ^ n) (y : E) 1)) *
          (ξ₀ ^ m * ξ₀ ^ n) := by rw [mul_assoc]
      _ = _ := by rw [hC, map_mul, map_mul, map_mul, map_mul, map_mul]; ring
  symbol_eq_zero_iff n x := by
    rw [orderSymbol_apply, symbolFun_eq_zero_iff]
    have h0 : ad ((ad ^ n) ((x : DX) : E)) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ']; exact mem_orderF.1 x.2
    constructor
    · intro h
      have hn : (ad ^ n) ((x : DX) : E) = 0 := by rw [eq_mul_of_ad_eq_zero h0, h]; rfl
      rcases n with _ | n
      · left
        rw [pow_zero, Module.End.one_apply] at hn
        exact_mod_cast hn
      · exact Or.inr ⟨n, Nat.lt_succ_self n, hn⟩
    · rintro (h | ⟨m, hm, h⟩)
      · rw [h]; simp
      · rw [ad_pow_eq_zero_of_le hm (mem_orderF.1 h), LinearMap.zero_apply]
  mem_pow_iff n s := by
    rw [mem_range_pow_iff]
    constructor
    · rintro ⟨c, rfl⟩
      have hx : ιDX c * δ ^ n ∈ orderF n := by
        rw [mem_orderF, Subalgebra.coe_mul, coe_ιDX, SubmonoidClass.coe_pow, coe_δ,
          mul_mul_eq_smul, map_smul, pow_succ', Module.End.mul_apply, ad_pow_dX_pow, map_nsmul,
          show ad 1 = 0 from by rw [ad_apply, one_mul, mul_one, sub_self],
          smul_zero, smul_zero]
      refine ⟨⟨_, hx⟩, ?_⟩
      rw [orderSymbol_apply]
      simp only [symbolFun, Subalgebra.coe_mul, coe_ιDX,
        SubmonoidClass.coe_pow, coe_δ, mul_mul_eq_smul, map_smul, ad_pow_dX_pow]
      congr 2
      rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul,
        nsmul_eq_mul, mul_one, ← map_natCast C, mul_left_comm, ← map_mul, inv_mul_cancel₀
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), map_one, mul_one]
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩

/-- The anchor of `D_X`: an operator `P` with `ad_X P = ξ(X)` has `[P, a] = ξ(a)`. -/
theorem commutator_eq_of_ad {P : E} (ξ : Derivation ℚ ℚ[X] ℚ[X]) (h : ad P = mul (ξ X))
    (a : ℚ[X]) : P * mul a - mul a * P = mul (ξ a) := by
  have hX (q : ℚ[X]) : P (X * q) - X * P q = ξ X * q := by
    simpa [ad_apply] using LinearMap.congr_fun h q
  have key (a : ℚ[X]) : ∀ q, P (a * q) - a * P q = ξ a * q := by
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      intro q
      rw [add_mul, map_add, add_mul, map_add, add_mul, ← ha, ← hb]
      ring
    | monomial n c =>
      induction n with
      | zero =>
        intro q
        rw [← C_mul_X_pow_eq_monomial, pow_zero, mul_one, C_mul', map_smul, ← C_mul',
          show C c = algebraMap ℚ ℚ[X] c from rfl, Derivation.map_algebraMap]
        ring
      | succ n ih =>
        intro q
        rw [← C_mul_X_pow_eq_monomial] at ih ⊢
        rw [show C c * X ^ (n + 1) = C c * X ^ n * X by ring, Derivation.leibniz, smul_eq_mul,
          smul_eq_mul, mul_assoc (C c * X ^ n) X q]
        linear_combination ih (X * q) + (C c * X ^ n) * hX q
  exact LinearMap.ext fun q => by simpa using key a q

theorem commutator_ι (x : orderF 1) (ξ : Derivation ℚ ℚ[X] ℚ[X]) (a : ℚ[X])
    (hx : orderSymbol 1 x = SymmetricAlgebra.ι ℚ[X] _ ξ) :
    (x : DX) * ιDX a - ιDX a * x = ιDX (ξ a) := by
  have h0 : ad (ad ((x : DX) : E)) = 0 := by
    rw [← Module.End.mul_apply, ← pow_two]; exact mem_orderF.1 x.2
  have h1 : ad ((x : DX) : E) 1 = ξ X := by
    have h := congrArg symEval hx
    rw [orderSymbol_apply, symbolFun, symEval_term, symEval_ι] at h
    simpa using monomial_injective 1 h
  apply Subtype.ext
  rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, coe_ιDX, coe_ιDX]
  refine commutator_eq_of_ad ξ ?_ a
  rw [eq_mul_of_ad_eq_zero h0, h1]

/-- `𝔾_a(ℚ) → Aut(𝔸¹)`, `c ↦ (p(X) ↦ p(X + c))`. -/
def translate : Multiplicative ℚ →* (ℚ[X] ≃ₐ[ℚ] ℚ[X]) where
  toFun c := algEquivAevalXAddC (Multiplicative.toAdd c)
  map_one' := AlgEquiv.coe_toAlgHom_injective (algHom_ext (by simp))
  map_mul' c d := AlgEquiv.coe_toAlgHom_injective (algHom_ext (by
    simp only [toAdd_mul, AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, algEquivAevalXAddC_apply,
      aeval_X, map_add, aeval_C, algebraMap_eq, map_add]
    ring))

/-- `𝔾_a(ℚ)` acts on `𝔸¹` by translation. -/
instance translateAction : MulSemiringAction (Multiplicative ℚ) ℚ[X] :=
  MulSemiringAction.compHom ℚ[X] translate

theorem smul_def (c : Multiplicative ℚ) (p : ℚ[X]) : c • p = translate c p := rfl

theorem derivative_translate (c : Multiplicative ℚ) (p : ℚ[X]) :
    derivative (translate c p) = translate c (derivative p) := by
  simp [translate, ← comp_eq_aeval, derivative_comp]

/-- Conjugation `P ↦ σ P σ⁻¹` by an automorphism of `ℚ[X]`. -/
def conj (σ : ℚ[X] ≃ₐ[ℚ] ℚ[X]) (P : E) : E :=
  σ.toLinearMap ∘ₗ P ∘ₗ σ.symm.toLinearMap

@[simp] theorem conj_apply (σ : ℚ[X] ≃ₐ[ℚ] ℚ[X]) (P : E) (p : ℚ[X]) :
    conj σ P p = σ (P (σ.symm p)) := rfl

theorem conj_mem_diffOpOrderLT (σ : ℚ[X] ≃ₐ[ℚ] ℚ[X]) : ∀ (n : ℕ) (P : E),
    P ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) n → conj σ P ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) n
  | 0, P, hP => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP ⊢
    rw [hP]; ext; simp
  | n + 1, P, hP => fun b => by
    convert conj_mem_diffOpOrderLT σ n _ (hP (σ.symm b)) using 1
    exact LinearMap.ext fun p => by simp [diffOpCommutator]

theorem conj_mem_diffOp (σ : ℚ[X] ≃ₐ[ℚ] ℚ[X]) {P : E} (hP : P ∈ diffOp ℚ ℚ[X]) :
    conj σ P ∈ diffOp ℚ ℚ[X] :=
  Submodule.iSup_induction (motive := fun P => conj σ P ∈ diffOpAlong (AlgHom.id ℚ ℚ[X])) _
    (show P ∈ diffOpAlong (AlgHom.id ℚ ℚ[X]) from hP)
    (fun n P h => Submodule.mem_iSup_of_mem n (conj_mem_diffOpOrderLT σ n P h))
    (by convert zero_mem (diffOpAlong (AlgHom.id ℚ ℚ[X])); ext; simp)
    fun P Q hP hQ => by
      convert add_mem hP hQ using 1
      exact LinearMap.ext fun p => by simp

/-- Conjugation by `σ` as an automorphism of `D_X`. -/
def conjDX (σ : ℚ[X] ≃ₐ[ℚ] ℚ[X]) : DX ≃ₐ[ℚ] DX where
  toFun x := ⟨conj σ x, conj_mem_diffOp σ x.2⟩
  invFun x := ⟨conj σ.symm x, conj_mem_diffOp σ.symm x.2⟩
  left_inv x := Subtype.ext (LinearMap.ext fun p => by simp)
  right_inv x := Subtype.ext (LinearMap.ext fun p => by simp)
  map_mul' x y := Subtype.ext (LinearMap.ext fun p => by simp)
  map_add' x y := Subtype.ext (LinearMap.ext fun p => by simp)
  commutes' c := Subtype.ext (LinearMap.ext fun p => by simp)

@[simp] theorem coe_conjDX (σ : ℚ[X] ≃ₐ[ℚ] ℚ[X]) (x : DX) : (conjDX σ x : E) = conj σ x := rfl

/-- The action `γ` of `𝔾_a(ℚ)` on `D_X`: `γ(c)P = T_c P T_c⁻¹`. -/
def translateDX : Multiplicative ℚ →* (DX ≃ₐ[ℚ] DX) where
  toFun c := conjDX (translate c)
  map_one' := AlgEquiv.ext fun x => Subtype.ext (LinearMap.ext fun p => by
    simp [map_one]; rfl)
  map_mul' c d := AlgEquiv.ext fun x => Subtype.ext (LinearMap.ext fun p => by
    simp [map_mul]; rfl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `τ : 𝔤 = ℚ → Θ_{𝔸¹}`, `ξ ↦ ξ d/dX`, the infinitesimal translation action. -/
def translateτ : ℚ →ₗ⁅ℚ⁆ Derivation ℚ ℚ[X] ℚ[X] where
  toFun ξ := ξ • derivative'
  map_add' ξ η := add_smul ξ η _
  map_smul' ξ η := mul_smul ξ η _
  map_lie' {ξ η} := by
    rw [Ring.lie_def, mul_comm, sub_self, zero_smul]
    ext p
    simp only [Derivation.commutator_apply, Derivation.smul_apply, derivative'_apply,
      Derivation.zero_apply, map_smul, smul_smul, mul_comm ξ η, sub_self]

/-- `𝔤 → D_X`, `ξ ↦ ξ ∂`. -/
def translateLie : ℚ →ₗ⁅ℚ⁆ DX where
  toFun ξ := ξ • δ
  map_add' ξ η := add_smul ξ η _
  map_smul' ξ η := mul_smul ξ η _
  map_lie' {ξ η} := by
    simp only [Ring.lie_def, mul_comm ξ η, sub_self, zero_smul, smul_mul_smul]

/-- `Ad : 𝔾_a → Aut(𝔤)` is trivial (`𝔾_a` is commutative). -/
def translateAd : Multiplicative ℚ → ℚ ≃ₗ⁅ℚ⁆ ℚ := fun _ => LieEquiv.refl

theorem commutator_δ (a : ℚ[X]) : δ * ιDX a - ιDX a * δ = ιDX (derivative a) :=
  Subtype.ext (LinearMap.ext fun q => by simp [derivative_mul])

theorem conjDX_δ (c : Multiplicative ℚ) : conjDX (translate c) δ = δ :=
  Subtype.ext (LinearMap.ext fun p => by
    rw [coe_conjDX, conj_apply, coe_δ, dX, ← derivative_translate]
    simp)


/-- `D_X` on `𝔸¹_ℚ` is not commutative: `[∂, X] = 1`. -/
theorem affineLineHomogeneousTdo_noncomm :
    δ * ιDX X - ιDX X * δ = 1 := by
  rw [commutator_δ, derivative_X, map_one]

end RT.Witnesses.AlgebraicGeometry.DModule.TwistedFlag

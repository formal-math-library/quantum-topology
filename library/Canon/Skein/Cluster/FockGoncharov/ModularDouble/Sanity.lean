import Canon.Skein.Cluster.FockGoncharov.ModularDouble
import Canon.Lemmas.Skein.Cluster.WeylOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Laurent

noncomputable section

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus
open scoped InnerProductSpace

namespace ModularDoubleSanity

section QuantumTorus
variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] {ω : Rˣ}
  {B : LinearMap.BilinForm ℤ E}

/-- `Z_a Z_b = ω^{B(a,b)} Z_{a+b}`. -/
theorem zMul (a b : E) : monomial R ω B a * monomial R ω B b =
    algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- `q`-commuting is symmetric: `xy = u^n yx` gives `yx = u^{-n} xy`.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_symm {A : Type*} [Semiring A] [Algebra R A] {u : Rˣ} {x y : A}
    (h : QCommute u x y) : QCommute u y x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, ?_⟩
  rw [hn, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

/-- The monomials of a quantum torus `q`-commute: `Z_a Z_b = ω^{B(a,b) − B(b,a)} Z_b Z_a`.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_monomial (a b : E) : QCommute ω (monomial R ω B a) (monomial R ω B b) := by
  refine ⟨B a b - B b a, ?_⟩
  rw [zMul, zMul, add_comm b a, Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_mul,
    ← zpow_add, sub_add_cancel]

/-- `Z_f ∈ T_ξ` for `ξ = B(·, f)` (skew `B`): `Z_e Z_f = ω^{2B(e,f)} Z_f Z_e`.
Catalogue: qt-def-weight-spaces-t-xi-of-the-quantum-torus-t-t-lambda. -/
theorem monomial_mem_weightSpace (hB : ∀ a b, B b a = -B a b) (f : E) :
    monomial R ω B f ∈ weightSpace ω B (B.flip f) := by
  rw [mem_weightSpace]
  intro e
  have hx : 2 * (B.flip f) e + B f e = B e f := by
    rw [hB e f]
    change 2 * B e f + -B e f = B e f
    ring
  rw [zMul, zMul, Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, hx,
    add_comm f e]

/-- An element commuting with everything lies in the weight space `T_0`.
Catalogue: qt-def-weight-spaces-t-xi-of-the-quantum-torus-t-t-lambda. -/
theorem mem_weightSpace_zero_of_comm (z : QuantumTorus R ω B) (hz : ∀ y, y * z = z * y) :
    z ∈ weightSpace ω B 0 := by
  rw [mem_weightSpace]
  intro e
  rw [hz, LinearMap.zero_apply, mul_zero, zpow_zero, Units.val_one, one_smul]
end QuantumTorus

/-- At `u = 1`, `q`-commuting is commuting: `x = diag(3,1)`, `y = E₁₂` have `xy = 3yx` (so they
commute up to a scalar) but do not `1`-commute.
Catalogue: qt-def-q-commuting-elements. -/
theorem not_qCommute_one :
    ¬ QCommute (1 : ℚˣ) (!![3, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 0, 0] := by
  rintro ⟨n, hn⟩
  have h := congrFun (congrFun hn 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h

section QCommuting
open LaurentPolynomial

/-- The source's parameter `q^{1/8}`: the variable `T` of the ring `ℤ[T;T⁻¹]` of integral Laurent
polynomials, which is the source's ground ring `ℤ[q^{±1/8}]`.  It is a unit, with inverse
`T⁻¹`. -/
def qEighth : (ℤ[T;T⁻¹])ˣ :=
  ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

/-- The power `(q^{1/8})^n` is the monomial `T^n`. -/
theorem val_qEighth_zpow (n : ℤ) : ((qEighth ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T n := by
  have key : ∀ k : ℕ, ((qEighth ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T k ∧
      (((qEighth⁻¹) ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-(k : ℤ)) := by
    intro k
    constructor
    · rw [Units.val_pow_eq_pow_val]
      change T 1 ^ k = T k
      rw [T_pow, mul_one]
    · rw [Units.val_pow_eq_pow_val]
      change T (-1) ^ k = T (-(k : ℤ))
      rw [T_pow, mul_neg, mul_one]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact (key k).1
  · rw [zpow_neg, ← inv_zpow, zpow_natCast]
    exact (key k).2

/-- The monomials `T^n` are pairwise different. -/
theorem T_injective : Function.Injective (T : ℤ → ℤ[T;T⁻¹]) := by
  intro m n h
  by_contra hmn
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff m) h
  simp only [T_apply, if_true, if_neg (Ne.symm hmn)] at h1
  exact one_ne_zero h1

/-- **The source's notion recovered.**  Over the source's ground ring `ℤ[q^{±1/8}]` with
`u = q^{1/8}`, the elements `x` and `y` are `q`-commuting exactly when `x y = q^C y x` for a
rational number `C` with `8 C ∈ ℤ`, where `q^C` is `(q^{1/8})^{8C}`.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_qEighth_iff {A : Type*} [Semiring A] [Algebra ℤ[T;T⁻¹] A] (x y : A) :
    QCommute qEighth x y ↔
      ∃ (C : ℚ) (m : ℤ), 8 * C = m ∧ x * y = (T m : ℤ[T;T⁻¹]) • (y * x) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n / 8, n, by ring, ?_⟩
    rw [hn, val_qEighth_zpow]
  · rintro ⟨C, m, -, h⟩
    refine ⟨m, ?_⟩
    rw [h, val_qEighth_zpow]

/-- An example with commutation coefficient `1/8`: `x = diag(q^{1/8}, 1)` and `y = E₁₂` have
`x y = q^{1/8} y x`, and `1/8` is the only coefficient of this pair.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_diag_E12 :
    QCommute qEighth (!![T 1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) !![0, 1; 0, 0] ∧
      ∀ m : ℤ, (!![T 1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) * !![0, 1; 0, 0] =
        (T m : ℤ[T;T⁻¹]) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) *
          !![T 1, 0; 0, 1]) ↔ m = 1 := by
  have key : ∀ m : ℤ, (!![T 1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) * !![0, 1; 0, 0] =
      (T m : ℤ[T;T⁻¹]) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) *
        !![T 1, 0; 0, 1]) ↔ m = 1 := by
    intro m
    constructor
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
      exact (T_injective h01).symm
    · rintro rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨1, ?_⟩, key⟩
  rw [val_qEighth_zpow]
  exact (key 1).2 rfl

/-- The same pair in the other order has the coefficient `-1/8`: negative exponents occur.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_E12_diag :
    QCommute qEighth (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) !![T 1, 0; 0, 1] := by
  refine ⟨-1, ?_⟩
  rw [val_qEighth_zpow]
  have h : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

/-- An example with commutation coefficient `1`: `x = diag(q, 1)` and `y = E₁₂` have
`x y = q y x`, where `q = (q^{1/8})^8`.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_diag_q_E12 :
    QCommute qEighth (!![T 8, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) !![0, 1; 0, 0] := by
  refine ⟨8, ?_⟩
  rw [val_qEighth_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix units `E₁₂` and `E₂₁` are not `q`-commuting: `E₁₂ E₂₁ = E₁₁` is not a multiple of
`E₂₁ E₁₂ = E₂₂`.
Catalogue: qt-def-q-commuting-elements. -/
theorem not_qCommute_E12_E21 :
    ¬ QCommute qEighth (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) !![0, 0; 1, 0] := by
  rintro ⟨n, hn⟩
  have h := congrFun (congrFun hn 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h

/-- Anticommuting elements are not `q`-commuting: `x = diag(-1, 1)` and `y = E₁₂` have
`x y = - y x ≠ 0`, and the unit `-1` of `ℤ[q^{±1/8}]` is not a power of `q^{1/8}`.
Catalogue: qt-def-q-commuting-elements. -/
theorem not_qCommute_neg_one :
    ¬ QCommute qEighth (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) !![0, 1; 0, 0] := by
  rintro ⟨n, hn⟩
  rw [val_qEighth_zpow] at hn
  have h := congrFun (congrFun hn 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  rw [map_neg, map_one, eval₂_T, one_zpow, Units.val_one] at h1
  exact absurd h1 (by decide)

/-- **The coefficient need not be unique** (the source's example `x y = y x = 0`): `x = E₁₁` and
`y = E₂₂` are `q`-commuting, and every exponent is a commutation coefficient of the pair.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_E11_E22 :
    QCommute qEighth (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) !![0, 0; 0, 1] ∧
      ∀ m : ℤ, (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) * !![0, 0; 0, 1] =
        (T m : ℤ[T;T⁻¹]) • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) *
          !![1, 0; 0, 0]) := by
  have key : ∀ m : ℤ, (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) * !![0, 0; 0, 1] =
      (T m : ℤ[T;T⁻¹]) • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) *
        !![1, 0; 0, 0]) := by
    intro m
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨0, ?_⟩, key⟩
  rw [val_qEighth_zpow]
  exact key 0

section General
variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A] {u : Rˣ}

/-- Commuting elements are `q`-commuting, with coefficient `0`.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_of_commute {x y : A} (h : Commute x y) : QCommute u x y :=
  ⟨0, by rw [zpow_zero, Units.val_one, one_smul]; exact h⟩

/-- At `u = 1` the notion is commutation.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_one_iff_commute (x y : A) : QCommute (1 : Rˣ) x y ↔ Commute x y := by
  constructor
  · rintro ⟨n, hn⟩
    rw [one_zpow, Units.val_one, one_smul] at hn
    exact hn
  · exact qCommute_of_commute

/-- If `x` is `q`-commuting with `y` and with `z`, it is `q`-commuting with `y z`: the
coefficients add.
Catalogue: qt-def-q-commuting-elements. -/
theorem qCommute_mul_right {x y z : A} (hy : QCommute u x y) (hz : QCommute u x z) :
    QCommute u x (y * z) := by
  obtain ⟨n, hn⟩ := hy
  obtain ⟨m, hm⟩ := hz
  refine ⟨n + m, ?_⟩
  rw [← mul_assoc, hn, smul_mul_assoc, mul_assoc, hm, mul_smul_comm, smul_smul, ← Units.val_mul,
    ← zpow_add, mul_assoc]

end General

end QCommuting

section DualLattice
variable {E : Type*} [AddCommGroup E]

/-- The vectors of `dualLattice N B` are those whose pairings are all divisible by `N`. -/
theorem mem_dualLattice (N : ℕ+) (B : LinearMap.BilinForm ℤ E) (w : E) :
    w ∈ dualLattice N B ↔ ∀ v, ((N : ℕ) : ℤ) ∣ B w v := by
  change w ∈ B.leftKernelMod N ↔ _
  rw [leftKernelMod, AddSubgroup.mem_iInf]
  exact forall_congr' fun v => ZMod.intCast_zmod_eq_zero_iff_dvd (B w v) N

/-- For an integral form `B / N` every vector belongs to the dual lattice. -/
theorem dualLattice_eq_top {N : ℕ+} {B : LinearMap.BilinForm ℤ E}
    (h : ∀ v w, ((N : ℕ) : ℤ) ∣ B v w) : dualLattice N B = ⊤ :=
  eq_top_iff.2 fun w _ => (mem_dualLattice N B w).2 (h w)

/-- The multiple `d e_j` of a basis vector belongs to the dual lattice when `N` divides
`d B (e_j, e_i)` for every `i`: so the Langlands dual basis of Fock and Goncharov lies in it. -/
theorem smul_mem_dualLattice {ι : Type*} {N : ℕ+} {B : LinearMap.BilinForm ℤ E} {e : ι → E}
    (he : Submodule.span ℤ (Set.range e) = ⊤) (j : ι) (d : ℤ)
    (h : ∀ i, ((N : ℕ) : ℤ) ∣ d * B (e j) (e i)) : d • e j ∈ dualLattice N B := by
  rw [mem_dualLattice]
  intro v
  have hv : v ∈ Submodule.span ℤ (Set.range e) := he ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact h i
  | zero => rw [map_zero]; exact dvd_zero _
  | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | smul c x _ hx => rw [map_smul]; exact hx.mul_left c

end DualLattice

section ModularDouble
variable {E : Type*} [AddCommGroup E] (ħ : ℂ) (N : ℕ+) (B : LinearMap.BilinForm ℤ E)

/-- `X_v X_w = e^{iπħ B(v,w)/N} X_{v+w}` in the first factor (`q = e^{iπħ}`, `(∗,∗) = B/N`).
Catalogue: qt-def-modular-double. -/
theorem X_mul_X (v w : E) : ModularDouble.X ħ N B v * ModularDouble.X ħ N B w =
    Complex.exp (B v w * (Real.pi * Complex.I * ħ / (N : ℕ))) • ModularDouble.X ħ N B (v + w) := by
  simp only [ModularDouble.X, Algebra.TensorProduct.tmul_mul_tmul, one_mul, zMul,
    ← Algebra.smul_def, ← TensorProduct.smul_tmul']
  congr 1
  simp only [ClusterAlgebra.modularParameter, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    ← Complex.exp_int_mul, Int.cast_natCast]

/-- `X∨_v X∨_w = e^{iπ B(v,w)/(ħN)} X∨_{v+w}` in the second factor (`q∨ = e^{iπ/ħ}`).
Catalogue: qt-def-modular-double. -/
theorem dualX_mul_dualX (v w : dualLattice N B) :
    ModularDouble.dualX ħ N B v * ModularDouble.dualX ħ N B w =
      Complex.exp (B v w * (Real.pi * Complex.I * ħ⁻¹ / (N : ℕ))) •
        ModularDouble.dualX ħ N B (v + w) := by
  simp only [ModularDouble.dualX, Algebra.TensorProduct.tmul_mul_tmul, one_mul, zMul,
    ← Algebra.smul_def, ← TensorProduct.smul_tmul]
  congr 1
  simp only [ClusterAlgebra.modularParameter, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    ← Complex.exp_int_mul, Int.cast_natCast]
  rfl

/-- The two factors of the modular double commute: `X_v X∨_w = X∨_w X_v`.
Catalogue: qt-def-modular-double. -/
theorem X_mul_dualX (v : E) (w : dualLattice N B) :
    ModularDouble.X ħ N B v * ModularDouble.dualX ħ N B w =
      ModularDouble.dualX ħ N B w * ModularDouble.X ħ N B v := by
  simp only [ModularDouble.X, ModularDouble.dualX, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]

/-- At `ħ = 0` (the junk `q∨ = 1`) the dual generators multiply without a scalar:
`X∨_v X∨_w = X∨_{v+w}`, so the dual factor is commutative.
Catalogue: qt-def-modular-double. -/
theorem dualX_mul_dualX_zero (v w : dualLattice N B) :
    ModularDouble.dualX 0 N B v * ModularDouble.dualX 0 N B w =
      ModularDouble.dualX 0 N B (v + w) := by
  rw [dualX_mul_dualX]
  simp only [inv_zero, mul_zero, zero_div, Complex.exp_zero, one_smul]

/-- `map` sends the generator at `a` to the generator at `f a`. -/
theorem map_monomial {F : Type*} [AddCommGroup F] {ω ω' : ℂˣ} {B : LinearMap.BilinForm ℤ E}
    {C : LinearMap.BilinForm ℤ F} (f : E →+ F) (hf : ∀ a b, ω' ^ C (f a) (f b) = ω ^ B a b)
    (a : E) : map f hf (monomial ℂ ω B a) = monomial ℂ ω' C (f a) := by
  simp [map, monomial]

/-- Maps out of a quantum torus that agree on the generators are equal. -/
theorem torus_hom_ext {ω : ℂˣ} {B : LinearMap.BilinForm ℤ E} {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : QuantumTorus ℂ ω B →ₐ[ℂ] A} (h : ∀ a, f (monomial ℂ ω B a) = g (monomial ℂ ω B a)) :
    f = g :=
  RingQuot.ringQuot_ext' ℂ _ _ (FreeAlgebra.hom_ext (funext h))

/-- The quantum torus of a submodule that contains every vector is that of the whole lattice. -/
def torusEquivOfMem {ω : ℂˣ} {B : LinearMap.BilinForm ℤ E} {W : Submodule ℤ E} (h : ∀ w, w ∈ W) :
    QuantumTorus ℂ ω (B.restrict W) ≃ₐ[ℂ] QuantumTorus ℂ ω B :=
  AlgEquiv.ofAlgHom (map W.subtype.toAddMonoidHom fun _ _ => rfl)
    (map (AddMonoidHom.mk' (fun w => ⟨w, h w⟩) fun _ _ => rfl) fun _ _ => rfl)
    (torus_hom_ext fun a => (congrArg _ (map_monomial _ _ a)).trans (map_monomial _ _ _))
    (torus_hom_ext fun a => (congrArg _ (map_monomial _ _ a)).trans (map_monomial _ _ _))

/-- **The source's notion recovered.**  For an integral form the modular double is the tensor
product of two quantum tori of the whole lattice. -/
theorem exists_algEquiv_of_dvd (h : ∀ v w, ((N : ℕ) : ℤ) ∣ B v w) :
    ∃ f : ModularDouble ħ N B ≃ₐ[ℂ] TensorProduct ℂ
        (QuantumTorus ℂ (ClusterAlgebra.modularParameter ħ (N : ℕ)) B)
        (QuantumTorus ℂ (ClusterAlgebra.modularParameter ħ⁻¹ (N : ℕ)) B),
      (∀ v, f (ModularDouble.X ħ N B v) = monomial ℂ _ B v ⊗ₜ[ℂ] 1) ∧
        ∀ w, f (ModularDouble.dualX ħ N B w) = 1 ⊗ₜ[ℂ] monomial ℂ _ B w := by
  refine ⟨Algebra.TensorProduct.congr AlgEquiv.refl (torusEquivOfMem fun w =>
    dualLattice_eq_top h ▸ Submodule.mem_top), fun v => ?_, fun w => ?_⟩
  · rw [ModularDouble.X, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · rw [ModularDouble.dualX, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      map_one]
    exact congrArg _ (map_monomial _ (fun _ _ => rfl) w)
end ModularDouble

section Star
variable {E : Type*} [AddCommGroup E] (ħ : ℝ) (N : ℕ+) {B : LinearMap.BilinForm ℤ E}
  (hB : ∀ a b, B b a = -B a b)

/-- The bar involution with `σ = conj` fixes `Z_a`. -/
theorem barConj_monomial {ω : ℂˣ} (hω : starRingEnd ℂ ω = ↑ω⁻¹) (a : E) :
    bar (starRingEnd ℂ) hω hB (monomial ℂ ω B a) = MulOpposite.op (monomial ℂ ω B a) := by
  let _ : Algebra ℂ (QuantumTorus ℂ ω B)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  have h : monomial ℂ ω B a = RingQuot.mkRingHom _ (FreeAlgebra.ι ℂ a) := by
    rw [monomial, ← RingQuot.mkAlgHom_coe ℂ]; rfl
  conv_lhs => rw [h, bar, RingQuot.lift_mkRingHom_apply]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, FreeAlgebra.lift_ι_apply]

/-- `∗X_v = X_v`: the `∗`-structure fixes the generators of the first factor.
Catalogue: qt-def-modular-double. -/
theorem star_X (v : E) : ModularDouble.star ħ N B hB (ModularDouble.X (ħ : ℂ) N B v) =
    MulOpposite.op (ModularDouble.X (ħ : ℂ) N B v) := by
  rw [ModularDouble.star, ModularDouble.X, RingHom.comp_apply]
  erw [TensorProduct.map_tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, barConj_monomial, map_one]
  rfl

/-- `∗X∨_v = X∨_v`: the `∗`-structure fixes the generators of the dual factor.
Catalogue: qt-def-modular-double. -/
theorem star_dualX (v : dualLattice N B) :
    ModularDouble.star ħ N B hB (ModularDouble.dualX (ħ : ℂ) N B v) =
      MulOpposite.op (ModularDouble.dualX (ħ : ℂ) N B v) := by
  rw [ModularDouble.star, ModularDouble.dualX, RingHom.comp_apply]
  erw [TensorProduct.map_tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one]
  erw [barConj_monomial]
  rfl

/-- `∗(c x) = c̄ ∗x`: the `∗`-structure is conjugate-linear.
Catalogue: qt-def-modular-double. -/
theorem star_smul (c : ℂ) (x : ModularDouble (ħ : ℂ) N B) :
    ModularDouble.star ħ N B hB (c • x) = starRingEnd ℂ c • ModularDouble.star ħ N B hB x := by
  rw [ModularDouble.star, RingHom.comp_apply, RingHom.comp_apply]
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.map_smulₛₗ,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, map_smul]
end Star

/-- The value at `2` of the Gaussian `e^{-x²/2}`. -/
theorem gaussianEntire_two :
    ModularDouble.gaussianEntire (ι := Unit) 1 0 1 (fun _ => 2) = Complex.exp (-2) := by
  simp only [ModularDouble.gaussianEntire, map_one, Finset.univ_unique, Finset.sum_singleton,
    Pi.zero_apply]
  norm_num

section Canonical
variable {ħ : ℝ} {N : ℕ+} {E : Type} [AddCommGroup E] {B : LinearMap.BilinForm ℤ E}
  {ι : Type} [Fintype ι]

/-- Darboux coordinates force the form to be skew: `B(w, v) = −B(v, w)`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem canonical_form_skew (π : ModularDouble.CanonicalRepresentation ħ N B ι) (v w : E) :
    B w v = -B v w := by
  have h : ((B w v : ℤ) : ℚ) = ((-B v w : ℤ) : ℚ) := by
    rw [π.form_eq w v, Int.cast_neg, π.form_eq v w, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  exact_mod_cast h

/-- A decomposition with `P = 0` (`ι` empty) exists only for the zero lattice.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem canonical_subsingleton_of_isEmpty [IsEmpty ι]
    (π : ModularDouble.CanonicalRepresentation ħ N B ι) : Subsingleton E :=
  ⟨fun _ _ => π.coord_injective (Subsingleton.elim _ _)⟩

/-- The Darboux sign: a canonical pair `p(e) = δ_k`, `q(e) = 0`, `p(f) = 0`, `q(f) = δ_k` pairs to
`(e, f) = +1/N`, i.e. `B(e, f) = N`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem canonical_form_canonicalPair [DecidableEq ι]
    (π : ModularDouble.CanonicalRepresentation ħ N B ι) (k : ι) (e f : E)
    (hpe : π.pCoord e = Pi.single k 1) (hqe : π.qCoord e = 0)
    (hpf : π.pCoord f = 0) (hqf : π.qCoord f = Pi.single k 1) : B e f = (N : ℕ) := by
  have h := π.form_eq e f
  simp only [hpe, hqe, hpf, hqf, Pi.zero_apply, mul_zero, sub_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h
  simp only [Pi.single_eq_same, mul_one] at h
  exact_mod_cast h

/-- The kernel `Z` of the form lies in `P` along the kernel coordinates: a vector `v` with
`B(v, w) = 0` for every `w` has `q(v) = 0`, and `p(v)` vanishes on every coordinate on which `q`
does not vanish identically.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem canonical_kernel (ρ : ModularDouble.CanonicalRepresentation ħ N B ι) (v : E)
    (hv : ∀ w, B v w = 0) :
    ρ.qCoord v = 0 ∧ ∀ k, (∃ w, ρ.qCoord w k ≠ 0) → ρ.pCoord v k = 0 := by
  classical
  have key : ∀ x : (ι → ℚ) × (ι → ℚ), (∀ k, (∀ u, ρ.qCoord u k = 0) → x.2 k = 0) →
      ∑ k, (ρ.pCoord v k * x.2 k - ρ.qCoord v k * x.1 k) = 0 := by
    intro x hx
    obtain ⟨n, w, hn, hw⟩ := ρ.coord_span x hx
    have h1 : ρ.pCoord w = (n : ℚ) • x.1 := congrArg Prod.fst hw
    have h2 : ρ.qCoord w = (n : ℚ) • x.2 := congrArg Prod.snd hw
    have h := ρ.form_eq v w
    rw [hv w, h1, h2] at h
    have hs : ∑ k, (ρ.pCoord v k * ((n : ℚ) • x.2) k - ρ.qCoord v k * ((n : ℚ) • x.1) k) =
        n * ∑ k, (ρ.pCoord v k * x.2 k - ρ.qCoord v k * x.1 k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [hs, Int.cast_zero] at h
    have hN : ((N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    rcases mul_eq_zero.1 h.symm with h | h
    · exact absurd h hN
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hn'
    · exact h
  refine ⟨funext fun k => ?_, fun k hk => ?_⟩
  · have := key (Pi.single k 1, 0) fun _ _ => rfl
    simpa only [Pi.zero_apply, mul_zero, Pi.single_apply, mul_ite, mul_one, zero_sub,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero]
      using this
  · have hx : ∀ j, (∀ u, ρ.qCoord u j = 0) → (Pi.single k (1 : ℚ) : ι → ℚ) j = 0 := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨w, hw⟩ := hk
        exact absurd (hj w) hw
      · exact Pi.single_eq_of_ne hjk 1
    have := key (0, Pi.single k 1) hx
    simpa only [Pi.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, sub_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using this

/-- For a nondegenerate form a canonical representation is a Schrödinger representation: every
coordinate of `Q` occurs. -/
theorem canonical_exists_qCoord_ne_zero (ρ : ModularDouble.CanonicalRepresentation ħ N B ι)
    (hB : ∀ v, (∀ w, B v w = 0) → v = 0) (k : ι) : ∃ v, ρ.qCoord v k ≠ 0 := by
  classical
  by_contra! hk
  obtain ⟨n, v, hn, hv⟩ := ρ.coord_span (Pi.single k 1, 0) fun _ _ => rfl
  have hp : ρ.pCoord v = (n : ℚ) • Pi.single k 1 := congrArg Prod.fst hv
  have hq : ρ.qCoord v = (n : ℚ) • (0 : ι → ℚ) := congrArg Prod.snd hv
  have hv0 : v = 0 := hB v fun w => by
    have h := ρ.form_eq v w
    rw [hp, hq, smul_zero, Finset.sum_eq_zero fun j _ => ?_, mul_zero] at h
    · exact_mod_cast h
    · by_cases hj : j = k
      · subst hj
        rw [hk w, mul_zero, Pi.zero_apply, zero_mul, sub_zero]
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, zero_mul, Pi.zero_apply, zero_mul,
          sub_zero]
  rw [hv0, map_zero] at hp
  have h1 := congrFun hp k
  rw [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  exact hn (by exact_mod_cast h1.symm)
end Canonical

namespace SchrodingerWitness
open MeasureTheory Complex ClusterAlgebra FurtherNotions.WeylOperators

/-- The standard symplectic form `B(v, w) = v₁w₂ − v₂w₁` on `ℤ²`. -/
def symplecticForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun v w => v.1 * w.2 - v.2 * w.1) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The standard symplectic form, unfolded. -/
theorem symplecticForm_apply (v w : ℤ × ℤ) : symplecticForm v w = v.1 * w.2 - v.2 * w.1 := rfl

/-- For the form `(v₁w₂ − v₂w₁) / 2` the vector `(1, 0)` does not belong to the dual lattice. -/
theorem notMem_dualLattice_half : ((1, 0) : ℤ × ℤ) ∉ dualLattice 2 symplecticForm := by
  rw [mem_dualLattice]
  intro h
  have h1 := h (0, 1)
  rw [symplecticForm_apply] at h1
  exact absurd h1 (by decide)

section OfCoord
variable {E : Type} [AddCommGroup E] {N : ℕ+} {B : LinearMap.BilinForm ℤ E} {p q : E →+ (Unit → ℚ)}
  (h : ∀ v w, (B v w : ℚ) = (N : ℕ) * ∑ k, (p v k * q w k - q v k * p w k))
include h

/-- The relations of `dualXOp_mul` for the vectors of the dual lattice. -/
theorem dualXOp_mul_dualLattice {ħ : ℝ} (hħ : ħ ≠ 0) (v w : dualLattice N B) :
    dualXOp p q ħ v * dualXOp p q ħ w = algebraMap ℂ _
      ↑(modularParameter (ħ : ℂ)⁻¹ (N : ℕ) ^ (B.restrict (dualLattice N B)) v w) *
        dualXOp p q ħ ↑(v + w) :=
  dualXOp_mul h hħ v w

/-- The action of the first factor of the modular double on `entireSpace`. -/
def xAlgHom (ħ : ℝ) :
    QuantumTorus ℂ (modularParameter (ħ : ℂ) (N : ℕ)) B →ₐ[ℂ] Module.End ℂ entireSpace :=
  torusLift (xOp p q ħ) (xOp_mul h ħ) (xOp_zero p q ħ)

/-- The action of the second factor of the modular double on `entireSpace`. -/
def dualXAlgHom {ħ : ℝ} (hħ : ħ ≠ 0) :
    QuantumTorus ℂ (modularParameter (ħ : ℂ)⁻¹ (N : ℕ)) (B.restrict (dualLattice N B)) →ₐ[ℂ]
      Module.End ℂ entireSpace :=
  torusLift (fun w : dualLattice N B => dualXOp p q ħ w) (dualXOp_mul_dualLattice h hħ)
    (dualXOp_zero p q ħ)

/-- The action of the modular double on `entireSpace`. -/
def entireAction {ħ : ℝ} (hħ : ħ ≠ 0) : ModularDouble (ħ : ℂ) N B →ₐ[ℂ] Module.End ℂ entireSpace :=
  Algebra.TensorProduct.lift (xAlgHom h ħ) (dualXAlgHom h hħ) fun x y =>
    torus_commute (xAlgHom h ħ) (dualXAlgHom h hħ y) (fun a =>
      (torus_commute (dualXAlgHom h hħ) (xAlgHom h ħ (QuantumTorus.monomial ℂ _ B a)) (fun b => by
        rw [xAlgHom, dualXAlgHom, torusLift_monomial, torusLift_monomial]
        exact (xOp_commute h hħ a b ((mem_dualLattice N B b).1 b.2 a)).symm) y).symm) x

theorem entireAction_X {ħ : ℝ} (hħ : ħ ≠ 0) (v : E) :
    entireAction h hħ (ModularDouble.X (ħ : ℂ) N B v) = xOp p q ħ v := by
  rw [entireAction, ModularDouble.X, Algebra.TensorProduct.lift_tmul, map_one, mul_one, xAlgHom,
    torusLift_monomial]

theorem entireAction_dualX {ħ : ℝ} (hħ : ħ ≠ 0) (w : dualLattice N B) :
    entireAction h hħ (ModularDouble.dualX (ħ : ℂ) N B w) = dualXOp p q ħ w := by
  rw [entireAction, ModularDouble.dualX, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    dualXAlgHom, torusLift_monomial]

end OfCoord

/-- The canonical representation of the modular double of a lattice with one pair of coordinates:
it exists for every form `B / N`, integral or not. -/
def canonicalOfCoord {E : Type} [AddCommGroup E] {N : ℕ+} {B : LinearMap.BilinForm ℤ E}
    (p q : E →+ (Unit → ℚ))
    (h : ∀ v w, (B v w : ℚ) = (N : ℕ) * ∑ k, (p v k * q w k - q v k * p w k))
    (hinj : Function.Injective fun v => (p v, q v))
    (hspan : ∀ x : (Unit → ℚ) × (Unit → ℚ), (∀ k, (∀ v, q v k = 0) → x.2 k = 0) →
      ∃ (n : ℕ) (v : E), n ≠ 0 ∧ (p v, q v) = (n : ℚ) • x) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ModularDouble.CanonicalRepresentation ħ N B Unit where
  pCoord := p
  qCoord := q
  form_eq := h
  coord_injective := hinj
  coord_span := hspan
  act := (restrictEquiv.conjAlgEquiv ℂ).toAlgHom.comp (entireAction h hħ)
  act_X v g α b P hg := by
    rw [AlgHom.comp_apply, entireAction_X]
    refine (conj_weylE_ae _ _ g α b P hg).trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    congr 1
    ring_nf
  act_dualX w g α b P hg := by
    rw [AlgHom.comp_apply, entireAction_dualX]
    refine (conj_weylE_ae _ _ g α b P hg).trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    congr 1
    ring_nf

/-- The Schrödinger model of the modular double of `ℤ²` with the form `(v₁w₂ − v₂w₁) / N`, Planck
constant `ħ ≠ 0`, on `W(ℝ) ⊂ L²(ℝ)`, in the coordinates `p(v) = v₁`, `q(v) = v₂ / N`. -/
def schrodinger {ħ : ℝ} (hħ : ħ ≠ 0) (N : ℕ+) :
    ModularDouble.SchrodingerRepresentation ħ N symplecticForm Unit where
  toCanonicalRepresentation := canonicalOfCoord
    (AddMonoidHom.mk' (fun v _ => (v.1 : ℚ)) fun v w => by funext; simp)
    (AddMonoidHom.mk' (fun v _ => (v.2 : ℚ) / (N : ℕ)) fun v w => by funext; simp [add_div])
    (fun v w => by
      have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
      simp only [AddMonoidHom.mk'_apply, Finset.univ_unique, Finset.sum_singleton,
        symplecticForm_apply]
      push_cast
      field_simp)
    (fun v w h => by
      have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
      have h1 := congrFun (Prod.ext_iff.1 h).1 ()
      have h2 := congrFun (Prod.ext_iff.1 h).2 ()
      simp only [AddMonoidHom.mk'_apply, Int.cast_inj, div_left_inj' hN] at h1 h2
      exact Prod.ext h1 h2)
    (fun x _ => by
      have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
      refine ⟨(x.1 ()).den * (x.2 ()).den, ((x.2 ()).den * (x.1 ()).num,
        (N : ℕ) * ((x.1 ()).den * (x.2 ()).num)), by positivity, ?_⟩
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · cases k
        simp only [AddMonoidHom.mk'_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [← Rat.mul_den_eq_num]
        ring
      · cases k
        simp only [AddMonoidHom.mk'_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [mul_div_cancel_left₀ _ hN, ← Rat.mul_den_eq_num (x.2 ())]
        ring) hħ
  exists_qCoord_ne_zero k := ⟨(0, 1), by
    simp [canonicalOfCoord]⟩

end SchrodingerWitness

/-- Faddeev's modular double of the rank-two symplectic lattice `(ℤ², v₁w₂ − v₂w₁)` at the
non-self-dual Planck constant `ħ = 1/2` (`ħ⁻¹ = 2`), `N = 1`, in its canonical Schrödinger model
on `W(ℝ) ⊂ L²(ℝ)`, Darboux coordinates `p(v) = v₁`, `q(v) = v₂`: FG §5.6's Weyl-ordered
`p̂ ↦ T_{2πiħp}`, `q̂ ↦ e^{(q,∗)}`, `p̂∨ ↦ T_{2πip}`, `q̂∨ ↦ e^{(q/ħ,∗)}`, read in the Darboux
coordinates `(−p, −q)`. Nondegenerate: the form is unimodular of rank two, the carrier `W(ℝ)` is
infinite-dimensional, and `X_{(1,0)}` acts by a nontrivial complex shift.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
def schrodinger_prepWitness :
    ModularDouble.SchrodingerRepresentation (1 / 2) 1 SchrodingerWitness.symplecticForm Unit :=
  SchrodingerWitness.schrodinger one_half_pos.ne' 1

/-- The form `(v₁w₂ − v₂w₁) / 2` on `ℤ²`, with values in `½ℤ` and not in `ℤ`, has a Schrödinger
representation as well. -/
def schrodinger_halfForm :
    ModularDouble.SchrodingerRepresentation (1 / 2) 2 SchrodingerWitness.symplecticForm Unit :=
  SchrodingerWitness.schrodinger one_half_pos.ne' 2

section SchrodingerChecks
variable {ħ : ℝ} {N : ℕ+} {E : Type} [AddCommGroup E] {B : LinearMap.BilinForm ℤ E}
  {ι : Type} [Fintype ι]

/-- In a Schrödinger representation every pair of components is a rational multiple of that of a
vector of the lattice. -/
theorem schrodinger_coord_span (π : ModularDouble.SchrodingerRepresentation ħ N B ι)
    (x : (ι → ℚ) × (ι → ℚ)) :
    ∃ (n : ℕ) (v : E), n ≠ 0 ∧ (π.pCoord v, π.qCoord v) = (n : ℚ) • x :=
  π.coord_span x fun k hk => by
    obtain ⟨v, hv⟩ := π.exists_qCoord_ne_zero k
    exact absurd (hk v) hv

/-- Darboux coordinates force the form to be nondegenerate: a vector `v` with `B(v, w) = 0` for
every `w` is zero. So FG's model for a degenerate form (kernel `Z ≠ 0`, `P, Q ⊇ Z`) is not a
`SchrodingerRepresentation`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem schrodinger_eq_zero_of_forall_form_eq_zero
    (π : ModularDouble.SchrodingerRepresentation ħ N B ι) (v : E) (hv : ∀ w, B v w = 0) :
    v = 0 := by
  have h := canonical_kernel π.toCanonicalRepresentation v hv
  apply π.coord_injective
  simp only [map_zero, h.1]
  exact Prod.ext (funext fun k => h.2 k (π.exists_qCoord_ne_zero k)) rfl

/-- The degenerate form `B = 0` on `Λ = ℤ` (kernel `Z = Λ`), for which FG give a model with
`P, Q ⊇ Z`, has no `SchrodingerRepresentation`, for any `ħ`, `N` and `ι`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem schrodinger_isEmpty_zero_form (ħ : ℝ) (N : ℕ+) (ι : Type) [Fintype ι] :
    IsEmpty (ModularDouble.SchrodingerRepresentation ħ N (0 : LinearMap.BilinForm ℤ ℤ) ι) :=
  ⟨fun π => one_ne_zero (schrodinger_eq_zero_of_forall_form_eq_zero π 1 fun _ => rfl)⟩

/-- Sign dictionary for `X_v`: in the Darboux coordinates `p' = −p(v)`, `q' = −q(v)`, the law
`act_X` reads `X_v f(x) = e^{(q',x) + iπħ q'·p'} f(x − 2πiħp')` with FG's pairing
`(q', x) = −q'·x` (the sign of `form_eq`) and FG's `T_a f(x) = f(x − a)`, `a = 2πiħp'`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem canonical_act_X_darboux (π : ModularDouble.CanonicalRepresentation ħ N B ι) (v : E)
    (g : ClusterAlgebra.gaussianTestFunctions ι) (α : ℝ) (b : ι → ℂ) (P : MvPolynomial ι ℂ)
    (hg : ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
      fun x => ModularDouble.gaussianEntire α b P fun k => x k) :
    ((π.act (ModularDouble.X (ħ : ℂ) N B v) g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ)
      =ᵐ[MeasureTheory.volume] fun x =>
      Complex.exp (-∑ k, (-(π.qCoord v k : ℂ)) * x k +
          Real.pi * Complex.I * ħ * ∑ k, (-(π.qCoord v k : ℂ)) * (-(π.pCoord v k : ℂ))) *
        ModularDouble.gaussianEntire α b P
          fun k => x k - 2 * Real.pi * Complex.I * ħ * (-(π.pCoord v k : ℂ)) := by
  refine (π.act_X v g α b P hg).trans (Filter.Eventually.of_forall fun x => ?_)
  have h1 : -∑ k, (-(π.qCoord v k : ℂ)) * x k +
      Real.pi * Complex.I * ħ * ∑ k, (-(π.qCoord v k : ℂ)) * (-(π.pCoord v k : ℂ)) =
      ∑ k, (π.qCoord v k : ℂ) * (x k + Real.pi * Complex.I * ħ * π.pCoord v k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : (fun k => (x k : ℂ) - 2 * Real.pi * Complex.I * ħ * (-(π.pCoord v k : ℂ))) =
      fun k => (x k : ℂ) + 2 * Real.pi * Complex.I * ħ * π.pCoord v k :=
    funext fun k => by ring
  dsimp only
  rw [h1, h2]

/-- Sign dictionary for `X∨_v`: in the Darboux coordinates `p' = −p(v)`, `q' = −q(v)`, the law
`act_dualX` reads `X∨_v f(x) = e^{((q',x) + iπ q'·p')/ħ} f(x − 2πip')` with FG's pairing
`(q', x) = −q'·x` and FG's `T_a f(x) = f(x − a)`, `a = 2πip'`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem canonical_act_dualX_darboux (π : ModularDouble.CanonicalRepresentation ħ N B ι)
    (v : dualLattice N B) (g : ClusterAlgebra.gaussianTestFunctions ι) (α : ℝ) (b : ι → ℂ)
    (P : MvPolynomial ι ℂ)
    (hg : ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
      fun x => ModularDouble.gaussianEntire α b P fun k => x k) :
    ((π.act (ModularDouble.dualX (ħ : ℂ) N B v) g : ClusterAlgebra.logFeedL2 ι) :
        (ι → ℝ) → ℂ)
      =ᵐ[MeasureTheory.volume] fun x =>
      Complex.exp ((-∑ k, (-(π.qCoord v k : ℂ)) * x k +
          Real.pi * Complex.I * ∑ k, (-(π.qCoord v k : ℂ)) * (-(π.pCoord v k : ℂ))) / ħ) *
        ModularDouble.gaussianEntire α b P
          fun k => x k - 2 * Real.pi * Complex.I * (-(π.pCoord v k : ℂ)) := by
  refine (π.act_dualX v g α b P hg).trans (Filter.Eventually.of_forall fun x => ?_)
  have h1 : (-∑ k, (-(π.qCoord v k : ℂ)) * x k +
      Real.pi * Complex.I * ∑ k, (-(π.qCoord v k : ℂ)) * (-(π.pCoord v k : ℂ))) / ħ =
      ∑ k, (π.qCoord v k : ℂ) * (x k + Real.pi * Complex.I * π.pCoord v k) / ħ := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : (fun k => (x k : ℂ) - 2 * Real.pi * Complex.I * (-(π.pCoord v k : ℂ))) =
      fun k => (x k : ℂ) + 2 * Real.pi * Complex.I * π.pCoord v k :=
    funext fun k => by ring
  dsimp only
  rw [h1, h2]

/-- A Weyl operator `e^{u·z + d} f(z + c)` maps a Gaussian `K e^{-Σ(z_k²/2 + b_k z_k)}` to the
Gaussian with `b + c − u` and constant `K e^{d − Σ(c_k²/2 + b_k c_k)}`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem gaussianEntire_one_weyl (b u c : ι → ℂ) (K d : ℂ) (z : ι → ℂ) :
    Complex.exp (∑ k, u k * z k + d) *
        ModularDouble.gaussianEntire 1 b (MvPolynomial.C K) (fun k => z k + c k) =
      ModularDouble.gaussianEntire 1 (fun k => b k + c k - u k)
        (MvPolynomial.C (K * Complex.exp (d - ∑ k, (c k ^ 2 / 2 + b k * c k)))) z := by
  simp only [ModularDouble.gaussianEntire, MvPolynomial.eval_C, Complex.ofReal_one, one_mul]
  rw [mul_left_comm, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  have hS : ∑ k, ((z k + c k) ^ 2 / 2 + b k * (z k + c k)) =
      ∑ k, (c k ^ 2 / 2 + b k * c k) + ∑ k, (z k ^ 2 / 2 + (b k + c k - u k) * z k) +
        ∑ k, u k * z k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hS]
  ring_nf

/-- The Gaussian `e^{-Σ x_k²/2}` is an element of `W(P_ℝ) = gaussianTestFunctions ι`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
theorem exists_gaussian_mem_gaussianTestFunctions :
    ∃ g : ClusterAlgebra.gaussianTestFunctions ι,
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        fun x => ModularDouble.gaussianEntire 1 0 (MvPolynomial.C 1) fun k => x k := by
  have hfe : (fun x : ι → ℝ => ModularDouble.gaussianEntire 1 0 (MvPolynomial.C 1) fun k => x k) =
      fun x => Complex.exp (-∑ k, (1 / 2 : ℂ) * (x k : ℂ) ^ 2 + ∑ k, (0 : ℂ) * x k) := by
    funext x
    simp only [ModularDouble.gaussianEntire, MvPolynomial.eval_C, Complex.ofReal_one, one_mul,
      Pi.zero_apply, zero_mul, add_zero, Finset.sum_const_zero]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hc : Continuous fun x : ι → ℝ =>
      Complex.exp (-∑ k, (1 / 2 : ℂ) * (x k : ℂ) ^ 2 + ∑ k, (0 : ℂ) * x k) := by
    fun_prop
  have hi := (GaussianFourier.integrable_cexp_neg_sum_mul_add (b := fun _ : ι => (1 : ℂ))
    (fun _ => by norm_num) 0).norm
  have hm : MeasureTheory.MemLp
      (fun x : ι → ℝ => Complex.exp (-∑ k, (1 / 2 : ℂ) * (x k : ℂ) ^ 2 + ∑ k, (0 : ℂ) * x k)) 2
      MeasureTheory.volume := by
    refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      (hi.congr (Filter.Eventually.of_forall fun x => ?_))
    simp only
    rw [sq, ← norm_mul, ← Complex.exp_add]
    congr 2
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfe]
  exact ⟨⟨hm.toLp _, Submodule.subset_span ⟨1, one_pos, 0, MvPolynomial.C 1,
    hm.coeFn_toLp.trans (Filter.Eventually.of_forall fun x => congrFun hfe.symm x)⟩⟩,
    hm.coeFn_toLp⟩

/-- The laws of the generators `X_v` and `X∨_w` give commuting operators only when the pairing of
the two vectors, with the coordinates `p`, `q` and `p'`, `q'`, is an integer: on the Gaussian
`e^{-Σ x_k²/2}` they give `X_v X∨_w = e^{2πi(v,w)} X∨_w X_v`. -/
theorem exists_int_of_commute (hħ : ħ ≠ 0) {p q p' q' : ι → ℚ}
    {S T : Module.End ℂ (ClusterAlgebra.gaussianTestFunctions ι)}
    (hS : ∀ (g : ClusterAlgebra.gaussianTestFunctions ι) α b P,
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        (fun x => ModularDouble.gaussianEntire α b P fun k => x k) →
      ((S g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume] fun x =>
        Complex.exp (∑ k, (q k : ℂ) * (x k + Real.pi * Complex.I * ħ * p k)) *
          ModularDouble.gaussianEntire α b P fun k => x k + 2 * Real.pi * Complex.I * ħ * p k)
    (hT : ∀ (g : ClusterAlgebra.gaussianTestFunctions ι) α b P,
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        (fun x => ModularDouble.gaussianEntire α b P fun k => x k) →
      ((T g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume] fun x =>
        Complex.exp (∑ k, (q' k : ℂ) * (x k + Real.pi * Complex.I * p' k) / ħ) *
          ModularDouble.gaussianEntire α b P fun k => x k + 2 * Real.pi * Complex.I * p' k)
    (hc : Commute S T) : ∃ n : ℤ, ∑ k, (p k * q' k - q k * p' k) = n := by
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hXgen : ∀ (b : ι → ℂ) (K : ℂ) (g : ClusterAlgebra.gaussianTestFunctions ι),
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        (fun x => ModularDouble.gaussianEntire 1 b (MvPolynomial.C K) fun k => x k) →
      ((S g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ)
        =ᵐ[MeasureTheory.volume] fun x => ModularDouble.gaussianEntire 1
          (fun k => b k + 2 * Real.pi * Complex.I * ħ * p k - q k)
          (MvPolynomial.C (K * Complex.exp
            (∑ k, Real.pi * Complex.I * ħ * (q k * p k) -
              ∑ k, ((2 * Real.pi * Complex.I * ħ * p k) ^ 2 / 2 +
                b k * (2 * Real.pi * Complex.I * ħ * p k))))) fun k => x k :=
    fun b K g hg => (hS g 1 b (MvPolynomial.C K) hg).trans
      (Filter.Eventually.of_forall fun x => by
        refine Eq.trans ?_ (gaussianEntire_one_weyl b (fun k => (q k : ℂ))
          (fun k => 2 * Real.pi * Complex.I * ħ * p k) K
          (∑ k, Real.pi * Complex.I * ħ * (q k * p k)) fun k => x k)
        dsimp only
        rw [← Finset.sum_add_distrib]
        congr 2
        exact Finset.sum_congr rfl fun k _ => by ring)
  have hDgen : ∀ (b : ι → ℂ) (K : ℂ) (g : ClusterAlgebra.gaussianTestFunctions ι),
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        (fun x => ModularDouble.gaussianEntire 1 b (MvPolynomial.C K) fun k => x k) →
      ((T g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ)
        =ᵐ[MeasureTheory.volume] fun x => ModularDouble.gaussianEntire 1
          (fun k => b k + 2 * Real.pi * Complex.I * p' k - q' k / ħ)
          (MvPolynomial.C (K * Complex.exp
            (∑ k, Real.pi * Complex.I * (q' k * p' k) / ħ -
              ∑ k, ((2 * Real.pi * Complex.I * p' k) ^ 2 / 2 +
                b k * (2 * Real.pi * Complex.I * p' k))))) fun k => x k :=
    fun b K g hg => (hT g 1 b (MvPolynomial.C K) hg).trans
      (Filter.Eventually.of_forall fun x => by
        refine Eq.trans ?_ (gaussianEntire_one_weyl b (fun k => (q' k : ℂ) / ħ)
          (fun k => 2 * Real.pi * Complex.I * p' k) K
          (∑ k, Real.pi * Complex.I * (q' k * p' k) / ħ) fun k => x k)
        dsimp only
        rw [← Finset.sum_add_distrib]
        congr 2
        exact Finset.sum_congr rfl fun k _ => by ring)
  obtain ⟨g, hg⟩ := exists_gaussian_mem_gaussianTestFunctions (ι := ι)
  have h1 := hXgen _ _ _ (hDgen 0 1 g hg)
  have h2 := hDgen _ _ _ (hXgen 0 1 g hg)
  rw [show S (T g) = T (S g) from LinearMap.congr_fun hc.eq g] at h1
  obtain ⟨x, hx⟩ := (h1.symm.trans h2).exists
  have hcancel : ∀ (b b' : ι → ℂ) (K K' : ℂ) (z : ι → ℂ), b = b' →
      ModularDouble.gaussianEntire 1 b (MvPolynomial.C K) z =
        ModularDouble.gaussianEntire 1 b' (MvPolynomial.C K') z → K = K' := by
    rintro b b' K K' z rfl h
    simp only [ModularDouble.gaussianEntire, MvPolynomial.eval_C] at h
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h
  have hK := hcancel _ _ _ _ _ (funext fun k => by ring) hx
  rw [one_mul, one_mul, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int] at hK
  obtain ⟨n, hn⟩ := hK
  refine ⟨n, ?_⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hn' := sub_eq_iff_eq_add'.2 hn
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at hn'
  have hS : ((∑ k, (p k * q' k - q k * p' k) : ℚ) : ℂ) = ((n : ℤ) : ℂ) := by
    refine mul_left_cancel₀ h2pi ?_
    rw [show (2 * Real.pi * Complex.I) * ((n : ℤ) : ℂ) = n * (2 * Real.pi * Complex.I) by
      ring, ← hn']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.zero_apply]
    field_simp
    ring
  exact_mod_cast hS

/-- **The dual lattice is as large as possible.**  If an operator follows the law of `X∨_w` for a
vector `w` of the lattice and commutes with every `X_v`, then `w` belongs to the dual lattice. -/
theorem mem_dualLattice_of_commute (π : ModularDouble.CanonicalRepresentation ħ N B ι) (hħ : ħ ≠ 0)
    (w : E) (T : Module.End ℂ (ClusterAlgebra.gaussianTestFunctions ι))
    (hT : ∀ (g : ClusterAlgebra.gaussianTestFunctions ι) α b P,
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        (fun x => ModularDouble.gaussianEntire α b P fun k => x k) →
      ((T g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume] fun x =>
        Complex.exp (∑ k, (π.qCoord w k : ℂ) * (x k + Real.pi * Complex.I * π.pCoord w k) / ħ) *
          ModularDouble.gaussianEntire α b P
            fun k => x k + 2 * Real.pi * Complex.I * π.pCoord w k)
    (hc : ∀ v, Commute (π.act (ModularDouble.X (ħ : ℂ) N B v)) T) : w ∈ dualLattice N B := by
  rw [mem_dualLattice]
  intro v
  obtain ⟨n, hn⟩ := exists_int_of_commute hħ (π.act_X v) hT (hc v)
  refine ⟨-n, ?_⟩
  have h := π.form_eq v w
  rw [hn] at h
  rw [canonical_form_skew π v w, show B v w = (N : ℕ) * n by exact_mod_cast h, mul_neg]

/-- With the whole lattice in both factors, as in the source, the representation does not exist for
the form `(v₁w₂ − v₂w₁) / 2` on `ℤ²`, for any coordinates. -/
theorem not_exists_act_halfForm (hħ : ħ ≠ 0) {p q : ℤ × ℤ →+ (ι → ℚ)}
    (h : ∀ v w, (SchrodingerWitness.symplecticForm v w : ℚ) =
      2 * ∑ k, (p v k * q w k - q v k * p w k))
    (act : TensorProduct ℂ
        (QuantumTorus ℂ (ClusterAlgebra.modularParameter (ħ : ℂ) 2)
          SchrodingerWitness.symplecticForm)
        (QuantumTorus ℂ (ClusterAlgebra.modularParameter (ħ : ℂ)⁻¹ 2)
          SchrodingerWitness.symplecticForm) →ₐ[ℂ]
      Module.End ℂ (ClusterAlgebra.gaussianTestFunctions ι))
    (hX : ∀ v (g : ClusterAlgebra.gaussianTestFunctions ι) α b P,
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        (fun x => ModularDouble.gaussianEntire α b P fun k => x k) →
      ((act (monomial ℂ _ _ v ⊗ₜ 1) g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ)
        =ᵐ[MeasureTheory.volume] fun x =>
        Complex.exp (∑ k, (q v k : ℂ) * (x k + Real.pi * Complex.I * ħ * p v k)) *
          ModularDouble.gaussianEntire α b P fun k => x k + 2 * Real.pi * Complex.I * ħ * p v k)
    (hD : ∀ w (g : ClusterAlgebra.gaussianTestFunctions ι) α b P,
      ((g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[MeasureTheory.volume]
        (fun x => ModularDouble.gaussianEntire α b P fun k => x k) →
      ((act (1 ⊗ₜ monomial ℂ _ _ w) g : ClusterAlgebra.logFeedL2 ι) : (ι → ℝ) → ℂ)
        =ᵐ[MeasureTheory.volume] fun x =>
        Complex.exp (∑ k, (q w k : ℂ) * (x k + Real.pi * Complex.I * p w k) / ħ) *
          ModularDouble.gaussianEntire α b P fun k => x k + 2 * Real.pi * Complex.I * p w k) :
    False := by
  obtain ⟨n, hn⟩ := exists_int_of_commute hħ (hX (1, 0)) (hD (0, 1)) (by
    rw [commute_iff_eq, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one])
  have h1 := h (1, 0) (0, 1)
  rw [hn, SchrodingerWitness.symplecticForm_apply] at h1
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

end SchrodingerChecks

namespace SchrodingerWitness

/-- The coordinates `v ↦ (v, 0)` of `ℤ` span `ℚ × 0` up to multiples. -/
theorem zeroForm_span (x : (Unit → ℚ) × (Unit → ℚ)) (hx : x.2 = 0) :
    ∃ (n : ℕ) (v : ℤ), n ≠ 0 ∧ ((fun _ => (v : ℚ)), (0 : Unit → ℚ)) = (n : ℚ) • x := by
  refine ⟨(x.1 ()).den, (x.1 ()).num, (x.1 ()).den_nz, Prod.ext (funext fun k => ?_) ?_⟩
  · cases k
    rw [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← Rat.mul_den_eq_num]
    ring
  · rw [Prod.smul_snd, hx, smul_zero]

/-- FG's model for the zero form on `ℤ` (kernel `Z = Λ`, `P = Λ_ℚ`): `p(v) = v`, `q = 0`, on
`W(ℝ)`, `X_v` and `X∨_v` acting by the complex shifts by `2πiħv` and `2πiv`. -/
def zeroFormCanonical {ħ : ℝ} (hħ : ħ ≠ 0) :
    ModularDouble.CanonicalRepresentation ħ 1 (0 : LinearMap.BilinForm ℤ ℤ) Unit :=
  canonicalOfCoord
    (AddMonoidHom.mk' (fun (v : ℤ) _ => (v : ℚ)) fun v w => funext fun _ => Int.cast_add v w)
    0 (fun v w => by simp) (fun v w h => by
      have h1 := congrFun (Prod.ext_iff.1 h).1 ()
      simp only [AddMonoidHom.mk'_apply, Int.cast_inj] at h1
      exact h1)
    (fun x hx => zeroForm_span x (funext fun k => hx k fun _ => rfl)) hħ

end SchrodingerWitness

/-- The canonical representation for the zero form on `ℤ` at `ħ = 1/2`.
Catalogue: qt-con-canonical-schrodinger-representation-of-the-modular-double. -/
def canonical_zeroFormWitness :
    ModularDouble.CanonicalRepresentation (1 / 2) 1 (0 : LinearMap.BilinForm ℤ ℤ) Unit :=
  SchrodingerWitness.zeroFormCanonical one_half_pos.ne'

section Distribution
open ClusterAlgebra

section General
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Type} [Semiring A] [Algebra ℂ A] (W : Submodule ℂ H) (ρ : A →ₐ[ℂ] Module.End ℂ W)

/-- `f ↦ ⟪g, Â* f⟫` is continuous on the Schwartz space. -/
theorem exists_distribution_innerAdjoint (g : H) (a : A) :
    ∃ φ : W.DistributionSpace ρ, ∀ f : W.SchwartzSpace ρ,
      φ f = ⟪g, W.schwartzAdjoint ρ a (show W.schwartzDomain ρ from f)⟫_ℂ := by
  have hp : WithSeminorms (W.schwartzSeminorm ρ) := ⟨rfl⟩
  let L : W.SchwartzSpace ρ →ₗ[ℂ] ℂ := (innerₛₗ ℂ g).comp (W.schwartzAdjoint ρ a)
  refine ⟨⟨L, ?_⟩, fun f => rfl⟩
  refine WithSeminorms.continuous_normedSpace_rng ℂ hp L
    ⟨{a}, ‖g‖₊, Seminorm.le_def.mpr fun f => ?_⟩
  rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnnorm]
  exact norm_inner_le_norm (𝕜 := ℂ) g _

/-- A distribution is bounded by finitely many seminorms. -/
theorem distribution_bound (φ : W.DistributionSpace ρ) :
    ∃ (s : Finset A) (C : NNReal), ∀ f, ‖φ f‖ ≤ (C • s.sup (W.schwartzSeminorm ρ)) f := by
  have hp : WithSeminorms (W.schwartzSeminorm ρ) := ⟨rfl⟩
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hp
    ((normSeminorm ℂ ℂ).comp φ.toLinearMap)
    (by rw [Seminorm.coe_comp, coe_normSeminorm]; exact continuous_norm.comp φ.continuous)
  exact ⟨s, C, fun f => Seminorm.le_def.mp hC f⟩
end General

end Distribution

end ModularDoubleSanity

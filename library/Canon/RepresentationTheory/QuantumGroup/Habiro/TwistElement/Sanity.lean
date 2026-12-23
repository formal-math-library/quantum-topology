import Canon.RepresentationTheory.QuantumGroup.Habiro.TwistElement
import Canon.Lemmas.QuantumSl2.HabiroPFiltration
import Canon.Lemmas.QuantumSl2.HabiroPSeparated
import Canon.Lemmas.QuantumSl2.HabiroTwistInverse
import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable section

open Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜]

/-- `P_0' = 1`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem habiroPPrime_zero_eq_one (v : 𝕜ˣ) : habiroPPrime v 0 = 1 := by
  simp [habiroPPrime, habiroP, balancedFallingProd]

/-- `P_n' = v^{n(n-1)/2} P̃_n'`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem habiroPPrime_eq_C_mul_habiroPTilde (v : 𝕜ˣ) (n : ℕ) :
    habiroPPrime v n = C ((v : 𝕜) ^ (n * (n - 1) / 2)) * habiroPTilde v n := by
  rw [habiroPTilde, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero _ v.ne_zero), C_1,
    one_mul]

/-- `c P_n' ∈ P` when `c v^{n(n-1)/2} ∈ ℤ[q, q⁻¹]`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem C_mul_habiroPPrime_mem_pSubmodule (v : 𝕜ˣ) {c : 𝕜} (n : ℕ)
    (hc : c * (v : 𝕜) ^ (n * (n - 1) / 2) ∈ qLaurentSubalgebra v) :
    C c * habiroPPrime v n ∈ pSubmodule v := by
  rw [habiroPPrime_eq_C_mul_habiroPTilde, ← mul_assoc, ← C_mul, ← smul_eq_C_mul]
  exact Submodule.smul_mem (pSubmodule v) (⟨_, hc⟩ : qLaurentSubalgebra v)
    (Submodule.subset_span (R := qLaurentSubalgebra v) (s := Set.range (habiroPTilde v)) ⟨n, rfl⟩)

/-- `q = v² ∈ ℤ[q, q⁻¹]`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem sq_mem_qLaurentSubalgebra (v : 𝕜ˣ) : (v : 𝕜) ^ 2 ∈ qLaurentSubalgebra v :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- `q⁻¹ = v⁻² ∈ ℤ[q, q⁻¹]`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem sq_inv_mem_qLaurentSubalgebra (v : 𝕜ˣ) : ((v : 𝕜) ^ 2)⁻¹ ∈ qLaurentSubalgebra v :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)

/-- `1 = P_0' ∈ P`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem one_mem_pSubmodule_of_habiroPPrime (v : 𝕜ˣ) : (1 : 𝕜[X]) ∈ pSubmodule v := by
  have h := C_mul_habiroPPrime_mem_pSubmodule v (c := 1) 0
    (by rw [pow_zero, mul_one]; exact one_mem _)
  rwa [C_1, one_mul, habiroPPrime_zero_eq_one] at h

/-- Every element of `P_1` vanishes at `V₁ = v + v⁻¹`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem eval_eq_zero_of_mem_pFiltration_one (v : 𝕜ˣ) {p : 𝕜[X]} (hp : p ∈ pFiltration v 1) :
    p.eval ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    have hP : (habiroP v n).eval ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 0 := by
      rw [habiroP, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
        (by simp)
    rw [habiroPTilde, habiroPPrime, eval_mul, eval_mul, hP, mul_zero, mul_zero]
  | zero => rw [eval_zero]
  | add x y _ _ hx hy => rw [eval_add, hx, hy, add_zero]
  | smul a x _ hx =>
    show eval _ ((a : 𝕜) • x) = 0
    rw [eval_smul, hx, smul_zero]

/-- The one-term series `(x, 0, 0, …)` with `x ∈ P = P_0` has its `n`-th term in `P_n`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem single_zero_mem_pFiltration (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (n : ℕ) :
    (Pi.single 0 (x : 𝕜[X]) : ℕ → 𝕜[X]) n ∈ pFiltration v n := by
  rcases n with _ | n
  · rw [Pi.single_eq_same]
    have h : habiroPTilde v '' Set.Ici 0 = Set.range (habiroPTilde v) := by
      ext p
      simp
    rw [pFiltration, h]
    exact x.2
  · rw [Pi.single_eq_of_ne (Nat.succ_ne_zero n)]
    exact zero_mem _

/-- The class of `1 + v² P_1' + v⁵ P_2'` in `P` (here `v⁵ P_2' = q³ P̃_2'`).
Catalogue: qt-def-ribbon-twist-element. -/
def omegaPlusModThree (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) : pSubalgebra v hv :=
  ⟨1 + C ((v : 𝕜) ^ 2) * habiroPPrime v 1 + C ((v : 𝕜) ^ 5) * habiroPPrime v 2, by
    refine add_mem (add_mem (one_mem_pSubmodule_of_habiroPPrime v) ?_) ?_
    · refine C_mul_habiroPPrime_mem_pSubmodule v 1 ?_
      show (v : 𝕜) ^ 2 * (v : 𝕜) ^ 0 ∈ qLaurentSubalgebra v
      rw [pow_zero, mul_one]
      exact sq_mem_qLaurentSubalgebra v
    · refine C_mul_habiroPPrime_mem_pSubmodule v 2 ?_
      show (v : 𝕜) ^ 5 * (v : 𝕜) ^ 1 ∈ qLaurentSubalgebra v
      rw [show (v : 𝕜) ^ 5 * (v : 𝕜) ^ 1 = ((v : 𝕜) ^ 2) ^ 3 by ring]
      exact pow_mem (sq_mem_qLaurentSubalgebra v) 3⟩

/-- The class of `1 - v⁻² P_1' + v⁻⁵ P_2'` in `P` (here `v⁻⁵ P_2' = q⁻² P̃_2'`).
Catalogue: qt-def-ribbon-twist-element. -/
def omegaMinusModThree (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) : pSubalgebra v hv :=
  ⟨1 + C (-((v : 𝕜) ^ 2)⁻¹) * habiroPPrime v 1 + C (((v : 𝕜) ^ 5)⁻¹) * habiroPPrime v 2, by
    refine add_mem (add_mem (one_mem_pSubmodule_of_habiroPPrime v) ?_) ?_
    · refine C_mul_habiroPPrime_mem_pSubmodule v 1 ?_
      show -((v : 𝕜) ^ 2)⁻¹ * (v : 𝕜) ^ 0 ∈ qLaurentSubalgebra v
      rw [pow_zero, mul_one]
      exact neg_mem (sq_inv_mem_qLaurentSubalgebra v)
    · refine C_mul_habiroPPrime_mem_pSubmodule v 2 ?_
      show ((v : 𝕜) ^ 5)⁻¹ * (v : 𝕜) ^ 1 ∈ qLaurentSubalgebra v
      rw [show (v : 𝕜) ^ 5 = ((v : 𝕜) ^ 2) ^ 2 * v by ring, pow_one, mul_inv, mul_assoc,
        inv_mul_cancel₀ v.ne_zero, mul_one, ← inv_pow]
      exact pow_mem (sq_inv_mem_qLaurentSubalgebra v) 2⟩

/-- Agreement with `P ⊂ P̂`: the sum of the one-term series `(x, 0, 0, …)` is, in every
`P/P_k`, the class of `x`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem pCompletionSum_single_zero (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (k : ℕ) :
    (pCompletionSum v hv (Pi.single 0 (x : 𝕜[X])) (single_zero_mem_pFiltration v hv x)).1 k =
      Ideal.Quotient.mk (pIdeal v hv k) x := by
  unfold pCompletionSum
  dsimp only
  rw [Ideal.Quotient.eq]
  show ∑ n ∈ Finset.range k, (Pi.single 0 (x : 𝕜[X]) : ℕ → 𝕜[X]) n - (x : 𝕜[X]) ∈
    pFiltration v k
  rcases k with _ | k
  · simpa using neg_mem (single_zero_mem_pFiltration v hv x 0)
  · simp [Finset.sum_pi_single']

/-- Non-instance of the junk value: the sum of `(1, 0, 0, …)` is nonzero in `P/P_1`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem pCompletionSum_single_one_ne_zero (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    (pCompletionSum v hv (Pi.single 0 ((1 : pSubalgebra v hv) : 𝕜[X]))
      (single_zero_mem_pFiltration v hv _)).1 1 ≠ 0 := by
  intro h
  rw [pCompletionSum_single_zero, Ideal.Quotient.eq_zero_iff_mem] at h
  have h1 : (1 : 𝕜[X]) ∈ pFiltration v 1 := h
  simpa using eval_eq_zero_of_mem_pFiltration_one v h1

/-- `ω₊ ≡ 1 + v² P_1' + v⁵ P_2' mod P_3` (exponents `n(n+3)/2 = 0, 2, 5`).
Catalogue: qt-def-ribbon-twist-element. -/
theorem twistElement_one_three (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    (twistElement v hv 1).1 3 = Ideal.Quotient.mk (pIdeal v hv 3) (omegaPlusModThree v hv) := by
  unfold twistElement pCompletionSum
  dsimp only
  congr 1
  apply Subtype.ext
  simp [omegaPlusModThree, Finset.sum_range_succ, habiroPPrime_zero_eq_one]

/-- `ω₋ ≡ 1 - v⁻² P_1' + v⁻⁵ P_2' mod P_3`: the sign `(-1)ⁿ` and the exponent
`-n(n+3)/2` both enter.
Catalogue: qt-def-ribbon-twist-element. -/
theorem twistElement_neg_one_three (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    (twistElement v hv (-1)).1 3 =
      Ideal.Quotient.mk (pIdeal v hv 3) (omegaMinusModThree v hv) := by
  unfold twistElement pCompletionSum
  dsimp only
  congr 1
  apply Subtype.ext
  simp [omegaMinusModThree, Finset.sum_range_succ, habiroPPrime_zero_eq_one, zpow_neg]

/-- Degenerate entry `n = 0`: `ω± ≡ 1 ≢ 0 mod P_1`, so `ω±` is not the zero of `P̂`.
Catalogue: qt-def-ribbon-twist-element. -/
theorem twistElement_apply_one_ne_zero (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (s : ℤˣ) :
    (twistElement v hv s).1 1 ≠ 0 := by
  unfold twistElement pCompletionSum
  dsimp only
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem] at h
  have h1 : (1 : 𝕜[X]) ∈ pFiltration v 1 := by
    have h' : ∑ n ∈ Finset.range 1, C (((s : ℤ) : 𝕜) ^ n *
        (v : 𝕜) ^ ((s : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) * habiroPPrime v n ∈
        pFiltration v 1 := h
    simpa [habiroPPrime_zero_eq_one] using h'
  simpa using eval_eq_zero_of_mem_pFiltration_one v h1

/-! ### Representatives, and the twist eigenvalues on the odd-dimensional representations

Evaluation at `V₁ = v^{2i+1} + v^{-2i-1}` kills `P_k` for `i < k`, so it is defined on `P/P_k`.
On `ω₊` it gives `v^{2i(i+1)}`, the scalar by which the twist acts on the representation of
dimension `2i + 1`; on `ω₋` it gives the inverse scalar. -/

/-- `ω₊ ≡ 1 + v² P_1' mod P_2`: any representative differs from it by an element of `P_2`. -/
theorem twistElement_one_two_rep (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (hx : (twistElement v hv 1).1 2 = Ideal.Quotient.mk (pIdeal v hv 2) x) :
    (x : 𝕜[X]) - (1 + C ((v : 𝕜) ^ 2) * habiroPPrime v 1) ∈ pFiltration v 2 := by
  unfold twistElement pCompletionSum at hx
  dsimp only at hx
  rw [eq_comm, Ideal.Quotient.eq] at hx
  have hx' : (x : 𝕜[X]) - ∑ n ∈ Finset.range 2, C ((((1 : ℤˣ) : ℤ) : 𝕜) ^ n *
      (v : 𝕜) ^ (((1 : ℤˣ) : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) * habiroPPrime v n ∈
      pFiltration v 2 := hx
  simpa [Finset.sum_range_succ, habiroPPrime_zero_eq_one] using hx'

/-- `ω₋ ≡ 1 - v⁻² P_1' mod P_2`: any representative differs from it by an element of `P_2`. -/
theorem twistElement_neg_one_two_rep (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (hx : (twistElement v hv (-1)).1 2 = Ideal.Quotient.mk (pIdeal v hv 2) x) :
    (x : 𝕜[X]) - (1 - C (((v : 𝕜) ^ 2)⁻¹) * habiroPPrime v 1) ∈ pFiltration v 2 := by
  unfold twistElement pCompletionSum at hx
  dsimp only at hx
  rw [eq_comm, Ideal.Quotient.eq] at hx
  have hx' : (x : 𝕜[X]) - ∑ n ∈ Finset.range 2, C ((((-1 : ℤˣ) : ℤ) : 𝕜) ^ n *
      (v : 𝕜) ^ (((-1 : ℤˣ) : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) * habiroPPrime v n ∈
      pFiltration v 2 := hx
  simpa [Finset.sum_range_succ, habiroPPrime_zero_eq_one, zpow_neg, sub_eq_add_neg] using hx'

/-- `ω₊ ≡ 1 + v² P_1' + v⁵ P_2' mod P_3`: any representative in `P` differs from it by an
element of `P_3`. -/
theorem twistElement_one_three_rep (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (hx : (twistElement v hv 1).1 3 = Ideal.Quotient.mk (pIdeal v hv 3) x) :
    (x : 𝕜[X]) - (1 + C ((v : 𝕜) ^ 2) * habiroPPrime v 1 + C ((v : 𝕜) ^ 5) * habiroPPrime v 2) ∈
      pFiltration v 3 := by
  rw [twistElement_one_three, eq_comm, Ideal.Quotient.eq] at hx
  exact hx

/-- `ω₋ ≡ 1 - v⁻² P_1' + v⁻⁵ P_2' mod P_3`: any representative in `P` differs from it by an
element of `P_3`. -/
theorem twistElement_neg_one_three_rep (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (hx : (twistElement v hv (-1)).1 3 = Ideal.Quotient.mk (pIdeal v hv 3) x) :
    (x : 𝕜[X]) - (1 + C (-((v : 𝕜) ^ 2)⁻¹) * habiroPPrime v 1 +
      C (((v : 𝕜) ^ 5)⁻¹) * habiroPPrime v 2) ∈ pFiltration v 3 := by
  rw [twistElement_neg_one_three, eq_comm, Ideal.Quotient.eq] at hx
  exact hx

/-- The twist eigenvalue on the three-dimensional representation: a representative of `ω₊`
modulo `P_2` takes the value `v⁴` at `V₁ = v³ + v⁻³`. -/
theorem twistElement_one_eval_three (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (hx : (twistElement v hv 1).1 2 = Ideal.Quotient.mk (pIdeal v hv 2) x) :
    (x : 𝕜[X]).eval ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹) = (v : 𝕜) ^ 4 := by
  have h := eval_root_eq_zero_of_mem_pFiltration v (i := 1) (k := 2) (by norm_num)
    (twistElement_one_two_rep v hv x hx)
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have hv2 : (v : 𝕜) ^ 2 ≠ 1 := val_pow_ne_one v hv two_ne_zero
  have h1 : (v : 𝕜) - (v : 𝕜)⁻¹ ≠ 0 := by
    intro h0
    apply hv2
    field_simp at h0
    linear_combination h0
  rw [eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_habiroPPrime_one, sub_eq_zero] at h
  norm_num at h
  rw [h]
  field_simp
  ring

/-- The inverse eigenvalue: a representative of `ω₋` modulo `P_2` takes the value `v⁻⁴` at
`V₁ = v³ + v⁻³`. -/
theorem twistElement_neg_one_eval_three (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (hx : (twistElement v hv (-1)).1 2 = Ideal.Quotient.mk (pIdeal v hv 2) x) :
    (x : 𝕜[X]).eval ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹) = ((v : 𝕜) ^ 4)⁻¹ := by
  have h := eval_root_eq_zero_of_mem_pFiltration v (i := 1) (k := 2) (by norm_num)
    (twistElement_neg_one_two_rep v hv x hx)
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have hv2 : (v : 𝕜) ^ 2 ≠ 1 := val_pow_ne_one v hv two_ne_zero
  have h1 : (v : 𝕜) - (v : 𝕜)⁻¹ ≠ 0 := by
    intro h0
    apply hv2
    field_simp at h0
    linear_combination h0
  rw [eval_sub, eval_sub, eval_one, eval_mul, eval_C, eval_habiroPPrime_one, sub_eq_zero] at h
  norm_num at h
  rw [h]
  field_simp
  ring

/-- On the three-dimensional representation `ω₋` acts as the inverse of `ω₊`: the values at
`V₁ = v³ + v⁻³` of representatives modulo `P_2` multiply to `1`. -/
theorem twistElement_eval_three_mul (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x y : pSubalgebra v hv)
    (hx : (twistElement v hv 1).1 2 = Ideal.Quotient.mk (pIdeal v hv 2) x)
    (hy : (twistElement v hv (-1)).1 2 = Ideal.Quotient.mk (pIdeal v hv 2) y) :
    (x : 𝕜[X]).eval ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹) *
      (y : 𝕜[X]).eval ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹) = 1 := by
  rw [twistElement_one_eval_three v hv x hx, twistElement_neg_one_eval_three v hv y hy,
    mul_inv_cancel₀ (pow_ne_zero 4 v.ne_zero)]

/-- The twist eigenvalue on the five-dimensional representation: a representative of `ω₊`
modulo `P_3` takes the value `v¹²` at `V₁ = v⁵ + v⁻⁵`. -/
theorem twistElement_one_eval_five (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv)
    (hx : (twistElement v hv 1).1 3 = Ideal.Quotient.mk (pIdeal v hv 3) x) :
    (x : 𝕜[X]).eval ((v : 𝕜) ^ 5 + ((v : 𝕜) ^ 5)⁻¹) = (v : 𝕜) ^ 12 := by
  have h := eval_root_eq_zero_of_mem_pFiltration v (i := 2) (k := 3) (by norm_num)
    (twistElement_one_three_rep v hv x hx)
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have hv2 : (v : 𝕜) ^ 2 ≠ 1 := val_pow_ne_one v hv two_ne_zero
  have hv4 : (v : 𝕜) ^ 4 ≠ 1 := val_pow_ne_one v hv four_ne_zero
  have h1 : (v : 𝕜) - (v : 𝕜)⁻¹ ≠ 0 := by
    intro h0
    apply hv2
    field_simp at h0
    linear_combination h0
  have h2 : (v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹ ≠ 0 := by
    intro h0
    apply hv4
    field_simp at h0
    linear_combination h0
  rw [eval_sub, eval_add, eval_add, eval_one, eval_mul, eval_mul, eval_C, eval_C,
    eval_habiroPPrime_one, eval_habiroPPrime_two, sub_eq_zero] at h
  norm_num at h
  rw [h]
  field_simp
  ring

/-! ### The twist eigenvalue on every odd-dimensional representation, and `ω₊ ω₋ = 1`

For every `i` the series of `ω₊`, evaluated at `V₁ = v^{2i+1} + v^{-2i-1}`, stops after the term
of index `i` and sums to `v^{2i(i+1)}`, the scalar by which the twist acts on the representation
of dimension `2i + 1`; the series of `ω₋` sums to the inverse scalar. An element of `P` that
vanishes at these points for all `i < k` lies in `P_k`, so `ω₊ ω₋ = 1` in every `P/P_k`. -/

/-- The coefficient of `P_n'` in the series of `ω₊` is `v^{n(n+3)/2}`. -/
theorem twistElement_one_coeff (v : 𝕜ˣ) (n : ℕ) :
    (((1 : ℤˣ) : ℤ) : 𝕜) ^ n * (v : 𝕜) ^ (((1 : ℤˣ) : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ)) =
      (v : 𝕜) ^ (n * (n + 3) / 2) := by
  rw [Units.val_one, Int.cast_one, one_pow, one_mul, one_mul, zpow_natCast]

/-- The coefficient of `P_n'` in the series of `ω₋` is `(-1)ⁿ v^{-n(n+3)/2}`. -/
theorem twistElement_neg_one_coeff (v : 𝕜ˣ) (n : ℕ) :
    (((-1 : ℤˣ) : ℤ) : 𝕜) ^ n * (v : 𝕜) ^ (((-1 : ℤˣ) : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ)) =
      (-1) ^ n * ((v : 𝕜) ^ (n * (n + 3) / 2))⁻¹ := by
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, zpow_neg,
    zpow_natCast]

/-- The twist eigenvalue on the representation of dimension `2i + 1`, for every `i`: a
representative of `ω₊` modulo `P_k`, `k > i`, takes the value `v^{2i(i+1)}` at
`V₁ = v^{2i+1} + v^{-2i-1}`. -/
theorem twistElement_one_eval_root (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) {i k : ℕ} (h : i < k)
    (x : pSubalgebra v hv)
    (hx : (twistElement v hv 1).1 k = Ideal.Quotient.mk (pIdeal v hv k) x) :
    (x : 𝕜[X]).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) =
      (v : 𝕜) ^ (2 * i * (i + 1)) := by
  unfold twistElement pCompletionSum at hx
  dsimp only at hx
  rw [eq_comm, Ideal.Quotient.eq] at hx
  have hx' : (x : 𝕜[X]) - ∑ n ∈ Finset.range k, C ((((1 : ℤˣ) : ℤ) : 𝕜) ^ n *
      (v : 𝕜) ^ (((1 : ℤˣ) : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) * habiroPPrime v n ∈
      pFiltration v k := hx
  have h0 := eval_root_eq_zero_of_mem_pFiltration v h hx'
  rw [eval_sub, sub_eq_zero, eval_sum_C_mul_habiroPPrime v _ h] at h0
  rw [h0, ← sum_eval_habiroPPrime_pos v hv i]
  exact Finset.sum_congr rfl fun n _ => by rw [twistElement_one_coeff]

/-- The inverse eigenvalue, for every `i`: a representative of `ω₋` modulo `P_k`, `k > i`,
takes the value `v^{-2i(i+1)}` at `V₁ = v^{2i+1} + v^{-2i-1}`. -/
theorem twistElement_neg_one_eval_root (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) {i k : ℕ} (h : i < k)
    (x : pSubalgebra v hv)
    (hx : (twistElement v hv (-1)).1 k = Ideal.Quotient.mk (pIdeal v hv k) x) :
    (x : 𝕜[X]).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) =
      ((v : 𝕜) ^ (2 * i * (i + 1)))⁻¹ := by
  unfold twistElement pCompletionSum at hx
  dsimp only at hx
  rw [eq_comm, Ideal.Quotient.eq] at hx
  have hx' : (x : 𝕜[X]) - ∑ n ∈ Finset.range k, C ((((-1 : ℤˣ) : ℤ) : 𝕜) ^ n *
      (v : 𝕜) ^ (((-1 : ℤˣ) : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) * habiroPPrime v n ∈
      pFiltration v k := hx
  have h0 := eval_root_eq_zero_of_mem_pFiltration v h hx'
  rw [eval_sub, sub_eq_zero, eval_sum_C_mul_habiroPPrime v _ h] at h0
  rw [h0, ← sum_eval_habiroPPrime_neg v hv i]
  exact Finset.sum_congr rfl fun n _ => by rw [twistElement_neg_one_coeff]

/-- Habiro's twist elements are inverse to each other: `ω₊ ω₋ = 1` in `P̂`. In `P/P_k` the
product of the partial sums, minus `1`, is an element of `P` vanishing at
`V₁ = v^{2i+1} + v^{-2i-1}` for all `i < k` (there the two factors are `v^{2i(i+1)}` and its
inverse), hence an element of `P_k`. -/
theorem twistElement_one_mul_neg_one (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    twistElement v hv 1 * twistElement v hv (-1) = 1 := by
  refine Subtype.ext (funext fun k => ?_)
  show (twistElement v hv 1).1 k * (twistElement v hv (-1)).1 k = 1
  unfold twistElement pCompletionSum
  dsimp only
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (pIdeal v hv k)), Ideal.Quotient.eq]
  refine mem_pFiltration_of_eval_root_eq_zero v hv (Subtype.coe_prop _) k fun i hi => ?_
  rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, eval_sub, eval_mul, eval_one]
  simp only [twistElement_one_coeff, twistElement_neg_one_coeff]
  rw [eval_sum_C_mul_habiroPPrime v _ hi, eval_sum_C_mul_habiroPPrime v _ hi,
    sum_eval_habiroPPrime_pos v hv i, sum_eval_habiroPPrime_neg v hv i,
    mul_inv_cancel₀ (pow_ne_zero _ v.ne_zero), sub_self]

/-- In the other order: `ω₋ ω₊ = 1` in `P̂`. -/
theorem twistElement_neg_one_mul_one (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    twistElement v hv (-1) * twistElement v hv 1 = 1 :=
  (mul_comm (twistElement v hv (-1)) (twistElement v hv 1)).trans
    (twistElement_one_mul_neg_one v hv)

/-- Both twist elements `ω₊` and `ω₋` are units of the ring `P̂`, inverse to each other. -/
theorem isUnit_twistElement (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (s : ℤˣ) :
    IsUnit (twistElement v hv s) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨⟨twistElement v hv 1, twistElement v hv (-1), twistElement_one_mul_neg_one v hv,
      twistElement_neg_one_mul_one v hv⟩, rfl⟩
  · exact ⟨⟨twistElement v hv (-1), twistElement v hv 1, twistElement_neg_one_mul_one v hv,
      twistElement_one_mul_neg_one v hv⟩, rfl⟩

/-! ### The twist elements are not trivial, and the source's setting `ℚ(v)`

The eigenvalue `v⁴` on the three-dimensional representation separates `ω₊` from `1` and from
`ω₋`. Habiro works over `ℚ(v)` with `v` an indeterminate: the indeterminate of `ℚ(v)` is not a
root of unity, so the twist elements over `ℚ(v)` are those of the source, and the tests above
apply to them. -/

/-- The twist element `ω₊` is not the unit of `P̂`: on the three-dimensional representation it
acts by `v⁴ ≠ 1`. -/
theorem twistElement_one_ne_one (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) : twistElement v hv 1 ≠ 1 := by
  intro h
  have hx : (twistElement v hv 1).1 2 = Ideal.Quotient.mk (pIdeal v hv 2) 1 := by
    rw [h]
    rfl
  have h1 := twistElement_one_eval_three v hv 1 hx
  rw [Subalgebra.coe_one, eval_one] at h1
  exact val_pow_ne_one v hv four_ne_zero h1.symm

/-- The two twist elements `ω₊` and `ω₋` are different: on the three-dimensional representation
they act by `v⁴` and by `v⁻⁴`. -/
theorem twistElement_one_ne_neg_one (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    twistElement v hv 1 ≠ twistElement v hv (-1) := by
  intro h
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((twistElement v hv 1).1 2)
  have h1 := twistElement_one_eval_three v hv x hx.symm
  have h2 := twistElement_neg_one_eval_three v hv x (by rw [← h]; exact hx.symm)
  rw [h1] at h2
  have hv0 : (v : 𝕜) ^ 4 ≠ 0 := pow_ne_zero _ v.ne_zero
  refine val_pow_ne_one v hv (n := 8) (by norm_num) ?_
  field_simp at h2
  linear_combination h2

/-- The indeterminate `v` of the field `ℚ(v)` of rational functions, as a unit: the parameter of
the source. -/
def ratFuncV : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The indeterminate of `ℚ(v)` is not a root of unity. -/
theorem not_isOfFinOrder_ratFuncV : ¬IsOfFinOrder ratFuncV := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm, h⟩
  have h' : (RatFunc.X : RatFunc ℚ) ^ m = 1 := by
    simpa [ratFuncV] using congrArg Units.val h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at h'
  have hP := congrArg natDegree (IsFractionRing.injective ℚ[X] (RatFunc ℚ) h')
  simp only [natDegree_X_pow, natDegree_one] at hP
  omega

/-- In the source's setting, over `ℚ(v)`: the twist eigenvalue on the three-dimensional
representation is `v⁴`, the value at `V₁ = v³ + v⁻³` of a representative of `ω₊` modulo `P_2`. -/
theorem twistElement_ratFuncV_eval_three
    (x : pSubalgebra ratFuncV not_isOfFinOrder_ratFuncV)
    (hx : (twistElement ratFuncV not_isOfFinOrder_ratFuncV 1).1 2 =
      Ideal.Quotient.mk (pIdeal ratFuncV not_isOfFinOrder_ratFuncV 2) x) :
    (x : (RatFunc ℚ)[X]).eval (RatFunc.X ^ 3 + (RatFunc.X ^ 3)⁻¹) = RatFunc.X ^ 4 :=
  twistElement_one_eval_three ratFuncV not_isOfFinOrder_ratFuncV x hx

/-- In the source's setting, over `ℚ(v)`: `ω₊ ω₋ = 1` in `P̂`, and `ω₊` is neither `1` nor
`ω₋`. -/
theorem twistElement_ratFuncV :
    twistElement ratFuncV not_isOfFinOrder_ratFuncV 1 *
        twistElement ratFuncV not_isOfFinOrder_ratFuncV (-1) = 1 ∧
      twistElement ratFuncV not_isOfFinOrder_ratFuncV 1 ≠ 1 ∧
      twistElement ratFuncV not_isOfFinOrder_ratFuncV 1 ≠
        twistElement ratFuncV not_isOfFinOrder_ratFuncV (-1) :=
  ⟨twistElement_one_mul_neg_one _ _, twistElement_one_ne_one _ _,
    twistElement_one_ne_neg_one _ _⟩

end QuantumSl2

end

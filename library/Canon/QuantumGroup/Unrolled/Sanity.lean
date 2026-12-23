/-
Tests for the unrolled quantum group of `sl(2)` by generators and relations.
-/
import Canon.QuantumGroup.Unrolled
import Canon.QuantumGroup.UnrolledHopf
import Canon.QuantumGroup.UnrolledHighestWeight
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Canon.Lemmas.QuantumGroup.Unrolled
import Canon.Lemmas.CGP.Scalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for `QuantumGroup.UnrolledSl2` and `QuantumGroup.UnrolledSl2.rootQ`

* The nine defining relations in the form the sources print them, and the rules for moving `K`
  and `H` past `E` and `F`.
* The universal property: five elements of an algebra satisfying the relations are the images
  of the generators under exactly one algebra map.
* Examples: the two-dimensional representation with `E`, `F` the matrix units, `K = diag(q, q⁻¹)`
  and `H = diag(1, -1)`; the one-dimensional representations with `H` acting by any scalar.
* Consequences: `E` and `F` are not zero and do not commute when `q² ≠ 1`; `H` is not a scalar;
  `K` is invertible; the five generators generate the algebra.
* The convention at `q² = 1`: there `E` and `F` commute.
* Size from above: the ordered monomials `F ^ a H ^ b K ^ c (K⁻¹) ^ e E ^ d` span the algebra.
* Size from below: at `q = exp (π i / r)` no power of `E` or `F` vanishes, so the algebra is not
  the restricted quotient by `E ^ r = F ^ r = 0`.
* Symmetries of the relations: the algebra maps with the values of the sources' coproduct and
  antipode exist, and so does the Cartan involution exchanging `E` and `F`.
* The quantum parameter `rootQ r`: its values at `r = 0, 1, 2`, its rectangular form,
  `q ^ r = -1`, and that it is a primitive `2r`-th root of unity.
-/

namespace QuantumGroup

namespace UnrolledSl2

open scoped TensorProduct

/-- `H` commutes with `K` and with `K⁻¹`. -/
theorem H_comm_K (k : Type*) [Field k] (q : kˣ) :
    (H * K : UnrolledSl2 k q) = K * H ∧ (H * Kinv : UnrolledSl2 k q) = Kinv * H :=
  ⟨H_mul_K, H_mul_Kinv⟩

/-- `[H, E] = 2 E` and `[H, F] = -2 F`. -/
theorem H_bracket (k : Type*) [Field k] (q : kˣ) :
    (H * E - E * H : UnrolledSl2 k q) = (2 : k) • E ∧
      (H * F - F * H : UnrolledSl2 k q) = (-2 : k) • F :=
  ⟨H_mul_E_sub, H_mul_F_sub⟩

/-- `K⁻¹` is a two-sided inverse of `K`. -/
theorem K_inverse (k : Type*) [Field k] (q : kˣ) :
    (K * Kinv : UnrolledSl2 k q) = 1 ∧ (Kinv * K : UnrolledSl2 k q) = 1 :=
  ⟨K_mul_Kinv, Kinv_mul_K⟩

/-- `K E K⁻¹ = q² E` and `K F K⁻¹ = q⁻² F`. -/
theorem K_conj (k : Type*) [Field k] (q : kˣ) :
    (K * E * Kinv : UnrolledSl2 k q) = ((q : k) ^ 2) • E ∧
      (K * F * Kinv : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • F :=
  ⟨K_mul_E_mul_Kinv, K_mul_F_mul_Kinv⟩

/-- `[E, F] = (K - K⁻¹) / (q - q⁻¹)`, in the form without division. -/
theorem E_F_bracket (k : Type*) [Field k] (q : kˣ) (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    ((q : k) - (q : k)⁻¹) • (E * F - F * E : UnrolledSl2 k q) = K - Kinv := by
  rw [E_mul_F_sub, smul_smul, mul_inv_cancel₀ hq, one_smul]

/-- `K` is invertible. -/
theorem isUnit_K (k : Type*) [Field k] (q : kˣ) : IsUnit (K : UnrolledSl2 k q) :=
  isUnit_iff_exists.mpr ⟨Kinv, K_mul_Kinv, Kinv_mul_K⟩

/-- `K E = q² E K` and `K F = q⁻² F K`: the weights of `E` and `F`. -/
theorem K_mul_E_F (k : Type*) [Field k] (q : kˣ) :
    (K * E : UnrolledSl2 k q) = ((q : k) ^ 2) • (E * K) ∧
      (K * F : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (F * K) :=
  ⟨K_mul_E, K_mul_F⟩

/-- When `q² = 1` the inverse of `q - q⁻¹` is read as `0`, and `E` and `F` commute. -/
theorem E_mul_F_of_sq_eq_one (k : Type*) [Field k] (q : kˣ) (hq : (q : k) ^ 2 = 1) :
    (E * F : UnrolledSl2 k q) = F * E := by
  have h : (q : k) - (q : k)⁻¹ = 0 :=
    sub_eq_zero.mpr (eq_inv_of_mul_eq_one_left (by rw [← sq]; exact hq))
  rw [E_mul_F, h, inv_zero, zero_smul, add_zero]

/-- The universal property: five elements of an algebra that satisfy the nine relations are the
images of `E`, `F`, `K`, `K⁻¹`, `H` under exactly one algebra map. -/
theorem existsUnique_algHom (k : Type*) [Field k] (q : kˣ) (B : Type*) [Ring B] [Algebra k B]
    (e f κ κ' h : B) (hK : h * κ = κ * h) (hK' : h * κ' = κ' * h)
    (hE : h * e - e * h = (2 : k) • e) (hF : h * f - f * h = (-2 : k) • f)
    (hκ : κ * κ' = 1) (hκ' : κ' * κ = 1)
    (hKE : κ * e * κ' = ((q : k) ^ 2) • e) (hKF : κ * f * κ' = ((q : k)⁻¹ ^ 2) • f)
    (hEF : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ')) :
    ∃! φ : UnrolledSl2 k q →ₐ[k] B,
      φ E = e ∧ φ F = f ∧ φ K = κ ∧ φ Kinv = κ' ∧ φ H = h := by
  refine ⟨lift e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF,
    ⟨lift_E .., lift_F .., lift_K .., lift_Kinv .., lift_H ..⟩, ?_⟩
  rintro ψ ⟨h1, h2, h3, h4, h5⟩
  apply hom_ext
  · rw [h1, lift_E]
  · rw [h2, lift_F]
  · rw [h3, lift_K]
  · rw [h4, lift_Kinv]
  · rw [h5, lift_H]

/-- The five generators generate the algebra. -/
theorem adjoin_generators (k : Type*) [Field k] (q : kˣ) :
    Algebra.adjoin k ({E, F, K, Kinv, H} : Set (UnrolledSl2 k q)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 i =>
    apply Algebra.subset_adjoin
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb

/-- The two-dimensional representation: when `q² ≠ 1` there is an algebra map to the `2 × 2`
matrices sending `E` and `F` to the matrix units, `K` to `diag(q, q⁻¹)`, `K⁻¹` to
`diag(q⁻¹, q)` and `H` to `diag(1, -1)`. -/
theorem exists_algHom_standard (k : Type*) [Field k] (q : kˣ)
    (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    ∃ φ : UnrolledSl2 k q →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      φ E = !![0, 1; 0, 0] ∧ φ F = !![0, 0; 1, 0] ∧ φ K = !![(q : k), 0; 0, (q : k)⁻¹] ∧
        φ Kinv = !![(q : k)⁻¹, 0; 0, (q : k)] ∧ φ H = !![1, 0; 0, -1] := by
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  refine ⟨lift !![0, 1; 0, 0] !![0, 0; 1, 0] !![(q : k), 0; 0, (q : k)⁻¹]
    !![(q : k)⁻¹, 0; 0, (q : k)] !![1, 0; 0, -1] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    lift_E .., lift_F .., lift_K .., lift_Kinv .., lift_H ..⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [one_add_one_eq_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [← one_add_one_eq_two, sub_eq_add_neg]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hq0]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hq0]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two]
  · have h1 : ((q : k) - (q : k)⁻¹)⁻¹ * ((q : k) - (q : k)⁻¹) = 1 := inv_mul_cancel₀ hq
    have h2 : ((q : k) - (q : k)⁻¹)⁻¹ * ((q : k)⁻¹ - (q : k)) = -1 := by
      rw [← neg_sub (q : k) (q : k)⁻¹, mul_neg, h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]

/-- The one-dimensional representations: for every scalar `c` there is an algebra map to `k`
sending `H` to `c`, `K` and `K⁻¹` to `1`, and `E`, `F` to `0`. -/
theorem exists_algHom_character (k : Type*) [Field k] (q : kˣ) (c : k) :
    ∃ χ : UnrolledSl2 k q →ₐ[k] k, χ H = c ∧ χ K = 1 ∧ χ Kinv = 1 ∧ χ E = 0 ∧ χ F = 0 :=
  ⟨lift 0 0 1 1 c (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp), lift_H .., lift_K .., lift_Kinv .., lift_E .., lift_F ..⟩

/-- `E` and `F` are not zero when `q² ≠ 1`. -/
theorem E_ne_zero_and_F_ne_zero (k : Type*) [Field k] (q : kˣ)
    (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    (E : UnrolledSl2 k q) ≠ 0 ∧ (F : UnrolledSl2 k q) ≠ 0 := by
  obtain ⟨φ, hE, hF, -, -, -⟩ := exists_algHom_standard k q hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrFun (congrFun (hE.symm.trans (by rw [h, map_zero])) 0) 1
    simp at h1
  · have h1 := congrFun (congrFun (hF.symm.trans (by rw [h, map_zero])) 1) 0
    simp at h1

/-- `E` and `F` do not commute when `q² ≠ 1`. -/
theorem E_mul_F_ne_F_mul_E (k : Type*) [Field k] (q : kˣ) (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    (E * F : UnrolledSl2 k q) ≠ F * E := by
  obtain ⟨φ, hE, hF, -, -, -⟩ := exists_algHom_standard k q hq
  intro h
  have h1 := congrArg φ h
  rw [map_mul, map_mul, hE, hF] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2

/-- `H` is not a scalar: it takes every value under some one-dimensional representation. -/
theorem H_ne_algebraMap (k : Type*) [Field k] (q : kˣ) (a : k) :
    (H : UnrolledSl2 k q) ≠ algebraMap k _ a := by
  obtain ⟨χ, hH, -⟩ := exists_algHom_character k q (a + 1)
  intro h
  have h1 := congrArg χ h
  rw [hH, AlgHom.commutes] at h1
  simp at h1

/-- The ordered monomials `F ^ a H ^ b K ^ c (K⁻¹) ^ e E ^ d` span the unrolled quantum group:
the relations allow to bring every product of generators into this form. -/
theorem span_monomials_eq_top (k : Type*) [Field k] (q : kˣ) :
    Submodule.span k (Set.range fun n : ℕ × ℕ × ℕ × ℕ × ℕ =>
      (F ^ n.1 * H ^ n.2.1 * K ^ n.2.2.1 * Kinv ^ n.2.2.2.1 * E ^ n.2.2.2.2 :
        UnrolledSl2 k q)) = ⊤ := by
  set T : Submodule k (UnrolledSl2 k q) := Submodule.span k (Set.range fun n : ℕ × ℕ × ℕ × ℕ × ℕ =>
      (F ^ n.1 * H ^ n.2.1 * K ^ n.2.2.1 * Kinv ^ n.2.2.2.1 * E ^ n.2.2.2.2 :
        UnrolledSl2 k q)) with hT
  -- the monomials, bracketed from the right
  have hmem : ∀ a b c e d : ℕ,
      (F ^ a * (H ^ b * (K ^ c * (Kinv ^ e * E ^ d))) : UnrolledSl2 k q) ∈ T := by
    intro a b c e d
    have h1 : (F ^ a * H ^ b * K ^ c * Kinv ^ e * E ^ d : UnrolledSl2 k q) ∈ T :=
      Submodule.subset_span ⟨(a, b, c, e, d), rfl⟩
    simpa only [mul_assoc] using h1
  -- commutation rules
  have hEK : (E * K : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (K * E) := by
    rw [K_mul_E, smul_smul, inv_sq_mul_sq, one_smul]
  have hKinvF : (Kinv * F : UnrolledSl2 k q) = ((q : k) ^ 2) • (F * Kinv) := by
    rw [F_mul_Kinv, smul_smul, mul_comm, inv_sq_mul_sq, one_smul]
  have hEdK : ∀ d : ℕ, (E ^ d * K : UnrolledSl2 k q) = (((q : k)⁻¹ ^ 2) ^ d) • (K * E ^ d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, mul_assoc, hEK, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, pow_succ' ((q : k)⁻¹ ^ 2) d]
  have hEdKinv : ∀ d : ℕ,
      (E ^ d * Kinv : UnrolledSl2 k q) = (((q : k) ^ 2) ^ d) • (Kinv * E ^ d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, mul_assoc, E_mul_Kinv, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
        smul_smul, mul_assoc, pow_succ' ((q : k) ^ 2) d]
  have hEdH : ∀ d : ℕ,
      (E ^ d * H : UnrolledSl2 k q) = H * E ^ d - ((2 : k) * d) • E ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : (E * H : UnrolledSl2 k q) = H * E - (2 : k) • E := by
        rw [H_mul_E]
        abel
      rw [pow_succ, mul_assoc, h1, mul_sub, ← mul_assoc, ih, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_assoc]
      push_cast
      rw [mul_add, add_smul, mul_one]
      abel
  have hEdF : ∀ d : ℕ, ∃ x y : k, (E ^ (d + 1) * F : UnrolledSl2 k q) =
      F * E ^ (d + 1) + x • (K * E ^ d) + y • (Kinv * E ^ d) := by
    intro d
    induction d with
    | zero =>
      refine ⟨((q : k) - (q : k)⁻¹)⁻¹, -((q : k) - (q : k)⁻¹)⁻¹, ?_⟩
      rw [zero_add, pow_one, pow_zero, mul_one, mul_one, E_mul_F, smul_sub, neg_smul]
      abel
    | succ d ih =>
      obtain ⟨x, y, e⟩ := ih
      refine ⟨((q : k) - (q : k)⁻¹)⁻¹ + x * (q : k)⁻¹ ^ 2,
        -((q : k) - (q : k)⁻¹)⁻¹ + y * (q : k) ^ 2, ?_⟩
      rw [pow_succ' E (d + 1), mul_assoc, e, mul_add, mul_add, ← mul_assoc, E_mul_F, add_mul,
        mul_smul_comm, mul_smul_comm, ← mul_assoc E K, hEK, ← mul_assoc E Kinv, E_mul_Kinv,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, sub_mul,
        mul_assoc F, ← pow_succ' E (d + 1), mul_assoc K, mul_assoc Kinv, ← pow_succ' E d,
        add_smul, add_smul, smul_sub, neg_smul]
      abel
  have hKcF : ∀ c : ℕ, (K ^ c * F : UnrolledSl2 k q) = (((q : k)⁻¹ ^ 2) ^ c) • (F * K ^ c) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ, mul_assoc, K_mul_F, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, pow_succ' ((q : k)⁻¹ ^ 2) c]
  have hKinveF : ∀ e : ℕ,
      (Kinv ^ e * F : UnrolledSl2 k q) = (((q : k) ^ 2) ^ e) • (F * Kinv ^ e) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, mul_assoc, hKinvF, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, pow_succ' ((q : k) ^ 2) e]
  have hcHK : Commute (H : UnrolledSl2 k q) K := H_mul_K
  have hcHKinv : Commute (H : UnrolledSl2 k q) Kinv := H_mul_Kinv
  have hcKKinv : Commute (K : UnrolledSl2 k q) Kinv := by
    change K * Kinv = Kinv * K
    rw [K_mul_Kinv, Kinv_mul_K]
  -- moving `F` to the left of a power of `H`
  have hHbF : ∀ (b b' a : ℕ) (Y : UnrolledSl2 k q),
      (∀ n : ℕ, F ^ (a + 1) * (H ^ n * Y) ∈ T) → F ^ a * (H ^ b * (F * (H ^ b' * Y))) ∈ T := by
    intro b
    induction b with
    | zero =>
      intro b' a Y hY
      rw [pow_zero, one_mul, ← mul_assoc, ← pow_succ]
      exact hY b'
    | succ b ih =>
      intro b' a Y hY
      have h1 : (H ^ (b + 1) * (F * (H ^ b' * Y)) : UnrolledSl2 k q) =
          H ^ b * (F * (H ^ (b' + 1) * Y)) + (-2 : k) • (H ^ b * (F * (H ^ b' * Y))) := by
        rw [pow_succ, mul_assoc, ← mul_assoc H F, H_mul_F, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, mul_assoc F H, ← mul_assoc H (H ^ b') Y, ← pow_succ']
      rw [h1, mul_add, mul_smul_comm]
      exact T.add_mem (ih (b' + 1) a Y hY) (T.smul_mem _ (ih b' a Y hY))
  -- `T` is stable under right multiplication by the generators
  have hgen : ∀ i : Fin 5, ∀ t ∈ T, t * (mk (FreeAlgebra.ι k i) : UnrolledSl2 k q) ∈ T := by
    intro i t ht
    induction ht using Submodule.span_induction with
    | zero =>
      rw [zero_mul]
      exact T.zero_mem
    | add x y _ _ hx hy =>
      rw [add_mul]
      exact T.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_mul_assoc]
      exact T.smul_mem c hx
    | mem x hx =>
      obtain ⟨⟨a, b, c, e, d⟩, rfl⟩ := hx
      simp only [mul_assoc]
      fin_cases i
      · -- `E`
        change F ^ a * (H ^ b * (K ^ c * (Kinv ^ e * (E ^ d * E)))) ∈ T
        rw [← pow_succ]
        exact hmem a b c e (d + 1)
      · -- `F`
        change F ^ a * (H ^ b * (K ^ c * (Kinv ^ e * (E ^ d * F)))) ∈ T
        have hmain : F ^ a * (H ^ b * (K ^ c * (Kinv ^ e * (F * E ^ d)))) ∈ T := by
          rw [← mul_assoc (Kinv ^ e) F, hKinveF, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
            mul_smul_comm, mul_assoc F, ← mul_assoc (K ^ c) F, hKcF, smul_mul_assoc, mul_smul_comm,
            mul_smul_comm, mul_assoc F]
          refine T.smul_mem _ (T.smul_mem _ ?_)
          have h2 := hHbF b 0 a (K ^ c * (Kinv ^ e * E ^ d)) fun n => hmem (a + 1) n c e d
          rwa [pow_zero, one_mul] at h2
        cases d with
        | zero =>
          rw [pow_zero, one_mul]
          rw [pow_zero, mul_one] at hmain
          exact hmain
        | succ d =>
          obtain ⟨x, y, hxy⟩ := hEdF d
          rw [hxy, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
            mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
            mul_smul_comm, mul_smul_comm, mul_smul_comm]
          refine T.add_mem (T.add_mem hmain (T.smul_mem _ ?_)) (T.smul_mem _ ?_)
          · rw [← mul_assoc (Kinv ^ e) K, ← (hcKKinv.pow_right e).eq, mul_assoc K,
              ← mul_assoc (K ^ c) K, ← pow_succ]
            exact hmem a b (c + 1) e d
          · rw [← mul_assoc (Kinv ^ e) Kinv, ← pow_succ]
            exact hmem a b c (e + 1) d
      · -- `K`
        change F ^ a * (H ^ b * (K ^ c * (Kinv ^ e * (E ^ d * K)))) ∈ T
        rw [hEdK, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
          ← mul_assoc (Kinv ^ e) K, ← (hcKKinv.pow_right e).eq, mul_assoc K,
          ← mul_assoc (K ^ c) K, ← pow_succ]
        exact T.smul_mem _ (hmem a b (c + 1) e d)
      · -- `K⁻¹`
        change F ^ a * (H ^ b * (K ^ c * (Kinv ^ e * (E ^ d * Kinv)))) ∈ T
        rw [hEdKinv, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
          ← mul_assoc (Kinv ^ e) Kinv, ← pow_succ]
        exact T.smul_mem _ (hmem a b c (e + 1) d)
      · -- `H`
        change F ^ a * (H ^ b * (K ^ c * (Kinv ^ e * (E ^ d * H)))) ∈ T
        rw [hEdH, mul_sub, mul_sub, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
          mul_smul_comm, ← mul_assoc (Kinv ^ e) H, ← (hcHKinv.pow_right e).eq, mul_assoc H,
          ← mul_assoc (K ^ c) H, ← (hcHK.pow_right c).eq, mul_assoc H, ← mul_assoc (H ^ b) H,
          ← pow_succ]
        exact T.sub_mem (hmem a (b + 1) c e d) (T.smul_mem _ (hmem a b c e d))
  -- hence under right multiplication by everything
  have hall : ∀ (x : FreeAlgebra k (Fin 5)), ∀ t ∈ T, t * (mk x : UnrolledSl2 k q) ∈ T := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      intro t ht
      rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
      exact T.smul_mem c ht
    | grade1 i => exact hgen i
    | mul x y hx hy =>
      intro t ht
      rw [map_mul, ← mul_assoc]
      exact hy _ (hx t ht)
    | add x y hx hy =>
      intro t ht
      rw [map_add, mul_add]
      exact T.add_mem (hx t ht) (hy t ht)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := mk_surjective x
  have h1 : (1 : UnrolledSl2 k q) ∈ T := by
    have h2 := hmem 0 0 0 0 0
    simpa using h2
  simpa using hall y 1 h1

/-- The relations are compatible with the coproduct of the sources: there is an algebra map `Δ`
to the tensor square with `Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K = K ⊗ K`,
`Δ K⁻¹ = K⁻¹ ⊗ K⁻¹` and `Δ H = H ⊗ 1 + 1 ⊗ H`. -/
theorem exists_algHom_comul (k : Type*) [Field k] (q : kˣ) :
    ∃ Δ : UnrolledSl2 k q →ₐ[k] UnrolledSl2 k q ⊗[k] UnrolledSl2 k q,
      Δ E = 1 ⊗ₜ E + E ⊗ₜ K ∧ Δ F = Kinv ⊗ₜ F + F ⊗ₜ 1 ∧ Δ K = K ⊗ₜ K ∧
        Δ Kinv = Kinv ⊗ₜ Kinv ∧ Δ H = H ⊗ₜ 1 + 1 ⊗ₜ H :=
  ⟨comulAlgHom, comulAlgHom_E, comulAlgHom_F, comulAlgHom_K, comulAlgHom_Kinv, comulAlgHom_H⟩

/-- The unrolled quantum group is a Hopf algebra, in the sense of Mathlib's `HopfAlgebra`, whose
coproduct, counit and antipode take the values of the sources on the generators:
`Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ H = H ⊗ 1 + 1 ⊗ H`, `Δ K = K ⊗ K`;
`ε E = ε F = ε H = 0`, `ε K = 1`; `S E = -E K⁻¹`, `S F = -K F`, `S H = -H`, `S K = K⁻¹`.
Coassociativity, the counit laws and the antipode laws are part of that structure. -/
theorem hopfAlgebra_generators (k : Type*) [Field k] (q : kˣ) :
    (Coalgebra.comul (R := k) (E : UnrolledSl2 k q) = 1 ⊗ₜ E + E ⊗ₜ K ∧
      Coalgebra.comul (R := k) (F : UnrolledSl2 k q) = Kinv ⊗ₜ F + F ⊗ₜ 1 ∧
      Coalgebra.comul (R := k) (H : UnrolledSl2 k q) = H ⊗ₜ 1 + 1 ⊗ₜ H ∧
      Coalgebra.comul (R := k) (K : UnrolledSl2 k q) = K ⊗ₜ K) ∧
    (Coalgebra.counit (R := k) (E : UnrolledSl2 k q) = 0 ∧
      Coalgebra.counit (R := k) (F : UnrolledSl2 k q) = 0 ∧
      Coalgebra.counit (R := k) (H : UnrolledSl2 k q) = 0 ∧
      Coalgebra.counit (R := k) (K : UnrolledSl2 k q) = 1) ∧
    HopfAlgebra.antipode k (E : UnrolledSl2 k q) = -(E * Kinv) ∧
      HopfAlgebra.antipode k (F : UnrolledSl2 k q) = -(K * F) ∧
      HopfAlgebra.antipode k (H : UnrolledSl2 k q) = -H ∧
      HopfAlgebra.antipode k (K : UnrolledSl2 k q) = Kinv :=
  ⟨⟨comulAlgHom_E, comulAlgHom_F, comulAlgHom_H, comulAlgHom_K⟩,
    ⟨counitAlgHom_E, counitAlgHom_F, counitAlgHom_H, counitAlgHom_K⟩,
    congrArg MulOpposite.unop antipodeAlgHom_E, congrArg MulOpposite.unop antipodeAlgHom_F,
    congrArg MulOpposite.unop antipodeAlgHom_H, congrArg MulOpposite.unop antipodeAlgHom_K⟩

/-- The relations are compatible with the antipode of the sources: there is an algebra map `S`
to the opposite algebra with `S E = -E K⁻¹`, `S F = -K F`, `S K = K⁻¹`, `S K⁻¹ = K` and
`S H = -H`. -/
theorem exists_algHom_antipode (k : Type*) [Field k] (q : kˣ) :
    ∃ S : UnrolledSl2 k q →ₐ[k] (UnrolledSl2 k q)ᵐᵒᵖ,
      S E = MulOpposite.op (-(E * Kinv)) ∧ S F = MulOpposite.op (-(K * F)) ∧
        S K = MulOpposite.op Kinv ∧ S Kinv = MulOpposite.op K ∧ S H = MulOpposite.op (-H) :=
  ⟨antipodeAlgHom, antipodeAlgHom_E, antipodeAlgHom_F, antipodeAlgHom_K, antipodeAlgHom_Kinv,
    antipodeAlgHom_H⟩

/-- The Cartan involution: there is an algebra map exchanging `E` with `F` and `K` with `K⁻¹`
and sending `H` to `-H`. -/
theorem exists_algHom_cartan (k : Type*) [Field k] (q : kˣ) :
    ∃ ω : UnrolledSl2 k q →ₐ[k] UnrolledSl2 k q,
      ω E = F ∧ ω F = E ∧ ω K = Kinv ∧ ω Kinv = K ∧ ω H = -H := by
  have hFK : (F * K : UnrolledSl2 k q) = ((q : k) ^ 2) • (K * F) := by
    rw [K_mul_F, smul_smul, mul_comm, inv_sq_mul_sq, one_smul]
  have hEK : (E * K : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (K * E) := by
    rw [K_mul_E, smul_smul, inv_sq_mul_sq, one_smul]
  refine ⟨lift F E Kinv K (-H) ?_ ?_ ?_ ?_ Kinv_mul_K K_mul_Kinv ?_ ?_ ?_, lift_E .., lift_F ..,
    lift_K .., lift_Kinv .., lift_H ..⟩
  · rw [neg_mul, mul_neg, H_mul_Kinv]
  · rw [neg_mul, mul_neg, H_mul_K]
  · rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, H_mul_F_sub, neg_smul,
      neg_neg]
  · rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, H_mul_E_sub, neg_smul]
  · rw [mul_assoc, hFK, mul_smul_comm, ← mul_assoc, Kinv_mul_K, one_mul]
  · rw [mul_assoc, hEK, mul_smul_comm, ← mul_assoc, Kinv_mul_K, one_mul]
  · rw [← neg_sub, E_mul_F_sub, ← smul_neg, neg_sub]

/-! ### The quantum parameter -/

/-- Outside the range of the sources, at `r = 0`, the parameter is `1`. -/
theorem rootQ_zero : rootQ 0 = 1 := by
  ext
  simp [rootQ, CGP.qPow]

/-- At `r = 1` the parameter is `-1`. -/
theorem rootQ_one : (rootQ 1 : ℂ) = -1 := by
  simp [rootQ, CGP.qPow, Complex.exp_pi_mul_I]

/-- At `r = 2` the parameter is the imaginary unit. -/
theorem rootQ_two : (rootQ 2 : ℂ) = Complex.I := by
  have h : (Real.pi : ℂ) * Complex.I * 1 / ((2 : ℕ) : ℂ) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [val_rootQ, CGP.qPow, h, Complex.exp_mul_I]
  simp

/-- The parameter in rectangular form: `q = cos (π / r) + i sin (π / r)`. -/
theorem rootQ_eq_cos_add_sin (r : ℕ) :
    (rootQ r : ℂ) = Real.cos (Real.pi / r) + Real.sin (Real.pi / r) * Complex.I := by
  have h : (Real.pi : ℂ) * Complex.I * 1 / (r : ℂ) = ((Real.pi / r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [val_rootQ, CGP.qPow, h, Complex.exp_mul_I]
  push_cast
  ring

/-- `q ^ r = -1` for `r ≥ 1`. -/
theorem rootQ_pow_self {r : ℕ} (hr : r ≠ 0) : rootQ r ^ r = -1 := by
  ext
  rw [Units.val_pow_eq_pow_val, val_rootQ_pow, CGP.qPow_cast_self hr]
  simp

/-- The notation `q ^ x = exp (π i x / r)` of the sources, at an integer `x = n`, is the `n`-th
power of the parameter `q`. -/
theorem rootQ_zpow (r : ℕ) (n : ℤ) : ((rootQ r ^ n : ℂˣ) : ℂ) = CGP.qPow r n :=
  val_rootQ_zpow r n

/-- The difference `q - q⁻¹`, the denominator of the relation between `E` and `F`, is
`{1} = 2 i sin (π / r)`. -/
theorem rootQ_sub_inv (r : ℕ) :
    (rootQ r : ℂ) - (((rootQ r)⁻¹ : ℂˣ) : ℂ) = 2 * Complex.I * Real.sin (Real.pi / r) := by
  have h : (Real.pi : ℂ) * Complex.I * 1 / (r : ℂ) = ((Real.pi / r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h' : (Real.pi : ℂ) * Complex.I * -1 / (r : ℂ) = (-(Real.pi / r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [val_rootQ, val_rootQ_inv, CGP.qPow, CGP.qPow, h, h', Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- For `r ≥ 1` the parameter is a primitive `2r`-th root of unity. -/
theorem isPrimitiveRoot_rootQ {r : ℕ} (hr : r ≠ 0) : IsPrimitiveRoot (rootQ r : ℂ) (2 * r) := by
  have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
  have e : (rootQ r : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ)) := by
    rw [val_rootQ_eq_exp]
    congr 1
    have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    push_cast
    field_simp
  rw [e]
  exact h

/-- For `r ≥ 2` the square of the parameter is not `1`, so that `q - q⁻¹` is invertible. -/
theorem rootQ_sq_ne_one {r : ℕ} (hr : 2 ≤ r) : (rootQ r : ℂ) ^ 2 ≠ 1 := by
  intro h
  have h1 := (isPrimitiveRoot_rootQ (r := r) (by omega)).dvd_of_pow_eq_one 2 h
  have h2 := Nat.le_of_dvd (by norm_num) h1
  omega

/-- At the root of unity `q = exp (π i / r)`, for every complex `α`, the unrolled quantum group
acts on `ℂ ^ r` with basis `v_0, …, v_(r-1)` so that `H v_j = (α + r - 1 - 2 j) v_j`,
`K v_j = q ^ (α + r - 1 - 2 j) v_j`, `F v_j = v_(j+1)`, `E v_0 = 0` and `E ^ r = F ^ r = 0`:
the module `V_α` of the sources, of highest weight `α + r - 1`. -/
theorem exists_algHom_highestWeight (r : ℕ) (α : ℂ) :
    ∃ ρ : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] Module.End ℂ (Fin r → ℂ),
      (∀ j : Fin r, ρ H (Pi.single j 1) = (α + r - 1 - 2 * (j : ℕ)) • Pi.single j 1) ∧
      (∀ j : Fin r,
        ρ K (Pi.single j 1) = CGP.qPow r (α + r - 1 - 2 * (j : ℕ)) • Pi.single j 1) ∧
      (∀ (j : ℕ) (hj : j + 1 < r),
        ρ F (Pi.single ⟨j, Nat.lt_of_succ_lt hj⟩ 1) = Pi.single ⟨j + 1, hj⟩ 1) ∧
      (∀ hr : 0 < r, ρ E (Pi.single ⟨0, hr⟩ 1) = 0) ∧ ρ E ^ r = 0 ∧ ρ F ^ r = 0 := by
  have h : hwCoeff r (α + r - 1) r = 0 := hwCoeff_cast_self r _
  have hw := isWeightModule_highestWeightRep h le_rfl
  exact ⟨(highestWeightRep r r (α + r - 1) h).ρ, fun j => highestWeightRep_H_single h j,
    fun j => highestWeightRep_K_single h j, fun j hj => highestWeightRep_F_single h hj,
    fun hr => highestWeightRep_E_single_zero h hr, hw.2.2.1, hw.2.2.2⟩

/-- At the root of unity `q = exp (π i / r)` no power of `E` and no power of `F` vanishes: the
relations `E ^ r = F ^ r = 0` of the restricted quotient do not hold in the unrolled quantum
group itself. -/
theorem E_pow_ne_zero_and_F_pow_ne_zero (r n : ℕ) :
    (E ^ n : UnrolledSl2 ℂ (rootQ r)) ≠ 0 ∧ (F ^ n : UnrolledSl2 ℂ (rootQ r)) ≠ 0 := by
  have hF : ∀ n : ℕ, (F ^ n : UnrolledSl2 ℂ (rootQ r)) ≠ 0 := by
    intro n h0
    have h1 := highestWeightRep_F_pow_single_zero (r := r) (hwCoeff_natCast_succ r n)
      (j := n) (Nat.lt_succ_self n)
    rw [← map_pow, h0, map_zero, LinearMap.zero_apply] at h1
    have h2 := congrFun h1 ⟨n, Nat.lt_succ_self n⟩
    rw [Pi.single_eq_same] at h2
    exact zero_ne_one h2
  obtain ⟨ω, hωE, -⟩ := exists_algHom_cartan ℂ (rootQ r)
  refine ⟨fun h0 => hF n ?_, hF n⟩
  rw [← hωE, ← map_pow, h0, map_zero]

end UnrolledSl2

end QuantumGroup

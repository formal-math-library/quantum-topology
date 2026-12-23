import Canon.Skein.WeylOrdering.QCommuting
import Canon.Skein.QuantumTorus
import Canon.Lemmas.Skein.WeylOrdering
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.QuantumTorusLattice
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Algebra.Rat

/-!
# Tests for the Weyl quantum ordering of elements that commute up to powers of a unit

The Weyl quantum ordering is computed for at most three elements, it is shown not to change when
the elements are permuted together with their exponents, and it is evaluated on two examples: a
pair of rational `2 × 2` matrices `Y`, `X` with `Y * X = 2 ^ 2 • (X * Y)`, and the generators of
a quantum torus, whose Weyl quantum ordering is the generator of the sum of their lattice
vectors. Two matrix units that do not commute up to a scalar have no exponents, symmetric
exponents are not admitted, and for `ω ^ 2 = 1` two arrays of exponents for the same elements
can give different orderings.
-/

namespace Skein.WeylQuantumOrderingSanity

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {ω : Rˣ} {k : ℕ}

/-! ### The link with `Skein.weylOrdering`, and few elements -/

/-- The Weyl quantum ordering of elements that commute up to powers of `ω` is
`Skein.weylOrdering` of their exponents and the elements. -/
theorem weylQuantumOrdering_eq_weylOrdering (a : Fin k → Fin k → ℤ) (Y : Fin k → A)
    (h : IsQCommuting ω a Y) : weylQuantumOrdering ω a Y h = weylOrdering ω a Y :=
  rfl

/-- The exponent of an element with itself vanishes. -/
theorem exponent_self (a : Fin k → Fin k → ℤ) (Y : Fin k → A) (h : IsQCommuting ω a Y)
    (i : Fin k) : a i i = 0 := by
  have h1 := h.1 i i
  omega

/-- The Weyl quantum ordering of no element is `1`. -/
theorem weylQuantumOrdering_zero (a : Fin 0 → Fin 0 → ℤ) (Y : Fin 0 → A)
    (h : IsQCommuting ω a Y) : weylQuantumOrdering ω a Y h = 1 := by
  simp [weylQuantumOrdering, weylOrdering]

/-- The Weyl quantum ordering of one element is that element. -/
theorem weylQuantumOrdering_one (a : Fin 1 → Fin 1 → ℤ) (Y : Fin 1 → A)
    (h : IsQCommuting ω a Y) : weylQuantumOrdering ω a Y h = Y 0 := by
  simp [weylQuantumOrdering, weylOrdering]

/-- The Weyl quantum ordering of two elements `Y 0`, `Y 1` with
`Y 0 * Y 1 = ω ^ (2 * a 0 1) • (Y 1 * Y 0)` is `ω ^ (-a 0 1) • (Y 0 * Y 1)`. -/
theorem weylQuantumOrdering_two (a : Fin 2 → Fin 2 → ℤ) (Y : Fin 2 → A)
    (h : IsQCommuting ω a Y) :
    weylQuantumOrdering ω a Y h = ((ω ^ (-a 0 1) : Rˣ) : R) • (Y 0 * Y 1) := by
  have hs : ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, a i j = a 0 1 := by
    rw [sum_Ioi_eq_pairSum]
    simp [List.finRange_succ, pairSum_cons, pairSum_nil]
  simp [weylQuantumOrdering, weylOrdering, hs]

/-- The Weyl quantum ordering of two elements, written with the product in the other order: it
is `ω ^ a 0 1 • (Y 1 * Y 0)`. -/
theorem weylQuantumOrdering_two_comm (a : Fin 2 → Fin 2 → ℤ) (Y : Fin 2 → A)
    (h : IsQCommuting ω a Y) :
    weylQuantumOrdering ω a Y h = ((ω ^ a 0 1 : Rˣ) : R) • (Y 1 * Y 0) := by
  rw [weylQuantumOrdering_two, h.2 0 1, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The Weyl quantum ordering of three elements: the exponents of the three pairs `0 < 1`,
`0 < 2`, `1 < 2` are subtracted. -/
theorem weylQuantumOrdering_three (a : Fin 3 → Fin 3 → ℤ) (Y : Fin 3 → A)
    (h : IsQCommuting ω a Y) :
    weylQuantumOrdering ω a Y h =
      ((ω ^ (-(a 0 1 + a 0 2 + a 1 2)) : Rˣ) : R) • (Y 0 * Y 1 * Y 2) := by
  have hs : ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, a i j = a 0 1 + a 0 2 + a 1 2 := by
    rw [sum_Ioi_eq_pairSum]
    simp [List.finRange_succ, pairSum_cons, pairSum_nil, add_assoc]
  simp [weylQuantumOrdering, weylOrdering, hs, mul_assoc]

/-- Elements that commute, with all exponents `0`: their Weyl quantum ordering is their
product. -/
theorem weylQuantumOrdering_of_commute (Y : Fin k → A) (hY : ∀ i j, Y i * Y j = Y j * Y i) :
    ∃ h : IsQCommuting ω (fun _ _ => 0) Y,
      weylQuantumOrdering ω (fun _ _ => 0) Y h = (List.ofFn Y).prod := by
  refine ⟨⟨fun _ _ => by simp, fun i j => by simpa using hY i j⟩, ?_⟩
  simp [weylQuantumOrdering, weylOrdering]

/-! ### Permutations of the elements -/

/-- Permuted elements, with the exponents permuted in the same way, commute up to powers of
`ω` again. -/
theorem isQCommuting_perm (a : Fin k → Fin k → ℤ) (Y : Fin k → A) (h : IsQCommuting ω a Y)
    (π : Equiv.Perm (Fin k)) : IsQCommuting ω (fun i j => a (π i) (π j)) (Y ∘ π) :=
  ⟨fun i j => h.1 (π i) (π j), fun i j => h.2 (π i) (π j)⟩

/-- The Weyl quantum ordering does not change when the elements are permuted, the exponents
being permuted with them. -/
theorem weylQuantumOrdering_perm (a : Fin k → Fin k → ℤ) (Y : Fin k → A)
    (h : IsQCommuting ω a Y) (π : Equiv.Perm (Fin k)) :
    weylQuantumOrdering ω (fun i j => a (π i) (π j)) (Y ∘ π) (isQCommuting_perm a Y h π) =
      weylQuantumOrdering ω a Y h :=
  weylOrdering_perm ω a Y h.1 h.2 π

/-- For two elements: the rescaled product of `Y 1`, `Y 0`, in this order, is the Weyl quantum
ordering of `Y 0`, `Y 1`. -/
theorem weylQuantumOrdering_swap (a : Fin 2 → Fin 2 → ℤ) (Y : Fin 2 → A)
    (h : IsQCommuting ω a Y) :
    ((ω ^ (-a 1 0) : Rˣ) : R) • (Y 1 * Y 0) = weylQuantumOrdering ω a Y h := by
  rw [weylQuantumOrdering_two_comm, h.1 0 1, neg_neg]

/-! ### Two matrices that commute up to a scalar -/

/-- The unit `2` of the rational numbers. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

/-- The elementary matrix with entry `1` in the first row and the second column. -/
def matY : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The diagonal matrix with entries `1` and `4`. -/
def matX : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 4]

/-- The plain products of the two matrices in the two orders differ. -/
theorem matY_mul_matX_ne : matY * matX ≠ matX * matY := by
  intro h
  have h1 := congrFun (congrFun h 0) 1
  norm_num [matY, matX, Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The matrices `Y`, `X` commute up to powers of the unit `2`, with the exponent `1`:
`Y * X = 2 ^ (2 * 1) • (X * Y)`. -/
theorem isQCommuting_mat : IsQCommuting two ![![0, 1], ![-1, 0]] ![matY, matX] := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [matY, matX, two, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg]

/-- The Weyl quantum ordering of `Y`, `X` is `2 • Y`: half of the product `Y * X` and twice the
product `X * Y`. -/
theorem weylQuantumOrdering_mat :
    weylQuantumOrdering two ![![0, 1], ![-1, 0]] ![matY, matX] isQCommuting_mat =
      (2 : ℚ) • matY := by
  rw [weylQuantumOrdering_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matY, matX, two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The hypothesis and the value in one statement: the matrices `Y`, `X` commute up to powers of
the unit `2` with the exponents `1` and `-1`, and then their Weyl quantum ordering is `2 • Y`. -/
theorem exists_weylQuantumOrdering_mat :
    ∃ h : IsQCommuting two ![![0, 1], ![-1, 0]] ![matY, matX],
      weylQuantumOrdering two ![![0, 1], ![-1, 0]] ![matY, matX] h = (2 : ℚ) • matY :=
  ⟨isQCommuting_mat, weylQuantumOrdering_mat⟩

/-- The Weyl quantum ordering of `X`, `Y`, the same matrices in the other order, is `2 • Y` as
well. -/
theorem weylQuantumOrdering_mat_swap :
    weylQuantumOrdering two (fun i j => (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → ℤ)
        (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)) (![matY, matX] ∘ Equiv.swap 0 1)
        (isQCommuting_perm _ _ isQCommuting_mat (Equiv.swap 0 1)) = (2 : ℚ) • matY :=
  (weylQuantumOrdering_perm _ _ isQCommuting_mat (Equiv.swap 0 1)).trans weylQuantumOrdering_mat

/-- The Weyl quantum ordering of `Y`, `X` is neither of the two plain products. -/
theorem weylQuantumOrdering_mat_ne :
    weylQuantumOrdering two ![![0, 1], ![-1, 0]] ![matY, matX] isQCommuting_mat ≠ matY * matX ∧
      weylQuantumOrdering two ![![0, 1], ![-1, 0]] ![matY, matX] isQCommuting_mat ≠
        matX * matY := by
  rw [weylQuantumOrdering_mat]
  constructor <;> intro h <;> have h1 := congrFun (congrFun h 0) 1 <;>
    norm_num [matY, matX, Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The exponent of the matrices `Y`, `X` over the unit `2` is forced: it is `1`. -/
theorem exponent_eq_one_of_isQCommuting_mat (a : Fin 2 → Fin 2 → ℤ)
    (h : IsQCommuting two a ![matY, matX]) : a 0 1 = 1 := by
  have h1 := h.2 0 1
  have h2 := congrFun (congrFun h1 0) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, matY, matX, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, smul_eq_mul] at h2
  norm_num at h2
  have h3 : ((two : ℚˣ) : ℚ) = 2 := rfl
  rw [h3] at h2
  have h4 : (2 : ℚ) ^ (2 * a 0 1) = (2 : ℚ) ^ (2 : ℤ) := by
    rw [← h2]; norm_num
  have h5 := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) h4
  omega

/-- The exponents `1`, `1` of the two pairs, which are not antisymmetric, are not admitted for
the matrices `Y`, `X`. -/
theorem not_isQCommuting_mat_symm :
    ¬ IsQCommuting two ![![0, 1], ![1, 0]] ![matY, matX] := by
  intro h
  have h1 := h.1 0 1
  simp at h1

/-! ### Elements that do not commute up to a scalar -/

/-- The matrix units `E₁₂` and `E₂₁`, whose products in the two orders are the two different
diagonal matrix units, commute up to powers of no unit, whatever the exponents. -/
theorem not_isQCommuting_matrixUnits (ω : ℚˣ) (a : Fin 2 → Fin 2 → ℤ) :
    ¬ IsQCommuting ω a ![(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ), !![0, 0; 1, 0]] := by
  intro h
  have h1 := h.2 0 1
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2

/-! ### The exponents are part of the data -/

/-- The rational numbers `1`, `1` commute up to powers of the unit `-1` with every exponent
`a`, since `(-1) ^ (2 * a) = 1`. -/
theorem isQCommuting_sign (a : ℤ) :
    IsQCommuting (-1 : ℚˣ) ![![0, a], ![-a, 0]] ![(1 : ℚ), 1] := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [zpow_mul]

/-- With the exponent `0` the Weyl quantum ordering of `1`, `1` over the unit `-1` is `1`, with
the exponent `1` it is `-1`: where `ω ^ 2 = 1` the elements do not determine the ordering. -/
theorem weylQuantumOrdering_sign :
    weylQuantumOrdering (-1 : ℚˣ) ![![0, 0], ![-0, 0]] ![(1 : ℚ), 1] (isQCommuting_sign 0) = 1 ∧
      weylQuantumOrdering (-1 : ℚˣ) ![![0, 1], ![-1, 0]] ![(1 : ℚ), 1] (isQCommuting_sign 1) =
        -1 := by
  constructor <;> rw [weylQuantumOrdering_two] <;> simp

/-! ### Generators of a quantum torus -/

section QuantumTorus

variable {S : Type*} [CommRing S] {Λ : Type*} [AddCommGroup Λ]

/-- The generators `e (v 0), …, e (v (l - 1))` of the quantum torus of a skew-symmetric form `σ`
commute up to powers of its parameter, with the exponents `σ (v i) (v j)`. -/
theorem isQCommuting_e (q : Sˣ) (σ : Λ →+ Λ →+ ℤ) (hσ : ∀ x y, σ y x = -σ x y) {l : ℕ}
    (v : Fin l → Λ) :
    IsQCommuting q (fun i j => σ (v i) (v j)) fun i => QuantumTorus.e (R := S) q σ (v i) := by
  refine ⟨fun i j => hσ (v i) (v j), fun i j => ?_⟩
  rw [QuantumTorus.e_mul_e_comm, hσ (v i) (v j)]
  congr 3
  ring

/-- The Weyl quantum ordering of the generators of lattice vectors `v i` in a quantum torus is
the generator of the sum of the `v i`. -/
theorem weylQuantumOrdering_e (q : Sˣ) (σ : Λ →+ Λ →+ ℤ) (hσ : ∀ x y, σ y x = -σ x y) {l : ℕ}
    (v : Fin l → Λ) :
    weylQuantumOrdering q (fun i j => σ (v i) (v j)) (fun i => QuantumTorus.e (R := S) q σ (v i))
        (isQCommuting_e q σ hσ v) = QuantumTorus.e q σ (∑ i, v i) :=
  (QuantumTorus.e_sum_eq_weylOrdering v).symm

/-- The determinant form is skew-symmetric. -/
theorem detForm_antisymm (x y : ℤ × ℤ) : detForm y x = -detForm x y := by
  simp only [detForm, AddMonoidHom.mk'_apply]
  ring

/-- In the rank two quantum torus, where `l = e (1, 0)` and `m = e (0, 1)` satisfy
`l * m = q ^ 2 • (m * l)`, the Weyl quantum ordering of `l`, `m` is `e (1, 1)`, which is
`q⁻¹ • (l * m)` and `q • (m * l)`. -/
theorem weylQuantumOrdering_e_detForm (q : Sˣ) :
    weylQuantumOrdering q
        (fun i j => detForm (![((1, 0) : ℤ × ℤ), (0, 1)] i) (![((1, 0) : ℤ × ℤ), (0, 1)] j))
        (fun i => QuantumTorus.e (R := S) q detForm (![((1, 0) : ℤ × ℤ), (0, 1)] i))
        (isQCommuting_e q detForm detForm_antisymm _) =
        QuantumTorus.e q detForm ((1, 1) : ℤ × ℤ) ∧
      QuantumTorus.e q detForm ((1, 1) : ℤ × ℤ) =
        ((q⁻¹ : Sˣ) : S) • (QuantumTorus.e q detForm ((1, 0) : ℤ × ℤ) *
          QuantumTorus.e q detForm ((0, 1) : ℤ × ℤ)) ∧
      QuantumTorus.e q detForm ((1, 1) : ℤ × ℤ) =
        (q : S) • (QuantumTorus.e q detForm ((0, 1) : ℤ × ℤ) *
          QuantumTorus.e q detForm ((1, 0) : ℤ × ℤ)) := by
  have h01 : detForm ((1, 0) : ℤ × ℤ) (0, 1) = 1 := by simp [detForm]
  have h10 : detForm ((0, 1) : ℤ × ℤ) (1, 0) = -1 := by simp [detForm]
  refine ⟨?_, ?_, ?_⟩
  · rw [weylQuantumOrdering_e q detForm detForm_antisymm]
    simp
  · rw [QuantumTorus.e_mul_e, smul_smul, h01, zpow_one, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
    rfl
  · rw [QuantumTorus.e_mul_e, smul_smul, h10, zpow_neg, zpow_one, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
    rfl

end QuantumTorus

end Skein.WeylQuantumOrderingSanity

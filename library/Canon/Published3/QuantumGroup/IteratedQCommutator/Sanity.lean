/-
Tests for the iterated q-commutators.
-/
import Canon.Hopf.Adjoint
import Canon.Lemmas.QuantumGroup.PBW.StringKernels
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.SerreLadder
import Canon.Lemmas.QuantumGroup.Sl3Vector
import Canon.Lemmas.QuantumGroup.TypeATwoRootVector
import Canon.Published3.QuantumGroup.BraidAutomorphism
import Canon.Published3.QuantumGroup.IteratedQCommutator
import Canon.RingTheory.HopfAlgebra.Nichols.CartanType

/-!
# Iterated q-commutators, tested

The iterated q-commutators are the iterates of the braided commutator `z ↦ x * z - g z * x`, if `g`
is an endomorphism that multiplies `x` by `p` and `y` by `r`, and the iterates of the adjoint action
of `x` in a Hopf algebra with `Δ x = x ⊗ 1 + K ⊗ x`.  They are the braided brackets
`[x_i, [x_i, …, [x_i, x_j]_c …]_c]_c` for a diagonal braiding.  For `p = r = 1` they are iterated
commutators, and for `p = v ^ 2` and `r = v ^ (1 - n)` the `n`-th one is the quantum Serre element.

Algebra maps carry them to each other, a skew derivation has a product formula on them, and for
powers of a unit they are a sum with Gaussian binomial coefficients.  They are computed for
integers, for matrices and in the vector representation of quantum `𝔰𝔩₃`.

In the quantized enveloping algebra of a Cartan datum of finite type the `n`-th one of `E i` and
`E j` vanishes exactly for `n > - a i j`; the last one that does not vanish is, up to a quantum
factorial, the value of the braid automorphism `T_i` at `E j`.  In type `A₂` it is the root vector
of the highest root.
-/

namespace Published3.QuantumGroup.IteratedQCommutatorSanity

open _root_.QuantumGroup

section Algebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (p r : k) (x y : A)

/-- The recursion: the next iterated q-commutator is a braided commutator with `x`. -/
theorem iteratedQCommutator_succ (n : ℕ) :
    iteratedQCommutator p r x y (n + 1) =
      x * iteratedQCommutator p r x y n - (r * p ^ n) • (iteratedQCommutator p r x y n * x) :=
  rfl

/-- The recursion with the scalars in the other order. -/
theorem iteratedQCommutator_succ' (n : ℕ) :
    iteratedQCommutator p r x y (n + 1) =
      x * iteratedQCommutator p r x y n - (p ^ n * r) • (iteratedQCommutator p r x y n * x) := by
  rw [iteratedQCommutator_succ, mul_comm r]

/-- It begins with the second element. -/
theorem iteratedQCommutator_zero : iteratedQCommutator p r x y 0 = y :=
  rfl

/-- The first iterated q-commutator is `x y - r y x`. -/
theorem iteratedQCommutator_one : iteratedQCommutator p r x y 1 = x * y - r • (y * x) := by
  rw [iteratedQCommutator_succ, iteratedQCommutator_zero, pow_zero, mul_one]

/-- The second iterated q-commutator is `x² y - r (1 + p) x y x + r² p y x²`. -/
theorem iteratedQCommutator_two :
    iteratedQCommutator p r x y 2 =
      x ^ 2 * y - (r * (1 + p)) • (x * y * x) + (r ^ 2 * p) • (y * x ^ 2) := by
  rw [iteratedQCommutator_succ, iteratedQCommutator_succ]
  simp only [iteratedQCommutator, qString_zero, pow_zero, mul_one, pow_one, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, pow_two, mul_assoc, mul_add, add_smul]
  rw [mul_comm p r]
  abel

variable {p r x y} in
/-- Let `g` be an endomorphism of the algebra that multiplies `x` by `p` and `y` by `r`.  The
iterated q-commutators are the iterates of the braided commutator `z ↦ x * z - g z * x`. -/
theorem iteratedQCommutator_eq_iterate (g : A →ₐ[k] A) (hx : g x = p • x) (hy : g y = r • y)
    (n : ℕ) : iteratedQCommutator p r x y n = (fun z => x * z - g z * x)^[n] y := by
  have h : ∀ n, g (iteratedQCommutator p r x y n) =
      (r * p ^ n) • iteratedQCommutator p r x y n := by
    intro n
    induction n with
    | zero => simpa [iteratedQCommutator] using hy
    | succ n ih =>
      rw [iteratedQCommutator_succ, map_sub, map_smul, map_mul, map_mul, ih, hx]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      congr 2 <;> ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, h, smul_mul_assoc]
    rfl

/-- For the trivial braiding the iterated q-commutators are iterated commutators. -/
theorem iteratedQCommutator_one_one (n : ℕ) :
    iteratedQCommutator (1 : k) 1 x y n = (fun z => ⁅x, z⁆)^[n] y :=
  iteratedQCommutator_eq_iterate (AlgHom.id k A) (one_smul k x).symm (one_smul k y).symm n

/-- The same for the braided adjoint action of a Hopf algebra: if `Δ x = x ⊗ 1 + K ⊗ x` for a
group-like element `K` with `K x = q x K` and `K y = s y K`, then `(ad_c x)^m(y)` is the `m`-th
iterate of the adjoint action of `x` at `y`. -/
theorem iteratedQCommutator_eq_adjoint_iterate {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] (q s : k) (x y K : A) (hK : IsGroupLikeElem k K)
    (hΔ : Coalgebra.comul (R := k) x = x ⊗ₜ 1 + K ⊗ₜ x) (hx : K * x = q • (x * K))
    (hy : K * y = s • (y * K)) (m : ℕ) :
    iteratedQCommutator q s x y m = (Hopf.adjoint k x)^[m] y := by
  have hKS : K * HopfAlgebra.antipode k K = 1 := by
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) K
    rw [hK.comul_eq_tmul_self, hK.counit_eq_one] at h
    simpa using h
  have hSK : HopfAlgebra.antipode k K * K = 1 := by
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) K
    rw [hK.comul_eq_tmul_self, hK.counit_eq_one] at h
    simpa using h
  have hε : algebraMap k A (Coalgebra.counit (R := k) x) = 0 := by
    have h := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) x)
    rw [hΔ] at h
    simpa [hK.counit_eq_one, Algebra.algebraMap_eq_smul_one] using h
  have hSx : HopfAlgebra.antipode k x = -(HopfAlgebra.antipode k K * x) := by
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) x
    rw [hΔ, hε] at h
    have h' : x + K * HopfAlgebra.antipode k x = 0 := by simpa using h
    rw [← one_mul (HopfAlgebra.antipode k x), ← hSK, mul_assoc, eq_neg_of_add_eq_zero_right h',
      mul_neg]
  have had : ∀ z, Hopf.adjoint k x z = x * z - K * z * HopfAlgebra.antipode k K * x := by
    intro z
    simp [Hopf.adjoint, hΔ, hSx, sub_eq_add_neg, mul_assoc]
  have hz : ∀ m : ℕ, K * iteratedQCommutator q s x y m =
      (q ^ m * s) • (iteratedQCommutator q s x y m * K) := by
    intro m
    induction m with
    | zero => simpa [iteratedQCommutator_zero] using hy
    | succ m ih =>
      have h1 : K * (x * iteratedQCommutator q s x y m) =
          (q ^ (m + 1) * s) • (x * iteratedQCommutator q s x y m * K) := by
        rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← mul_assoc,
          ← mul_assoc, pow_succ', mul_assoc q]
      have h2 : K * (iteratedQCommutator q s x y m * x) =
          (q ^ (m + 1) * s) • (iteratedQCommutator q s x y m * x * K) := by
        rw [← mul_assoc, ih, smul_mul_assoc, mul_assoc, hx, mul_smul_comm, smul_smul, ← mul_assoc,
          pow_succ, mul_right_comm]
      rw [iteratedQCommutator_succ', mul_sub, mul_smul_comm, h1, h2, sub_mul, smul_mul_assoc,
        smul_sub, smul_comm]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih, had, hz, smul_mul_assoc, smul_mul_assoc,
      mul_assoc _ K, hKS, mul_one, iteratedQCommutator_succ']

/-- It is the braided bracket `[x_i, [x_i, …, [x_i, x_j]_c …]_c]_c` for the diagonal braiding with
matrix `(q i j)`, with parameters `q i i` and `q i j`. -/
theorem braidedBracket_eq_iteratedQCommutator {k A ι : Type*} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] (q : Matrix ι ι k) (x : ι → A) (i j : ι) (m : ℕ) :
    ((FreeMagma.of i * ·)^[m] (FreeMagma.of j)).braidedBracket q x =
      iteratedQCommutator (q i i) (q i j) (x i) (x j) m := by
  have hdeg : ∀ m : ℕ, ((FreeMagma.of i * ·)^[m] (FreeMagma.of j)).degree =
      m • Pi.single i 1 + Pi.single j 1 := by
    intro m
    induction m with
    | zero => simp [FreeMagma.degree]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← FreeMagma.mul_eq, FreeMagma.degree, ih, succ_nsmul']
      simp [FreeMagma.degree, add_assoc]
  have hq : ∀ m : ℕ, q.diagonalChar (Pi.single i 1) (m • Pi.single i 1 + Pi.single j 1) =
      q i i ^ m * q i j := by
    intro m
    have h : ∀ l : ι, q i l ^ (m • Pi.single i 1 + Pi.single j 1 : ι → ℕ) l =
        (if l = i then q i i ^ m else 1) * (if l = j then q i j else 1) := by
      intro l
      rcases eq_or_ne l i with rfl | hi
      · rcases eq_or_ne l j with rfl | hj <;> simp [pow_add, *]
      · rcases eq_or_ne l j with rfl | hj <;> simp [*]
    rw [Matrix.diagonalChar, Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [Pi.single_eq_same, one_mul, h, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.mem_univ, if_true]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← FreeMagma.mul_eq, FreeMagma.braidedBracket, ih, hdeg,
      FreeMagma.degree, hq]
    simp only [FreeMagma.braidedBracket, iteratedQCommutator_succ']

/-- Algebra maps carry iterated braided commutators to iterated braided commutators. -/
theorem map_iteratedQCommutator {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (f : A →ₐ[k] B) (q s : k) (x y : A) (m : ℕ) :
    f (iteratedQCommutator q s x y m) = iteratedQCommutator q s (f x) (f y) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iteratedQCommutator_succ', ih]

/-- A skew derivation `D` with `D(x z) = x D(z)`, `D(z x) = r D(z) x` and `D(y) = 1` sends
`(ad_c x)^m(y)` to `(1 - s r) (1 - q s r) ⋯ (1 - q ^ (m - 1) s r) x ^ m`. -/
theorem skewDerivation_iteratedQCommutator (q s : k) (D : A →ₗ[k] A) (r : k)
    (hl : ∀ z, D (x * z) = x * D z) (hr : ∀ z, D (z * x) = r • (D z * x)) (hy : D y = 1) (m : ℕ) :
    D (iteratedQCommutator q s x y m) =
      (∏ j ∈ Finset.range m, (1 - q ^ j * s * r)) • x ^ m := by
  induction m with
  | zero => simpa [iteratedQCommutator_zero] using hy
  | succ m ih =>
    rw [iteratedQCommutator_succ', map_sub, map_smul, hl, hr, ih, Finset.prod_range_succ,
      mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ', smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring

/-- The closed formula, for `q = v ^ 2` and `s = v ^ a`: the coefficient of `x ^ (m - l) y x ^ l`
is `(-1) ^ l v ^ (l (a + m - 1))` times the Gaussian binomial coefficient. -/
theorem iteratedQCommutator_eq_sum (v : kˣ) (a : ℤ) (m : ℕ) :
    iteratedQCommutator ((v ^ (2 : ℤ) : kˣ) : k) ((v ^ a : kˣ) : k) x y m =
      ∑ l ∈ Finset.range (m + 1), ((-1 : k) ^ l * ((v ^ ((l : ℤ) * (a + m - 1)) : kˣ) : k) *
        qBinomial v m l) • (x ^ (m - l) * y * x ^ l) := by
  induction m with
  | zero => simp [iteratedQCommutator_zero]
  | succ m ih =>
    have h1 : x * ∑ l ∈ Finset.range (m + 1), ((-1 : k) ^ l *
        ((v ^ ((l : ℤ) * (a + m - 1)) : kˣ) : k) * qBinomial v m l) • (x ^ (m - l) * y * x ^ l) =
        ∑ l ∈ Finset.range (m + 2), ((-1 : k) ^ l *
          ((v ^ ((l : ℤ) * (a + m - 1)) : kˣ) : k) * qBinomial v m l) •
            (x ^ (m + 1 - l) * y * x ^ l) := by
      rw [Finset.sum_range_succ _ (m + 1), qBinomial_eq_zero_of_lt v m.lt_succ_self, mul_zero,
        zero_smul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ',
        Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    rw [iteratedQCommutator_succ', ih, h1, Finset.sum_range_succ', Finset.sum_range_succ' _ (m + 1),
      Finset.sum_mul, Finset.smul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc, mul_assoc _ (x ^ l), ← pow_succ, smul_smul, Nat.succ_sub_succ, ← sub_smul,
        qBinomial_succ_succ]
      congr 1
      have e1 : ((v ^ (((l + 1 : ℕ) : ℤ) * (a + (m + 1 : ℕ) - 1)) : kˣ) : k) *
          ((v ^ (-((l : ℤ) + 1)) : kˣ) : k) =
            ((v ^ (((l + 1 : ℕ) : ℤ) * (a + m - 1)) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        push_cast
        ring
      have e2 : ((v ^ (((l + 1 : ℕ) : ℤ) * (a + (m + 1 : ℕ) - 1)) : kˣ) : k) *
          ((v ^ ((m : ℤ) - l) : kˣ) : k) =
            ((v ^ (2 : ℤ) : kˣ) : k) ^ m * ((v ^ a : kˣ) : k) *
              ((v ^ ((l : ℤ) * (a + m - 1)) : kˣ) : k) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
          ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add, ← zpow_add]
        congr 2
        push_cast
        ring
      linear_combination -(-1 : k) ^ (l + 1) * qBinomial v m (l + 1) * e1 -
        (-1 : k) ^ (l + 1) * qBinomial v m l * e2
    · simp [qBinomial_zero_right]

/-- A value in a commutative algebra, where every step multiplies by `(1 - q ^ m s) x`: for `q = 2`,
`s = 3`, `x = 5` and `y = 7` the second commutator is `(1 - 3) (1 - 6) 5² 7 = 1750`. -/
theorem iteratedQCommutator_int : iteratedQCommutator (2 : ℤ) 3 (5 : ℤ) 7 2 = 1750 := by
  decide

/-- A value in an algebra of matrices: for `q = 2` and `s = 3` the second commutator of the diagonal
matrix with entries `1`, `2` and the matrix unit `e_01` is
`(1 - 2 · 3) (1 - 2 · 6) e_01 = 55 e_01`. -/
theorem iteratedQCommutator_matrix :
    iteratedQCommutator (2 : ℤ) 3 (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) !![0, 1; 0, 0] 2 =
      !![0, 55; 0, 0] := by
  decide

/-- In the vector representation of quantum `𝔰𝔩₃` the first commutator of `E_0` and `E_1` is the
matrix unit `e_02`, so it does not vanish; the second one vanishes. -/
theorem iteratedQCommutator_sl3 {R : Type*} [CommRing R] (q s : R) :
    iteratedQCommutator q s (Sl3Vector.E 0 : Matrix (Fin 3) (Fin 3) R) (Sl3Vector.E 1) 1 =
        !![0, 0, 1; 0, 0, 0; 0, 0, 0] ∧
      iteratedQCommutator q s (Sl3Vector.E 0 : Matrix (Fin 3) (Fin 3) R) (Sl3Vector.E 1) 2 = 0 := by
  have h1 : iteratedQCommutator q s (Sl3Vector.E 0 : Matrix (Fin 3) (Fin 3) R) (Sl3Vector.E 1) 1 =
      !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    rw [iteratedQCommutator_one, Sl3Vector.E_one_mul_E_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl3Vector.E]
  refine ⟨h1, ?_⟩
  rw [iteratedQCommutator_succ', h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sl3Vector.E]

/-- For `p = v ^ 2` and `r = v ^ (1 - n)` the `n`-th iterated q-commutator is the quantum Serre
element `∑ (-1)^l [n choose l]_v x^(n - l) y x^l`. -/
theorem iteratedQCommutator_eq_qSerre (v : kˣ) (n : ℕ) :
    iteratedQCommutator ((v ^ (2 : ℤ) : kˣ) : k) ((v ^ (1 - (n : ℤ)) : kˣ) : k) x y n =
      qSerre k v n x y :=
  (qSerre_eq_twAd v n x y).symm

end Algebra

section QuantumGroup

variable {I k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- In a quantum group the iterated q-commutators of `E i` and `E j` are the iterates of the map
`z ↦ E i * z - K i * z * (K i)⁻¹ * E i`. -/
theorem iteratedQCommutator_E (i j : I) (n : ℕ) :
    iteratedQCommutator (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) (((q ^ C.d i) ^ C.cartan i j : kˣ) : k)
        (Uq.E k q (RootDatum.rootLattice C) i) (Uq.E k q (RootDatum.rootLattice C) j) n =
      (fun z => Uq.E k q (RootDatum.rootLattice C) i * z -
        Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) * z *
          Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            Uq.E k q (RootDatum.rootLattice C) i)^[n] (Uq.E k q (RootDatum.rootLattice C) j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := Uq.conjK_root_qString (q := q) (C := C) (((q ^ C.d i) ^ C.cartan i j : kˣ) : k)
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) i j n
    rw [Uq.val_zpow_add_two_mul] at h
    rw [Function.iterate_succ_apply', ← ih, iteratedQCommutator_succ, ← smul_mul_assoc]
    exact congrArg (fun z => _ - z * Uq.E k q (RootDatum.rootLattice C) i) h.symm

variable [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hC hq

/-- The braid automorphism `T_i` sends `E j` to the iterated q-commutator with `n = - a i j`,
divided by the quantum factorial of `n`. -/
theorem braidAut_E {i j : I} (hij : j ≠ i) :
    braidAut k q hC hq i (Uq.E k q (RootDatum.rootLattice C) j) =
      (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹ •
        iteratedQCommutator (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
          (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (Uq.E k q (RootDatum.rootLattice C) i)
          (Uq.E k q (RootDatum.rootLattice C) j) (-C.cartan i j).toNat := by
  classical
  refine ((existsUnique_isBraidAut hC hq i).choose_spec.1.2.2.2.1 j hij).trans ?_
  rw [← Uq.braidE_eq_sum hq hij, Uq.braidE, if_neg hij]
  rfl

/-- The quantum Serre relation, and that it is sharp: for `j ≠ i` the `n`-th iterated q-commutator
of `E i` and `E j` vanishes exactly for `n > - a i j`. -/
theorem iteratedQCommutator_E_eq_zero_iff {i j : I} (hij : j ≠ i) (n : ℕ) :
    iteratedQCommutator (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) (((q ^ C.d i) ^ C.cartan i j : kˣ) : k)
        (Uq.E k q (RootDatum.rootLattice C) i) (Uq.E k q (RootDatum.rootLattice C) j) n = 0 ↔
      -C.cartan i j < n := by
  have hr := Int.toNat_of_nonneg (neg_nonneg.mpr (C.cartan_nonpos i j hij.symm))
  refine ⟨fun h => ?_, fun h => Uq.stringE_eq_zero_of_lt hij.symm (by omega)⟩
  by_contra hn
  have h0 : ∀ m, n ≤ m → iteratedQCommutator (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
      (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (Uq.E k q (RootDatum.rootLattice C) i)
      (Uq.E k q (RootDatum.rootLattice C) j) m = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => rw [iteratedQCommutator_succ, ih, mul_zero, zero_mul, smul_zero, sub_zero]
  have h1 := braidAut_E hC hq hij
  rw [h0 _ (by omega), smul_zero, map_eq_zero_iff _ (braidAut k q hC hq i).injective] at h1
  exact Uq.pow_E_ne_zero _ j 1 ((pow_one _).trans h1)

end QuantumGroup

/-- In type `A₂` the first iterated q-commutator of `E 0` and `E 1` is the root vector of the
highest root. -/
theorem iteratedQCommutator_typeA_two {k : Type*} [Field k] (q : kˣ) :
    iteratedQCommutator ((q ^ 2 : kˣ) : k) ((q⁻¹ : kˣ) : k)
        (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0)
        (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) 1 =
      Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1, 0] 1 := by
  rw [iteratedQCommutator_succ, pow_zero, mul_one]
  exact (Uq.posRootVector_typeA_two k q).symm

end Published3.QuantumGroup.IteratedQCommutatorSanity

import Canon.Cluster.DonaldsonThomas
import Canon.Published2.Cluster.TropicalMutation
import Canon.Published2.QuantumCluster.Lattice
import Canon.Published3.Cluster.ScatteringMutation
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Properties of the piecewise linear map `T_k`

The map is the tropicalisation of the mutation of tori, and in coordinates that of Goncharov and
Shen.  It preserves the lattice `M°`, and the map
of the mutated seed, whose vector is `-v_k`, is its inverse.  It carries the half of the hyperplane
of `e i` on one side of that of `e k` into the hyperplane of the mutated basis vector `e' i`, which
contains a wall of the mutated seed.
-/

namespace Published3.ScatteringMutationSanity

open Published3.Cluster _root_.Cluster Published2.QuantumCluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (d : ι → ℕ+) (B : Matrix ι ex ℤ) (k : ex)

/-- The coordinates of the image under `T_{k,+}`. -/
theorem linearMutation_one (m : ι → ℝ) (i : ι) :
    linearMutation d B k 1 m i = m i + (d k : ℕ) / multiplierLcm d * m k * B i k := by
  simp [linearMutation, LinearMap.transvection.apply]

/-- `T_{k,-}` is the identity. -/
theorem linearMutation_neg_one (m : ι → ℝ) : linearMutation d B k (-1) m = m := by
  simp [linearMutation]

/-- On the two half spaces `T_k` is `T_{k,+}` and `T_{k,-}`; on their common boundary these two
agree. -/
theorem piecewiseMutation_halfSpaces (m : ι → ℝ) :
    (0 ≤ m k → piecewiseMutation d B k m = linearMutation d B k 1 m) ∧
      (m k ≤ 0 → piecewiseMutation d B k m = linearMutation d B k (-1) m) := by
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  rw [piecewiseMutation]
  split_ifs with h1
  · funext i
    rw [linearMutation_one, linearMutation_neg_one, le_antisymm h h1, mul_zero, zero_mul, add_zero]
  · rfl

/-- Proposition 2.4 of Gross, Hacking, Keel and Kontsevich: `T_k` is the tropicalisation
`m ↦ m + [⟨d_k e_k, m⟩]₊ v_k` of the mutation of tori. -/
theorem piecewiseMutation_apply (m : ι → ℝ) (i : ι) :
    piecewiseMutation d B k m i =
      m i + max ((d k : ℕ) / multiplierLcm d * m k : ℝ) 0 * B i k := by
  have h0 : (0 : ℝ) ≤ (d k : ℕ) / multiplierLcm d :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [piecewiseMutation]
  split_ifs with h
  · rw [linearMutation_one, max_eq_left (mul_nonneg h0 h)]
  · rw [linearMutation_neg_one, max_eq_right (mul_nonpos_of_nonneg_of_nonpos h0 (not_le.1 h).le),
      zero_mul, add_zero]

/-- Link. For the multipliers `1` the map is, on the lattice, the tropicalisation of the basic
mutation that belongs to the vector `v_k` and the character `e k`. -/
theorem piecewiseMutation_intCast (m : ι → ℤ) :
    piecewiseMutation (fun _ => 1) B k (fun i => (m i : ℝ)) = fun i =>
      (Published2.TropicalMutation.basic (fun i => B i k)
        (Pi.evalAddMonoidHom (fun _ => ℤ) (k : ι)) m i : ℝ) := by
  have hD : multiplierLcm (fun _ : ι => (1 : ℕ+)) = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => by simp)
  funext i
  rw [piecewiseMutation_apply, hD]
  simp [Published2.TropicalMutation.basic]

/-- The map of the mutated seed, whose vector is `v'_k = -v_k`, leads back. -/
theorem piecewiseMutation_neg (hk : B k k = 0) (m : ι → ℝ) :
    piecewiseMutation d (-B) k (piecewiseMutation d B k m) = m := by
  have h : ∀ m : ι → ℝ, piecewiseMutation d B k m k = m k := fun m => by
    rw [piecewiseMutation]
    split_ifs
    · rw [linearMutation_one, hk, Int.cast_zero, mul_zero, add_zero]
    · rw [linearMutation_neg_one]
  have h1 := h m
  by_cases h2 : 0 ≤ m k
  · rw [(piecewiseMutation_halfSpaces d (-B) k _).1 (h1 ▸ h2)]
    funext i
    rw [linearMutation_one, h1, (piecewiseMutation_halfSpaces d B k m).1 h2, linearMutation_one,
      Matrix.neg_apply]
    push_cast
    ring
  · rw [(piecewiseMutation_halfSpaces d (-B) k _).2 (h1 ▸ (not_le.1 h2).le),
      linearMutation_neg_one, (piecewiseMutation_halfSpaces d B k m).2 (not_le.1 h2).le,
      linearMutation_neg_one]

/-- `T_{k,+}` preserves the lattice `M°` of fixed data. -/
theorem linearMutation_intCast (hB : HasMultipliers B d) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) :
    IsMultiplierExponent d (fun i => m i + (d k : ℕ) * m k / multiplierLcm d * B i k) ∧
      linearMutation d B k 1 (fun i => (m i : ℝ)) =
        fun i => ((m i + (d k : ℕ) * m k / multiplierLcm d * B i k : ℤ) : ℝ) := by
  obtain ⟨t, ht⟩ := hm k
  have h0 : multiplierLcm d ≠ 0 := Finset.lcm_ne_zero_iff.2 fun i _ => (d i).ne_zero
  have hD : (multiplierLcm d : ℤ) ≠ 0 := by exact_mod_cast h0
  have hD' : (multiplierLcm d : ℝ) ≠ 0 := by exact_mod_cast h0
  have h1 : ((d k : ℕ) * m k / multiplierLcm d : ℤ) = t := by
    rw [ht, Int.mul_ediv_cancel_left _ hD]
  have h2 : ((d k : ℕ) : ℝ) * m k = multiplierLcm d * t := by exact_mod_cast ht
  rw [h1]
  refine ⟨fun i => ?_, funext fun i => ?_⟩
  · rw [mul_add]
    refine dvd_add (hm i) ?_
    rw [mul_left_comm]
    exact (hB i k).1.mul_left t
  · rw [linearMutation_one]
    push_cast
    field_simp
    linear_combination (B i k : ℝ) * h2

/-- `T_k` carries the half of the hyperplane of `e i` on the side of `e k` that is given by the sign
of `ε i k = -B i k d_k / D` into the hyperplane of the mutated basis vector `e' i`: there the
value of `e' i` on the image is that of `e i`. -/
theorem mutatedBasis_dotProduct_piecewiseMutation [DecidableEq ι] (hk : B k k = 0)
    {ε : Matrix ι ι ℤ} (hε : ∀ i, (ε i k : ℝ) = -((d k : ℕ) / multiplierLcm d * B i k)) {i : ι}
    (hi : i ≠ k) (m : ι → ℝ) (h : B i k ≤ 0 ∧ 0 ≤ m k ∨ 0 ≤ B i k ∧ m k ≤ 0) :
    mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℝ)) i ⬝ᵥ piecewiseMutation d B k m = m i := by
  have h0 : (0 : ℝ) ≤ (d k : ℕ) / multiplierLcm d :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [mutatedBasis, if_neg hi, add_dotProduct, smul_dotProduct, single_one_dotProduct,
    single_one_dotProduct, zsmul_eq_mul, Int.cast_max, Int.cast_zero, hε, piecewiseMutation]
  split_ifs with h2
  · rw [linearMutation_one, linearMutation_one, hk, Int.cast_zero, mul_zero, add_zero]
    rcases h with h3 | h3
    · rw [max_eq_left (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h0 (by exact_mod_cast h3.1)))]
      ring
    · rw [le_antisymm h3.2 h2]
      ring
  · rw [linearMutation_neg_one]
    have h3 := h.resolve_left fun h3 => h2 h3.2
    rw [max_eq_right (neg_nonpos.2 (mul_nonneg h0 (by exact_mod_cast h3.1))), zero_mul, add_zero]

/-- In the coordinates `⟨e i, x⟩` and `⟨e' i, x⟩` of the two seeds, the map `T_k` of the multipliers
`1` is, up to the sign that exchanges maximum and minimum, the tropical mutation of Goncharov and
Shen. -/
theorem tropicalXMutation_neg [DecidableEq ι] (ε : Matrix ι ι ℤ) (hε : ∀ i j, ε i j = -ε j i)
    (k : (Finset.univ : Finset ι)) (i : ι) (x : ι → ℤ) :
    mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℝ)) i ⬝ᵥ
        piecewiseMutation (fun _ => 1) (ε.transpose.submatrix id Subtype.val) k
          (fun j => (x j : ℝ)) =
      -(tropicalXMutation ε k (-x) i : ℝ) := by
  have hD : multiplierLcm (fun _ : ι => (1 : ℕ+)) = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => by simp)
  have hk : ε k k = 0 := by have := hε k k; omega
  by_cases h : i = k
  · subst h
    rw [mutatedBasis, if_pos rfl, neg_dotProduct, single_one_dotProduct]
    simp [piecewiseMutation_apply, tropicalXMutation, hk]
  · rw [mutatedBasis, if_neg h, add_dotProduct, smul_dotProduct, single_one_dotProduct,
      single_one_dotProduct, zsmul_eq_mul, Int.cast_max, Int.cast_zero]
    have h1 : tropicalXMutation ε k (-x) i = -x i - ε i k * min 0 ((ε i k).sign * x k) := by
      simp [tropicalXMutation, h]
    rw [h1, piecewiseMutation_apply, piecewiseMutation_apply]
    simp only [hD, PNat.val_ofNat, Nat.cast_one, div_one, one_mul, Matrix.submatrix_apply, id,
      Matrix.transpose_apply, hk, hε k i, Int.cast_zero, mul_zero, add_zero]
    push_cast
    rcases lt_trichotomy (ε i k) 0 with h2 | h2 | h2
    · have h3 : (ε i k : ℝ) < 0 := by exact_mod_cast h2
      rw [Int.sign_eq_neg_one_of_neg h2, max_eq_right h3.le]
      rcases le_total (x k : ℝ) 0 with h4 | h4
      · rw [max_eq_right h4, min_eq_left (by push_cast; linarith)]; ring
      · rw [max_eq_left h4, min_eq_right (by push_cast; linarith)]; push_cast; ring
    · simp [h2]
    · have h3 : (0 : ℝ) < ε i k := by exact_mod_cast h2
      rw [Int.sign_eq_one_of_pos h2, max_eq_left h3.le]
      rcases le_total (x k : ℝ) 0 with h4 | h4
      · rw [max_eq_right h4, min_eq_right (by push_cast; linarith)]; push_cast; ring
      · rw [max_eq_left h4, min_eq_left (by push_cast; linarith)]; ring

/-- The seed of type `B₂` with the multipliers `1, 2`, so `D = 2`: in the basis `f 0 = (2, 0)`,
`f 1 = (0, 1)` of `M°` the map in the direction `0` sends `f 0` to `f 0 + 2 f 1` and fixes
`-f 0`. -/
theorem example_typeB :
    piecewiseMutation (![1, 2] : Fin 2 → ℕ+)
        ((!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix id Subtype.val)
        (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 2))) ![2, 0] = ![2, 2] ∧
      piecewiseMutation (![1, 2] : Fin 2 → ℕ+)
        ((!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix id Subtype.val)
        (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 2))) ![-2, 0] = ![-2, 0] := by
  have hD : multiplierLcm (![1, 2] : Fin 2 → ℕ+) = 2 := by decide
  constructor
  · rw [piecewiseMutation, if_pos (by simp)]
    ext i
    rw [linearMutation_one, hD]
    fin_cases i <;> simp
  · rw [piecewiseMutation, if_neg (by simp), linearMutation_neg_one]

/-- In the direction `1` of the same seed, where the multiplier is `2`, the map sends `f 1` to
`f 1 - f 0`, and so does `T_{1,+}`. -/
theorem example_typeB_second :
    piecewiseMutation (![1, 2] : Fin 2 → ℕ+)
        ((!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix id Subtype.val)
        (⟨1, Finset.mem_univ 1⟩ : (Finset.univ : Finset (Fin 2))) ![0, 1] = ![-2, 1] ∧
      linearMutation (![1, 2] : Fin 2 → ℕ+)
        ((!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix id Subtype.val)
        (⟨1, Finset.mem_univ 1⟩ : (Finset.univ : Finset (Fin 2))) 1 ![0, 1] = ![-2, 1] := by
  have hD : multiplierLcm (![1, 2] : Fin 2 → ℕ+) = 2 := by decide
  have h : linearMutation (![1, 2] : Fin 2 → ℕ+)
      ((!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix id Subtype.val)
      (⟨1, Finset.mem_univ 1⟩ : (Finset.univ : Finset (Fin 2))) 1 ![0, 1] = ![-2, 1] := by
    ext i
    rw [linearMutation_one, hD]
    fin_cases i <;> simp
  exact ⟨by rw [piecewiseMutation, if_pos (by simp), h], h⟩

end Published3.ScatteringMutationSanity

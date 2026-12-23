/-
Tests for the root systems of the classical types in coordinates.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Published2.ClassicalRoots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the root systems of the classical types

The roots in a frame of two numbers.  In the standard basis of the integral vectors the roots of the
types `A`, `B` and `D` are the vectors of certain square lengths, and those of type `C` are the
vectors of square length 2 and the doubles of the unit vectors.  The four sets are root systems: the
reflection in a root maps roots to roots, and a root differs from its reflection by an integral
multiple.  The simple roots of type `C` form a base, with the Cartan matrix `C`.
-/

namespace Published2.ClassicalRootsSanity

open ClassicalRoots Matrix

/-- A property of one of the two signs. -/
theorem exists_sign {P : ℤˣ → Prop} : (∃ s, P s) ↔ P 1 ∨ P (-1) :=
  ⟨fun ⟨s, hs⟩ => by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hs],
    fun h => h.elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩⟩

/-- Value. In the frame of the two numbers `1` and `10` the roots of type `A` are `±9`. -/
theorem typeA_value : typeA ![(1 : ℤ), 10] = {-9, 9} := by
  ext x
  simp [typeA, Fin.exists_fin_two]

/-- Value. In the frame of the two numbers `1` and `10` the roots of type `D` are `±9` and `±11`. -/
theorem typeD_value : typeD ![(1 : ℤ), 10] = {11, -9, 9, -11} := by
  ext x
  simp [typeD, Fin.exists_fin_two, Units.smul_def, exists_sign]
  omega

/-- Value. In the frame of the two numbers `1` and `10` the roots of type `B` are `±1`, `±9`, `±10`
and `±11`. -/
theorem typeB_value : typeB ![(1 : ℤ), 10] = {11, -9, 9, -11, 1, -1, 10, -10} := by
  ext x
  simp [typeB, typeD_value, Fin.exists_fin_two, Units.smul_def, exists_sign]
  omega

/-- Value. In the frame of the two numbers `1` and `10` the roots of type `C` are `±2`, `±9`, `±11`
and `±20`. -/
theorem typeC_value : typeC ![(1 : ℤ), 10] = {11, -9, 9, -11, 2, -2, 20, -20} := by
  ext x
  simp [typeC, typeD_value, Fin.exists_fin_two, Units.smul_def, exists_sign]
  omega

/-- Value. In the frame of the numbers `1`, `10` and `100` the simple roots of type `C` are `-9`,
`-90` and `200`. -/
theorem simpleRootC_value : simpleRootC ![(1 : ℤ), 10, 100] = ![-9, -90, 200] := by
  ext i
  fin_cases i <;> simp [simpleRootC]

section Standard

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard basis of the integral vectors. -/
def std (ι : Type*) [DecidableEq ι] (i : ι) : ι → ℤ := Pi.single i 1

/-- An integral vector of square length 1 is a unit vector up to sign. -/
theorem exists_eq_smul_std {x : ι → ℤ} (h : x ⬝ᵥ x = 1) : ∃ i, ∃ t : ℤˣ, x = t • std ι i := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [dotProduct, hcon] at h
  have h1 : 0 < x i * x i := mul_self_pos.2 hi
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i, x j * x j :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have h3 : x i * x i = 1 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).1
    (by linarith : ∑ j ∈ Finset.univ.erase i, x j * x j = 0)
  refine ⟨i, Units.mkOfMulEqOne _ _ h3, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp [std, Units.smul_def]
  · simp [std, hj, mul_self_eq_zero.1 (h4 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))]

/-- Value. In the standard basis the roots of type `D` are the integral vectors of square length
2. -/
theorem mem_typeD_iff (x : ι → ℤ) : x ∈ typeD (std ι) ↔ x ⬝ᵥ x = 2 := by
  constructor
  · rintro ⟨i, j, hij, s, t, rfl⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [std, Units.smul_def, hij, hij.symm]
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [dotProduct, hcon] at h
    have h1 : 0 < x i * x i := mul_self_pos.2 hi
    have h0 := h
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i, x j * x j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have h3 : x i * x i = 1 := by
      have h4 : x i * x i ≤ 2 := by linarith
      have h5 : x i < 2 := by nlinarith
      have h6 : -2 < x i := by nlinarith
      have : x i = 1 ∨ x i = -1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
    obtain ⟨j, t, hj⟩ := exists_eq_smul_std (x := x - x i • std ι i) (by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h]
      simp only [std, smul_dotProduct, dotProduct_smul, single_one_dotProduct,
        dotProduct_single_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      linarith)
    have hij : i ≠ j := by
      rintro rfl
      have h6 := congrFun hj i
      rcases Int.units_eq_one_or t with rfl | rfl <;> simp [std, Units.smul_def] at h6
    refine ⟨i, j, hij, Units.mkOfMulEqOne _ _ h3, t, ?_⟩
    rw [← hj, Units.smul_def]
    simp

/-- Value. In the standard basis the roots of type `B` are the integral vectors of square length
1 or 2. -/
theorem mem_typeB_iff (x : ι → ℤ) : x ∈ typeB (std ι) ↔ x ⬝ᵥ x = 1 ∨ x ⬝ᵥ x = 2 := by
  rw [typeB, Set.mem_union, mem_typeD_iff, or_comm]
  refine or_congr_left ⟨?_, fun h => exists_eq_smul_std h⟩
  rintro ⟨i, s, rfl⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [std, Units.smul_def]

/-- Value. In the standard basis the roots of type `C` are the integral vectors of square length
2 and the doubles of those of square length 1. -/
theorem mem_typeC_iff (x : ι → ℤ) :
    x ∈ typeC (std ι) ↔ x ⬝ᵥ x = 2 ∨ ∃ y : ι → ℤ, y ⬝ᵥ y = 1 ∧ x = 2 • y := by
  rw [typeC, Set.mem_union, mem_typeD_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, s, rfl⟩
    refine ⟨s • std ι i, ?_, smul_comm _ _ _⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [std, Units.smul_def]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, s, rfl⟩ := exists_eq_smul_std hy
    exact ⟨i, s, smul_comm _ _ _⟩

/-- Value. In the standard basis the roots of type `A` are the integral vectors of square length
2 with sum zero. -/
theorem mem_typeA_iff (x : ι → ℤ) : x ∈ typeA (std ι) ↔ x ⬝ᵥ x = 2 ∧ ∑ i, x i = 0 := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    simp [std, hij, hij.symm]
  · rintro ⟨h, h0⟩
    obtain ⟨i, j, hij, s, t, rfl⟩ := (mem_typeD_iff x).2 h
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [std, Units.smul_def, Finset.sum_add_distrib] at h0
    · exact ⟨i, j, hij, by simp [sub_eq_add_neg]⟩
    · exact ⟨j, i, hij.symm, by simp [sub_eq_add_neg, add_comm]⟩

omit [DecidableEq ι] in
/-- A reflection keeps the square length. -/
theorem dotProduct_reflection {x y : ι → ℤ} {k : ℤ} (hk : k * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y)) :
    (y - k • x) ⬝ᵥ (y - k • x) = y ⬝ᵥ y := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x]
  linear_combination k * hk

/-- Property. The roots of type `A` form a root system: for two roots `x` and `y` the number
`k = 2(x, y)/(x, x)` is an integer, and the reflection `y - kx` of `y` in `x` is a root. -/
theorem typeA_reflection {x y : ι → ℤ} (hx : x ∈ typeA (std ι)) (hy : y ∈ typeA (std ι)) :
    ∃ k : ℤ, k * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y) ∧ y - k • x ∈ typeA (std ι) := by
  rw [mem_typeA_iff] at hx hy
  have hk : (x ⬝ᵥ y) * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y) := by rw [hx.1, mul_comm]
  refine ⟨_, hk, (mem_typeA_iff _).2 ⟨(dotProduct_reflection hk).trans hy.1, ?_⟩⟩
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2, hy.2]

/-- Property. The roots of type `D` form a root system. -/
theorem typeD_reflection {x y : ι → ℤ} (hx : x ∈ typeD (std ι)) (hy : y ∈ typeD (std ι)) :
    ∃ k : ℤ, k * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y) ∧ y - k • x ∈ typeD (std ι) := by
  rw [mem_typeD_iff] at hx hy
  have hk : (x ⬝ᵥ y) * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y) := by rw [hx, mul_comm]
  exact ⟨_, hk, (mem_typeD_iff _).2 ((dotProduct_reflection hk).trans hy)⟩

/-- Property. The roots of type `B` form a root system. -/
theorem typeB_reflection {x y : ι → ℤ} (hx : x ∈ typeB (std ι)) (hy : y ∈ typeB (std ι)) :
    ∃ k : ℤ, k * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y) ∧ y - k • x ∈ typeB (std ι) := by
  rw [mem_typeB_iff] at hx hy
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y) := by
    rcases hx with h | h
    · exact ⟨2 * (x ⬝ᵥ y), by rw [h, mul_one]⟩
    · exact ⟨x ⬝ᵥ y, by rw [h, mul_comm]⟩
  exact ⟨k, hk, (mem_typeB_iff _).2 (by rwa [dotProduct_reflection hk])⟩

/-- Property. The roots of type `C` form a root system. -/
theorem typeC_reflection {x y : ι → ℤ} (hx : x ∈ typeC (std ι)) (hy : y ∈ typeC (std ι)) :
    ∃ k : ℤ, k * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ y) ∧ y - k • x ∈ typeC (std ι) := by
  rw [mem_typeC_iff] at hx hy
  -- the integer for an arbitrary vector
  have key : ∃ φ : (ι → ℤ) →ₗ[ℤ] ℤ, ∀ z, φ z * (x ⬝ᵥ x) = 2 * (x ⬝ᵥ z) := by
    rcases hx with h | ⟨w, hw, rfl⟩
    · exact ⟨dotProductBilin ℤ ℤ x, fun z => by rw [h, mul_comm]; rfl⟩
    · refine ⟨dotProductBilin ℤ ℤ w, fun z => ?_⟩
      change (w ⬝ᵥ z) * _ = _
      rw [smul_dotProduct, smul_dotProduct, dotProduct_smul, hw]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨φ, hφ⟩ := key
  refine ⟨φ y, hφ y, (mem_typeC_iff _).2 ?_⟩
  rcases hy with h | ⟨z, hz, rfl⟩
  · exact Or.inl ((dotProduct_reflection (hφ y)).trans h)
  · refine Or.inr ⟨z - φ z • x, (dotProduct_reflection (hφ z)).trans hz, ?_⟩
    rw [map_nsmul, smul_sub, smul_assoc]

end Standard

section Base

variable {M : Type*} [AddCommGroup M] {n : ℕ}

/-- Property. The simple roots of type `C` are roots of type `C`. -/
theorem simpleRootC_mem (e : Fin n → M) (i : Fin n) : simpleRootC e i ∈ typeC e := by
  unfold simpleRootC
  split_ifs with h
  · refine Or.inl ⟨i, ⟨i + 1, h⟩, fun hi => ?_, 1, -1, by simp [sub_eq_add_neg]⟩
    exact absurd (congrArg Fin.val hi) (Nat.ne_of_lt (Nat.lt_succ_self _))
  · exact Or.inr ⟨i, 1, (one_smul _ _).symm⟩

/-- The difference `e_i - e_j` with `i ≤ j` is a sum of simple roots. -/
theorem sub_mem_closure (e : Fin n → M) {i j : Fin n} (h : i ≤ j) :
    e i - e j ∈ AddSubmonoid.closure (Set.range (simpleRootC e)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  rw [Fin.mk_le_mk] at h
  induction j, h using Nat.le_induction with
  | base => rw [sub_self]; exact zero_mem _
  | succ j hij ih =>
    have h1 := ih (Nat.lt_of_succ_lt hj)
    have h2 : simpleRootC e ⟨j, Nat.lt_of_succ_lt hj⟩ ∈
        AddSubmonoid.closure (Set.range (simpleRootC e)) :=
      AddSubmonoid.subset_closure (Set.mem_range_self _)
    rw [simpleRootC, dif_pos hj] at h2
    simpa using add_mem h1 h2

/-- The sum `e_i + e_j` is a sum of simple roots. -/
theorem add_mem_closure (e : Fin n → M) (i j : Fin n) :
    e i + e j ∈ AddSubmonoid.closure (Set.range (simpleRootC e)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have h2 : simpleRootC e (Fin.last m) ∈ AddSubmonoid.closure (Set.range (simpleRootC e)) :=
    AddSubmonoid.subset_closure (Set.mem_range_self _)
  rw [simpleRootC, dif_neg (by simp)] at h2
  have h := add_mem (add_mem (sub_mem_closure e (Fin.le_last i)) (sub_mem_closure e (Fin.le_last j)))
    h2
  convert h using 1
  module

/-- Property. The simple roots of type `C` form a base: each root is a sum of simple roots or the
negative of such a sum. -/
theorem simpleRootC_base (e : Fin n → M) {x : M} (hx : x ∈ typeC e) :
    x ∈ AddSubmonoid.closure (Set.range (simpleRootC e)) ∨
      -x ∈ AddSubmonoid.closure (Set.range (simpleRootC e)) := by
  rcases hx with ⟨i, j, -, s, t, rfl⟩ | ⟨i, s, rfl⟩
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl
    · exact Or.inl (by simpa using add_mem_closure e i j)
    · rcases le_total i j with h | h
      · exact Or.inl (by simpa [sub_eq_add_neg] using sub_mem_closure e h)
      · exact Or.inr (by simpa [sub_eq_add_neg] using sub_mem_closure e h)
    · rcases le_total i j with h | h
      · exact Or.inr (by simpa [sub_eq_add_neg, add_comm] using sub_mem_closure e h)
      · exact Or.inl (by simpa [sub_eq_add_neg, add_comm] using sub_mem_closure e h)
    · exact Or.inr (by simpa [add_comm] using add_mem_closure e i j)
  · have h := add_mem_closure e i i
    rw [← two_smul ℕ] at h
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)

/-- Property. The integers `2(α_i, α_j)/(α_j, α_j)` of the simple roots of type `C` are the entries
of the Cartan matrix of type `C`. -/
theorem simpleRootC_cartanMatrix (i j : Fin n) :
    2 * (simpleRootC (std (Fin n)) i ⬝ᵥ simpleRootC (std (Fin n)) j) =
      CartanMatrix.C n i j *
        (simpleRootC (std (Fin n)) j ⬝ᵥ simpleRootC (std (Fin n)) j) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [simpleRootC, simpleRootC, CartanMatrix.C, Matrix.of_apply]
  simp only [Fin.ext_iff]
  split_ifs <;>
    simp only [std, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      single_one_dotProduct, Pi.single_apply, Fin.ext_iff] <;>
    split_ifs <;> first | omega | norm_num

/-- Property. The simple roots of type `C` in the standard basis are those of the classical series
of quantum groups. -/
theorem simpleRootC_eq_classicalSeries (i : Fin n) :
    simpleRootC (std (Fin n)) i = ClassicalSeries.C.simpleRoot n i := by
  funext l
  have hi := i.isLt
  have hl := l.isLt
  unfold simpleRootC ClassicalSeries.simpleRoot
  split_ifs <;> simp [std, Pi.single_apply, Fin.ext_iff] <;> omega

end Base
end Published2.ClassicalRootsSanity

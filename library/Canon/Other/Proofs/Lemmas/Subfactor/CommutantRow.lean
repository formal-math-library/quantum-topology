import Canon.Other.Proofs.Lemmas.Subfactor.RowFiniteDimensional
import Canon.Other.Proofs.Lemmas.Subfactor.TowerMarkov
import Canon.Other.Proofs.Subfactor.HigherRelativeCommutant

/-!
# The two rows of higher relative commutants as row data

In a Jones tower the Markov property and the push-down restrict to the commutants of an earlier
algebra, so both rows `N′ ∩ M_k` and `M′ ∩ M_k` are row data and finite dimensional. The
inclusions, projections and traces of the rows are arguments, given by their values in the tower.

## Main results

* `Canon.Subfactor.JonesTower.isRowData_zero`, `isRowData_one`
* `Canon.Subfactor.JonesTower.finiteDimensional_zero`, `finiteDimensional_one`
* `Canon.Subfactor.JonesTower.isTracialMarkovTower_zero`, `isTracialMarkovTower_one`
-/

open scoped ComplexOrder ENNReal

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- An image of an earlier algebra two levels up is the image of its image. -/
theorem inclLE_add_two {m n : ℕ} (h : m ≤ n) (a : T.obj m) :
    T.inclLE (show m ≤ n + 2 by omega) a = T.incl (n + 1) (T.incl n (T.inclLE h a)) := by
  rw [T.inclLE_succ (show m ≤ n + 1 by omega), T.inclLE_succ h]
  rfl

/-- The Jones projection `e_{n+1}` commutes with the algebras up to `P_n`. -/
theorem commute_proj_inclLE {m n : ℕ} (h : m ≤ n) (a : T.obj m) :
    T.proj n * T.inclLE (show m ≤ n + 2 by omega) a =
      T.inclLE (show m ≤ n + 2 by omega) a * T.proj n := by
  rw [T.inclLE_add_two h, T.proj_mul_incl_incl]

/-- The push-down keeps an element in the commutant of an earlier algebra. -/
theorem exists_pushdown_mem {m n : ℕ} (h : m ≤ n) {x : T.obj (n + 2)}
    (hx : x ∈ T.higherRelativeCommutant (show m ≤ n + 2 by omega)) :
    ∃ y ∈ T.higherRelativeCommutant (show m ≤ n + 1 by omega),
      x * T.proj n = T.incl (n + 1) y * T.proj n := by
  have hP := T.isBasicConstruction n
  obtain ⟨y, hy⟩ := hP.exists_mul_proj_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub n) x
  refine ⟨y, (T.mem_higherRelativeCommutant_iff _ y).2 fun a => hP.ι_mul_proj_injective ?_, hy⟩
  have hx' := (T.mem_higherRelativeCommutant_iff _ _).1 hx a
  rw [T.inclLE_add_two h] at hx'
  rw [T.inclLE_succ h, StarAlgHom.comp_apply, map_mul, map_mul, mul_assoc, ← hy, ← mul_assoc, hx',
    mul_assoc, ← T.proj_mul_incl_incl, ← mul_assoc, hy, mul_assoc, T.proj_mul_incl_incl, mul_assoc]

/-- The corner of a Jones projection in the commutant of an earlier algebra comes from two levels
below. -/
theorem exists_corner_mem {m n : ℕ} (h : m ≤ n) {y : T.obj (n + 1)}
    (hy : y ∈ T.higherRelativeCommutant (show m ≤ n + 1 by omega)) :
    ∃ z ∈ T.higherRelativeCommutant h,
      T.proj n * T.incl (n + 1) y * T.proj n = T.incl (n + 1) (T.incl n z) * T.proj n := by
  have hP := T.isBasicConstruction n
  obtain ⟨z, hz⟩ : ((T.sub n).condExp y : T.obj (n + 1)) ∈ Set.range (T.incl n) :=
    T.coe_sub n ▸ ((T.sub n).condExp y).2
  have hey : T.proj n * T.incl (n + 1) y * T.proj n =
      T.incl (n + 1) (T.incl n z) * T.proj n := by
    rw [hP.proj_mul_ι_mul_proj, hz]
  refine ⟨z, (T.mem_higherRelativeCommutant_iff _ z).2 fun a =>
    injective_of_tr_eq _ (T.tr_incl n) (hP.ι_mul_proj_injective ?_), hey⟩
  have hy' := (T.mem_higherRelativeCommutant_iff _ _).1 hy a
  rw [T.inclLE_succ h, StarAlgHom.comp_apply] at hy'
  rw [map_mul, map_mul, map_mul, map_mul, mul_assoc, ← hey, ← mul_assoc, ← mul_assoc,
    ← T.proj_mul_incl_incl, mul_assoc (T.proj n), ← map_mul, hy', map_mul, ← mul_assoc,
    mul_assoc _ _ (T.proj n), ← T.proj_mul_incl_incl, ← mul_assoc, hey, mul_assoc,
    T.proj_mul_incl_incl, mul_assoc]

/-- The commutant of an algebra in itself consists of scalars. -/
theorem exists_algebraMap_eq_self (n : ℕ) (q : T.higherRelativeCommutant (le_refl n)) :
    ∃ c : ℂ, algebraMap ℂ (T.higherRelativeCommutant (le_refl n)) c = q := by
  have hc : (q : T.obj n) ∈ Set.center (T.obj n) := Semigroup.mem_center_iff.2 fun a => by
    simpa using (T.mem_higherRelativeCommutant_iff le_rfl q.1).1 q.2 a
  rw [IIOneFactor.center_eq] at hc
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, Subtype.ext hc⟩

section zero

variable (ι : ∀ k, T.higherRelativeCommutant (Nat.zero_le k) →⋆ₐ[ℂ]
    T.higherRelativeCommutant (Nat.zero_le (k + 1)))
  (e : ∀ k, T.higherRelativeCommutant (Nat.zero_le (k + 2)))
  (φ : ∀ k, T.higherRelativeCommutant (Nat.zero_le k) →ₗ[ℂ] ℂ)
  (hι : ∀ k x, (ι k x : T.obj (k + 1)) = T.incl k x)
  (he : ∀ k, (e k : T.obj (k + 2)) = T.proj k)
  (hφ : ∀ k x, φ k x = tr (x : T.obj k))

include hι he hφ

/-- The row `N′ ∩ M_{k-1}` of a Jones tower is row data. -/
theorem isRowData_zero :
    IsRowData (A := fun k => T.higherRelativeCommutant (Nat.zero_le k)) e ι φ
      N.index.toReal⁻¹ where
  pos := T.inv_index_pos
  trace_mul_comm k x y := by
    rw [hφ, hφ, MulMemClass.coe_mul, MulMemClass.coe_mul]
    exact tr_mul_comm _ _
  trace_pos k x hx := by
    rw [hφ, MulMemClass.coe_mul, StarMemClass.coe_star]
    exact tr_star_mul_self_pos (x : T.obj k) fun h => hx (Subtype.ext h)
  trace_map k x := by rw [hφ, hφ, hι, T.tr_incl]
  isStarProjection k :=
    ⟨Subtype.ext (by rw [MulMemClass.coe_mul, he]; exact (T.isBasicConstruction k).proj_mul_self),
      Subtype.ext (by rw [StarMemClass.coe_star, he]; exact (T.isBasicConstruction k).proj_star)⟩
  commute k r := Subtype.ext (by
    simp only [MulMemClass.coe_mul, hι, he]
    exact T.proj_mul_incl_incl k r)
  mul_succ_mul k := Subtype.ext (by
    simp only [MulMemClass.coe_mul, SetLike.val_smul, hι, he]
    exact T.proj_mul_proj_succ_mul_proj k)
  pushdown k x := by
    obtain ⟨y, hy, hxy⟩ := T.exists_pushdown_mem (Nat.zero_le k) x.2
    exact ⟨⟨y, hy⟩, Subtype.ext (by simp only [MulMemClass.coe_mul, hι, he]; exact hxy)⟩
  corner k y := by
    obtain ⟨z, hz, hyz⟩ := T.exists_corner_mem (Nat.zero_le k) y.2
    exact ⟨⟨z, hz⟩, Subtype.ext (by simp only [MulMemClass.coe_mul, hι, he]; exact hyz)⟩
  markov k y := by
    rw [hφ, hφ, MulMemClass.coe_mul, hι, he]
    exact T.tr_incl_mul_proj k y

/-- The algebras `N′ ∩ M_{k-1}` are finite dimensional. -/
theorem finiteDimensional_zero (k : ℕ) :
    FiniteDimensional ℂ (T.higherRelativeCommutant (Nat.zero_le k)) := by
  induction k with
  | zero =>
    exact Module.Finite.of_surjective (Algebra.linearMap ℂ _) (T.exists_algebraMap_eq_self 0)
  | succ k ih => exact (T.isRowData_zero ι e φ hι he hφ).finiteDimensional_succ

/-- The row is a tracial Markov tower. -/
theorem isTracialMarkovTower_zero :
    IsTracialMarkovTower (A := fun k => T.higherRelativeCommutant (Nat.zero_le k)) e ι φ
      N.index.toReal⁻¹ where
  __ := T.isRowData_zero ι e φ hι he hφ
  finiteDimensional := T.finiteDimensional_zero ι e φ hι he hφ
  trace_one _ := (hφ _ 1).trans tr_one
  succ_mul_succ := (T.isRowData_zero ι e φ hι he hφ).proj_mul_map_proj_mul_proj
  proj_mul_mul_proj := (T.isRowData_zero ι e φ hι he hφ).exists_expectation

end zero

section one

variable (ι : ∀ k, T.higherRelativeCommutant (Nat.le_add_left 1 k) →⋆ₐ[ℂ]
    T.higherRelativeCommutant (Nat.le_add_left 1 (k + 1)))
  (e : ∀ k, T.higherRelativeCommutant (Nat.le_add_left 1 (k + 2)))
  (φ : ∀ k, T.higherRelativeCommutant (Nat.le_add_left 1 k) →ₗ[ℂ] ℂ)
  (hι : ∀ k x, (ι k x : T.obj (k + 2)) = T.incl (k + 1) x)
  (he : ∀ k, (e k : T.obj (k + 3)) = T.proj (k + 1))
  (hφ : ∀ k x, φ k x = tr (x : T.obj (k + 1)))

include hι he hφ

/-- The row `M′ ∩ M_k` of a Jones tower is row data, with the same parameter. -/
theorem isRowData_one :
    IsRowData (A := fun k => T.higherRelativeCommutant (Nat.le_add_left 1 k)) e ι φ
      N.index.toReal⁻¹ where
  pos := T.inv_index_pos
  trace_mul_comm k x y := by
    rw [hφ, hφ, MulMemClass.coe_mul, MulMemClass.coe_mul]
    exact tr_mul_comm _ _
  trace_pos k x hx := by
    rw [hφ, MulMemClass.coe_mul, StarMemClass.coe_star]
    exact tr_star_mul_self_pos (x : T.obj (k + 1)) fun h => hx (Subtype.ext h)
  trace_map k x := by rw [hφ, hφ, hι, T.tr_incl]
  isStarProjection k :=
    ⟨Subtype.ext (by
        rw [MulMemClass.coe_mul, he]; exact (T.isBasicConstruction (k + 1)).proj_mul_self),
      Subtype.ext (by
        rw [StarMemClass.coe_star, he]; exact (T.isBasicConstruction (k + 1)).proj_star)⟩
  commute k r := Subtype.ext (by
    simp only [MulMemClass.coe_mul, hι, he]
    exact T.proj_mul_incl_incl (k + 1) r)
  mul_succ_mul k := Subtype.ext (by
    simp only [MulMemClass.coe_mul, SetLike.val_smul, hι, he]
    exact T.proj_mul_proj_succ_mul_proj (k + 1))
  pushdown k x := by
    obtain ⟨y, hy, hxy⟩ := T.exists_pushdown_mem (Nat.le_add_left 1 k) x.2
    exact ⟨⟨y, hy⟩, Subtype.ext (by simp only [MulMemClass.coe_mul, hι, he]; exact hxy)⟩
  corner k y := by
    obtain ⟨z, hz, hyz⟩ := T.exists_corner_mem (Nat.le_add_left 1 k) y.2
    exact ⟨⟨z, hz⟩, Subtype.ext (by simp only [MulMemClass.coe_mul, hι, he]; exact hyz)⟩
  markov k y := by
    rw [hφ, hφ, MulMemClass.coe_mul, hι, he]
    exact T.tr_incl_mul_proj (k + 1) y

/-- The algebras `M′ ∩ M_k` are finite dimensional. -/
theorem finiteDimensional_one (k : ℕ) :
    FiniteDimensional ℂ (T.higherRelativeCommutant (Nat.le_add_left 1 k)) := by
  induction k with
  | zero =>
    exact Module.Finite.of_surjective (Algebra.linearMap ℂ _) (T.exists_algebraMap_eq_self 1)
  | succ k ih => exact (T.isRowData_one ι e φ hι he hφ).finiteDimensional_succ

/-- The row is a tracial Markov tower. -/
theorem isTracialMarkovTower_one :
    IsTracialMarkovTower (A := fun k => T.higherRelativeCommutant (Nat.le_add_left 1 k)) e ι φ
      N.index.toReal⁻¹ where
  __ := T.isRowData_one ι e φ hι he hφ
  finiteDimensional := T.finiteDimensional_one ι e φ hι he hφ
  trace_one _ := (hφ _ 1).trans tr_one
  succ_mul_succ := (T.isRowData_one ι e φ hι he hφ).proj_mul_map_proj_mul_proj
  proj_mul_mul_proj := (T.isRowData_one ι e φ hι he hφ).exists_expectation

end one

end Canon.Subfactor.JonesTower

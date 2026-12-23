/-
Tests for reducible and breakable vectors of an integral lattice.
-/
import Canon.Published3.LinearAlgebra.LatticeVectors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.NormNum

/-!
# Tests for reducible and breakable vectors

* Isometries and signs do not matter. A vector of least norm outside a subgroup is irreducible, and
  the irreducible vectors generate the lattice.
* In `ℤⁿ` the irreducible vectors are `0` and the vectors `± e_i`.
* A breakable vector has norm at least four. The sum of the two vertices of norm three of a linear
  lattice is breakable and irreducible; no vector of `ℤ` is breakable, but `2` is reducible.
-/

namespace Published3

open LinearMap (BilinForm)

variable {L L' : Type*} [AddCommGroup L] [AddCommGroup L'] {B : BilinForm ℤ L}

/-- Property. An isometry preserves reducible vectors. -/
theorem isReducibleVector_map_iff {B' : BilinForm ℤ L'} (f : L ≃ₗ[ℤ] L')
    (hf : ∀ x y, B' (f x) (f y) = B x y) (v : L) :
    IsReducibleVector B' (f v) ↔ IsReducibleVector B v := by
  constructor
  · rintro ⟨x, y, hx, hy, h, hB⟩
    refine ⟨f.symm x, f.symm y, by simpa using hx, by simpa using hy, ?_, ?_⟩
    · rw [← map_add, ← h, f.symm_apply_apply]
    · rw [← hf]
      simpa using hB
  · rintro ⟨x, y, hx, hy, rfl, hB⟩
    exact ⟨f x, f y, by simpa using hx, by simpa using hy, map_add f x y, by rwa [hf]⟩

/-- Property. An isometry preserves breakable vectors. -/
theorem isBreakableVector_map_iff {B' : BilinForm ℤ L'} (f : L ≃ₗ[ℤ] L')
    (hf : ∀ x y, B' (f x) (f y) = B x y) (v : L) :
    IsBreakableVector B' (f v) ↔ IsBreakableVector B v := by
  constructor
  · rintro ⟨x, y, hx, hy, h, hB⟩
    refine ⟨f.symm x, f.symm y, by simpa [← hf] using hx, by simpa [← hf] using hy, ?_, ?_⟩
    · rw [← map_add, ← h, f.symm_apply_apply]
    · rw [← hf]
      simpa using hB
  · rintro ⟨x, y, hx, hy, rfl, hB⟩
    exact ⟨f x, f y, by rwa [hf], by rwa [hf], map_add f x y, by rwa [hf]⟩

/-- The norm of a sum. -/
theorem norm_add_eq (hs : ∀ x y, B x y = B y x) (x y : L) :
    B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
  simp only [map_add, LinearMap.add_apply, hs y x]
  ring

/-- Property. A vector of least norm outside a subgroup is irreducible. -/
theorem not_isReducibleVector_of_minimal (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (W : AddSubgroup L) {v : L} (hv : v ∉ W)
    (hmin : ∀ w ∉ W, B v v ≤ B w w) : ¬ IsReducibleVector B v := by
  rintro ⟨x, y, hx, hy, rfl, hB⟩
  rw [norm_add_eq hs] at hmin
  by_cases hxW : x ∈ W
  · have := hmin y fun hyW => hv (W.add_mem hxW hyW)
    linarith [hp x hx]
  · linarith [hmin x hxW, hp y hy]

/-- Property. The irreducible vectors generate the lattice. -/
theorem closure_irreducible (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x) :
    AddSubgroup.closure {v | ¬ IsReducibleVector B v} = ⊤ := by
  by_contra h
  obtain ⟨v, hv⟩ : ∃ v, v ∉ AddSubgroup.closure {v | ¬ IsReducibleVector B v} := by
    by_contra h'
    push Not at h'
    exact h (eq_top_iff.2 fun v _ => h' v)
  have hn : ∀ w, 0 ≤ B w w := fun w => by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hp w hw).le
  obtain ⟨v, hv, hmin⟩ := (measure fun w : L => (B w w).toNat).wf.has_min
    {v | v ∉ AddSubgroup.closure {v | ¬ IsReducibleVector B v}} ⟨v, hv⟩
  refine hv (AddSubgroup.subset_closure (not_isReducibleVector_of_minimal hs hp _ hv
    fun w hw => ?_))
  have : ¬ (B w w).toNat < (B v v).toNat := hmin w hw
  have h1 := hn w
  have h2 := hn v
  omega

/-- Example. In `ℤⁿ` with the dot product the irreducible vectors are `0` and the `± e_i`. -/
theorem not_isReducibleVector_dotProduct {n : ℕ} (v : Fin n → ℤ) :
    ¬ IsReducibleVector (dotProductBilin ℤ ℤ) v ↔
      v = 0 ∨ ∃ i, v = Pi.single i 1 ∨ v = -Pi.single i 1 := by
  have hp : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact (mul_self_pos.2 hi).trans_le (Finset.single_le_sum (f := fun i => x i * x i)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
    have hs : Int.sign (v i) = 1 ∨ Int.sign (v i) = -1 := by
      rcases lt_or_gt_of_ne hi with h | h
      · exact .inr (Int.sign_eq_neg_one_of_neg h)
      · exact .inl (Int.sign_eq_one_of_pos h)
    refine h ⟨Pi.single i (Int.sign (v i)), v - Pi.single i (Int.sign (v i)), ?_, ?_, by simp, ?_⟩
    · rcases hs with h | h <;> simp [h]
    · intro h0
      rcases hs with h | h <;> rw [h, sub_eq_zero] at h0
      · exact (hc.2 i).1 h0
      · exact (hc.2 i).2 (by rw [h0, Pi.single_neg])
    · show 0 ≤ Pi.single i (Int.sign (v i)) ⬝ᵥ (v - Pi.single i (Int.sign (v i)))
      rw [single_dotProduct, Pi.sub_apply, Pi.single_eq_same]
      rcases lt_or_gt_of_ne hi with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]
        simp only [Pi.zero_apply] at h
        linarith
      · rw [Int.sign_eq_one_of_pos h]
        simp only [Pi.zero_apply] at h
        linarith
  · rintro hv ⟨x, y, hx, hy, h, hB⟩
    have h1 : v ⬝ᵥ v ≤ 1 := by
      rcases hv with rfl | ⟨i, rfl | rfl⟩ <;> simp
    have h2 := hp x hx
    have h3 := hp y hy
    have h4 : v ⬝ᵥ v = x ⬝ᵥ x + y ⬝ᵥ y + 2 * x ⬝ᵥ y := by
      rw [h, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]
      ring
    have h5 : 0 ≤ x ⬝ᵥ y := hB
    linarith

/-- Property. A breakable vector has norm at least four. -/
theorem IsBreakableVector.four_le (hs : ∀ x y, B x y = B y x) {v : L}
    (hv : IsBreakableVector B v) : 4 ≤ B v v := by
  obtain ⟨x, y, hx, hy, rfl, h⟩ := hv
  rw [norm_add_eq hs, h]
  linarith

/-- Example. In the lattice with two basis vectors of norm three that pair to `-1` their sum is
breakable but irreducible, and the first of them is neither breakable nor reducible. -/
theorem isBreakableVector_linear {B : BilinForm ℤ (Fin 2 → ℤ)}
    (hB : B = Matrix.toBilin' !![3, -1; -1, 3]) :
    IsBreakableVector B ![1, 1] ∧ ¬ IsReducibleVector B ![1, 1] ∧ ¬ IsBreakableVector B ![1, 0] ∧
      ¬ IsReducibleVector B ![1, 0] := by
  have hv : ∀ x y, B x y = 3 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 3 * x 1 * y 1 := fun x y => by
    rw [hB, Matrix.toBilin'_apply]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hs : ∀ x y, B x y = B y x := fun x y => by
    rw [hv, hv]
    ring
  have hp : ∀ x, x ≠ 0 → 3 ≤ B x x := fun x hx => by
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext (Fin.forall_fin_two.2 h))
    have h1 : 0 < x 0 * x 0 + x 1 * x 1 := by
      rcases h with h | h
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h)
    have h2 : B x x = 2 * (x 0 * x 0 + x 1 * x 1) + (x 0 - x 1) * (x 0 - x 1) := by
      rw [hv]
      ring
    rcases eq_or_ne (x 0) (x 1) with h3 | h3
    · rw [h3] at h1 h2
      omega
    · have := mul_self_pos.2 (sub_ne_zero.2 h3)
      omega
  have hr : ∀ v, B v v < 6 → ¬ IsReducibleVector B v := by
    rintro v h ⟨x, y, hx, hy, rfl, h0⟩
    rw [norm_add_eq hs] at h
    linarith [hp x hx, hp y hy]
  refine ⟨⟨![1, 0], ![0, 1], by simp [hv], by simp [hv], by simp, by simp [hv]⟩,
    hr _ (by simp [hv]), fun h => ?_, hr _ (by simp [hv])⟩
  have := h.four_le hs
  simp [hv] at this

/-- Example. In `ℤ` the vector `2` is reducible, and no vector is breakable. -/
theorem isReducibleVector_two :
    IsReducibleVector (LinearMap.mul ℤ ℤ) 2 ∧ ∀ v, ¬ IsBreakableVector (LinearMap.mul ℤ ℤ) v := by
  refine ⟨⟨1, 1, one_ne_zero, one_ne_zero, rfl, by simp⟩, ?_⟩
  rintro v ⟨x, y, hx, hy, -, h⟩
  simp only [LinearMap.mul_apply'] at hx hy h
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h with rfl | rfl <;> norm_num at hx

end Published3

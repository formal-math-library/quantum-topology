/-
Tests for the types and bases of the root systems of Lie superalgebras.
-/
import Canon.Lemmas.Links2.SuperRootSystem.Examples
import Canon.Lie.Root
import Canon.Published2.SuperRootSystem.Types
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Tests for the types and bases of the root systems of Lie superalgebras

The roots of `osp(2|2)` are `±2δ` and `±ε ± δ`, with the base `ε - δ`, `2δ`. In `G(3)` the roots
`±δ` are odd but not isotropic.
-/

namespace Published2.SuperRootSystem.TypesSanity

open ClassicalRoots ExceptionalRoots

/-- A property of one of the two signs. -/
private theorem exists_sign {P : ℤˣ → Prop} : (∃ s, P s) ↔ P 1 ∨ P (-1) :=
  ⟨fun ⟨s, hs⟩ => by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hs],
    fun h => h.elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩⟩

section Properties

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {Φ : ZMod 2 → Set V} {m n : ℕ}

/-- **Property.** The odd roots of `osp(2m|2n)` are isotropic. -/
theorem apply_self_eq_zero_of_odd (h : IsTypeD B Φ m n) {β : V} (hβ : β ∈ Φ 1) : B β β = 0 := by
  obtain ⟨c, ε, δ, -, h1, h2, h3, -, h5⟩ := h
  rw [h5] at hβ
  obtain ⟨i, j, s, t, rfl⟩ := hβ
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [h1, h2, h3]

/-- The square length of the roots of type `D` in an orthogonal frame. -/
theorem apply_self_of_mem_typeD {r : ℕ} {b : K} {e : Fin r → V}
    (h : ∀ i j, B (e i) (e j) = if i = j then b else 0) {β : V} (hβ : β ∈ typeD e) :
    B β β = 2 * b := by
  obtain ⟨i, j, hij, s, t, rfl⟩ := hβ
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [h, hij, hij.symm, two_mul]

/-- **Property.** The even roots of `osp(2m|2n)` are not isotropic in characteristic zero. -/
theorem apply_self_ne_zero_of_even [CharZero K] (h : IsTypeD B Φ m n) {β : V} (hβ : β ∈ Φ 0) :
    B β β ≠ 0 := by
  obtain ⟨c, ε, δ, hc, h1, h2, -, h4, -⟩ := h
  rw [h4] at hβ
  rcases hβ with hβ | hβ | ⟨j, s, rfl⟩
  · simpa [apply_self_of_mem_typeD h1 hβ] using hc
  · simpa [apply_self_of_mem_typeD h2 hβ] using hc
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h2, hc]

/-- **Property.** An odd root of `G(3)` is isotropic unless its double is an even root. -/
theorem apply_self_eq_zero_or_of_isTypeG (h : IsTypeG B Φ) {β : V} (hβ : β ∈ Φ 1) :
    B β β = 0 ∨ 2 • β ∈ Φ 0 := by
  obtain ⟨c, ε, δ, -, -, h1, h2, h3, h4, h5⟩ := h
  rw [h5] at hβ
  rcases hβ with ⟨s, rfl⟩ | ⟨i, s, t, rfl⟩
  · rw [h4]
    exact .inr (.inr ⟨s, smul_comm _ _ _⟩)
  · rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [h1, h2, h3]

/-- **Property.** The even roots of `G(3)` are not isotropic in characteristic zero. -/
theorem apply_self_ne_zero_of_isTypeG [CharZero K] (h : IsTypeG B Φ) {β : V} (hβ : β ∈ Φ 0) :
    B β β ≠ 0 := by
  obtain ⟨c, ε, δ, hc, -, h1, h2, -, h4, -⟩ := h
  rw [h4] at hβ
  rcases hβ with (⟨i, j, hij, rfl⟩ | ⟨i, s, rfl⟩) | ⟨s, rfl⟩
  · have h5 : B (ε i - ε j) (ε i - ε j) = -6 * c := by
      simp [h1, hij, hij.symm]
      ring
    rw [h5]
    exact mul_ne_zero (by norm_num) hc
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h1, hc]
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h2, hc]

end Properties

/-- **Example.** The roots of `osp(2|2)` form the root system of type `D(1,1)`. -/
theorem isTypeD_plane : IsTypeD planeForm planeRoots 1 1 := by
  refine ⟨1, fun _ => ![1, 0], fun _ => ![0, 1], one_ne_zero, fun i j => ?_, fun i j => ?_,
    fun i j => ?_, ?_, ?_⟩
  · rw [if_pos (Subsingleton.elim i j)]
    simp [planeForm_apply]
  · rw [if_pos (Subsingleton.elim i j)]
    simp [planeForm_apply]
  · constructor <;> simp [planeForm_apply]
  · ext x
    simp [planeRoots, typeC, typeD, exists_sign]
  · ext x
    simp [planeRoots, exists_sign, or_assoc]

/-- **Non-example.** With a positive definite form the same vectors are not the roots of
`osp(2|2)`. -/
theorem not_isTypeD_dot :
    ¬ IsTypeD (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ)) planeRoots 1 1 := by
  intro h
  have h1 := apply_self_eq_zero_of_odd h (β := ![1, 1]) (.inl rfl)
  norm_num [Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.one_apply] at h1

/-- **Example.** The roots of `G(3)` in coordinates: there are `14` even and `14` odd roots. -/
theorem isTypeG_space : IsTypeG spaceForm spaceRoots := by
  refine ⟨1, spaceVector, ![0, 0, 1], one_ne_zero, ?_, fun i j => ?_, ?_, fun i => ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three, spaceVector]
  · fin_cases i <;> fin_cases j <;> simp [spaceForm_apply, spaceVector] <;> norm_num
  · simp [spaceForm_apply]
  · fin_cases i <;> simp [spaceForm_apply, spaceVector]
  · ext x
    simp [spaceRoots, gThreeEven, typeA, Fin.exists_fin_succ, exists_sign, spaceVector, or_assoc]
    norm_num
  · ext x
    simp [spaceRoots, gThreeOdd, Fin.exists_fin_succ, exists_sign, spaceVector, or_assoc]

/-- **Non-example.** With a definite form the same vectors are not the roots of `G(3)`. -/
theorem not_isTypeG_definite :
    ¬ IsTypeG (Matrix.toBilin' !![-2, 1, 0; 1, -2, 0; 0, 0, (-2 : ℚ)]) spaceRoots := by
  intro h
  rcases apply_self_eq_zero_or_of_isTypeG h (β := ![1, 0, 1]) (.inr (.inr (.inl rfl))) with h1 | h1
  · simp [Matrix.toBilin'_apply, Fin.sum_univ_three] at h1
  · norm_num [spaceRoots] at h1

/-- **Example.** The roots `ε - δ` and `2δ` are a base. -/
theorem isBase_plane : IsBase ℚ (planeRoots 0 ∪ planeRoots 1) ![![1, -1], ![0, 2]] := by
  refine ⟨fun i => ?_, LinearIndependent.pair_iff.2 fun s t h => ?_, fun β hβ => ?_⟩
  · fin_cases i
    · exact .inr (.inr (.inl rfl))
    · exact .inl (.inl rfl)
  · have h0 : s * 1 + t * 0 = 0 := congrFun h 0
    have h1 : s * -1 + t * 2 = 0 := congrFun h 1
    constructor <;> linarith
  · rcases hβ with (rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact ⟨![0, 1], .inl (by decide), by simp⟩
    · exact ⟨![0, -1], .inr (by decide), by simp⟩
    · exact ⟨![1, 1], .inl (by decide), by simp; norm_num⟩
    · exact ⟨![1, 0], .inl (by decide), by simp⟩
    · exact ⟨![-1, 0], .inr (by decide), by simp⟩
    · exact ⟨![-1, -1], .inr (by decide), by simp; norm_num⟩

/-- **Non-example.** The roots `ε - δ` and `ε + δ` are not a base: the root `2δ` is their
difference. -/
theorem not_isBase_plane : ¬ IsBase ℚ (planeRoots 0 ∪ planeRoots 1) ![![1, -1], ![1, 1]] := by
  intro h
  obtain ⟨c, hc, h1⟩ := h.2.2 ![0, 2] (.inl (.inl rfl))
  have h2 : (0 : ℚ) = c 0 + c 1 := by simpa [Fin.sum_univ_two] using congrFun h1 0
  have h3 : (2 : ℚ) = -c 0 + c 1 := by simpa [Fin.sum_univ_two] using congrFun h1 1
  have h4 : c 1 = 1 := by exact_mod_cast (by linarith : (c 1 : ℚ) = 1)
  have h5 : c 0 = -1 := by exact_mod_cast (by push_cast; linarith : (c 0 : ℚ) = ((-1 : ℤ) : ℚ))
  rcases hc with hc | hc
  · exact absurd (hc 0) (by rw [h5]; decide)
  · exact absurd (hc 1) (by rw [h4]; decide)

/-- **Non-example.** The roots `ε - δ`, `2δ` and `ε + δ` are not a base: they are linearly
dependent. -/
theorem not_isBase_dependent :
    ¬ IsBase ℚ (planeRoots 0 ∪ planeRoots 1) ![![1, -1], ![0, 2], ![1, 1]] := by
  intro h
  have h1 := Fintype.linearIndependent_iff.1 h.2.1 ![1, 1, -1] (by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
    norm_num) 0
  exact one_ne_zero h1

/-- **Link.** For a Lie algebra the bases are those of the roots of a Cartan subalgebra. -/
theorem isRootBase_iff {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Fintype ι] (H : LieSubalgebra K L) (α : ι → Module.Dual K H) :
    H.IsRootBase α ↔ H.IsCartanSubalgebra ∧ IsBase K {β | H.IsRootOf ⊤ β} α :=
  Iff.rfl

end Published2.SuperRootSystem.TypesSanity

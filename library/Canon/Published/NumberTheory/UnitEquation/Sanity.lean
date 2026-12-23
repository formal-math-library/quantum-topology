import Canon.Published.NumberTheory.UnitEquation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests of solutions of the S-unit equation
-/

namespace Published.UnitEquationTest

open IsDedekindDomain UnitEquation

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} {ι : Type*} [Fintype ι]

/-- A root of unity is an `S`-unit for every `S`. -/
theorem mem_unit_of_pow_eq_one {u : Kˣ} {n : ℕ} (hn : n ≠ 0) (hu : u ^ n = 1) : u ∈ S.unit K := by
  intro v _
  have h : v.valuation K (u : K) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]
  exact (pow_eq_one_iff_left hn).1 h

/-- In one unknown the only solution of `x = 1` is `1`. -/
theorem one_unknown (x : Fin 1 → Kˣ) : IsNondegenerateSolution S 1 x ↔ x = 1 := by
  constructor
  · intro h
    funext i
    fin_cases i
    exact Units.ext (by simpa using h.sum_eq_one)
  · rintro rfl
    refine ⟨fun _ => one_mem _, by simp, fun I hI => ?_⟩
    obtain rfl := (Finset.eq_univ_iff_forall (s := I)).2 fun j => by
      obtain ⟨i, hi⟩ := hI
      exact Subsingleton.elim i j ▸ hi
    simp

/-- In two unknowns every solution in `S`-units is non-degenerate. -/
theorem two_unknowns (x : Fin 2 → Kˣ) :
    IsNondegenerateSolution S 1 x ↔ (∀ i, x i ∈ S.unit K) ∧ (x 0 + x 1 : K) = 1 := by
  refine ⟨fun h => ⟨h.mem_unit, by simpa using h.sum_eq_one⟩,
    fun h => ⟨h.1, by simpa using h.2, fun I hI => ?_⟩⟩
  fin_cases I
  · simp at hI
  · simp
  · simp
  · simp [h.2]

/-- A primitive sixth root of unity and its inverse solve `x₁ + x₂ = 1` in units of the ring of
integers of a number field. -/
theorem sixth_root (K : Type*) [Field K] [NumberField K] (ζ : Kˣ)
    (hζ : IsPrimitiveRoot (ζ : K) 6) :
    IsNondegenerateSolution (∅ : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))) 1
      ![ζ, ζ⁻¹] := by
  have h6 : ζ ^ 6 = 1 := Units.ext (by simpa using hζ.pow_eq_one)
  refine (two_unknowns _).2 ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact mem_unit_of_pow_eq_one (by norm_num) h6
    · exact inv_mem (mem_unit_of_pow_eq_one (by norm_num) h6)
  · have h3 : (ζ : K) ^ 3 = -1 := by
      refine (mul_self_eq_one_iff.1 ?_).resolve_left
        (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
      rw [← pow_add, hζ.pow_eq_one]
    have h1 : (ζ : K) + 1 ≠ 0 := fun h => by
      refine hζ.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num) ?_
      rw [eq_neg_of_add_eq_zero_left h]
      norm_num
    have h2 : (ζ : K) ^ 2 - ζ + 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : ((ζ : K) + 1) * (ζ ^ 2 - ζ + 1) = 0)).resolve_left h1
      linear_combination h3
    have h0 : (ζ : K) ≠ 0 := ζ.ne_zero
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination h2

/-- The solutions `(1, u, -u)` of `x₁ + x₂ + x₃ = 1`, one for every `S`-unit, are degenerate. -/
theorem degenerate (u : Kˣ) :
    (∑ i, ((![1, u, -u] : Fin 3 → Kˣ) i : K)) = 1 ∧
      ¬ IsNondegenerateSolution S 1 ![1, u, -u] := by
  refine ⟨by simp [Fin.sum_univ_three], fun h => ?_⟩
  exact h.subsum_ne_zero {1, 2} ⟨1, by simp⟩ (by simp)

/-- Coefficients that are `S`-units can be moved into the unknowns. -/
theorem coefficients (c x : ι → Kˣ) (hc : ∀ i, c i ∈ S.unit K) :
    IsNondegenerateSolution S (fun i => (c i : K)) x ↔
      IsNondegenerateSolution S 1 fun i => c i * x i := by
  refine ⟨fun h => ⟨fun i => mul_mem (hc i) (h.mem_unit i), ?_, fun I hI => ?_⟩,
    fun h => ⟨fun i => ?_, ?_, fun I hI => ?_⟩⟩
  · simpa using h.sum_eq_one
  · simpa using h.subsum_ne_zero I hI
  · simpa using mul_mem (inv_mem (hc i)) (h.mem_unit i)
  · simpa using h.sum_eq_one
  · simpa using h.subsum_ne_zero I hI

/-- The homogeneous form: the solutions of `x₀ + x₁ + ⋯ + xₙ = 0` in `S`-units, up to scaling, such
that no proper subsum vanishes, are the non-degenerate solutions `(-xᵢ / x₀)`. -/
theorem homogeneous [DecidableEq ι] (x : Option ι → Kˣ) (hx : ∀ i, x i ∈ S.unit K) :
    ((∑ i, (x i : K)) = 0 ∧
        ∀ I : Finset (Option ι), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, (x i : K)) ≠ 0) ↔
      IsNondegenerateSolution S 1 fun i => -x (some i) / x none := by
  have h0 : (x none : K) ≠ 0 := (x none).ne_zero
  have hs : ∀ I : Finset ι, ∑ i ∈ I, (1 : ι → K) i * ((-x (some i) / x none : Kˣ) : K) =
      -(∑ i ∈ I, (x (some i) : K)) / x none := fun I => by
    simp [neg_div, Finset.sum_div]
  have hm : ∀ I : Finset ι, ∑ i ∈ I.map .some, (x i : K) = ∑ i ∈ I, (x (some i) : K) := fun I => by
    simp
  have hneg : ∀ u : Kˣ, u ∈ S.unit K → -u ∈ S.unit K := fun u hu v hv => by
    simpa using hu v hv
  constructor
  · rintro ⟨h, hI⟩
    rw [Fintype.sum_option] at h
    refine ⟨fun i => div_mem (hneg _ (hx _)) (hx _), ?_, fun I hne => ?_⟩
    · rw [hs, ← eq_neg_of_add_eq_zero_left h, div_self h0]
    · rw [hs]
      refine div_ne_zero (neg_ne_zero.2 ?_) h0
      rw [← hm]
      refine hI _ hne.map fun h' => ?_
      have hn : none ∈ I.map (.some : ι ↪ Option ι) := h' ▸ Finset.mem_univ none
      simp at hn
  · intro h
    have h1 := h.sum_eq_one
    rw [hs, div_eq_one_iff_eq h0] at h1
    have ht : (∑ i, (x i : K)) = 0 := by
      rw [Fintype.sum_option, ← h1, neg_add_cancel]
    have key : ∀ I : Finset (Option ι), I.Nonempty → none ∉ I → (∑ i ∈ I, (x i : K)) ≠ 0 := by
      intro I hne hn
      have hI : I = I.eraseNone.map .some := by
        rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
      have hne' : I.eraseNone.Nonempty := Finset.map_nonempty.1 (hI ▸ hne)
      have := h.subsum_ne_zero _ hne'
      rw [hs, ← hm, ← hI] at this
      exact fun h' => this (by rw [h', neg_zero, zero_div])
    refine ⟨ht, fun I hne hu => ?_⟩
    by_cases hn : none ∈ I
    · have := key Iᶜ
        (Finset.nonempty_iff_ne_empty.2 fun h' => hu ((Finset.compl_eq_empty_iff I).1 h'))
        (by simpa using hn)
      intro h'
      rw [← Finset.sum_add_sum_compl I, h', zero_add] at ht
      exact this ht
    · exact key I hne hn

section Rational

/-- The primes of `ℤ` that contain `2`. -/
def primesAboveTwo : Set (HeightOneSpectrum ℤ) := {v | (2 : ℤ) ∈ v.asIdeal}

/-- Over the rational numbers `1 / 2 + 1 / 2 = 1` is a solution once `2` is inverted. -/
theorem half_add_half : IsNondegenerateSolution primesAboveTwo (1 : Fin 2 → ℚ)
    fun _ => (Units.mk0 2 two_ne_zero)⁻¹ := by
  refine (two_unknowns _).2 ⟨fun _ => inv_mem fun v hv => ?_, by norm_num⟩
  have := (v.valuation_eq_one_iff_notMem (K := ℚ) (r := 2)).2 hv
  simpa using this

/-- Over the rational numbers `x₁ + x₂ = 1` has no solution in the units `1` and `-1` of `ℤ`. -/
theorem no_solution_int (x : Fin 2 → ℚˣ) :
    ¬ IsNondegenerateSolution (∅ : Set (HeightOneSpectrum ℤ)) 1 x := by
  intro h
  have hu : ∀ i, (x i : ℚ) = 1 ∨ (x i : ℚ) = -1 := by
    intro i
    have hi : ∀ u : ℚˣ, u ∈ (∅ : Set (HeightOneSpectrum ℤ)).unit ℚ → ∃ n : ℤ, (n : ℚ) = u := by
      intro u hu
      have : (u : ℚ) ∈ (∅ : Set (HeightOneSpectrum ℤ)).integer ℚ := fun v hv => (hu v hv).le
      rw [IsDedekindDomain.integer_empty] at this
      exact this
    obtain ⟨m, hm⟩ := hi _ (h.mem_unit i)
    obtain ⟨n, hn⟩ := hi _ (inv_mem (h.mem_unit i))
    have hmn : m * n = 1 := by
      have : (m * n : ℚ) = 1 := by rw [hm, hn, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with rfl | rfl
    · exact .inl (by simpa using hm.symm)
    · exact .inr (by simpa using hm.symm)
  have h1 := ((two_unknowns x).1 h).2
  rcases hu 0 with h2 | h2 <;> rcases hu 1 with h3 | h3 <;> rw [h2, h3] at h1 <;> norm_num at h1

end Rational

end Published.UnitEquationTest

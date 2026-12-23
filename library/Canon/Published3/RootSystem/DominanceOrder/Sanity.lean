/-
Tests for the dominance order on weights.
-/
import Canon.ClassicalLanglands.BorelTorus
import Canon.Published3.RootSystem.DominanceOrder
import Canon.Skein.Spider.Weight
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-!
# Tests for the dominance order

* The relation is transitive, and for linearly independent simple roots it is irreflexive: then
  `μ < ν` says that `ν - μ` is a sum of simple roots and `ν ≠ μ`.
* The weak forms of the order for a Cartan matrix and for the coroots of a reductive group are this
  relation or equality.
* For `sl₂`, with the weights `ℤ` and the simple root `2`, it is the order of the integers on the
  even weights and on the odd weights.
* For `sl₃` the highest root `(1, 1)` is greater than `0`, and the fundamental weight `(1, 0)` is
  not.
-/

namespace Published3.DominanceOrderSanity

universe u

variable {I X : Type*} [AddCommGroup X] {α : I → X} {μ ν ξ : X}

/-- The relation is transitive. -/
theorem dominanceLT_trans (h : DominanceLT α μ ν) (h' : DominanceLT α ν ξ) :
    DominanceLT α μ ξ := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  refine ⟨c + d, fun h => hc ?_, ?_⟩
  · exact (add_eq_zero.1 h).1
  · rw [Finsupp.sum_add_index' (fun i => zero_smul ℕ (α i)) fun i m n => add_smul m n (α i),
      add_assoc]

/-- For linearly independent simple roots `μ < ν` says that `ν - μ` is a sum of simple roots and
that `ν ≠ μ`. -/
theorem dominanceLT_iff (hα : LinearIndependent ℤ α) :
    DominanceLT α μ ν ↔ ν ≠ μ ∧ ν - μ ∈ AddSubmonoid.closure (Set.range α) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun h => hc ?_, ?_⟩
    · have h1 : Finsupp.linearCombination ℤ α (c.mapRange Nat.cast Nat.cast_zero) = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun i => zero_smul ℤ (α i)]
        simpa using h
      have h2 := (linearIndependent_iff.1 hα) _ h1
      ext i
      simpa using DFunLike.congr_fun h2 i
    · rw [add_sub_cancel_left]
      exact AddSubmonoid.sum_mem _ fun i _ =>
        nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  · rintro ⟨hne, h⟩
    obtain ⟨c, hc⟩ := AddSubmonoid.exists_finsupp_of_mem_closure_range α _ h
    refine ⟨c, fun h0 => hne ?_, ?_⟩
    · rw [h0, Finsupp.sum_zero_index] at hc
      exact sub_eq_zero.1 hc
    · exact eq_add_of_sub_eq' hc

/-- The weak form of the order: the difference is a sum of simple roots. -/
theorem eq_or_dominanceLT_iff :
    μ = ν ∨ DominanceLT α μ ν ↔ ν - μ ∈ AddSubmonoid.closure (Set.range α) := by
  rw [AddSubmonoid.mem_closure_range_iff]
  constructor
  · rintro (rfl | ⟨c, -, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨c, add_sub_cancel_left _ _⟩
  · rintro ⟨c, hc⟩
    by_cases h : c = 0
    · left
      rw [h, Finsupp.sum_zero_index] at hc
      exact (sub_eq_zero.1 hc).symm
    · exact Or.inr ⟨c, h, eq_add_of_sub_eq' hc⟩

/-- The weak form of the order for a Cartan matrix, whose columns are the simple roots. -/
theorem dominanceLE_cartanMatrix [Fintype I] (A : Matrix I I ℤ) (μ ν : I → ℤ) :
    CartanMatrix.DominanceLE A μ ν ↔ μ = ν ∨ DominanceLT A.col μ ν := by
  rw [eq_or_dominanceLT_iff, AddSubmonoid.mem_closure_range_iff, CartanMatrix.DominanceLE]
  have h : ∀ c : I →₀ ℕ, (c.sum fun i n => n • A.col i) = A.mulVec fun i => (c i : ℤ) := fun c => by
    rw [Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (A.col i)]
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨fun ⟨n, hn⟩ => ⟨Finsupp.equivFunOnFinite.symm n, ?_⟩, fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
  · rw [h, hn]
    rfl
  · rw [hc, h]

/-- The weak form of the order on the cocharacters of a reductive group. -/
theorem dominanceLE_borelTorus {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (l m : X →+ ℤ) :
    P.DominanceLE l m ↔ l = m ∨ DominanceLT (Subtype.val : P.positiveCoroots → X →+ ℤ) l m := by
  rw [eq_or_dominanceLT_iff, Subtype.range_val]
  rfl

/-- For linearly independent simple roots the relation is irreflexive. -/
theorem not_dominanceLT_self (hα : LinearIndependent ℤ α) : ¬ DominanceLT α μ μ :=
  fun h => ((dominanceLT_iff hα).1 h).1 rfl

/-- For `sl₂` the weights are the integers, with the simple root `2`. -/
theorem dominanceLT_slTwo (m n : ℤ) :
    DominanceLT (fun _ : Unit => (2 : ℤ)) m n ↔ m < n ∧ Even (n - m) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h0 : c () ≠ 0 := fun h => hc (Finsupp.ext fun _ => h)
    have h1 : (c.sum fun _ n => n • (2 : ℤ)) = c () + c () := by
      rw [Finsupp.sum_fintype _ _ fun _ => zero_smul ℕ (2 : ℤ)]
      simp [mul_two]
    rw [h1]
    exact ⟨by omega, c (), by ring⟩
  · rintro ⟨h, r, hr⟩
    refine ⟨Finsupp.single () r.toNat, fun h0 => ?_, ?_⟩
    · have h1 := DFunLike.congr_fun h0 ()
      rw [Finsupp.single_eq_same, Finsupp.zero_apply] at h1
      omega
    · rw [Finsupp.sum_single_index (zero_smul ℕ (2 : ℤ)), nsmul_eq_mul,
        Int.toNat_of_nonneg (by omega)]
      linear_combination hr

/-- The sums of simple roots of `sl₃`, in the fundamental weights. -/
theorem sum_slThree (c : Fin 2 →₀ ℕ) :
    (c.sum fun i n => n • (![![2, -1], ![-1, 2]] : Fin 2 → Fin 2 → ℤ) i) =
      c 0 • ![2, -1] + c 1 • ![-1, 2] :=
  (Finsupp.sum_fintype c (fun i n => n • (![![2, -1], ![-1, 2]] : Fin 2 → Fin 2 → ℤ) i)
    fun _ => zero_smul ℕ _).trans (Fin.sum_univ_two _)

/-- The highest root of `sl₃` is greater than zero. -/
theorem dominanceLT_slThree : DominanceLT ![![2, -1], ![-1, 2]] (0 : Fin 2 → ℤ) ![1, 1] := by
  refine ⟨Finsupp.equivFunOnFinite.symm 1, fun h => one_ne_zero (DFunLike.congr_fun h 0), ?_⟩
  rw [sum_slThree]
  ext i
  fin_cases i <;> simp

/-- The first fundamental weight of `sl₃` is not greater than zero. -/
theorem not_dominanceLT_slThree : ¬ DominanceLT ![![2, -1], ![-1, 2]] (0 : Fin 2 → ℤ) ![1, 0] := by
  rintro ⟨c, -, h⟩
  rw [sum_slThree] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  omega

end Published3.DominanceOrderSanity

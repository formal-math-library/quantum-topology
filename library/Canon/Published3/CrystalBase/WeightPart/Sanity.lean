/-
Tests for the weight spaces of the negative part of a quantum group.
-/
import Canon.Published3.CrystalBase.WeightPart
import Canon.Lemmas.Links3.CrystalBase.WeightPart
import Canon.Crystal.WeightLattice
import Canon.QuantumGroup.IntegrableModule
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Tests for the weight spaces of the negative part

* For a weight lattice the weight space at `μ` is the source's: the elements `x` of the negative
  part with `q^h x q^(-h) = q^⟨h, μ⟩ x` for all `h` in `P*`.
* `1` has weight `0` and `θ_i` has weight `-α_i`; the weights of products add; the negative part is
  the direct sum of its weight spaces.
* The weight space is zero outside the cone `-∑ ℕ α_i`, and for independent simple roots it is `f_ν`
  at `-∑ i, ν_i α_i`.
* Extreme cases: if all `α_i` are zero, everything has weight `0`; for `𝔰𝔩₂` with `P = ℤ` and
  `α = 2` there is nothing of weight `-1` or `2`.
-/

namespace Published3.CrystalBase.WeightPartSanity

open QuantumGroup StandardForms.CanonicalBasis.CrystalPresentation

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]

/-- For a weight lattice the weight space at `μ` consists of the elements `x` with
`q^h x q^(-h) = q^⟨h, μ⟩ x` for all `h` in `P* = Hom (P, ℤ)`, where `f` is carried to the negative
part of the quantum group by `θ_i ↦ F_i`. -/
theorem mem_iff_conj (W : WeightLattice C P) (μ : P) (x : LusztigAlgebraB C) :
    x ∈ negWeightPart C W.root μ ↔ ∀ h : P →+ ℤ,
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum h *
          toNeg W.torusDatum x *
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum (-h) =
        (RatFunc.X : RatFunc ℚ) ^ h μ • toNeg W.torusDatum x := by
  have hfree := W.free
  have hsep : ∀ y : P, (∀ h : P →+ ℤ, AddMonoidHom.id (P →+ ℤ) h y = 0) → y = 0 := fun y hy =>
    Module.forall_dual_apply_eq_zero_iff ℤ y |>.mp fun f => hy f.toAddMonoidHom
  rw [mem_negWeightPart_iff W.torusDatum (AddMonoidHom.id (P →+ ℤ)) (fun h i => rfl) hsep]
  have hX (m : ℤ) : (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ m : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) = RatFunc.X ^ m := by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  refine forall_congr' fun h => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hx, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, hX]
    rfl
  · have h1 := congrArg (· * Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum h) hx
    simp only [mul_assoc, Uq.K_neg_mul_K, mul_one, smul_mul_assoc] at h1
    rw [hX]
    exact h1

/-- The element `1` has weight `0`. -/
theorem one_mem (α : I → P) : (1 : LusztigAlgebraB C) ∈ negWeightPart C α 0 :=
  (le_iSup₂_of_le (0 : I →₀ ℕ) (by simp) le_rfl : LusztigAlgebraB.weightSpace C 0 ≤ _)
    (LusztigAlgebraB.one_mem_weightSpace C)

/-- The generator `θ_i` has weight `-α_i`. -/
theorem theta_mem (α : I → P) (i : I) :
    LusztigAlgebraB.theta C i ∈ negWeightPart C α (-α i) :=
  (le_iSup₂_of_le (Finsupp.single i 1) (by simp) le_rfl :
    LusztigAlgebraB.weightSpace C (Finsupp.single i 1) ≤ _)
    (LusztigAlgebraB.theta_mem_weightSpace C i)

/-- The weights of products add. -/
theorem mul_mem (α : I → P) {μ μ' : P} {x y : LusztigAlgebraB C} (hx : x ∈ negWeightPart C α μ)
    (hy : y ∈ negWeightPart C α μ') : x * y ∈ negWeightPart C α (μ + μ') := by
  suffices h : negWeightPart C α μ * negWeightPart C α μ' ≤ negWeightPart C α (μ + μ') from
    h (Submodule.mul_mem_mul hx hy)
  simp only [negWeightPart, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun ν' hν' => iSup₂_le fun ν hν => Submodule.mul_le.mpr fun a ha b hb => ?_
  refine (le_iSup₂_of_le (ν + ν') ?_ le_rfl : LusztigAlgebraB.weightSpace C (ν + ν') ≤ _)
    (LusztigAlgebraB.mul_mem_weightSpace C ha hb)
  rw [Finsupp.sum_add_index' (by simp) (fun i m n => add_smul m n (α i)), neg_add, ← hν, ← hν']

/-- The negative part is the direct sum of its weight spaces. -/
theorem isInternal (α : I → P) [DecidableEq P] : DirectSum.IsInternal (negWeightPart C α) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_negWeightPart C α, iSup_negWeightPart C α⟩

/-- The weight space is zero at the elements outside `-∑ ℕ α_i`. -/
theorem eq_bot (α : I → P) {μ : P} (h : ∀ ν : I →₀ ℕ, μ ≠ -ν.sum fun i n => n • α i) :
    negWeightPart C α μ = ⊥ :=
  le_bot_iff.mp (iSup₂_le fun ν hν => absurd hν (h ν))

/-- For independent simple roots the weight space at `-∑ i, ν_i α_i` is `f_ν`. -/
theorem eq_weightSpace {α : I → P} (hα : LinearIndependent ℤ α) (ν : I →₀ ℕ) :
    negWeightPart C α (-ν.sum fun i n => n • α i) = LusztigAlgebraB.weightSpace C ν := by
  refine le_antisymm (iSup₂_le fun ν' hν => ?_) (le_iSup₂_of_le ν rfl le_rfl)
  have h := hα.restrict_scalars (R := ℕ) (fun a b h => by simpa using h)
  rw [h (neg_injective hν)]

/-- If all simple roots are taken to be zero, every element has weight `0`. -/
theorem eq_top : negWeightPart C (fun _ : I => (0 : P)) 0 = ⊤ := by
  rw [eq_top_iff, ← LusztigAlgebraB.iSup_weightSpace C]
  exact iSup_le fun ν => le_iSup₂_of_le ν (by simp) le_rfl

/-- For `𝔰𝔩₂`, with `P = ℤ` and `α = 2`, the weight space at `-2 n` is the line of `θ ^ n`, and
there is nothing of weight `-1` or `2`. -/
theorem typeA_one (n : ℕ) :
    negWeightPart (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (-(2 * n)) =
        Submodule.span (RatFunc ℚ) {LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ n} ∧
      negWeightPart (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (-1) = ⊥ ∧
      negWeightPart (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) 2 = ⊥ := by
  have hsum (ν : Fin 1 →₀ ℕ) : (ν.sum fun _ n => n • (2 : ℤ)) = 2 * ν 0 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_comm]
  refine ⟨?_, eq_bot _ fun ν h => ?_, eq_bot _ fun ν h => ?_⟩
  · refine le_antisymm (iSup₂_le fun ν hν => Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨w, rfl, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, w = List.replicate m 0 :=
        ⟨_, List.eq_replicate_of_mem fun i _ => Subsingleton.elim i 0⟩
      have hw : LusztigFree.weight (List.replicate m (0 : Fin 1)) 0 = m := by
        simp [LusztigFree.weight]
      rw [hsum, hw] at hν
      obtain rfl : n = m := by omega
      have hword : LusztigAlgebraB.mk (CartanDatum.typeA 1)
          (LusztigFree.word (List.replicate n (0 : Fin 1))) =
          LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ n := by
        rw [LusztigFree.word, List.map_replicate, List.prod_replicate, map_pow]
        rfl
      rw [hword]
      exact Submodule.mem_span_singleton_self
        (LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ n)
    · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
      refine (le_iSup₂_of_le (Finsupp.single 0 n) ?_ le_rfl :
        LusztigAlgebraB.weightSpace (CartanDatum.typeA 1) (Finsupp.single 0 n) ≤
          negWeightPart (CartanDatum.typeA 1) (fun _ => (2 : ℤ)) (-(2 * n)))
        (LusztigAlgebraB.theta_pow_mem_weightSpace _ 0 n)
      rw [hsum, Finsupp.single_eq_same]
  · rw [hsum] at h
    omega
  · rw [hsum] at h
    omega

end Published3.CrystalBase.WeightPartSanity

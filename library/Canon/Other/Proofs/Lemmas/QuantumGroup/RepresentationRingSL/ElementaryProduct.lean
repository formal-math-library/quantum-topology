import Canon.Other.Proofs.Lemmas.Combinatorics.BoundedShapeStrip
import Canon.Other.Proofs.Lemmas.QuantumGroup.RepresentationRingSL.VectorProduct
import Mathlib.Data.Finset.Powerset

/-!
# Products with the fundamental representations in the representation ring of SL(n)

The character of the `j`th fundamental representation of `SL(n)` is the `j`th elementary symmetric
function of the exponentials of the coordinates, and its product with the irreducible character
of a shape is the sum over the vertical strips of `j` boxes that can be added.
-/

noncomputable section

namespace Canon

open CartanDatum CartanDatum.TypeA Finset Function AddMonoidAlgebra

namespace representationRingSL

variable {m k : ℕ}

/-- The `j`th elementary symmetric function of the exponentials of the coordinates. -/
def elementary (m j : ℕ) : AddMonoidAlgebra ℤ (Fin m → ℤ) :=
  ∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard j, single (∑ i ∈ S, eps i) 1

/-- The Weyl group permutes the coordinates. -/
theorem act_eps (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) : act σ (eps i) = eps (σ i) := by
  rw [eps, act_proj]
  congr 1
  funext c
  simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- Multiplying an alternating sum by an elementary symmetric function translates its weight by
every sum of `j` different coordinates. -/
theorem elementary_mul_alternatingSum (j : ℕ) (μ : Fin m → ℤ) :
    elementary m j * (typeA m).alternatingSum μ =
      ∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard j,
        (typeA m).alternatingSum (μ + ∑ i ∈ S, eps i) := by
  rw [alternatingSum_eq, Finset.mul_sum,
    Finset.sum_congr rfl fun S _ => alternatingSum_eq (μ + ∑ i ∈ S, eps i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [elementary, Finset.sum_mul]
  refine Finset.sum_equiv (Equiv.finsetCongr σ).symm (fun S => ?_) fun S _ => ?_
  · simp [Finset.mem_powersetCard]
  · rw [single_mul_single, one_mul]
    congr 1
    simp only [map_add, map_sum, act_eps, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply,
      Finset.sum_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact add_comm _ _

/-- Adding a strip adds its coordinates to the weight. -/
theorem weight_addStrip_eq (μ : BoundedShape (m + 1) k) (S : Finset (Fin (m + 1)))
    (h : μ.CanAddStrip S) :
    (μ.addStrip S h).weight = (proj fun i => (μ.1 i : ℤ)) + ∑ i ∈ S, eps i := by
  rw [BoundedShape.weight_eq_proj]
  simp only [eps, ← map_sum, ← map_add]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The alternating sum of a weight moved by rows that form no strip vanishes. -/
theorem alternatingSum_eq_zero_of_not_canAddStrip (μ : BoundedShape (m + 1) k)
    (S : Finset (Fin (m + 1))) (h : ¬ μ.CanAddStrip S) :
    (typeA m).alternatingSum
      ((proj fun i => (μ.1 i : ℤ)) + ∑ i ∈ S, eps i + (typeA m).weylVector) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin m, μ.1 a.castSucc + (if a.castSucc ∈ S then 1 else 0) <
      μ.1 a.succ + if a.succ ∈ S then 1 else 0 := by
    by_contra hc
    push Not at hc
    exact h (Fin.antitone_iff_succ_le.2 hc)
  refine alternatingSum_eq_zero a ?_
  have hanti := μ.antitone a.castSucc_lt_succ.le
  simp only [eps, Pi.add_apply, Finset.sum_apply, proj_apply, Pi.single_apply, weylVector,
    Finset.sum_sub_distrib, Finset.sum_ite_eq]
  split_ifs at ha ⊢ <;> omega

open scoped Classical in
/-- The product of an elementary symmetric function with the irreducible character of a shape is
the sum over the vertical strips that can be added. -/
theorem elementary_mul_irreducibleCharacter (j : ℕ) (μ : BoundedShape (m + 1) k) :
    elementary m j * (show AddMonoidAlgebra ℤ (Fin m → ℤ) from
        (irreducibleCharacter (m + 1) μ.dominantWeight).1) =
      ∑ S : {S : Finset (Fin (m + 1)) // S.card = j ∧ μ.CanAddStrip S},
        (show AddMonoidAlgebra ℤ (Fin m → ℤ) from
          (irreducibleCharacter (m + 1) (μ.addStrip S.1 S.2.2).dominantWeight).1) := by
  have hd : (typeA m).alternatingSum (typeA m).weylVector ≠ 0 := fun e => by
    simpa [e] using (isFiniteType (m := m)).alternatingSum_coeff_weylVector
  refine mul_right_cancel₀ hd ?_
  rw [mul_assoc, Finset.sum_mul,
    show (show AddMonoidAlgebra ℤ (Fin m → ℤ) from
        (irreducibleCharacter (m + 1) μ.dominantWeight).1) *
          (typeA m).alternatingSum (typeA m).weylVector =
      (typeA m).alternatingSum ((proj fun i => (μ.1 i : ℤ)) + (typeA m).weylVector) from
      (isWeylCharacter (m + 1) μ.dominantWeight).2.2]
  refine (elementary_mul_alternatingSum j _).trans ?_
  rw [← Finset.sum_filter_of_ne (p := μ.CanAddStrip) fun S _ hS => by
      by_contra hc
      exact hS (by rw [add_right_comm]; exact alternatingSum_eq_zero_of_not_canAddStrip μ S hc),
    Finset.sum_subtype _ (p := fun S => S.card = j ∧ μ.CanAddStrip S) fun S => by simp]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e := (isWeylCharacter (m + 1) (μ.addStrip S.1 S.2.2).dominantWeight).2.2
  rw [add_right_comm, ← weight_addStrip_eq μ S.1 S.2.2]
  exact e.symm

/-- The character of a column is an elementary symmetric function. -/
theorem irreducibleCharacter_column (j : ℕ) (hj : j ≤ m + 1) :
    (irreducibleCharacter (m + 1) (BoundedShape.column (m + 1) j hj).dominantWeight).1 =
      elementary m j := by
  classical
  have h := elementary_mul_irreducibleCharacter j (default : BoundedShape (m + 1) 0)
  have h1 : (irreducibleCharacter (m + 1)
      (default : BoundedShape (m + 1) 0).dominantWeight).1 = 1 := by
    rw [irreducibleCharacter_zero _ (funext fun _ => sub_self _)]
    rfl
  rw [show (show AddMonoidAlgebra ℤ (Fin m → ℤ) from (irreducibleCharacter (m + 1)
      (default : BoundedShape (m + 1) 0).dominantWeight).1) = 1 from h1, mul_one] at h
  have hS : (default : BoundedShape (m + 1) 0).CanAddStrip (BoundedShape.initialRows (m + 1) j) :=
    BoundedShape.canAddStrip_default_iff.2 (by rw [BoundedShape.card_initialRows hj])
  rw [h, Fintype.sum_eq_single ⟨BoundedShape.initialRows (m + 1) j,
    BoundedShape.card_initialRows hj, hS⟩ fun S hne => absurd (Subtype.ext ?_) hne]
  · refine congrArg (fun l => (irreducibleCharacter (m + 1) l).1)
      (Subtype.ext (funext fun i => ?_))
    simp only [BoundedShape.weight, BoundedShape.addStrip_val, BoundedShape.column_val,
      BoundedShape.mem_initialRows, BoundedShape.dominantWeight,
      Nat.le_zero.mp ((default : BoundedShape (m + 1) 0).le_size _), zero_add]
  · rw [BoundedShape.canAddStrip_default_iff.1 S.2.2, S.2.1]

open scoped Classical in
/-- The product of the irreducible character of a shape with that of a column of `j` boxes is the
sum over the vertical strips of `j` boxes that can be added. -/
theorem basis_mul_column {n j : ℕ} [NeZero n] (hj : j ≤ n) (μ : BoundedShape n k) :
    basis n μ.dominantWeight * basis n (BoundedShape.column n j hj).dominantWeight =
      ∑ S : {S : Finset (Fin n) // S.card = j ∧ μ.CanAddStrip S},
        basis n (μ.addStrip S.1 S.2.2).dominantWeight := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred (NeZero.ne n)).symm⟩
  apply Subtype.ext
  simp only [basis_apply, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum]
  rw [irreducibleCharacter_column j hj, mul_comm]
  exact elementary_mul_irreducibleCharacter j μ

end representationRingSL

end Canon

end

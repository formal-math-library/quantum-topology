import Canon.Other.Proofs.Lemmas.Combinatorics.BoundedShape
import Canon.Other.Proofs.QuantumGroup.RepresentationRingSL.Basis

/-!
# Products with the vector representation in the representation ring of SL(n)

The dominant weight of a shape with at most `n` rows, and the rule for multiplying the irreducible
character of a shape by that of the vector representation: one box is added in every possible row.
-/

noncomputable section

namespace Canon

open CartanDatum CartanDatum.TypeA Finset Function

namespace BoundedShape

variable {n k : ℕ}

/-- The dominant weight of a shape. -/
def dominantWeight (μ : BoundedShape n k) : DominantWeightSL n :=
  ⟨μ.weight, μ.weight_nonneg⟩

/-- For a fixed number of boxes the dominant weight determines the shape. -/
theorem dominantWeight_injective : Function.Injective (dominantWeight (n := n) (k := k)) :=
  fun _ _ h => weight_injective (congrArg Subtype.val h)

/-- The shape of one box. -/
def box (n : ℕ) [NeZero n] : BoundedShape n 1 :=
  (default : BoundedShape n 0).add 0 fun _ hj => absurd hj (by simp)

theorem box_val [NeZero n] : (box n).1 = Pi.single 0 1 := by
  funext i
  by_cases hi : i = 0
  · subst hi
    show update (default : BoundedShape n 0).1 0 _ 0 = _
    rw [update_self, Pi.single_eq_same]
    exact congrArg (· + 1) (Nat.le_zero.mp ((default : BoundedShape n 0).le_size 0))
  · show update (default : BoundedShape n 0).1 0 _ i = _
    rw [update_of_ne hi, Pi.single_eq_of_ne hi]
    exact Nat.le_zero.mp ((default : BoundedShape n 0).le_size i)

theorem weight_eq_proj {m : ℕ} (μ : BoundedShape (m + 1) k) :
    μ.weight = proj fun i => (μ.1 i : ℤ) :=
  rfl

theorem weight_add_eq {m : ℕ} (μ : BoundedShape (m + 1) k) (i : Fin (m + 1)) (h : μ.CanAdd i) :
    (μ.add i h).weight = (proj fun j => (μ.1 j : ℤ)) + eps i := by
  rw [weight_eq_proj, eps, ← map_add]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- A box can be added exactly where the sum of the weights is dominant. -/
theorem canAdd_iff_isDominant {m : ℕ} (μ : BoundedShape (m + 1) k) (i : Fin (m + 1)) :
    μ.CanAdd i ↔
      (typeA m).weightLattice.IsDominant ((proj fun j => (μ.1 j : ℤ)) + eps i) := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · rw [← weight_add_eq μ i h]
    exact (μ.add i h).weight_nonneg j
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hj)
    have hd : (0 : ℤ) ≤ ((proj fun j => (μ.1 j : ℤ)) + eps i'.succ) i' := h i'
    have hne : i'.castSucc ≠ i'.succ := Fin.castSucc_lt_succ.ne
    simp only [eps, Pi.add_apply, proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne] at hd
    have := μ.antitone (Fin.le_castSucc_iff.mpr hj : j ≤ i'.castSucc)
    omega

/-- Every dominant weight is the weight of a shape. -/
theorem exists_dominantWeight_eq {m : ℕ} (l : DominantWeightSL (m + 1)) :
    ∃ (j : ℕ) (μ : BoundedShape (m + 1) j), μ.dominantWeight = l := by
  obtain ⟨l, hl⟩ := l
  have h0 : ∀ a : Fin m, (0 : ℤ) ≤ l a := hl
  have hnn : ∀ i, 0 ≤ sect (m := m) l i := fun i => by
    show (0 : ℤ) ≤ ∑ a : Fin m, if (i : ℕ) ≤ a then l a else 0
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    exacts [h0 a, le_rfl]
  refine ⟨_, ⟨fun i => (sect (m := m) l i).toNat, fun a b hab => ?_, rfl⟩, Subtype.ext ?_⟩
  · refine Int.toNat_le_toNat ?_
    show (∑ c : Fin m, if (b : ℕ) ≤ c then l c else 0) ≤
      ∑ c : Fin m, if (a : ℕ) ≤ c then l c else 0
    refine Finset.sum_le_sum fun c _ => ?_
    have := h0 c
    have hab' : (a : ℕ) ≤ b := hab
    split_ifs <;> omega
  · show (proj fun i => (((sect (m := m) l i).toNat : ℕ) : ℤ)) = l
    have e : (fun i => (((sect (m := m) l i).toNat : ℕ) : ℤ)) = sect (m := m) l :=
      funext fun i => Int.toNat_of_nonneg (hnn i)
    rw [e, proj_sect]

/-- A column of full length has trivial weight. -/
theorem dominantWeight_addColumn (μ : BoundedShape n k) :
    μ.addColumn.dominantWeight = μ.dominantWeight :=
  Subtype.ext μ.weight_addColumn

end BoundedShape

namespace representationRingSL

theorem irreducibleCharacter_zero {n : ℕ} (l : DominantWeightSL n) (hl : l.1 = 0) :
    irreducibleCharacter n l = 1 :=
  Subtype.ext ((isWeylCharacter n l).unique
    ⟨TypeA.isFiniteType, l.2, by rw [OneMemClass.coe_one, one_mul, hl, zero_add]⟩)

/-- The empty shape gives the unit. -/
theorem basis_default (n : ℕ) : basis n (default : BoundedShape n 0).dominantWeight = 1 := by
  rw [basis_apply]
  exact irreducibleCharacter_zero _ (funext fun _ => sub_self _)

open scoped Classical in
/-- The product of the irreducible character of a shape with the character of the vector
representation is the sum over the boxes that can be added. -/
theorem basis_mul_box {n : ℕ} [NeZero n] (hn : 2 ≤ n) {k : ℕ} (μ : BoundedShape n k) :
    basis n μ.dominantWeight * basis n (BoundedShape.box n).dominantWeight =
      ∑ i : {i // μ.CanAdd i}, basis n (μ.add i.1 i.2).dominantWeight := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  apply Subtype.ext
  have hd : (typeA (m + 1)).alternatingSum (typeA (m + 1)).weylVector ≠ 0 := fun e => by
    simpa [e] using (isFiniteType (m := m + 1)).alternatingSum_coeff_weylVector
  refine mul_right_cancel₀ hd ?_
  simp only [basis_apply, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  have hv : (irreducibleCharacter (m + 2) (BoundedShape.box (m + 2)).dominantWeight).1 =
      ∑ i : Fin (m + 2), expEps i := by
    refine (isWeylCharacter (m + 2) _).unique ?_
    have e : (BoundedShape.box (m + 2)).weight = (Pi.single 0 1 : Fin (m + 1) → ℤ) := by
      funext j
      rw [BoundedShape.weight_eq_proj, proj_apply, BoundedShape.box_val]
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
        Nat.succ_ne_zero, if_false, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sub_zero]
    rw [show (BoundedShape.box (m + 2)).dominantWeight.1 = _ from e]
    exact isWeylCharacter_defining
  have hμ : (show AddMonoidAlgebra ℤ (Fin (m + 1) → ℤ) from
      (irreducibleCharacter (m + 2) μ.dominantWeight).1) *
      (typeA (m + 1)).alternatingSum (typeA (m + 1)).weylVector =
      (typeA (m + 1)).alternatingSum
        ((proj fun j => (μ.1 j : ℤ)) + (typeA (m + 1)).weylVector) :=
    (isWeylCharacter (m + 2) μ.dominantWeight).2.2
  rw [mul_comm (irreducibleCharacter (m + 2) μ.dominantWeight).1, mul_assoc, hμ, hv]
  refine (sum_expEps_mul (m := m + 1) _).trans ?_
  have hadd : ∀ i : {i // μ.CanAdd i},
      (show AddMonoidAlgebra ℤ (Fin (m + 1) → ℤ) from
        (irreducibleCharacter (m + 2) (μ.add i.1 i.2).dominantWeight).1) *
        (typeA (m + 1)).alternatingSum (typeA (m + 1)).weylVector =
      (typeA (m + 1)).alternatingSum
        ((proj fun j => ((μ.add i.1 i.2).1 j : ℤ)) + (typeA (m + 1)).weylVector) :=
    fun i => (isWeylCharacter (m + 2) (μ.add i.1 i.2).dominantWeight).2.2
  rw [Finset.sum_congr rfl fun i _ => hadd i]
  rw [← Finset.sum_filter_add_sum_filter_not univ fun i => μ.CanAdd i,
    Finset.sum_eq_zero (s := univ.filter fun i => ¬ μ.CanAdd i) fun i hi => ?_, add_zero,
    Finset.sum_subtype (univ.filter fun i => μ.CanAdd i) (p := μ.CanAdd) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have e : (proj fun j => ((μ.add i.1 i.2).1 j : ℤ)) =
        (proj fun j => (μ.1 j : ℤ)) + eps i.1 := BoundedShape.weight_add_eq μ i.1 i.2
    rw [e, add_right_comm]
  · have hnd := mt (μ.canAdd_iff_isDominant i).mpr (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj⟩ : ∃ j, ((proj fun j => (μ.1 j : ℤ)) + eps i) j < 0 := by
      by_contra hc
      push Not at hc
      exact hnd hc
    refine alternatingSum_eq_zero j ?_
    have h0 : 0 ≤ proj (fun j => (μ.1 j : ℤ)) j := μ.weight_nonneg j
    simp only [Pi.add_apply, eps, proj_apply, Pi.single_apply, weylVector] at hj h0 ⊢
    split_ifs at hj ⊢ <;> omega

end representationRingSL

end Canon

end

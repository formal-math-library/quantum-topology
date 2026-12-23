import Mathlib.Tactic.LinearCombination
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Published3.QuantumGroup.VectorDynkinLabel
import Canon.QuantumGroup.WeightModule

/-!
# Tests of the Dynkin labels of the vector representation

* The division by the symmetrizer is exact, and the quotient is the pairing with the simple coroot.
* The weight with these coordinates in the fundamental weights is the weight of the basis vector,
  and no other coordinates give it.
* In the vector representation of the quantum group `K_i` multiplies the basis vector by `q_i` to
  the Dynkin label.
* The labels of `sl_n`; the highest weight is the first fundamental one.
* The tables of `so_5`, `sp_4` and `so_4`, and the highest weight `2 ϖ` of `so_3`.
-/

namespace Published3

open ClassicalSeries Matrix
open _root_.QuantumGroup

/-- Property. The division by the symmetrizer is exact: `d i` times the Dynkin label is the pairing
of the simple root with the weight. -/
theorem d_mul_vectorDynkinLabel (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n))
    (i : Fin (S.rank n)) :
    ((S.cartanDatum n).d i : ℤ) * vectorDynkinLabel S n a i = S.rootWeightPairing n i a := by
  refine Int.mul_ediv_cancel' ?_
  rcases S with _ | (_ | _) | _
  · exact one_dvd _
  · exact one_dvd _
  · change (((if (i : ℕ) + 1 = n then 1 else 2 : ℕ)) : ℤ) ∣ ((2 : ℕ) : ℤ) * _
    split_ifs
    · exact one_dvd _
    · exact dvd_mul_right _ _
  · change (((if (i : ℕ) + 1 = n then 2 else 1 : ℕ)) : ℤ) ∣ ((1 : ℕ) : ℤ) * _
    split_ifs with h
    · refine Dvd.dvd.mul_left (Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _) _
      rw [simpleRoot, if_neg (by omega)]
      change (2 : ℤ) ∣ if (l : ℕ) + 1 = n then 2 else 0
      split_ifs
      · exact dvd_rfl
      · exact dvd_zero _
    · exact one_dvd _

private theorem simpleRoot_chain (S : ClassicalSeries) (n : ℕ) (i : Fin (S.rank n))
    (hi : (i : ℕ) + 1 < n) (l : Fin n) : S.simpleRoot n i l =
      (if l = ⟨i, by omega⟩ then 1 else 0) - (if l = ⟨i + 1, hi⟩ then 1 else 0) := by
  simp only [Fin.ext_iff]
  exact if_pos hi

private theorem two_mul_d (S : ClassicalSeries) (n : ℕ) (hn : S.minParam ≤ n) (i : Fin (S.rank n)) :
    2 * ((S.cartanDatum n).d i : ℤ) = S.scale * (S.simpleRoot n i ⬝ᵥ S.simpleRoot n i) := by
  by_cases hi : (i : ℕ) + 1 < n
  · have h : S.simpleRoot n i ⬝ᵥ S.simpleRoot n i = 2 := by
      simp only [dotProduct, simpleRoot_chain S n i hi, mul_sub, mul_ite, mul_one,
        mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Fin.mk.injEq]
      rw [if_neg (by omega), if_neg (by omega)]
      norm_num
    rw [h, mul_comm]
    congr 1
    rcases S with _ | (_ | _) | _
    · rfl
    · rfl
    · change ((if (i : ℕ) + 1 = n then 1 else 2 : ℕ) : ℤ) = _
      rw [if_neg (by omega)]
      rfl
    · change ((if (i : ℕ) + 1 = n then 2 else 1 : ℕ) : ℤ) = _
      rw [if_neg (by omega)]
      rfl
  · have hlt := i.is_lt
    rcases S with _ | (_ | _) | _
    · change (i : ℕ) < n - 1 at hlt
      omega
    · change (i : ℕ) < n at hlt
      have h2 : 2 ≤ n := hn
      have h : ∀ l : Fin n, (orthogonal false).simpleRoot n i l =
          (if l = ⟨n - 1, by omega⟩ then 1 else 0) + (if l = ⟨n - 2, by omega⟩ then 1 else 0) := by
        intro l
        have := l.is_lt
        refine (if_neg hi).trans ?_
        change (if n ≤ (l : ℕ) + 2 then (1 : ℤ) else 0) = _
        simp only [Fin.ext_iff]
        split_ifs <;> omega
      simp only [dotProduct, h, mul_add, mul_ite, mul_one,
        mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Fin.mk.injEq]
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
    · change (i : ℕ) < n at hlt
      have h : ∀ l : Fin n, (orthogonal true).simpleRoot n i l =
          (if l = ⟨n - 1, by omega⟩ then 1 else 0) := by
        intro l
        refine (if_neg hi).trans ?_
        change (if (l : ℕ) + 1 = n then (1 : ℤ) else 0) = _
        simp only [Fin.ext_iff]
        exact if_congr (by omega) rfl rfl
      simp only [dotProduct, h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      change 2 * ((if (i : ℕ) + 1 = n then 1 else 2 : ℕ) : ℤ) = _
      rw [if_pos (by omega)]
      rfl
    · change (i : ℕ) < n at hlt
      have h : ∀ l : Fin n, C.simpleRoot n i l =
          (if l = ⟨n - 1, by omega⟩ then 2 else 0) := by
        intro l
        refine (if_neg hi).trans ?_
        change (if (l : ℕ) + 1 = n then (2 : ℤ) else 0) = _
        simp only [Fin.ext_iff]
        exact if_congr (by omega) rfl rfl
      simp only [dotProduct, h, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      change 2 * ((if (i : ℕ) + 1 = n then 2 else 1 : ℕ) : ℤ) = _
      rw [if_pos (by omega)]
      rfl

/-- Property. The Dynkin label is the pairing `2 (λ_a, α_i) / (α_i, α_i)` with the simple coroot,
here in the standard basis and for every `n` from the least parameter of the series on. -/
theorem vectorDynkinLabel_mul_norm (S : ClassicalSeries) (n : ℕ) (hn : S.minParam ≤ n)
    (a : Fin (S.dim n)) (i : Fin (S.rank n)) :
    vectorDynkinLabel S n a i * (S.simpleRoot n i ⬝ᵥ S.simpleRoot n i) =
      2 * (S.simpleRoot n i ⬝ᵥ S.vectorWeight n a) := by
  have hs : ((S.scale : ℕ) : ℤ) ≠ 0 := by
    rcases S with _ | (_ | _) | _ <;> decide
  have h := d_mul_vectorDynkinLabel S n a i
  rw [rootWeightPairing] at h
  have h2 := two_mul_d S n hn i
  refine mul_left_cancel₀ hs ?_
  linear_combination 2 * h - vectorDynkinLabel S n a i * h2

/-- Property. The weight with the Dynkin labels as its coordinates in the fundamental weights is the
weight of the basis vector: it pairs with every simple root as that weight does. -/
theorem weight_vectorDynkinLabel (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n))
    (i : Fin (S.rank n)) :
    (S.cartanDatum n).weight (vectorDynkinLabel S n a) (Finsupp.single i 1) =
      S.rootWeightPairing n i a := by
  rw [← d_mul_vectorDynkinLabel, CartanDatum.weight, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_smul]

/-- Property. The Dynkin labels are the only coordinates in the fundamental weights that give the
weight of the basis vector. -/
theorem eq_vectorDynkinLabel (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n))
    (x : Fin (S.rank n) → ℤ)
    (h : ∀ i, (S.cartanDatum n).weight x (Finsupp.single i 1) = S.rootWeightPairing n i a) :
    x = vectorDynkinLabel S n a := by
  funext i
  have hi := h i
  rw [← d_mul_vectorDynkinLabel, CartanDatum.weight, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_smul] at hi
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 ((S.cartanDatum n).d_pos i).ne') hi

/-- Property. In the vector representation of the quantised enveloping algebra with the parameter
`t` the generator `K_i` multiplies the `a`-th basis vector by `t_i = t ^ (d i)` to its Dynkin
label. -/
theorem map_K_eq_vectorDynkinLabel {k : Type*} [Field k] (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    (π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k)
    (hπ : S.IsVectorRepresentation n t π) (i : Fin (S.rank n)) :
    π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
        ((RootDatum.rootLattice (S.cartanDatum n)).root i)) =
      Matrix.diagonal fun a =>
        (((t ^ (S.cartanDatum n).d i) ^ vectorDynkinLabel S n a i : kˣ) : k) := by
  rw [(hπ i).1]
  congr 1
  funext a
  rw [← d_mul_vectorDynkinLabel, ← zpow_natCast, ← zpow_mul]

/-- Property. For `sl_n` the Dynkin labels of the weight of the `a`-th basis vector, counted from
`0` with the highest weight last, are `1` at `i = n - 1 - a`, `-1` at `i = n - 2 - a` and `0`
elsewhere. -/
theorem vectorDynkinLabel_A (n : ℕ) (a : Fin n) (i : Fin (n - 1)) :
    vectorDynkinLabel A n a i =
      (if (i : ℕ) + a + 1 = n then 1 else 0) - (if (i : ℕ) + a + 2 = n then 1 else 0) := by
  have h := d_mul_vectorDynkinLabel A n a i
  rw [show ((A.cartanDatum n).d i : ℤ) = 1 from rfl, one_mul] at h
  rw [h]
  change ((A.scale : ℕ) : ℤ) * (A.simpleRoot n i ⬝ᵥ A.vectorWeight n a) = _
  rw [show ((A.scale : ℕ) : ℤ) = 1 from rfl, one_mul]
  have ha := a.is_lt
  have hi := i.is_lt
  have hw : ∀ l : Fin n, A.vectorWeight n a l = if l = a.rev then 1 else 0 := by
    intro l
    change (if (l : ℕ) = a.rev then (1 : ℤ) else 0) - (if A ≠ A ∧ (l : ℕ) = a then 1 else 0) = _
    rw [if_neg (fun h : A ≠ A ∧ (l : ℕ) = a => h.1 rfl), sub_zero]
    exact if_congr Fin.ext_iff.symm rfl rfl
  rw [dotProduct, Finset.sum_eq_single a.rev]
  · rw [hw, if_pos rfl, mul_one]
    change (if (i : ℕ) + 1 < n then (if (a.rev : ℕ) = i then (1 : ℤ) else 0) -
      (if (a.rev : ℕ) = i + 1 then 1 else 0) else 0) = _
    rw [if_pos (by omega), Fin.val_rev]
    congr 1 <;> exact if_congr (by omega) rfl rfl
  · intro l _ hl
    rw [hw, if_neg hl, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Property. The highest weight, that of the last basis vector, is the first fundamental weight:
its Dynkin labels are `1, 0, …, 0`. -/
theorem vectorDynkinLabel_last (S : ClassicalSeries) (n : ℕ) (hn : 3 ≤ n) (a : Fin (S.dim n))
    (ha : (a : ℕ) + 1 = S.dim n) (i : Fin (S.rank n)) :
    vectorDynkinLabel S n a i = if (i : ℕ) = 0 then 1 else 0 := by
  have hw : ∀ l : Fin n, S.vectorWeight n a l = if l = ⟨0, by omega⟩ then 1 else 0 := by
    intro l
    have hl := l.is_lt
    have h0 : ¬(S ≠ A ∧ (l : ℕ) = a) := by
      rcases S with _ | (_ | _) | _
      · exact fun h => h.1 rfl
      · intro h
        have : (orthogonal false).dim n = 2 * n := rfl
        omega
      · intro h
        have : (orthogonal true).dim n = 2 * n + 1 := rfl
        omega
      · intro h
        have : C.dim n = 2 * n := rfl
        omega
    rw [vectorWeight, if_neg h0, sub_zero, Fin.val_rev]
    exact if_congr ⟨fun h => Fin.ext (by simp only; omega), fun h => by rw [h]; simp only; omega⟩
      rfl rfl
  have hp : S.rootWeightPairing n i a = S.scale * S.simpleRoot n i ⟨0, by omega⟩ := by
    rw [rootWeightPairing, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [hw, if_pos rfl, mul_one]
    · intro l _ hl
      rw [hw, if_neg hl, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 ((S.cartanDatum n).d_pos i).ne') ?_
  rw [d_mul_vectorDynkinLabel, hp]
  rcases S with _ | (_ | _) | _
  · change ((1 : ℕ) : ℤ) * (if (i : ℕ) + 1 < n then (if 0 = (i : ℕ) then (1 : ℤ) else 0) -
      (if 0 = (i : ℕ) + 1 then 1 else 0) else 0) = ((1 : ℕ) : ℤ) * _
    push_cast
    split_ifs <;> omega
  · change ((1 : ℕ) : ℤ) * (if (i : ℕ) + 1 < n then (if 0 = (i : ℕ) then (1 : ℤ) else 0) -
      (if 0 = (i : ℕ) + 1 then 1 else 0) else if n ≤ 0 + 2 then 1 else 0) = ((1 : ℕ) : ℤ) * _
    push_cast
    split_ifs <;> omega
  · change ((2 : ℕ) : ℤ) * (if (i : ℕ) + 1 < n then (if 0 = (i : ℕ) then (1 : ℤ) else 0) -
      (if 0 = (i : ℕ) + 1 then 1 else 0) else if 0 + 1 = n then 1 else 0) =
        ((if (i : ℕ) + 1 = n then 1 else 2 : ℕ) : ℤ) * _
    push_cast
    split_ifs <;> omega
  · change ((1 : ℕ) : ℤ) * (if (i : ℕ) + 1 < n then (if 0 = (i : ℕ) then (1 : ℤ) else 0) -
      (if 0 = (i : ℕ) + 1 then 1 else 0) else if 0 + 1 = n then 2 else 0) =
        ((if (i : ℕ) + 1 = n then 2 else 1 : ℕ) : ℤ) * _
    push_cast
    split_ifs <;> omega

/-- Value. The Dynkin labels of the five weights of the vector representation of `so_5`, the last
node being the short root: from the highest weight down `ϖ_0`, `-ϖ_0 + 2 ϖ_1`, `0`, `ϖ_0 - 2 ϖ_1`,
`-ϖ_0`. -/
theorem vectorDynkinLabel_B_two :
    vectorDynkinLabel B 2 = ![![-1, 0], ![1, -2], ![0, 0], ![-1, 2], ![1, 0]] := by
  ext a i
  fin_cases a <;> fin_cases i <;> rfl

/-- Value. The Dynkin labels of the four weights of the vector representation of `sp_4`, the last
node being the long root: from the highest weight down `ϖ_0`, `-ϖ_0 + ϖ_1`, `ϖ_0 - ϖ_1`, `-ϖ_0`. -/
theorem vectorDynkinLabel_C_two :
    vectorDynkinLabel C 2 = ![![-1, 0], ![1, -1], ![-1, 1], ![1, 0]] := by
  ext a i
  fin_cases a <;> fin_cases i <;> rfl

/-- Value. For `so_4`, whose two simple roots are orthogonal, the highest weight of the vector
representation is the sum of the two fundamental weights. -/
theorem vectorDynkinLabel_D_two :
    vectorDynkinLabel D 2 = ![![-1, -1], ![1, -1], ![-1, 1], ![1, 1]] := by
  ext a i
  fin_cases a <;> fin_cases i <;> rfl

/-- Value. The vector representation of `so_3` is the adjoint representation of `sl_2`, with the
weights `-2 ϖ`, `0` and `2 ϖ`. -/
theorem vectorDynkinLabel_B_one : vectorDynkinLabel B 1 = ![![-2], ![0], ![2]] := by
  ext a i
  fin_cases a <;> fin_cases i <;> rfl

/-- Non-example. The pairing of the simple root with the weight is not the Dynkin label: at the long
root of `so_5` the highest weight pairs to `2`, and its label is `1`. -/
theorem vectorDynkinLabel_ne_rootWeightPairing :
    vectorDynkinLabel B 2 (4 : Fin 5) (0 : Fin 2) ≠
      B.rootWeightPairing 2 (0 : Fin 2) (4 : Fin 5) := by
  decide

end Published3

/-
Tests for the relations of Torres.
-/
import Canon.Lemmas.Links3.LinkPoly.TorresPair
import Canon.Published3.LinkPoly.TorresFamily
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module

/-!
# Torres families: tests

In every Torres family the value at one of the polynomial of two components is their linking number.
The potential function `1` of the positive Hopf link fits the linking number one and no other. The
potential function of the Borromean rings fits the linking numbers zero, together with those of the
unlinks that are left when a component is removed.

The parity of the exponents shows in the values at minus one: they are those at one. The symmetry
shows in the derivatives of odd order: those of two components vanish.
-/

namespace Published3

open scoped DualNumber Pointwise

variable {ι : Type*}

/-- The exponents of a difference of two monomials. -/
theorem eq_or_eq_neg_of_mem_support_oddBinomial {v w : ι → ℤ}
    (h : w ∈ (oddBinomial v).coeff.support) : w = v ∨ w = -v := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_sub h) with h | h
  · exact .inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  · exact .inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))

/-- The difference of two monomials changes its sign under the inversion of the variables. -/
theorem mapDomain_neg_oddBinomial (v : ι → ℤ) :
    (oddBinomial v).mapDomain (fun w => -w) = -oddBinomial v := by
  have h := map_sub (AddMonoidAlgebra.mapDomainRingHom ℤ (-AddMonoidHom.id (ι → ℤ)))
    (.single v 1) (.single (-v) 1)
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single] at h
  refine h.trans ?_
  simp [oddBinomial]

/-- The value at one of the polynomial of two components is their linking number. -/
theorem IsTorresFamily.sum_pair {E : Matrix (Fin 2) (Fin 2) ℤ}
    {N : Finset (Fin 2) → AddMonoidAlgebra ℤ (Fin 2 → ℤ)} (h : IsTorresFamily E N) {i j : Fin 2}
    (hij : i ≠ j) : ((N {i, j}).coeff.sum fun _ c => c) = E i j :=
  sum_eq_of_torres_pair (h.sum_knot j) (h.torres_pair i j hij)

/-- The positive Hopf link has potential function `1`, and this fits its linking number only. -/
theorem isTorresFamily_one_iff (E : Matrix (Fin 2) (Fin 2) ℤ) :
    IsTorresFamily E (fun _ => 1) ↔ E 0 1 = 1 ∧ E 1 0 = 1 := by
  have hsum : ((1 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)).coeff.sum fun _ c => c) = 1 :=
    Finsupp.sum_single_index rfl
  constructor
  · intro h
    exact ⟨(h.sum_pair (by decide)).symm.trans hsum, (h.sum_pair (by decide)).symm.trans hsum⟩
  · rintro ⟨h01, h10⟩
    have hneg : (1 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)).mapDomain (fun v => -v) = 1 :=
      AddMonoidAlgebra.mapDomain_single.trans (by rw [neg_zero]; rfl)
    have huniv : ∀ J : Finset (Fin 2), 2 ≤ J.card → J = Finset.univ := fun J hJ =>
      Finset.eq_univ_of_card J (le_antisymm (Finset.card_le_univ J) hJ)
    refine ⟨.ext fun i j => ?_, fun J v hv i _ => ?_, fun _ => hsum, fun i v hv => ?_,
      fun _ => hneg, fun J hJ v hv i _ => ?_, fun J hJ => ?_, fun i j hij => ?_,
      fun J i hi hJ => ?_⟩
    · match i, j with
      | 0, 0 | 1, 1 => rfl
      | 0, 1 | 1, 0 => rw [h01, h10]
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv), Pi.zero_apply]
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
      exact Even.zero
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv), huniv J hJ, Pi.zero_apply,
        zero_add]
      match i with
      | 0 => exact (Finset.sum_singleton (E 0) 1).trans h01 ▸ odd_one
      | 1 => exact (Finset.sum_singleton (E 1) 0).trans h10 ▸ odd_one
    · rw [hneg, huniv J hJ, Finset.card_univ, Fintype.card_fin, neg_one_sq, one_mul]
    · have hE : E i j = 1 := by
        match i, j with
        | 0, 0 | 1, 1 => exact absurd rfl hij
        | 0, 1 => exact h01
        | 1, 0 => exact h10
      have h1 : setVariableOne i (1 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) = 1 :=
        AddMonoidAlgebra.mapDomain_single.trans
          (congrArg (AddMonoidAlgebra.single · 1) (Function.update_eq_self i (0 : Fin 2 → ℤ)))
      rw [hE, h1, one_mul, mul_one]
    · have := Finset.card_lt_univ_of_notMem hi
      rw [Fintype.card_fin] at this
      omega

/-- The numerators of the sublinks of the Borromean rings: `1` for the three unknots, `0` for the
three unlinks and `∏ i, (t i - (t i)⁻¹)` for the whole link. -/
theorem isTorresFamily_borromeanRings : IsTorresFamily (0 : Matrix (Fin 3) (Fin 3) ℤ) fun J =>
    if J.card = 1 then 1 else if J.card = 3 then ∏ i, oddBinomial (Pi.single i 1) else 0 := by
  refine ⟨Matrix.isSymm_zero, fun J v hv i hi => ?_, fun i => ?_, fun i v hv => ?_, fun i => ?_,
    fun J hJ v hv i _ => ?_, fun J hJ => ?_, fun i j hij => ?_, fun J i hi hJ => ?_⟩
  · split_ifs at hv with h1 h3
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv), Pi.zero_apply]
    · exact absurd (Finset.card_lt_univ_of_notMem hi) (by simp [h3])
    · simp at hv
  · rw [Finset.card_singleton, if_pos rfl]
    exact Finsupp.sum_single_index rfl
  · rw [Finset.card_singleton, if_pos rfl] at hv
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
    exact Even.zero
  · rw [Finset.card_singleton, if_pos rfl]
    exact AddMonoidAlgebra.mapDomain_single.trans (by rw [neg_zero]; rfl)
  · rw [if_neg (by omega)] at hv
    split_ifs at hv with h3
    · rw [Fin.prod_univ_three] at hv
      obtain ⟨v', hv', v₂, h₂, rfl⟩ := Finset.mem_add.1
        (AddMonoidAlgebra.support_coeff_mul_subset _ _ hv)
      obtain ⟨v₀, h₀, v₁, h₁, rfl⟩ := Finset.mem_add.1
        (AddMonoidAlgebra.support_coeff_mul_subset _ _ hv')
      rcases eq_or_eq_neg_of_mem_support_oddBinomial h₀ with rfl | rfl <;>
      rcases eq_or_eq_neg_of_mem_support_oddBinomial h₁ with rfl | rfl <;>
      rcases eq_or_eq_neg_of_mem_support_oddBinomial h₂ with rfl | rfl <;>
      fin_cases i <;> simp
    · simp at hv
  · rw [if_neg (by omega)]
    split_ifs with h3
    · have h := map_prod (AddMonoidAlgebra.mapDomainRingHom ℤ (-AddMonoidHom.id (Fin 3 → ℤ)))
        (fun i => oddBinomial (Pi.single i 1)) Finset.univ
      refine h.trans ?_
      simp only [AddMonoidAlgebra.mapDomainRingHom_apply]
      refine (Finset.prod_congr rfl fun i _ => mapDomain_neg_oddBinomial _).trans ?_
      rw [Finset.prod_neg, h3, Finset.card_univ, Fintype.card_fin]
    · rw [AddMonoidAlgebra.mapDomain_zero, mul_zero]
  · rw [Finset.card_pair hij, if_neg (by decide), if_neg (by decide), setVariableOne,
      AddMonoidAlgebra.mapDomain_zero, zero_mul, Matrix.zero_apply, Pi.single_zero, oddBinomial,
      neg_zero, sub_self, zero_mul]
  · have hlt := Finset.card_lt_univ_of_notMem hi
    rw [Fintype.card_fin] at hlt
    have h2 : J.card = 2 := by omega
    rw [Finset.card_insert_of_notMem hi, h2, if_neg (by decide), if_pos rfl, if_neg (by decide),
      if_neg (by decide), mul_zero]
    let f : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) :=
      { toFun := fun v => Function.update v i 0
        map_zero' := Function.update_eq_self i 0
        map_add' := fun v w => by
          ext j
          rcases eq_or_ne j i with rfl | hj
          · simp
          · simp [hj] }
    refine (map_prod (AddMonoidAlgebra.mapDomainRingHom ℤ f) _ _).trans
      (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    have h0 : f (Pi.single i 1) = 0 := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [f]
      · simp [f, hj]
    rw [oddBinomial, map_sub, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, map_neg, h0, neg_zero, sub_self]

/-- A chain of three circles, with linking numbers one between neighbours, has the potential
function `t 1 - (t 1)⁻¹` of a connected sum of Hopf links. The framings on the diagonal play no
role. -/
theorem isTorresFamily_chain (a b c : ℤ) : IsTorresFamily !![a, 1, 0; 1, b, 1; 0, 1, c] fun J =>
    if J.card = 3 then oddBinomial (Pi.single 1 1) else if J = {0, 2} then 0 else 1 := by
  have hset : ∀ i : Fin 3, setVariableOne i (1 : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) = 1 := fun i =>
    AddMonoidAlgebra.mapDomain_single.trans
      (congrArg (AddMonoidAlgebra.single · 1) (Function.update_eq_self i (0 : Fin 3 → ℤ)))
  have hodd : ∀ (i : Fin 3) (v : Fin 3 → ℤ), setVariableOne i (oddBinomial v) =
      oddBinomial (Function.update v i 0) := fun i v => by
    have hneg : Function.update (-v) i 0 = -Function.update v i 0 := by
      rw [← Function.update_neg, neg_zero]
    rw [oddBinomial, oddBinomial, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg, setVariableOne,
      AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, hneg, AddMonoidAlgebra.single_neg, sub_eq_add_neg]
  have h0 : oddBinomial (0 : Fin 3 → ℤ) = 0 := by rw [oddBinomial, neg_zero, sub_self]
  have hknot : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ≠ {0, 2} := by decide
  refine ⟨.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun J v hv i hi => ?_,
    fun i => ?_, fun i v hv => ?_, fun i => ?_, fun J hJ v hv i hi => ?_, fun J hJ => ?_,
    fun i j hij => ?_, fun J i hi hJ => ?_⟩
  · split_ifs at hv with h1 h3
    · exact absurd (Finset.card_lt_univ_of_notMem hi) (by simp [h1])
    · simp at hv
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv), Pi.zero_apply]
  · rw [Finset.card_singleton, if_neg (by decide), if_neg (hknot i)]
    exact Finsupp.sum_single_index rfl
  · rw [Finset.card_singleton, if_neg (by decide), if_neg (hknot i)] at hv
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
    exact Even.zero
  · rw [Finset.card_singleton, if_neg (by decide), if_neg (hknot i)]
    exact AddMonoidAlgebra.mapDomain_single.trans (by rw [neg_zero]; rfl)
  · split_ifs at hv with h3 h02
    · obtain rfl := Finset.eq_univ_of_card J h3
      have hE : ∀ i : Fin 3, ∑ j ∈ Finset.univ.erase i, !![a, 1, 0; 1, b, 1; 0, 1, c] i j =
          if i = 1 then 2 else 1
        | 0 | 1 | 2 => rfl
      rw [hE]
      revert i
      rcases eq_or_eq_neg_of_mem_support_oddBinomial hv with rfl | rfl <;> decide
    · simp at hv
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv), Pi.zero_apply, zero_add]
      have hJ' : J = {0, 1} ∨ J = {1, 2} := by
        clear hv hi
        revert J
        decide
      rcases hJ' with rfl | rfl <;> fin_cases i <;> exact odd_one
  · split_ifs with h3 h02
    · rw [mapDomain_neg_oddBinomial, h3]
      ring
    · rw [AddMonoidAlgebra.mapDomain_zero, mul_zero]
    · have h2 : J.card = 2 := by
        have := Finset.card_le_univ J
        rw [Fintype.card_fin] at this
        omega
      rw [h2, neg_one_sq, one_mul]
      exact AddMonoidAlgebra.mapDomain_single.trans (by rw [neg_zero]; rfl)
  · simp only [Finset.card_pair hij, Finset.card_singleton, hknot, Nat.reduceEqDiff,
      OfNat.one_ne_ofNat, if_false, mul_one]
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [if_neg (by decide), hset, one_mul]; rfl
    | 0, 2 | 2, 0 =>
      rw [if_pos (by decide), setVariableOne, AddMonoidAlgebra.mapDomain_zero, zero_mul]
      exact h0.symm.trans (congrArg oddBinomial (Pi.single_zero _).symm)
  · have hlt := Finset.card_lt_univ_of_notMem hi
    rw [Fintype.card_fin] at hlt
    have h2 : J.card = 2 := by omega
    rw [Finset.card_insert_of_notMem hi, h2, if_pos rfl, if_neg (by decide), hodd]
    obtain rfl : J = {i}ᶜ := by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by simp [Finset.card_compl, h2])
      exact Finset.mem_compl.2 fun h => hi (Finset.mem_singleton.1 h ▸ hj)
    match i with
    | 0 =>
      rw [if_neg (by decide), mul_one]
      congr 1
      ext j
      fin_cases j <;> rfl
    | 1 =>
      rw [if_pos (by decide), mul_zero, ← h0]
      congr 1
      ext j
      fin_cases j <;> rfl
    | 2 =>
      rw [if_neg (by decide), mul_one]
      congr 1
      ext j
      fin_cases j <;> rfl

/-- The polynomial of a knot has the derivative zero at one. -/
theorem IsTorresFamily.derivative_knot {E : Matrix (Fin 1) (Fin 1) ℤ}
    {N : Finset (Fin 1) → AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (h : IsTorresFamily E N) :
    ((N {0}).coeff.sum fun v c => c * v 0) = 0 := by
  have h1 : ((N {0}).mapDomain (fun v => -v)).coeff.sum (fun v c => c * v 0) =
      (N {0}).coeff.sum fun v c => c * (-v) 0 :=
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  rw [h.neg_knot] at h1
  simp only [Pi.neg_apply, mul_neg, Finsupp.sum, Finset.sum_neg_distrib] at h1 ⊢
  omega

/-- The polynomial of a component does not depend on the variable of another one. -/
theorem IsTorresFamily.setVariableOne_knot {E : Matrix (Fin 2) (Fin 2) ℤ}
    {N : Finset (Fin 2) → AddMonoidAlgebra ℤ (Fin 2 → ℤ)} (h : IsTorresFamily E N) :
    setVariableOne 1 (N {0}) = N {0} := by
  refine congrArg AddMonoidAlgebra.ofCoeff ((Finsupp.mapDomain_congr fun v hv => ?_).trans
    Finsupp.mapDomain_id)
  exact Function.update_eq_self_iff.2 (h.eq_zero_of_notMem {0} v hv 1 (by decide)).symm

/-- The value at one of the polynomial of three components is zero. -/
theorem IsTorresFamily.sum_triple {E : Matrix (Fin 3) (Fin 3) ℤ}
    {N : Finset (Fin 3) → AddMonoidAlgebra ℤ (Fin 3 → ℤ)} (h : IsTorresFamily E N) :
    ((N {0, 1, 2}).coeff.sum fun _ c => c) = 0 := by
  have hset : ((setVariableOne 0 (N {0, 1, 2})).coeff.sum fun _ c => c) =
      (N {0, 1, 2}).coeff.sum fun _ c => c :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl
  have h1 := congrArg (firstOrderExpansion 0) (h.torres {1, 2} 0 (by decide) (by decide))
  rw [map_mul, oddBinomial, map_sub, firstOrderExpansion_single, firstOrderExpansion_single] at h1
  have h2 := congrArg TrivSqZeroExt.fst h1
  rw [fst_firstOrderExpansion, hset] at h2
  simpa using h2

/-- The polynomial of a knot has the value one at minus one. -/
theorem IsTorresFamily.sum_negOnePow_knot {E : Matrix (Fin 1) (Fin 1) ℤ}
    {N : Finset (Fin 1) → AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (h : IsTorresFamily E N) :
    ((N {0}).coeff.sum fun v c => ((v 0).negOnePow : ℤ) * c) = 1 := by
  refine (Finset.sum_congr rfl fun v hv => ?_).trans (h.sum_knot 0)
  change ((v 0).negOnePow : ℤ) * _ = _
  rw [Int.negOnePow_even _ (h.even_knot 0 v hv), Units.val_one, one_mul]

/-- The linking number is also the value where the variables of both components are minus one. -/
theorem IsTorresFamily.sum_negOnePow_pair {E : Matrix (Fin 2) (Fin 2) ℤ}
    {N : Finset (Fin 2) → AddMonoidAlgebra ℤ (Fin 2 → ℤ)} (h : IsTorresFamily E N) :
    ((N {0, 1}).coeff.sum fun v c => ((v 0 + v 1).negOnePow : ℤ) * c) = E 0 1 := by
  refine (Finset.sum_congr rfl fun v hv => ?_).trans (h.sum_pair (i := 0) (j := 1) (by decide))
  have h01 : Odd (v 0 + E 0 1) := Finset.sum_singleton (E 0) 1 ▸
    h.odd_link {0, 1} le_rfl v hv 0 (by decide)
  have h10 : Odd (v 1 + E 1 0) := Finset.sum_singleton (E 1) 0 ▸
    h.odd_link {0, 1} le_rfl v hv 1 (by decide)
  have heven : Even (v 0 + v 1) := by
    rw [h.isSymm.apply 0 1] at h10
    obtain ⟨a, ha⟩ := h01.add_odd h10
    exact ⟨a - E 0 1, by omega⟩
  change ((v 0 + v 1).negOnePow : ℤ) * _ = _
  rw [Int.negOnePow_even _ heven, Units.val_one, one_mul]

/-- The derivatives of odd order of the polynomial of two components vanish at one. -/
theorem IsTorresFamily.sum_mul_pow_pair {E : Matrix (Fin 2) (Fin 2) ℤ}
    {N : Finset (Fin 2) → AddMonoidAlgebra ℤ (Fin 2 → ℤ)} (h : IsTorresFamily E N) {a b : ℕ}
    (hab : Odd (a + b)) : ((N {0, 1}).coeff.sum fun v c => c * (v 0 ^ a * v 1 ^ b)) = 0 := by
  have h1 : ((N {0, 1}).mapDomain (fun v => -v)).coeff.sum (fun v c => c * (v 0 ^ a * v 1 ^ b)) =
      (N {0, 1}).coeff.sum fun v c => c * ((-v) 0 ^ a * (-v) 1 ^ b) :=
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  have h2 : ∀ x y : ℤ, (-x) ^ a * (-y) ^ b = -(x ^ a * y ^ b) := fun x y => by
    rw [neg_pow, neg_pow y, mul_mul_mul_comm, ← pow_add, hab.neg_one_pow, neg_one_mul]
  rw [h.neg_link _ le_rfl, Finset.card_pair (by decide), neg_one_sq, one_mul] at h1
  simp only [Pi.neg_apply, h2, mul_neg, Finsupp.sum, Finset.sum_neg_distrib] at h1 ⊢
  omega

end Published3

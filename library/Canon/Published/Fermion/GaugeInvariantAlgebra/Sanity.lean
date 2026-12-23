/-
Tests for the charge-conserving observables of a region.
-/
import Canon.Published.Fermion.GaugeInvariantAlgebra
import Canon.Quantum.FermionFock.Sanity
import Canon.Quantum.HallConductance
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the gauge-invariant algebra

* The members are the operators of the region that commute with its own charge, and the ones that
  every gauge transformation fixes.
* On all `n` modes the members are the operators that keep the number of particles of every basis
  state, and the algebra has the dimension `(2n).choose n`.
* The hopping operators and the charges are members; a single annihilation operator and the
  creation of a pair are not, although the latter is even.
* The algebras grow with the region, and those of disjoint regions commute.
* On the torus the self-adjoint members of the algebra of a set of sites are the charge-conserving
  terms of a Hamiltonian.
-/

namespace Published.Fermion

namespace GaugeInvariantAlgebraSanity

open Quantum Quantum.Fermion FermionFockTest

variable {M : Type*} [Fintype M] [LinearOrder M] {X Y : Finset M}
  {A B : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)}

/-- Membership is being supported in the region and commuting with the total charge. -/
theorem mem_iff : A ∈ gaugeInvariantAlgebra X ↔
    A ∈ operatorsOn X ∧ Commute (charge Finset.univ) A := by
  rw [gaugeInvariantAlgebra, StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq, (isSelfAdjoint_charge Finset.univ).star_eq, and_self]
  rfl

/-- The total charge may be replaced by the charge of the region. -/
theorem mem_iff_charge : A ∈ gaugeInvariantAlgebra X ↔
    A ∈ operatorsOn X ∧ Commute (charge X) A := by
  rw [mem_iff]
  refine and_congr_right fun hA => ?_
  have hc : Commute (charge Xᶜ) A :=
    Commute.sum_left _ _ _ fun j hj => commute_numberOp (Finset.mem_compl.1 hj) hA
  rw [← Finset.union_compl X, charge_union _ _ disjoint_compl_right]
  refine ⟨fun h => ?_, fun h => h.add_left hc⟩
  simpa only [add_sub_cancel_right] using h.sub_left hc

/-- The total charge of a vector in coordinates. -/
theorem charge_univ_apply (v : EuclideanSpace ℂ (Finset M)) (T : Finset M) :
    charge Finset.univ v T = (T.card : ℂ) * v T := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Finset M) ℂ).sum_repr v]
  simp [map_sum, charge_single, Pi.single_apply, mul_comm]

/-- Commuting with the total charge is keeping the number of particles of every basis state. -/
theorem commute_charge_iff : Commute (charge Finset.univ) A ↔
    ∀ S T : Finset M, A (EuclideanSpace.single S 1) T ≠ 0 → T.card = S.card := by
  have key (S T : Finset M) : charge Finset.univ (A (EuclideanSpace.single S 1)) T =
      A (charge Finset.univ (EuclideanSpace.single S 1)) T ↔
        (A (EuclideanSpace.single S 1) T ≠ 0 → T.card = S.card) := by
    simp only [charge_univ_apply, charge_univ, map_smul, PiLp.smul_apply, smul_eq_mul,
      mul_eq_mul_right_iff, Nat.cast_inj]
    tauto
  refine ⟨fun h S T => (key S T).1 ?_, fun h => ext_basis fun S => PiLp.ext fun T => ?_⟩
  · exact congrArg (fun B : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M) =>
      B (EuclideanSpace.single S 1) T) h.eq
  · exact (key S T).2 (h S T)

/-- On all the modes the members are the operators whose matrix has no entry between basis states
with different numbers of particles. -/
theorem mem_univ_iff : A ∈ gaugeInvariantAlgebra Finset.univ ↔
    ∀ S T : Finset M, A (EuclideanSpace.single S 1) T ≠ 0 → T.card = S.card := by
  rw [mem_iff, operatorsOn_univ, commute_charge_iff]
  exact and_iff_right trivial

/-- On `n` modes the algebra is the sum of the matrix algebras of the sectors with `k` particles,
so its dimension is `∑ₖ (n.choose k) ^ 2 = (2n).choose n`. -/
theorem finrank_univ : Module.finrank ℂ (gaugeInvariantAlgebra (Finset.univ : Finset M)) =
    (2 * Fintype.card M).choose (Fintype.card M) := by
  let e : gaugeInvariantAlgebra (Finset.univ : Finset M) →ₗ[ℂ]
      ({p : Finset M × Finset M // p.1.card = p.2.card} → ℂ) :=
    { toFun := fun A p => A.1 (EuclideanSpace.single p.1.2 1) p.1.1
      map_add' := fun A B => rfl
      map_smul' := fun c A => rfl }
  have he : Function.Bijective e := by
    refine ⟨fun A B h => Subtype.ext (ext_basis fun S => PiLp.ext fun T => ?_), fun f => ?_⟩
    · by_cases hc : T.card = S.card
      · exact congrFun h ⟨(T, S), hc⟩
      · rw [not_imp_comm.1 (mem_univ_iff.1 A.2 S T) hc, not_imp_comm.1 (mem_univ_iff.1 B.2 S T) hc]
    · obtain ⟨B, hB⟩ : ∃ B : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M),
          ∀ S T, B (EuclideanSpace.single S 1) T =
            if h : T.card = S.card then f ⟨(T, S), h⟩ else 0 :=
        ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun T S : Finset M =>
          if h : T.card = S.card then f ⟨(T, S), h⟩ else 0), by simp [Matrix.mulVec, dotProduct]⟩
      refine ⟨⟨B, mem_univ_iff.2 fun S T => not_imp_comm.1 fun h => ?_⟩,
        funext fun p => (hB p.1.2 p.1.1).trans (dif_pos p.2)⟩
      exact (hB S T).trans (dif_neg h)
  have h (T : Finset M) : (∑ S : Finset M, if T.card = S.card then 1 else 0) =
      (Fintype.card M).choose T.card := by
    rw [← Finset.card_filter, ← Finset.card_univ, ← Finset.card_powersetCard]
    congr 1
    ext S
    simp [Finset.mem_powersetCard, eq_comm]
  rw [(LinearEquiv.ofBijective e he).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [h]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card fun k => (Fintype.card M).choose k,
    Finset.card_univ, ← Nat.sum_range_choose_sq]
  simp [sq]

/-- The gauge transformation of the phase `z`, which multiplies a state of `k` particles by
`z ^ k`. -/
noncomputable def gauge (z : ℂ) :
    EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun S : Finset M => z ^ S.card)

/-- A gauge transformation in coordinates. -/
theorem gauge_apply (z : ℂ) (v : EuclideanSpace ℂ (Finset M)) (T : Finset M) :
    gauge z v T = z ^ T.card * v T := by
  simp [gauge, Matrix.mulVec_diagonal]

/-- A gauge transformation on a basis state. -/
theorem gauge_single (z : ℂ) (S : Finset M) :
    gauge z (EuclideanSpace.single S 1) = z ^ S.card • EuclideanSpace.single S 1 := by
  ext T
  rw [gauge_apply]
  by_cases hT : T = S <;> simp [hT]

/-- The gauge transformations multiply every annihilation operator by the same phase. -/
theorem annihilation_mul_gauge (z : ℂ) (i : M) :
    annihilation i * gauge z = z • (gauge z * annihilation i) := by
  refine ext_basis fun S => ?_
  rw [smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, gauge_single, map_smul, annihilation_single]
  split_ifs with h
  · rw [map_smul, gauge_single, ← Finset.card_erase_add_one h, pow_succ', smul_smul, smul_smul,
      smul_smul]
    congr 1
    ring
  · simp

/-- Gauge invariance. The members of the algebra are the operators supported in `X` that commute
with the gauge transformations of all phases `z` of the circle. -/
theorem mem_iff_gauge : A ∈ gaugeInvariantAlgebra X ↔
    A ∈ operatorsOn X ∧ ∀ z : ℂ, ‖z‖ = 1 → Commute (gauge z) A := by
  rw [mem_iff, commute_charge_iff]
  refine and_congr_right fun _ => ⟨fun h z _ => ext_basis fun S => PiLp.ext fun T => ?_,
    fun h S T hne => ?_⟩
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, gauge_apply, gauge_single, map_smul, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hne : A (EuclideanSpace.single S 1) T = 0
    · simp [hne]
    · rw [h S T hne]
  · have hz := Complex.isPrimitiveRoot_exp (Fintype.card M + 1) (by omega)
    have := congrArg (fun B : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M) =>
      B (EuclideanSpace.single S 1) T) (h _ (hz.norm'_eq_one (by omega))).eq
    simp only [mul_apply_eq_comp, gauge_apply, gauge_single, map_smul, PiLp.smul_apply,
      smul_eq_mul] at this
    exact hz.pow_inj (Nat.lt_succ_of_le (Finset.card_le_univ T))
      (Nat.lt_succ_of_le (Finset.card_le_univ S)) (mul_right_cancel₀ hne this)

/-- The members are even. -/
theorem isEven_of_mem (hA : A ∈ gaugeInvariantAlgebra X) : IsEven A :=
  (isEven_iff A).2 fun S T hne => by rw [commute_charge_iff.1 (mem_iff.1 hA).2 S T hne]

/-- The algebras grow with the region. -/
theorem gaugeInvariantAlgebra_mono (h : X ⊆ Y) :
    gaugeInvariantAlgebra X ≤ gaugeInvariantAlgebra Y := fun _ hA =>
  mem_iff.2 ⟨operatorsOn_mono h (mem_iff.1 hA).1, (mem_iff.1 hA).2⟩

/-- Locality: the observables of disjoint regions commute. -/
theorem commute_of_disjoint_regions (h : Disjoint X Y) (hA : A ∈ gaugeInvariantAlgebra X)
    (hB : B ∈ gaugeInvariantAlgebra Y) : Commute A B :=
  commute_of_disjoint h (mem_iff.1 hA).1 (isEven_of_mem hA) (mem_iff.1 hB).1

/-- The hopping operator from the mode `j` to the mode `i` is a member exactly when both modes are
in the region. -/
theorem hopping_mem_iff (i j : M) :
    star (annihilation i) * annihilation j ∈ gaugeInvariantAlgebra X ↔ i ∈ X ∧ j ∈ X := by
  have aux : ∀ i j : M, star (annihilation i) * annihilation j ∈ gaugeInvariantAlgebra X →
      i ∈ X := by
    intro i j h
    by_contra hi
    have := congrArg (fun B : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M) =>
      B (EuclideanSpace.single {j} 1) ∅)
      (mul_annihilation_of_notMem hi (mem_iff.1 h).1 (isEven_of_mem h)).1.eq
    by_cases hij : i = j <;>
      simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single, hij] at this
  refine ⟨fun h => ⟨aux i j h, aux j i ?_⟩, fun h => mem_iff.2 ⟨mul_mem (creation_mem h.1)
    ((annihilation_mem_iff j X).2 h.2), commute_charge_iff.2 fun S T hne => ?_⟩⟩
  · simpa using star_mem h
  · rw [mul_apply_eq_comp, annihilation_single] at hne
    split_ifs at hne with hj
    · rw [map_smul, star_annihilation_single] at hne
      split_ifs at hne with hi
      · simp at hne
      · obtain rfl : T = insert i (S.erase j) := by
          by_contra hc
          simp [hc] at hne
        rw [Finset.card_insert_of_notMem hi, Finset.card_erase_add_one hj]
    · simp at hne

/-- The charge of the region is a member. -/
theorem charge_mem_gaugeInvariantAlgebra (X : Finset M) : charge X ∈ gaugeInvariantAlgebra X :=
  sum_mem fun i hi => (hopping_mem_iff i i).2 ⟨hi, hi⟩

/-- A single annihilation operator is never a member: it removes a particle. -/
theorem annihilation_notMem (i : M) : annihilation i ∉ gaugeInvariantAlgebra X := fun h =>
  (isEven_annihilation i i).1 (isEven_of_mem h)

/-- A single mode has an annihilation operator that is not gauge invariant. -/
theorem annihilation_notMem_one_mode :
    annihilation (0 : Fin 1) ∉ gaugeInvariantAlgebra Finset.univ :=
  annihilation_notMem 0

/-- The product of two annihilation operators is even, and yet not a member: being even is less
than conserving the charge. -/
theorem pair_notMem {i j : M} (h : i ≠ j) : IsEven (annihilation i * annihilation j) ∧
    annihilation i * annihilation j ∉ gaugeInvariantAlgebra X := by
  refine ⟨(isEven_annihilation i j).2, fun hA => ?_⟩
  have he : (({i, j} : Finset M).erase j).erase i = ∅ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
    tauto
  have := commute_charge_iff.1 (mem_iff.1 hA).2 {i, j} ∅ (by
    simp [mul_apply_eq_comp, annihilation_single, h, he])
  rw [Finset.card_empty, Finset.card_pair h] at this
  omega

/-- The region without modes has only the scalars. -/
theorem gaugeInvariantAlgebra_empty : gaugeInvariantAlgebra (∅ : Finset M) = ⊥ := by
  refine eq_bot_iff.2 fun A hA => StarAlgebra.adjoin_le (S := ⊥) ?_ (mem_iff.1 hA).1
  simp

/-- On the torus. The self-adjoint observables of a set of sites that conserve the charge are the
terms allowed in a charge-conserving Hamiltonian. -/
theorem isChargeConservingTerm_iff {L m : ℕ} {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (HallTorus.Mode L m)) →L[ℂ]
      EuclideanSpace ℂ (Finset (HallTorus.Mode L m))} :
    HallTorus.IsChargeConservingTerm X A ↔
      IsSelfAdjoint A ∧ A ∈ gaugeInvariantAlgebra (HallTorus.siteModes X) :=
  and_congr_right fun _ => mem_iff_charge.symm

end GaugeInvariantAlgebraSanity

end Published.Fermion

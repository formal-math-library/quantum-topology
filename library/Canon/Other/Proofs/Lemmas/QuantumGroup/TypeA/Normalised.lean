import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.ConnectionIndex
import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRoots
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimplyLacedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA

/-!
# The normalised datum of type `A`

For `m ≥ 1` the datum of type `A m` is simple and normalised with lacing number one, the sum of
all simple roots is its highest root, its dual Coxeter number and connection index are `m + 1`,
and the denominator of its form on weights is the connection index. Its fundamental alcove at
`k + m + 1` consists of the weights of level at most `k`.

## Main results

* `Canon.CartanDatum.TypeA.isNormalisedSimple`
* `Canon.CartanDatum.TypeA.dualCoxeterNumber_eq`
* `Canon.CartanDatum.TypeA.weightDenominator_eq_connectionIndex`
* `Canon.CartanDatum.TypeA.mem_fundamentalAlcove_iff_sum_le`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum.TypeA

variable {m : ℕ}

/-- A row of the Cartan matrix against a sequence. -/
lemma sum_a_mul (f : ℕ → ℤ) (i : Fin m) :
    ∑ j : Fin m, (typeA m).a i j * f j =
      2 * f i - (if 0 < (i : ℕ) then f ((i : ℕ) - 1) else 0) -
        (if (i : ℕ) + 1 < m then f ((i : ℕ) + 1) else 0) := by
  have he : ∀ j : Fin m, (typeA m).a i j * f j =
      (if (i : ℕ) = j then 2 * f i else 0) -
        (if (j : ℕ) + 1 = i then f j else 0) - (if (i : ℕ) + 1 = j then f j else 0) := fun j => by
    simp only [typeA, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs with h <;> first | omega | (rw [h]; ring)
  rw [Finset.sum_congr rfl fun j _ => he j, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (Fin.ext h).symm) (by simp),
      if_pos rfl]
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [if_neg (by omega)]
      exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    · have := i.isLt
      rw [if_pos h, Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩
        (fun j _ hj => if_neg fun e => hj (Fin.ext (by simp; omega))) (by simp),
        if_pos (by simp; omega)]
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩
        (fun j _ hj => if_neg fun e => hj (Fin.ext (by simp; omega))) (by simp), if_pos rfl]
    · exact Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; omega)

/-- The sum of the simple roots with index below `t`. -/
private def prefixRoot (m t : ℕ) : Fin m →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun i => if (i : ℕ) < t then 1 else 0

/-- The pairing of a simple coroot with a root-lattice vector given by a sequence. -/
private lemma coroot_apply (x : Fin m →₀ ℤ) (f : ℕ → ℤ) (hf : ∀ j : Fin m, x j = f j)
    (i : Fin m) : (typeA m).rootLattice.coroot i x = ∑ j, (typeA m).a i j * f j := by
  show linearCombination ℤ ((typeA m).a i) x = _
  rw [linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun j _ => by rw [hf, smul_eq_mul, mul_comm]

/-- The sums of the first simple roots are positive roots. -/
private lemma prefixRoot_mem_positiveRoots : ∀ {t : ℕ}, 1 ≤ t → t ≤ m →
    prefixRoot m t ∈ (typeA m).positiveRoots := by
  intro t h1 hm
  refine ⟨?_, fun i => by simp [prefixRoot]; split_ifs <;> simp⟩
  induction t, h1 using Nat.le_induction with
  | base =>
    refine ⟨1, one_mem _, ⟨0, hm⟩, Finsupp.ext fun i => ?_⟩
    simp [prefixRoot, Finsupp.single_apply, Fin.ext_iff, eq_comm]
  | succ t h1 ih =>
    obtain ⟨g, hg, j, hj⟩ := ih (by omega)
    refine ⟨(typeA m).simpleReflection ⟨t, hm⟩ * g,
      mul_mem (Subgroup.subset_closure ⟨_, rfl⟩) hg, j, ?_⟩
    rw [LinearEquiv.mul_apply, hj, simpleReflection, RootDatum.reflection_apply,
      coroot_apply _ (fun n => if n < t then 1 else 0) (fun j => by simp [prefixRoot])]
    refine Eq.trans (congrArg (fun c => _ - c • _) (sum_a_mul (fun n => if n < t then 1 else 0) _))
      ?_
    refine Finsupp.ext fun i => ?_
    simp only [lt_irrefl, if_false, if_pos (show 0 < t by omega),
      if_pos (show t - 1 < t by omega), if_neg (show ¬ t + 1 < t by omega)]
    simp [prefixRoot, rootLattice, Finsupp.single_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- The datum of type `A m` is simple for `m ≥ 1`. -/
theorem isSimple [NeZero m] : (typeA m).IsSimple := by
  refine ⟨isFiniteType, inferInstance, fun s hs hne => ?_⟩
  by_contra h
  push Not at h
  have step : ∀ i j : Fin m, (i : ℕ) + 1 = j → (i ∈ s ↔ j ∈ s) := fun i j e => by
    have ha : (typeA m).a i j ≠ 0 ∧ (typeA m).a j i ≠ 0 := by
      simp only [typeA, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    exact ⟨fun hi => by_contra fun hj => ha.1 (h i hi j hj),
      fun hj => by_contra fun hi => ha.2 (h j hj i hi)⟩
  have hall : ∀ (n : ℕ) (hn : n < m), (⟨n, hn⟩ : Fin m) ∈ s ↔ (0 : Fin m) ∈ s := by
    intro n
    induction n with
    | zero => exact fun _ => Iff.rfl
    | succ n ih => exact fun hn => (step ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl).symm.trans (ih _)
  obtain ⟨i, hi⟩ := hs
  exact hne (Set.eq_univ_of_forall fun j => (hall j j.isLt).2 ((hall i i.isLt).1 hi))

/-- The datum of type `A m` is normalised simple for `m ≥ 1`. -/
theorem isNormalisedSimple [NeZero m] : (typeA m).IsNormalisedSimple :=
  isSimple.isNormalisedSimple fun _ => rfl

/-- The lacing number of type `A m` is one. -/
theorem lacingNumber_eq [NeZero m] : (typeA m).lacingNumber = 1 :=
  isSimple.lacingNumber_eq_one fun _ => rfl

/-- The coefficients of the sum of all simple roots are one. -/
private lemma prefixRoot_self (j : Fin m) : prefixRoot m m j = 1 := by
  simp [prefixRoot]

/-- The sum of all simple roots pairs non-negatively with every simple coroot. -/
private lemma coroot_prefixRoot_nonneg (i : Fin m) :
    0 ≤ (typeA m).rootLattice.coroot i (prefixRoot m m) := by
  rw [coroot_apply _ (fun _ => 1) prefixRoot_self]
  refine le_of_le_of_eq ?_ (sum_a_mul (fun _ => 1) i).symm
  split_ifs <;> norm_num

/-- The dual Coxeter number of type `A m` is `m + 1`. -/
theorem dualCoxeterNumber_eq [NeZero m] : (typeA m).dualCoxeterNumber = m + 1 := by
  have hθ := prefixRoot_mem_positiveRoots (NeZero.one_le (n := m)) le_rfl
  have h := IsHighestRoot.two_mul_weightPairing_weylVector
    (isSimple.isHighestRoot_of_coroot_nonneg (fun _ => rfl) hθ coroot_prefixRoot_nonneg).1
  rw [form_self_eq_two (fun _ => rfl) hθ, weightPairing, linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)] at h
  simp [prefixRoot_self, weylVector, show ∀ i, (typeA m).d i = 1 from fun _ => rfl] at h
  omega

/-- The weights of the fundamental alcove of type `A m` at `k + m + 1` are those of level at
most `k`. -/
theorem mem_fundamentalAlcove_iff_sum_le [NeZero m] (k : ℕ) (w : Fin m → ℕ) :
    (fun i => (w i : ℤ)) ∈ (typeA m).fundamentalAlcove (k + (m + 1)) ↔ ∑ i, w i ≤ k := by
  rw [isSimple.mem_fundamentalAlcove_iff_of_highestRoot (fun _ => rfl)
    (prefixRoot_mem_positiveRoots (NeZero.one_le (n := m)) le_rfl) coroot_prefixRoot_nonneg]
  simp only [prefixRoot_self, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Int.natCast_nonneg, implies_true, true_and, nsmul_eq_mul, mul_one]
  constructor <;> intro h
  · exact_mod_cast (show (∑ i, (w i : ℤ)) ≤ (k : ℤ) by push_cast at h; omega)
  · have : (∑ i, (w i : ℤ)) ≤ (k : ℤ) := by exact_mod_cast h
    push_cast
    omega

/-- In type `A m` the class of the first fundamental weight generates the weights modulo the
roots, and `m + 1` times it is a root: the connection index is at most `m + 1`. -/
private lemma connectionIndex_dvd : (typeA m).connectionIndex ∣ m + 1 := by
  set R := (LinearMap.range (typeA m).weightLattice.rootHom).toAddSubgroup with hR
  let π := (QuotientAddGroup.mk' R).comp (proj (m := m)).toAddMonoidHom
  have hroot : ∀ j : Fin m, π (root j) = 0 := fun j => by
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨single j 1, ?_⟩
    rw [RootDatum.rootHom_single, one_smul]
    funext i
    show CartanMatrix.A m i j = proj (root j) i
    simp only [root, proj_apply, Pi.sub_apply, Pi.single_apply, CartanMatrix.A, Matrix.of_apply,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hgen : ∀ p : Fin (m + 1), π (Pi.single p 1) = π (Pi.single 0 1) := fun p => by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h := hroot j
      rw [root, map_sub, sub_eq_zero] at h
      exact h.symm.trans ih
  have hx : ∀ x, π x = (∑ p, x p) • π (Pi.single 0 1) := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hgen p, ← map_zsmul]
    congr 1
    funext q
    simp [Pi.single_apply]
  have htors : (m + 1 : ℤ) • π (Pi.single 0 1) = 0 := by
    have h := hx fun _ => 1
    have h0 : π (fun _ => 1) = 0 := by
      show QuotientAddGroup.mk' R (proj (fun _ => (1 : ℤ))) = 0
      rw [show proj (fun _ => (1 : ℤ)) = (0 : Fin m → ℤ) from funext fun i => sub_self 1, map_zero]
    rw [h0] at h
    simpa using h.symm
  have hsurj : Function.Surjective π := fun q => by
    obtain ⟨μ, rfl⟩ := QuotientAddGroup.mk'_surjective R q
    exact ⟨sect μ, congrArg (QuotientAddGroup.mk' R) (proj_sect μ)⟩
  have hzm : AddSubgroup.zmultiples (π (Pi.single 0 1)) = ⊤ := eq_top_iff.2 fun q _ => by
    obtain ⟨x, rfl⟩ := hsurj q
    exact ⟨∑ p, x p, (hx x).symm⟩
  have hcard : Nat.card ((Fin m → ℤ) ⧸ R) = addOrderOf (π (Pi.single 0 1)) := by
    rw [← Nat.card_zmultiples, hzm, AddSubgroup.card_top]
  rw [connectionIndex, ← hR, AddSubgroup.index, hcard]
  exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [← natCast_zsmul]; exact_mod_cast htors)

/-- In type `A m` the denominator of the form on weights is the connection index, `m + 1`. -/
theorem weightDenominator_eq_connectionIndex [NeZero m] :
    (typeA m).weightDenominator = (typeA m).connectionIndex := by
  refine Nat.dvd_antisymm isFiniteType.weightDenominator_dvd_connectionIndex
    (connectionIndex_dvd.trans ?_)
  let ν : Fin m → ℤ := fun i => if (i : ℕ) + 1 = m then 1 else 0
  let y : Fin m →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i => (i : ℕ) + 1
  have hy : (typeA m).weightLattice.rootHom y = fun i => ((m + 1 : ℕ) : ℤ) * ν i := by
    funext i
    rw [RootDatum.rootHom, linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      ((sum_a_mul (fun n => (n : ℤ) + 1) i).trans ?_)
    · simp [y, weightLattice, mul_comm]
    · have := i.isLt
      simp only [ν]
      split_ifs <;> push_cast <;> omega
  let μ : Fin m → ℤ := fun i => if (i : ℕ) = 0 then 1 else 0
  have h1 : ((m + 1 : ℕ) : ℚ) * (typeA m).weightForm μ ν = 1 := by
    have hw : (typeA m).weightPairing μ y = 1 := by
      rw [weightPairing, linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
        Finset.sum_eq_single (⟨0, NeZero.pos m⟩ : Fin m)
          (fun j _ hj => by
            rw [show μ j = 0 from if_neg fun e => hj (Fin.ext e), mul_zero, smul_zero]) (by simp)]
      simp [μ, y, typeA]
    have h := isFiniteType.weightForm_rootHom μ y
    rw [hy, hw, (typeA m).symmetriserGcd_eq_one (i := 0) rfl] at h
    simp [weightForm, Matrix.mulVec, dotProduct, Finset.mul_sum, div_eq_mul_inv, mul_comm,
      mul_left_comm, mul_assoc] at h ⊢
    exact h
  obtain ⟨n, hn⟩ := (Nat.sInf_mem (exists_mul_weightForm_eq (typeA m))).2 μ ν
  change ((typeA m).weightDenominator : ℚ) * _ = n at hn
  rw [← Int.natCast_dvd_natCast]
  refine ⟨n, ?_⟩
  have : ((typeA m).weightDenominator : ℚ) = ((m + 1 : ℕ) : ℚ) * n := by
    rw [← hn, mul_left_comm, h1, mul_one]
  exact_mod_cast this

end Canon.CartanDatum.TypeA

end

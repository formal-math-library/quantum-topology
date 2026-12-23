/-
Tests for joint cumulants.
-/
import Canon.Lemmas.LMOV.Cumulant.LogSeries
import Canon.Probability.RandomMatrix.ExternalField
import Canon.Published2.Cumulant
import Mathlib.Probability.Moments.Covariance

/-!
# Tests for joint cumulants

* The cumulants of one, two and three variables; that of two random variables is their covariance.
* The recursion: a moment is the sum, over the blocks of one variable, of the cumulant of the block
  times the moment of the rest.
* The cumulant of a set with a variable that is independent of the others is zero.
* **The logarithm**: the cumulants are the coefficients of the logarithm of the generating series of
  the moments.
* The connected expectations of a matrix model are the joint cumulants.
-/

namespace Published2.Cumulant.Sanity

open Finset MeasureTheory

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The recursion at one variable. -/
theorem sum_jointCumulant_mul {m : Finset ι → R} (hm : m ∅ = 1) {s : Finset ι} {i : ι}
    (hi : i ∉ s) :
    ∑ t ∈ s.powerset, jointCumulant m (insert i t) * m (s \ t) = m (insert i s) :=
  LMOV.Cumulant.sum_cumulant_mul hm hi

/-- Only the moments of nonempty sets matter, so that of no variables may be taken to be one. -/
theorem jointCumulant_update (m : Finset ι → R) (s : Finset ι) :
    jointCumulant (Function.update m ∅ 1) s = jointCumulant m s :=
  LMOV.Cumulant.cumulant_congr fun _ _ h => Function.update_of_ne h.ne_empty _ _

/-- The cumulant of no variables. -/
theorem jointCumulant_empty (m : Finset ι → R) : jointCumulant m ∅ = 1 := by
  refine (sum_eq_single (default : Finpartition (⊥ : Finset ι))
    (fun P _ h => absurd (Subsingleton.elim P default) h) fun h => absurd (mem_univ _) h).trans ?_
  rw [Finpartition.parts_eq_empty_iff.2 rfl]
  simp

/-- The cumulant of one variable is its expectation. -/
theorem jointCumulant_singleton (m : Finset ι → R) (i : ι) : jointCumulant m {i} = m {i} := by
  have h := sum_jointCumulant_mul (m := Function.update m ∅ 1) (by simp) (notMem_empty i)
  simpa [jointCumulant_update] using h

/-- The cumulant of two variables. -/
theorem jointCumulant_pair (m : Finset ι → R) {i j : ι} (h : i ≠ j) :
    jointCumulant m {i, j} = m {i, j} - m {i} * m {j} := by
  have := sum_jointCumulant_mul (m := Function.update m ∅ 1) (by simp) (notMem_singleton.2 h)
  rw [← insert_empty_eq j, sum_powerset_insert (notMem_empty j), powerset_empty] at this
  simp only [jointCumulant_update, sum_singleton, insert_empty_eq, sdiff_empty, sdiff_self,
    jointCumulant_singleton] at this
  simp at this
  linear_combination this

/-- The cumulant of three variables. -/
theorem jointCumulant_triple (m : Finset ι → R) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : jointCumulant m {i, j, k} =
      m {i, j, k} - m {i} * m {j, k} - m {j} * m {i, k} - m {k} * m {i, j} +
        2 * m {i} * m {j} * m {k} := by
  have := sum_jointCumulant_mul (m := Function.update m ∅ 1) (s := {j, k}) (i := i) (by simp)
    (by simp [hij, hik])
  rw [sum_powerset_insert (by simpa), ← insert_empty_eq k, sum_powerset_insert (notMem_empty k),
    powerset_empty, sum_powerset_insert (notMem_empty k), powerset_empty] at this
  have h₁ : ({k} : Finset ι) \ {j} = {k} := sdiff_eq_self_of_disjoint (by simpa using hjk.symm)
  have h₂ : ({k} : Finset ι) \ {j, k} = ∅ := sdiff_eq_empty_iff_subset.2 (by simp)
  simp [jointCumulant_update, jointCumulant_singleton, jointCumulant_pair, hij, hik, hjk, h₁,
    h₂] at this
  linear_combination this

/-- **The cumulant of two random variables is their covariance.** -/
theorem jointCumulant_eq_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {i j : ι} (h : i ≠ j) (hi : MemLp (X i) 2 μ)
    (hj : MemLp (X j) 2 μ) :
    jointCumulant (fun s => ∫ ω, ∏ k ∈ s, X k ω ∂μ) {i, j} =
      ProbabilityTheory.covariance (X i) (X j) μ := by
  rw [jointCumulant_pair _ h, ProbabilityTheory.covariance_eq_sub hi hj]
  simp [prod_pair h]

/-- **Independence**: the cumulant of a set with two independent parts is zero. -/
theorem jointCumulant_union {m : Finset ι → R} (hm : m ∅ = 1) {s t : Finset ι} (hs : s.Nonempty)
    (ht : t.Nonempty) (hst : Disjoint s t) (h : ∀ a ⊆ s, ∀ b ⊆ t, m (a ∪ b) = m a * m b) :
    jointCumulant m (s ∪ t) = 0 := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := ht
  have hit : i ∉ t := disjoint_left.1 hst hi
  have hu : insert i (s.erase i ∪ t) = s ∪ t := by rw [← insert_union, insert_erase hi]
  rw [← hu]
  refine (LMOV.Cumulant.eq_cumulant (X := fun u =>
    if u ⊆ s.erase i then jointCumulant m (insert i u) else 0) hm (by simp [hit]) ?_).symm.trans
    (if_neg fun h => disjoint_left.1 hst (mem_of_mem_erase (h (mem_union_right _ hj))) hj)
  intro u hu
  have hut : u = u ∩ s.erase i ∪ u ∩ t := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hu]
  have hd : Disjoint (u ∩ s.erase i) (u ∩ t) :=
    hst.mono (inter_subset_right.trans (erase_subset i s)) inter_subset_right
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, show u.powerset.filter (· ⊆ s.erase i) = (u ∩ s.erase i).powerset by
    ext a; simp [subset_inter_iff]]
  have hm' (a : Finset ι) (ha : a ∈ (u ∩ s.erase i).powerset) :
      jointCumulant m (insert i a) * m (u \ a) =
        jointCumulant m (insert i a) * m ((u ∩ s.erase i) \ a) * m (u ∩ t) := by
    rw [mul_assoc, ← h _ (sdiff_subset.trans (inter_subset_right.trans (erase_subset i s))) _
      inter_subset_right]
    conv_lhs => rw [hut, union_sdiff_distrib,
      sdiff_eq_self_of_disjoint (hd.symm.mono_right (mem_powerset.1 ha))]
  rw [sum_congr rfl hm', ← sum_mul, sum_jointCumulant_mul hm (by simp), ← h _
    (insert_subset hi (inter_subset_right.trans (erase_subset i s))) _ inter_subset_right,
    insert_union, ← hut]

/-- **The logarithm**: if a series `G` without constant term has the exponential `∑_s m(s) X^s + …`,
its coefficient at the product of the variables in `s` is the cumulant of `s`. -/
theorem jointCumulant_coeff_exp [Algebra ℚ R] {G : MvPowerSeries ι R}
    (hG : MvPowerSeries.constantCoeff G = 0) {s : Finset ι} (hs : s.Nonempty) :
    jointCumulant (fun t => MvPowerSeries.coeff (∑ i ∈ t, Finsupp.single i 1)
      ((PowerSeries.exp R).subst G)) s = MvPowerSeries.coeff (∑ i ∈ s, Finsupp.single i 1) G := by
  have h (t : Finset ι) (F : MvPowerSeries ι R) : LMOV.Cumulant.moment id t F =
      MvPowerSeries.coeff (∑ i ∈ t, Finsupp.single i 1) F := by
    rw [LMOV.Cumulant.moment_apply, Finsupp.prod, prod_eq_one, Nat.cast_one, one_mul]
    · rfl
    · intro i _
      have : (∑ k ∈ t, Finsupp.single k 1) i = if i ∈ t then 1 else 0 := by
        simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine (congrArg Nat.factorial this).trans ?_
      split_ifs <;> rfl
  have := LMOV.Cumulant.cumulant_moment_exp id hG hs
  simp only [h] at this
  exact this

/-- The connected expectations of a matrix model are the joint cumulants. -/
theorem connectedExpectation_eq_jointCumulant {N k : ℕ} (M : RandomMatrix.ExternalFieldModel N)
    (f : Fin k → Matrix (Fin N) (Fin N) ℂ → ℂ) : M.connectedExpectation f =
      jointCumulant (fun s => M.expectation fun A => ∏ i ∈ s, f i A) univ := by
  refine (sum_bij (fun P _ => P.parts) (fun P _ => ?_) (fun P _ Q _ h => Finpartition.ext h)
    (fun p hp => ?_) fun _ _ => rfl).symm
  · simp only [RandomMatrix.setPartitions, mem_filter, mem_powerset]
    exact ⟨fun _ _ => mem_powerset.2 (subset_univ _), P.bot_notMem, P.sup_parts,
      fun a ha b hb h => P.disjoint ha hb h⟩
  · simp only [RandomMatrix.setPartitions, mem_filter, mem_powerset] at hp
    exact ⟨⟨p, supIndep_iff_pairwiseDisjoint.2 fun a ha b hb h => hp.2.2.2 a ha b hb h, hp.2.2.1,
      hp.2.1⟩, mem_univ _, rfl⟩

end Published2.Cumulant.Sanity

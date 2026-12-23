/-
One curve of a loose system replaced or slightly moved.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Band
import Canon.Trisection.Proofs.Loose.Basic

/-!
# Replacing and moving one curve

## Main results

* `HandleCalculus.IsLooseSystem.update`: the conditions for one new curve.
* `HandleCalculus.IsLooseSystem.eventually_update`: a small motion keeps a system loose.
* `HandleCalculus.IsLooseSystem.exists_null`: in a band almost every parallel will do.
-/

open Set Function Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {I : Type*} [DecidableEq I] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {col : I → Fin 3}
  {γ : I → SimpleClosedCurve (𝓡 2) F} {i : I}

/-- The points on curves of two colours both other than that of `i`. -/
def otherCorners (col : I → Fin 3) (γ : I → SimpleClosedCurve (𝓡 2) F) (i : I) : Set F :=
  {z | ∃ j k, col j ≠ col i ∧ col k ≠ col i ∧ col j ≠ col k ∧ z ∈ (γ j).range ∧ z ∈ (γ k).range}

/-- A system with one new curve is loose when the curve misses the others of its colour and the
corners of the other colours and is transverse to their curves. -/
theorem IsLooseSystem.update (hl : IsLooseSystem col γ) {g : SimpleClosedCurve (𝓡 2) F}
    (hd : ∀ j, j ≠ i → col j = col i → Disjoint g.range (γ j).range)
    (ht : ∀ j, col j ≠ col i → g.IsTransverse (γ j))
    (hc : Disjoint g.range (otherCorners col γ i)) :
    IsLooseSystem col (Function.update γ i g) := by
  refine ⟨fun j k hjk hne => ?_, fun j k hjk => ?_, fun j k m h1 h2 h3 z hz1 hz2 hz3 => ?_⟩
  · by_cases hj : j = i <;> by_cases hk : k = i
    · exact absurd (hj.trans hk.symm) hne
    · subst hj
      rw [update_self, update_of_ne hk]
      exact hd k hk hjk.symm
    · subst hk
      rw [update_self, update_of_ne hj]
      exact (hd j hj hjk).symm
    · rw [update_of_ne hj, update_of_ne hk]
      exact hl.disjoint j k hjk hne
  · by_cases hj : j = i <;> by_cases hk : k = i
    · exact absurd (by rw [hj, hk]) hjk
    · subst hj
      rw [update_self, update_of_ne hk]
      exact ht k (Ne.symm hjk)
    · subst hk
      rw [update_self, update_of_ne hj]
      exact (ht j hjk).symm
    · rw [update_of_ne hj, update_of_ne hk]
      exact hl.transverse j k hjk
  · by_cases hj : j = i
    · subst hj
      rw [update_of_ne (fun h => h1 (by rw [h]))] at hz2
      rw [update_of_ne (fun h => h3 (by rw [h]))] at hz3
      rw [update_self] at hz1
      exact disjoint_left.1 hc hz1 ⟨k, m, Ne.symm h1, h3, h2, hz2, hz3⟩
    by_cases hk : k = i
    · subst hk
      rw [update_of_ne hj] at hz1
      rw [update_of_ne (fun h => h2 (by rw [h]))] at hz3
      rw [update_self] at hz2
      exact disjoint_left.1 hc hz2 ⟨j, m, h1, Ne.symm h2, Ne.symm h3, hz1, hz3⟩
    by_cases hm : m = i
    · subst hm
      rw [update_of_ne hj] at hz1
      rw [update_of_ne hk] at hz2
      rw [update_self] at hz3
      exact disjoint_left.1 hc hz3 ⟨j, k, Ne.symm h3, h2, h1, hz1, hz2⟩
    rw [update_of_ne hj] at hz1
    rw [update_of_ne hk] at hz2
    rw [update_of_ne hm] at hz3
    exact hl.noTriple j k m h1 h2 h3 z hz1 hz2 hz3

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [Finite I]

omit [DecidableEq I] in
/-- The corners of the other colours are finite in number. -/
theorem IsLooseSystem.finite_otherCorners (hl : IsLooseSystem col γ)
    (o : ManifoldOrientation (𝓡 2) F) : (otherCorners col γ i).Finite :=
  (hl.finite_crossingSet o).subset fun _ ⟨j, k, _, _, h, hj, hk⟩ => ⟨j, k, h, hj, hk⟩

/-- A small motion of one curve, off the others of its colour, keeps a system loose. -/
theorem IsLooseSystem.eventually_update {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (o : ManifoldOrientation (𝓡 2) F) (hl : IsLooseSystem col γ)
    {B : P → SimpleClosedCurve (𝓡 2) F}
    (hB : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun z : P × ℝ => B z.1 z.2) {p₀ : P}
    (h₀ : B p₀ = γ i)
    (hd : ∀ᶠ p in 𝓝 p₀, ∀ j, j ≠ i → col j = col i → Disjoint (B p).range (γ j).range) :
    ∀ᶠ p in 𝓝 p₀, IsLooseSystem col (Function.update γ i (B p)) := by
  have hperiod : ∀ p t, B p t = B p (Int.fract t) := fun p t => by
    rw [← apply_add_int (B p) (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have hmem : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have htr : ∀ j, col j ≠ col i → ∀ᶠ p in 𝓝 p₀, (B p).IsTransverse (γ j) := by
    intro j hj
    obtain ⟨e, he, hcore⟩ := exists_annularBand o (γ j)
    have he0 : he.parallel 0 = γ j := SimpleClosedCurve.ext_toFun (funext hcore)
    have hC : IsClosed (γ j).range := (γ j).isCompact_range.isClosed
    have hev : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (0 : ℝ) 1, B p t ∈ (γ j).range →
        deriv (fun u => bandHeight e (B p u)) t ≠ 0 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      by_cases ht : B p₀ t ∈ (γ j).range
      swap
      · exact (hB.continuous.continuousAt (x := (p₀, t)) |>.eventually
          (hC.isOpen_compl.mem_nhds ht)).mono fun w hw h => absurd h hw
      obtain ⟨hr, hh⟩ := he.mem_range_parallel_iff.1 (he0 ▸ ht : B p₀ t ∈ (he.parallel 0).range)
      have hne : deriv (fun u => bandHeight e (B p₀ u)) t ≠ 0 :=
        (he.isTransverse_parallel_iff (B p₀) 0).1
          (by rw [he0, h₀]; exact hl.transverse j i hj) t hr hh
      exact ((continuousAt_deriv_snd (φ := fun w : P × ℝ => bandHeight e (B w.1 w.2))
        (w := (p₀, t)) (contDiffAt_bandHeight_comp he (hB (p₀, t)) hr)).eventually_ne hne).mono
        fun w hw _ => hw
    filter_upwards [hev] with p hp
    rw [← he0]
    refine ((he.isTransverse_parallel_iff (B p) 0).2 fun t hr hh => ?_).symm
    have hmemj : B p (Int.fract t) ∈ (γ j).range := by
      rw [← hperiod, ← he0]
      exact he.mem_range_parallel_iff.2 ⟨hr, hh⟩
    have hd' := hp _ (hmem t) hmemj
    have hfun : (fun u => bandHeight e (B p u)) =
        fun u => bandHeight e (B p (u + -(⌊t⌋ : ℝ))) := funext fun u => by
      have := apply_add_int (B p) u (-⌊t⌋)
      push_cast at this
      rw [this]
    rw [hfun, deriv_comp_add_const (f := fun u => bandHeight e (B p u)),
      show t + -(⌊t⌋ : ℝ) = Int.fract t by rw [Int.fract]; ring]
    exact hd'
  have hco : ∀ z ∈ otherCorners col γ i, ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (0 : ℝ) 1, B p t ≠ z := by
    rintro z ⟨j, k, hj, hk, hjk, hzj, hzk⟩
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      hB.continuous.continuousAt (x := (p₀, t)) |>.eventually (isOpen_ne.mem_nhds fun he => ?_)
    exact hl.noTriple i j k (Ne.symm hj) hjk hk z ⟨t, by rw [← he, ← h₀]⟩ hzj hzk
  filter_upwards [hd, (eventually_all.2 fun j => eventually_imp_distrib_left.2 (htr j)),
    (eventually_all_finite (hl.finite_otherCorners o)).2 hco] with p h1 h2 h3
  refine hl.update h1 h2 (disjoint_left.2 ?_)
  rintro _ ⟨t, rfl⟩ hz
  exact h3 _ hz _ (hmem t) (hperiod p t).symm

omit [DecidableEq I] in
/-- In any band almost every parallel is transverse to the curves of the other colours and off
their corners. -/
theorem IsLooseSystem.exists_null_transverse (o : ManifoldOrientation (𝓡 2) F)
    (hl : IsLooseSystem col γ) (i : I) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) :
    ∃ S : Set ℝ, MeasureTheory.volume S = 0 ∧ ∀ r, r ∉ S →
      (∀ j, (he.parallel r).IsTransverse (γ j)) ∧
        Disjoint (he.parallel r).range (otherCorners col γ i) := by
  refine ⟨(⋃ j, {r | ¬(he.parallel r).IsTransverse (γ j)}) ∪
      bandHeight e '' otherCorners col γ i,
    MeasureTheory.measure_union_null
      (MeasureTheory.measure_iUnion_null fun j => he.volume_setOf_not_isTransverse (γ j))
      (((hl.finite_otherCorners o).image _).measure_zero _), fun r hr => ?_⟩
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not] at hr
  exact ⟨hr.1, disjoint_left.2 fun z hz hzc =>
    hr.2 ⟨z, hzc, (he.mem_range_parallel_iff.1 hz).2⟩⟩

/-- In a band off the other curves of its colour almost every parallel makes a loose system. -/
theorem IsLooseSystem.exists_null (o : ManifoldOrientation (𝓡 2) F) (hl : IsLooseSystem col γ)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hd : ∀ j, j ≠ i → col j = col i → Disjoint (Set.range e) (γ j).range) :
    ∃ S : Set ℝ, MeasureTheory.volume S = 0 ∧
      ∀ r, r ∉ S → IsLooseSystem col (Function.update γ i (he.parallel r)) := by
  obtain ⟨S, hS, hr⟩ := hl.exists_null_transverse o i he
  exact ⟨S, hS, fun r h => hl.update (fun j hj hc => (hd j hj hc).mono_left
    (range_subset_iff.2 fun t => mem_range_self (t, r))) (fun j _ => (hr r h).1 j) (hr r h).2⟩

end HandleCalculus

end

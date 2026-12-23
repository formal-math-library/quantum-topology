import Canon.Topology.Algebra.HuberRing.PowerBoundedSubring
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section

namespace PowerBoundedSubringSanity

open Filter Topology

/-- The carrier of `powerBoundedSubring R` is the set `powerBounded R` of power-bounded elements.
Ours. -/
theorem coe_powerBoundedSubring (R : Type*) [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] : (powerBoundedSubring R : Set R) = powerBounded R :=
  rfl

section Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- In a Huber ring, `0` has a basis of neighbourhoods that are additive subgroups, the
images in `A` of the powers `Iⁿ` of an ideal of definition `I` of a ring of definition `A₀`.
Ours. -/
theorem exists_addSubgroup_nhds_subset [IsHuberRing A] :
    ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, (G : Set A) ∈ 𝓝 (0 : A) ∧ (G : Set A) ⊆ U := by
  obtain ⟨A₀, hA₀, I, -, hI⟩ := IsHuberRing.exists_isRingOfDefinition (A := A)
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  intro U hU
  have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (0 : A₀) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨n, hn⟩ := hbasis _ hU'
  refine ⟨(I ^ n).toAddSubgroup.map A₀.subtype.toAddMonoidHom, ?_, ?_⟩
  · rw [AddSubgroup.coe_map]
    exact (hA₀.isOpenMap_subtype_val _ (hopen n)).mem_nhds ⟨0, (I ^ n).zero_mem, rfl⟩
  · rw [AddSubgroup.coe_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hn ha

/-- A Huber ring is non-archimedean (Mathlib's `NonarchimedeanRing`): every neighbourhood
of `0` contains an open additive subgroup (an additive subgroup that is a neighbourhood of `0` is
open).
So `powerBoundedSubring A` is defined for every Huber ring `A`. Ours.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.8.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem nonarchimedeanRing_of_isHuberRing [IsHuberRing A] : NonarchimedeanRing A :=
  { toIsTopologicalRing := inferInstance
    is_nonarchimedean := fun U hU => by
      obtain ⟨G, hG0, hGU⟩ := PowerBoundedSubringSanity.exists_addSubgroup_nhds_subset U hU
      exact ⟨⟨G, AddSubgroup.isOpen_of_mem_nhds G hG0⟩, hGU⟩ }

/-- At the source's binders: for every Huber ring `A` the subring `A° = powerBoundedSubring A`
exists (a Huber ring is non-archimedean) and its carrier is the set `powerBounded A` of
power-bounded elements. Ours.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.8.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem exists_nonarchimedeanRing_coe_powerBoundedSubring [IsHuberRing A] :
    ∃ _ : NonarchimedeanRing A, (powerBoundedSubring A : Set A) = powerBounded A :=
  ⟨PowerBoundedSubringSanity.nonarchimedeanRing_of_isHuberRing,
    @PowerBoundedSubringSanity.coe_powerBoundedSubring A _ _
      PowerBoundedSubringSanity.nonarchimedeanRing_of_isHuberRing⟩

end Huber

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ℚ_p` is non-archimedean: the open balls around `0` are open additive subgroups
(the ultrametric inequality). Ours. -/
theorem nonarchimedeanRing_padic : NonarchimedeanRing ℚ_[p] :=
  { is_nonarchimedean := fun U hU => by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨{ carrier := Metric.ball 0 ε
                add_mem' := fun {a b} ha hb => ?_
                zero_mem' := Metric.mem_ball_self hε
                neg_mem' := fun {a} ha => ?_
                isOpen' := Metric.isOpen_ball }, hball⟩
      · rw [mem_ball_zero_iff] at ha hb ⊢
        exact lt_of_le_of_lt (Padic.nonarchimedean a b) (max_lt ha hb)
      · rw [mem_ball_zero_iff] at ha ⊢
        rwa [norm_neg] }

/-- Subsets of `ℚ_p` of norm `≤ 1` are bounded. Ours. -/
theorem padic_isBounded_of_norm_le_one {S : Set ℚ_[p]} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv s hs => hball ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul]
  calc ‖v‖ * ‖s‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hS s hs) (norm_nonneg v)
    _ < ε := by rwa [mul_one]

/-- An element of `ℚ_p` of norm `> 1` is not power-bounded. Ours. -/
theorem padic_not_isPowerBounded {x : ℚ_[p]} (hx : 1 < ‖x‖) : ¬ IsPowerBounded x := by
  intro h
  obtain ⟨V, hV, hVS⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).eventually hV).exists
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ m) hx
  have h' := hVS ((p : ℚ_[p]) ^ m) hm (x ^ n) ⟨n, rfl⟩
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_lt_iff₀ hp0, mul_one] at h'
  exact lt_asymm hn h'

/-- `ℚ_p° = ℤ_p` as sets. Ours. -/
theorem powerBounded_padic : powerBounded ℚ_[p] = (PadicInt.subring p : Set ℚ_[p]) := by
  ext x
  refine ⟨fun h => not_lt.mp fun hx => PowerBoundedSubringSanity.padic_not_isPowerBounded hx h,
    fun hx => ?_⟩
  apply PowerBoundedSubringSanity.padic_isBounded_of_norm_le_one
  rintro _ ⟨n, rfl⟩
  have hx' : ‖x‖ ≤ 1 := hx
  show ‖x ^ n‖ ≤ 1
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg x) hx'

end Padic

/-- The subring `A°` of `ℚ₂` (Huber: `isHuberRing_padic_two`, HuberRing's file of checks): it is
defined there (`ℚ₂` is non-archimedean) and it is `ℤ₂`; in particular `1/2 ∉ ℚ₂°`. Ours.
See more: scholze-torsion-locally-symmetric, p. 11, footnote 2.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem exists_nonarchimedeanRing_coe_powerBoundedSubring_padic_two :
    ∃ _ : NonarchimedeanRing ℚ_[2],
      (powerBoundedSubring ℚ_[2] : Set ℚ_[2]) = (PadicInt.subring 2 : Set ℚ_[2]) :=
  ⟨PowerBoundedSubringSanity.nonarchimedeanRing_padic,
    PowerBoundedSubringSanity.powerBounded_padic⟩

end PowerBoundedSubringSanity

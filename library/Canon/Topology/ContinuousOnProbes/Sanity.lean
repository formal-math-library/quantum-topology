import Canon.Topology.ContinuousOnProbes
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Topology.DiscreteSubset

namespace ContinuousOnProbesSanity

open Topology

/-- The identity of the Fortissimo space onto the discrete real line is continuous on compact
Hausdorff probes: a probe has compact, hence finite, image, so it is locally constant.
Catalogue: infrastructure. -/
theorem fortissimo_id_continuousOnProbes :
    @ContinuousOnProbes ℝ ℝ (nhdsAdjoint 0 Filter.cocountable) ⊥ id := by
  let τ : TopologicalSpace ℝ := nhdsAdjoint 0 Filter.cocountable
  intro K _ _ _ p
  have hcl : ∀ C : Set ℝ, C.Countable → IsClosed C := fun C hC ↦
    isOpen_compl_iff.mp fun _ ↦ Filter.mem_cocountable.2 (by rwa [compl_compl])
  have hfin : (Set.range p \ {0}).Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding _ hinf
    let D : Set ℝ := Set.range fun n ↦ (e n : ℝ)
    have hDS : D ⊆ Set.range p \ {0} := by
      rintro _ ⟨n, rfl⟩
      exact (e n).2
    have hDc : IsCompact D :=
      (isCompact_range p.continuous).of_isClosed_subset (hcl D (Set.countable_range _))
        (hDS.trans Set.sdiff_subset)
    have hDd : IsDiscrete D := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro y hy
      refine ⟨{y}, fun h0 ↦ absurd (Set.mem_singleton_iff.1 h0).symm (hDS hy).2, ?_⟩
      exact Set.singleton_inter_of_mem hy
    have hinj : Function.Injective fun n ↦ (e n : ℝ) :=
      fun m n h ↦ e.injective (Subtype.ext h)
    exact Set.infinite_range_of_injective hinj (hDc.finite hDd)
  have hrange : (Set.range p).Finite :=
    (hfin.union (Set.finite_singleton 0)).subset fun x hx ↦ by
      by_cases h : x = 0
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
  refine continuous_def.2 fun s _ ↦ ?_
  have hpre : (id ∘ p) ⁻¹' s = (p ⁻¹' (Set.range p \ s))ᶜ := by
    ext t
    simp
  rw [hpre]
  exact ((hcl _ (hrange.subset Set.sdiff_subset).countable).preimage p.continuous).isOpen_compl

/-- A separating example: the identity of the Fortissimo space onto the discrete real line is
continuous on compact Hausdorff probes and is not continuous.
Catalogue: infrastructure. -/
theorem fortissimo_id_continuousOnProbes_not_continuous :
    @ContinuousOnProbes ℝ ℝ (nhdsAdjoint 0 Filter.cocountable) ⊥ id ∧
      ¬ @Continuous ℝ ℝ (nhdsAdjoint 0 Filter.cocountable) ⊥ id := by
  refine ⟨fortissimo_id_continuousOnProbes, fun h ↦ ?_⟩
  have h0 : @IsOpen ℝ (nhdsAdjoint 0 Filter.cocountable) {0} :=
    @Continuous.isOpen_preimage ℝ ℝ (nhdsAdjoint 0 Filter.cocountable) ⊥ id h {0}
      (@isOpen_discrete ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl) {0})
  have hc : ({0}ᶜ : Set ℝ).Countable := Filter.mem_cocountable.1 (h0 rfl)
  apply Cardinal.not_countable_real
  rw [← Set.union_compl_self ({0} : Set ℝ)]
  exact (Set.countable_singleton 0).union hc

end ContinuousOnProbesSanity

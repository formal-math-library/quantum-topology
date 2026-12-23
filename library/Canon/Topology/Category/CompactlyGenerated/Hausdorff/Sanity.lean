import Canon.Topology.Category.CompactlyGenerated.Hausdorff
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Sequences

universe u

open Topology

namespace HausdorffCompactlyGeneratedSpace.Sanity

/-- Every locally compact Hausdorff space is a Hausdorff compactly generated space.
Catalogue: ht-def-compactly-generated-space-2. -/
theorem of_locallyCompactSpace (X : Type u) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : HausdorffCompactlyGeneratedSpace X :=
  { toT2Space := inferInstance, toCompactlyCoherentSpace := inferInstance }

/-- The real line `ℝ` is a Hausdorff compactly generated space: it is a locally compact Hausdorff
space.
Catalogue: ht-def-compactly-generated-space-2. -/
theorem real : HausdorffCompactlyGeneratedSpace ℝ :=
  of_locallyCompactSpace ℝ

/-- A space is a Hausdorff compactly generated space iff it is Hausdorff and a subset `A` is
closed whenever `A ∩ C` is closed for every compact subset `C` (Davis–Kirk, Definition 6.1, as
written).
Catalogue: ht-def-compactly-generated-space-2. -/
theorem iff_t2Space_and_isClosed_of_isClosed_inter (X : Type u) [TopologicalSpace X] :
    HausdorffCompactlyGeneratedSpace X ↔
      T2Space X ∧ ∀ A : Set X, (∀ C : Set X, IsCompact C → IsClosed (A ∩ C)) → IsClosed A := by
  constructor
  · intro h
    refine ⟨h.toT2Space, fun A hA => (CompactlyCoherentSpace.isClosed_iff A).2 fun C hC => ?_⟩
    rw [← Subtype.preimage_coe_inter_self]
    exact (hA C hC).preimage_val
  · rintro ⟨h2, h⟩
    have : CompactlyGeneratedSpace X := compactlyGeneratedSpace_of_isClosed_of_t2 h
    exact { toT2Space := h2, toCompactlyCoherentSpace := inferInstance }

/-- The rationals `ℚ` are a Hausdorff compactly generated space (a metric space), but they are
not locally compact.
Catalogue: ht-def-compactly-generated-space-2. -/
theorem rat_and_not_locallyCompactSpace :
    HausdorffCompactlyGeneratedSpace ℚ ∧ ¬ LocallyCompactSpace ℚ := by
  refine ⟨{ toT2Space := inferInstance, toCompactlyCoherentSpace := inferInstance }, fun h => ?_⟩
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : ℚ)
  have h0 : (0 : ℚ) ∈ interior K := mem_interior_iff_mem_nhds.2 hK0
  rw [Rat.interior_compact_eq_empty hK] at h0
  exact h0

/-- The Sierpiński space `Prop` (open sets `∅`, `{True}`, `univ`) is not a Hausdorff compactly
generated space: the only neighbourhood of `False` is the whole space. Being finite, it is compact
and so satisfies the compact-subset condition.
Catalogue: ht-def-compactly-generated-space-2. -/
theorem not_sierpinski : ¬ HausdorffCompactlyGeneratedSpace Prop := by
  intro h
  obtain ⟨U, V, hU, -, hFU, hTV, hUV⟩ :=
    t2_separation (show (False : Prop) ≠ True by simp)
  have hUuniv : U = Set.univ := by simpa [nhds_false] using hU.mem_nhds hFU
  subst hUuniv
  exact Set.disjoint_left.mp hUV (Set.mem_univ True) hTV

end HausdorffCompactlyGeneratedSpace.Sanity

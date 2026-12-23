import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Path

/-!
# Powers in fundamental groups hold near a compact set

If a loop is a power in the fundamental group of a space, it is a power in that of every subspace
that contains a certain compact set.

## Main results

* `Canon.exists_isCompact_forall_zpow_eq`
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

variable {Y : Type*} [TopologicalSpace Y]

/-- A relation `g ^ n = [q]` holds in every subspace containing a certain compact set. -/
theorem exists_isCompact_forall_zpow_eq {y : Y} (g : FundamentalGroup Y y) (n : ℤ) (q : Path y y)
    (h : g ^ n = FundamentalGroup.fromPath (.mk q)) :
    ∃ K : Set Y, IsCompact K ∧ range q ⊆ K ∧ ∀ U : Set Y, K ⊆ U →
      ∀ (z : U) (b : Path z z), (z : Y) = y → (∀ t, (b t : Y) = q t) →
        ∃ a : FundamentalGroup U z, a ^ n = FundamentalGroup.fromPath (.mk b) := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
  set A : Set Y := range p
  let x₀ : A := ⟨y, ⟨0, p.source⟩⟩
  let p₀ : Path x₀ x₀ := ⟨⟨fun t => ⟨p t, mem_range_self t⟩,
    p.continuous.subtype_mk _⟩, Subtype.ext p.source, Subtype.ext p.target⟩
  let incl : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨P, hP⟩ := Quotient.exists_rep (FundamentalGroup.fromPath (.mk p₀) ^ n :
    FundamentalGroup A x₀)
  have hmap : FundamentalGroup.map incl x₀ (FundamentalGroup.fromPath (.mk P)) =
      FundamentalGroup.fromPath (.mk q) := by
    rw [show (FundamentalGroup.fromPath (.mk P) : FundamentalGroup A x₀) =
      FundamentalGroup.fromPath (.mk p₀) ^ n from hP, map_zpow, ← h]
    rfl
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact (hmap : Path.Homotopic.Quotient.mk (P.map
    incl.continuous) = Path.Homotopic.Quotient.mk q)
  refine ⟨A ∪ range H, (isCompact_range p.continuous).union (isCompact_range H.continuous),
    fun w hw => ?_, fun U hU z b hz hb => ?_⟩
  · obtain ⟨t, rfl⟩ := hw
    exact .inr ⟨(1, t), H.apply_one t⟩
  obtain ⟨z, hzU⟩ := z
  subst hz
  let j : C(A, U) := ⟨fun w => ⟨w, hU (.inl w.2)⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨FundamentalGroup.map j x₀ (FundamentalGroup.fromPath (.mk p₀)), ?_⟩
  rw [← map_zpow, ← hP]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
    ⟨{ toFun := fun s => ⟨H s, hU (.inr (mem_range_self s))⟩
       continuous_toFun := H.continuous.subtype_mk _
       map_zero_left := fun t => Subtype.ext (H.apply_zero t)
       map_one_left := fun t => Subtype.ext ((H.apply_one t).trans (hb t).symm)
       prop' := fun s t ht => Subtype.ext (H.prop' s t ht) }⟩)

end Canon

import Canon.TangleGeneral.Excision.Proofs.Margins.Base
import Canon.TangleGeneral.Labels.Proofs.LabelModel

/-!
# Margins of families with labels in open sets

Over a closed window the labels of a family are continuous, so if they lie in one open set over a
parameter they do so over the nearby ones.  So the families whose labels lie in one of several
open sets give a base of a tower with the margin property for windows.

## Main results

* `TangleGeneral.Labels.hasWindowMargin_smallBase_memberLabelSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Continuous TangleGeneral.Excision
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n)) {ι : Type*}
  {U : ι → Set X}

/-- The members of a family have one part, so its points are those of the part. -/
theorem union_eq_part {d : ℕ} {K : Fin d → ℕ} (μ : FamilyMember d 1 K) :
    μ.union = μ.part 0 :=
  Set.ext fun e ↦ ⟨fun h ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 h
    rwa [Subsingleton.elim β 0] at hβ, fun h ↦ mem_iUnion.2 ⟨0, h⟩⟩

/-- **Margins of label pieces.** The families whose labels lie in one of several open sets give a
base with the margin property for windows. -/
theorem hasWindowMargin_smallBase_memberLabelSub (hU : ∀ a, IsOpen (U a)) :
    CutModel.HasWindowMargin
      (CutModel.smallBase (Local.Sub.iUnion fun a ↦ memberLabelSub π (U a))) 0 := by
  refine CutModel.hasWindowMargin_smallBase (M := labelModel π) (ι := ι)
    (fun a {K} μ e ↦ ∀ z ∈ μ.label e, z.1.1 ∈ U a) ?_ ?_ ?_ ?_
  · intro a K K' lo hi μ e he
    exact iff_of_eq (congrArg (fun o : Option (PathSpace π) ↦ ∀ z ∈ o, z.1.1 ∈ U a)
      (label_regridLabels_of_mem μ he))
  · intro a K l v p hp hQ
    obtain ⟨w, hw, hwv⟩ := v.2.exists_label
    have hp' : p ∈ totalSet (fun s ↦ (v.1 s).base) := by
      change p.1 ∈ (v.1 p.2).base.union
      rw [union_eq_part]
      exact hp
    have hU' : IsOpen ((fun q ↦ (w q).1.1) ⁻¹' U a) :=
      (hU a).preimage ((continuous_fst.comp continuous_subtype_val).comp hw)
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU'
    have hpV : p ∈ V := by
      have h : (⟨p, hp'⟩ : totalSet (fun s ↦ (v.1 s).base)) ∈ Subtype.val ⁻¹' V := by
        rw [hVU]
        exact hQ _ (hwv ⟨p, hp'⟩).1
      exact h
    filter_upwards [hV.mem_nhds hpV] with q hqV hq z hz
    have hq' : q ∈ totalSet (fun s ↦ (v.1 s).base) := by
      change q.1 ∈ (v.1 q.2).base.union
      rw [union_eq_part]
      exact hq
    have h : (⟨q, hq'⟩ : totalSet (fun s ↦ (v.1 s).base)) ∈ (fun q ↦ (w q).1.1) ⁻¹' U a := by
      rw [← hVU]
      exact hqV
    obtain rfl := Option.some_injective _ ((hwv ⟨q, hq'⟩).1.symm.trans hz)
    exact h
  · rintro d ρ ⟨a, ha⟩
    exact ⟨a, fun s e _ ↦ ha s e⟩
  · intro d L τ a h
    refine ⟨a, fun s e z hz ↦ h s e ?_ z hz⟩
    rw [← union_eq_part]
    by_contra hne
    exact Option.some_ne_none z (hz.symm.trans (τ.2.label_eq_none s e hne))

end TangleGeneral.Labels

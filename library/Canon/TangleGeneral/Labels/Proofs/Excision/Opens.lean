import Canon.TangleGeneral.Labels.Proofs.Excision.Motions
import Canon.TangleGeneral.Labels.Proofs.PathLabelSub

/-!
# Excision inside the union of two open sets of labels

For two open sets of the space under the labels the tangles with labels over one of them include
locally in those with labels over their union, as excision holds for the restriction of the map to
the planes to this union.  This is the hypothesis under which pointed maps out of the tangles with
labels over the union are the pairs of pointed maps out of the two parts that agree.

## Main results

* `TangleGeneral.Labels.isLocal_homOfLE_union_labelSub`.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The tangles with labels over one of two sets lie in those with labels over their union. -/
theorem union_labelSub_le (U V : Set X) :
    Sub.union (labelSub (r := 0) (pathStart π) (pathLabels π U))
        (labelSub (pathStart π) (pathLabels π V)) ≤
      labelSub (pathStart π) (pathLabels π (U ∪ V)) :=
  fun _ _ _ h ↦ h.elim (fun h q ↦ Or.inl (h q)) fun h q ↦ Or.inr (h q)

/-- **Excision inside a union.** The tangles with labels over one of two open sets include locally
in those with labels over the union of the two sets. -/
theorem isLocal_homOfLE_union_labelSub {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    IsLocal (Sub.homOfLE (union_labelSub_le π U V)) := by
  let W := U ∪ V
  let φ := toPathLabelSub (r := 0) π W
  have : IsIso φ := isIso_toPathLabelSub π W
  let U' : Set W := Subtype.val ⁻¹' U
  let V' : Set W := Subtype.val ⁻¹' V
  let u' := Sub.union (labelSub (r := 0) (pathStart (π.restrict W)) (pathLabels _ U'))
    (labelSub (pathStart (π.restrict W)) (pathLabels _ V'))
  have hu' : IsLocal u'.ι := isLocal_union_labelSub_of_isOpen
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ x.2)
  have hbij : ∀ d L, Function.Bijective ((φ.app d).app L) := fun d L ↦
    (isIso_iff_bijective _).1 inferInstance
  have hmem : ∀ {d L} (z : (u'.toDiagram.obj d).obj L),
      (Sub.union (labelSub (r := 0) (pathStart π) (pathLabels π U))
        (labelSub (pathStart π) (pathLabels π V))).Mem
          (((u'.ι ≫ φ ≫ (labelSub (pathStart π) (pathLabels π W)).ι).app d).app L z) :=
    fun z ↦ z.2.imp (fun h q ↦ h q) fun h q ↦ h q
  have := Sub.isIso_lift _ _ hmem
    (fun {d L} z z' h ↦ Subtype.ext ((hbij d L).1 (Subtype.ext h)))
    fun {d L} z hz ↦ by
      obtain ⟨σ, hσ⟩ := (hbij d L).2 ⟨z, union_labelSub_le π U V z hz⟩
      obtain rfl : (((toPathLabelSub π W ≫ (labelSub (pathStart π) (pathLabels π W)).ι).app d).app L
          σ) = z := congrArg Subtype.val hσ
      exact ⟨⟨σ, hz.imp (fun h q ↦ h q) fun h q ↦ h q⟩, rfl⟩
  refine (Local.isLocal_of_isIso (Sub.lift _ _ hmem)).of_comp_left ?_
  rw [show Sub.lift _ _ hmem ≫ Sub.homOfLE (union_labelSub_le π U V) = u'.ι ≫ φ from
    (cancel_mono (labelSub (pathStart π) (pathLabels π W)).ι).1 rfl]
  exact hu'.comp (Local.isLocal_of_isIso φ)

end TangleGeneral.Labels

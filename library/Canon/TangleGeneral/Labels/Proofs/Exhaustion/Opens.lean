import Canon.TangleGeneral.Labels.Proofs.Exhaustion.Transfer

/-!
# Exhaustion inside a union of open sets of labels

For a directed family of open sets of the space under the labels the tangles with labels over one
of them include locally in those with labels over their union, as exhaustion holds for the
restriction of the map to the planes to this union.

## Main results

* `TangleGeneral.Labels.isLocal_homOfLE_iUnion_labelSub`.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n)) {ι : Type*}

/-- The tangles with labels over one of some sets lie in those with labels over their union. -/
theorem iUnion_labelSub_le (U : ι → Set X) :
    Sub.iUnion (fun j ↦ labelSub (r := 0) (pathStart π) (pathLabels π (U j))) ≤
      labelSub (pathStart π) (pathLabels π (⋃ j, U j)) :=
  fun _ _ _ ⟨j, h⟩ q ↦ mem_iUnion.2 ⟨j, h q⟩

/-- **Exhaustion inside a union.** The tangles with labels over one member of a directed family of
open sets include locally in those with labels over the union of the family. -/
theorem isLocal_homOfLE_iUnion_labelSub [Nonempty ι] {U : ι → Set X} (hU : ∀ j, IsOpen (U j))
    (hdir : Directed (· ⊆ ·) U) : IsLocal (Sub.homOfLE (iUnion_labelSub_le π U)) := by
  let W := ⋃ j, U j
  let φ := toPathLabelSub (r := 0) π W
  have : IsIso φ := isIso_toPathLabelSub π W
  let U' : ι → Set W := fun j ↦ Subtype.val ⁻¹' U j
  let u' := Sub.iUnion fun j ↦ labelSub (r := 0) (pathStart (π.restrict W)) (pathLabels _ (U' j))
  have hu' : IsLocal u'.ι := isLocal_iUnion_labelSub (π.restrict W)
    (fun j ↦ (hU j).preimage continuous_subtype_val)
    (fun i j ↦ (hdir i j).imp fun _ h ↦ ⟨preimage_mono h.1, preimage_mono h.2⟩)
    (eq_univ_of_forall fun x ↦ (mem_iUnion.1 x.2).elim fun j hj ↦ mem_iUnion.2 ⟨j, hj⟩)
  have hbij : ∀ d L, Function.Bijective ((φ.app d).app L) := fun d L ↦
    (isIso_iff_bijective _).1 inferInstance
  have hmem : ∀ {d L} (z : (u'.toDiagram.obj d).obj L),
      (Sub.iUnion fun j ↦ labelSub (r := 0) (pathStart π) (pathLabels π (U j))).Mem
        (((u'.ι ≫ φ ≫ (labelSub (pathStart π) (pathLabels π W)).ι).app d).app L z) :=
    fun z ↦ z.2.imp fun _ h q ↦ h q
  have := Sub.isIso_lift _ _ hmem
    (fun {d L} z z' h ↦ Subtype.ext ((hbij d L).1 (Subtype.ext h)))
    fun {d L} z hz ↦ by
      obtain ⟨σ, hσ⟩ := (hbij d L).2 ⟨z, iUnion_labelSub_le π U z hz⟩
      obtain rfl : (((φ ≫ (labelSub (pathStart π) (pathLabels π W)).ι).app d).app L σ) = z :=
        congrArg Subtype.val hσ
      exact ⟨⟨σ, hz.imp fun _ h q ↦ h q⟩, rfl⟩
  refine (Local.isLocal_of_isIso (Sub.lift _ _ hmem)).of_comp_left ?_
  rw [show Sub.lift _ _ hmem ≫ Sub.homOfLE (iUnion_labelSub_le π U) = u'.ι ≫ φ from
    (cancel_mono (labelSub (pathStart π) (pathLabels π W)).ι).1 rfl]
  exact hu'.comp (Local.isLocal_of_isIso φ)

end TangleGeneral.Labels

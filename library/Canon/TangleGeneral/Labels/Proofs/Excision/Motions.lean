import Canon.TangleGeneral.Excision.Proofs.Margins.Tower
import Canon.TangleGeneral.Excision.Proofs.Top
import Canon.TangleGeneral.Labels.Proofs.Excision.Transfer
import Canon.TangleGeneral.Labels.Proofs.LabelMargin
import Canon.TangleGeneral.Labels.Proofs.LabelPieces
import Canon.TangleGeneral.Labels.Proofs.Thinning

/-!
# Excision for the labels of tangles

For an open cover of the space under the labels the families labelled in one member of the cover
form a hereditary subdiagram with margins, and thin members are trimmable into the last stage of
its tower of cuts.  Every family with robust boundary moves, fixed over the boundary, to trimmable
members, as generic small moves make members thin.  So this subdiagram includes locally in all
families, and for two open sets the same holds for tangles.

## Main results

* `TangleGeneral.Labels.isLocal_iUnion_memberLabelSub_of_isOpen`: excision for families.
* `TangleGeneral.Labels.isLocal_union_labelSub_of_isOpen`: excision for tangles.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The spaces of continuous families of labelled tangles are Kan complexes. -/
theorem kanComplex_labelModel (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((labelModel π).diagram.obj K) :=
  (tangModel π fun i ↦ (K.unop i).len).kanComplex_cont

variable {π}

/-- **Excision for families.** For an open cover the families labelled in one of its members
include locally in all families. -/
theorem isLocal_iUnion_memberLabelSub_of_isOpen {ι : Type*}
    [Nonempty ι] {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hcov : ⋃ a, U a = univ) :
    IsLocal (Sub.iUnion fun a ↦ memberLabelSub π (U a)).ι := by
  have hY : IsHereditary (Sub.iUnion fun a ↦ memberLabelSub π (U a)) 0 :=
    isHereditary_iUnion fun a ↦ isHereditary_memberLabelSub (U a) 0
  have hmargin : (trimming (labelModel π)).HasMargin
      (lastStage (Sub.iUnion fun a ↦ memberLabelSub π (U a))) :=
    hasMargin_stageTower (hasWindowMargin_smallBase_memberLabelSub π hU)
  refine isLocal_ι_of_motions hY hmargin (kanComplex_labelModel π) fun {_ _} x hx ↦ ?_
  obtain ⟨Φ, hnat, hzero, -, hend, hfix⟩ := exists_thinning_motion x (fun _ ↦ True)
    (fun _ _ _ _ _ _ _ _ _ ↦ ⟨1, one_pos, fun _ _ _ ↦ trivial⟩) _
    (fun y _ ↦ Local.Trimming.isOpen_isTrimmable hmargin y)
    (fun v _ hv ↦ isTrimmable_of_isThinWindow v hU hcov
      (fun a {_ _} z hz ↦ le_smallBase hY z ⟨a, hz⟩) hv)
    fun _ hs ↦ Local.Trimming.isTrimmable_of_boundary
      (isLocalInParameter_stageTower isLocalInParameter_smallBase _) hmargin x hx hs
  exact ⟨Φ, hnat, hzero, hend, hfix⟩

/-- **Excision for tangles.** The tangles with labels over one of two open sets which cover the
space under the labels include locally in all. -/
theorem isLocal_union_labelSub_of_isOpen {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    IsLocal (Sub.union (labelSub (r := 0) (pathStart π) (pathLabels π U))
      (labelSub (pathStart π) (pathLabels π V))).ι := by
  refine isLocal_union_labelSub_of_member π U V ?_
  have h := isLocal_iUnion_memberLabelSub_of_isOpen (π := π) (ι := Bool)
    (U := fun b ↦ bif b then U else V) (fun b ↦ by cases b <;> assumption)
    (by rw [← union_eq_iUnion]; exact hUV)
  rwa [show Sub.union (memberLabelSub π U) (memberLabelSub π V) =
    Sub.iUnion fun b : Bool ↦ memberLabelSub π (bif b then U else V) from
      Sub.ext fun {_ _} z ↦ ⟨fun hz ↦ hz.elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩,
        fun ⟨b, hb⟩ ↦ by cases b <;> [exact Or.inr hb; exact Or.inl hb]⟩]

end TangleGeneral.Labels

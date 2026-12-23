import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.Labels.Proofs.Exhaustion.Transfer
import Canon.TangleGeneral.Labels.Proofs.UnionTransfer

/-!
# Excision moves from continuous families to tangles

The comparison of labelled tangles with continuous families of labelled members restricts, for
every set of the space under the labels, to a weak equivalence between those with labels over the
set.  So the locality of the families with labels over one of two sets gives the same for tangles.

## Main results

* `TangleGeneral.Labels.isWeakEquivalence_toMemberLabelSub`: the comparison over a set.
* `TangleGeneral.Labels.isLocal_union_labelSub_of_member`: the transfer of excision.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The comparison sends tangles with labels over a set to such families. -/
theorem mem_memberLabelSub_toLabelDiagram (S : Set X) {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (σ : ((Labelled (r := 0) (pathStart π)).obj d).obj L)
    (h : (labelSub (pathStart π) (pathLabels π S)).Mem σ) :
    (memberLabelSub π S).Mem (((toLabelDiagram π).app d).app L σ) :=
  fun _ e z hz ↦ (forall_label_simplexMembers_iff π σ S).2 h _ e z hz

/-- The comparison between the tangles and the families with labels over a set. -/
abbrev toMemberLabelSub (S : Set X) :
    (labelSub (pathStart π) (pathLabels π S)).toDiagram ⟶ (memberLabelSub π S).toDiagram :=
  Sub.restrictAlong (toLabelDiagram π) fun z hz ↦ mem_memberLabelSub_toLabelDiagram π S z hz

/-- **The comparison over a set** is a weak equivalence in each space. -/
theorem isWeakEquivalence_toMemberLabelSub (S : Set X)
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((toMemberLabelSub π S).app d) := by
  let U : PUnit.{1} → Set X := fun _ ↦ S
  let M := coverModel π U (fun a b ↦ ⟨a, subset_rfl, subset_rfl⟩) fun i ↦ (d.unop i).len
  let a : (labelSub (r := 0) (e := k) (n := n) (pathStart π) (pathLabels π S)).toDiagram.obj d ⟶
      M.smooth :=
    { app := fun L ↦ ↾fun σ ↦ ⟨simplexMembers σ.1,
        ⟨isTangFamily_simplexMembers σ.1, stableTuple σ.1.toPBordSimplex, rfl⟩, ⟨⟩,
        (forall_label_simplexMembers_iff π σ.1 S).2 σ.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        Subtype.ext (simplexMembers_spatial f.unop.toOrderHom σ.1) }
  have : ∀ L, IsIso (a.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun σ τ h ↦ Subtype.ext (simplexMembers_injective (congrArg Subtype.val h :)), fun v ↦ by
      obtain ⟨σ, hσ⟩ := exists_simplexMembers_eq v.2.1.1 v.2.1.2
      refine ⟨⟨σ, (forall_label_simplexMembers_iff π σ S).1 fun s ↦ ?_⟩, Subtype.ext hσ⟩
      rw [hσ]
      exact v.2.2.elim fun _ h ↦ h s⟩
  have := NatIso.isIso_of_isIso_app a
  let b : M.cont ⟶ (memberLabelSub π S).toDiagram.obj d :=
    { app := fun L ↦ ↾fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2.elim fun _ h ↦ h⟩ }
  have : IsIso b :=
    ⟨{ app := fun L ↦ ↾fun v ↦ ⟨v.1.1, v.1.2, ⟨⟩, v.2⟩ }, rfl, rfl⟩
  rw [show (toMemberLabelSub π S).app d = a ≫ M.restrict ≫ b from
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext rfl)]
  exact (Canon.IsWeakEquivalence.of_isIso a).comp
    (M.isWeakEquivalence_restrict.comp (Canon.IsWeakEquivalence.of_isIso b))

/-- **Transfer of excision.** If the families with labels over one of two sets include locally in
all, so do the tangles with labels over one of them. -/
theorem isLocal_union_labelSub_of_member (U V : Set X)
    (h : IsLocal (Sub.union (memberLabelSub π U) (memberLabelSub π V)).ι) :
    IsLocal (Sub.union (labelSub (pathStart π) (pathLabels π U))
      (labelSub (pathStart π) (pathLabels π V))).ι :=
  Sub.isLocal_union_ι_of_map (toLabelDiagram π)
    (r := labelSub (pathStart π) (pathLabels π (U ∩ V))) (r' := memberLabelSub π (U ∩ V))
    (s' := memberLabelSub π U) (t' := memberLabelSub π V)
    (fun _ _ _ hz q ↦ (hz q).1) (fun _ _ _ hz q ↦ (hz q).2) (fun _ hU hV q ↦ ⟨hU q, hV q⟩)
    (fun _ _ _ hv s e z hz ↦ (hv s e z hz).1) (fun _ _ _ hv s e z hz ↦ (hv s e z hz).2)
    (fun _ hU hV s e z hz ↦ ⟨hU s e z hz, hV s e z hz⟩)
    (fun z hz ↦ mem_memberLabelSub_toLabelDiagram π (U ∩ V) z hz)
    (fun z hz ↦ mem_memberLabelSub_toLabelDiagram π U z hz)
    (fun z hz ↦ mem_memberLabelSub_toLabelDiagram π V z hz)
    (Local.isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toLabelDiagram π d))
    (Local.isLocal_of_levelwise (isWeakEquivalence_toMemberLabelSub π _))
    (Local.isLocal_of_levelwise (isWeakEquivalence_toMemberLabelSub π _))
    (Local.isLocal_of_levelwise (isWeakEquivalence_toMemberLabelSub π _)) h

end TangleGeneral.Labels

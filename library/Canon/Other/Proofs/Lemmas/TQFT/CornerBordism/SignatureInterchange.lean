import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.GluedRelation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Interchange
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureHorizontal

/-!
# Interchange with signatures

On glued classes the Maslov index is the sum over the two pieces, so the correction of the
composite of two horizontal composites is the sum of the corrections of the two columns.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.SignatureCornerBordism

variable {X Y Z : ClosedOrientedManifold 1} {A A' A'' : SignatureBordism X Y}
  {B B' B'' : SignatureBordism Y Z}

/-- The interchange law. -/
theorem interchange (M₁ : SignatureCornerBordism A A')
    (M₂ : SignatureCornerBordism A' A'') (N₁ : SignatureCornerBordism B B')
    (N₂ : SignatureCornerBordism B' B'') :
    IsEquivalent ((M₁.vcomp M₂).hcomp (N₁.vcomp N₂)) ((M₁.hcomp N₁).vcomp (M₂.hcomp N₂)) := by
  refine isEquivalent_of_via (CornerBordism.isEquivalentVia_interchange _ _ _ _) fun c ↦ ?_
  let P₁ := M₁.bordism
  let P₂ := M₂.bordism
  let Q₁ := N₁.bordism
  let Q₂ := N₂.bordism
  let GH := CornerBordism.squareGluingH P₁ P₂ Q₁ Q₂
  let GV := CornerBordism.squareGluingV P₁ P₂ Q₁ Q₂
  let F := (CornerBordism.squareDiffeomorph P₁ P₂ Q₁ Q₂).toHomeomorph
  change ConnectedComponents ((P₁.vcomp P₂).hcomp (Q₁.vcomp Q₂)).carrier at c
  let eF : ConnectedComponents ((P₁.vcomp P₂).hcomp (Q₁.vcomp Q₂)).carrier →
      ConnectedComponents ((P₁.hcomp Q₁).vcomp (P₂.hcomp Q₂)).carrier :=
    F.continuous.connectedComponentsMap
  have hinj : ∀ {a b}, eF a = eF b → a = b := fun h ↦ (connectedComponentsEquiv F).injective h
  let im₁ : ConnectedComponents P₁.carrier → ConnectedComponents (P₁.vcomp P₂).carrier :=
    (P₁.vgluing P₂).continuous_inl.connectedComponentsMap
  let im₂ : ConnectedComponents P₂.carrier → ConnectedComponents (P₁.vcomp P₂).carrier :=
    (P₁.vgluing P₂).continuous_inr.connectedComponentsMap
  let in₁ : ConnectedComponents Q₁.carrier → ConnectedComponents (Q₁.vcomp Q₂).carrier :=
    (Q₁.vgluing Q₂).continuous_inl.connectedComponentsMap
  let in₂ : ConnectedComponents Q₂.carrier → ConnectedComponents (Q₁.vcomp Q₂).carrier :=
    (Q₁.vgluing Q₂).continuous_inr.connectedComponentsMap
  let kM : ConnectedComponents (P₁.vcomp P₂).carrier →
      ConnectedComponents ((P₁.vcomp P₂).hcomp (Q₁.vcomp Q₂)).carrier :=
    GH.continuous_inl.connectedComponentsMap
  let kN : ConnectedComponents (Q₁.vcomp Q₂).carrier →
      ConnectedComponents ((P₁.vcomp P₂).hcomp (Q₁.vcomp Q₂)).carrier :=
    GH.continuous_inr.connectedComponentsMap
  let j₁m : ConnectedComponents P₁.carrier → ConnectedComponents (P₁.hcomp Q₁).carrier :=
    (P₁.hgluing Q₁).continuous_inl.connectedComponentsMap
  let j₁n : ConnectedComponents Q₁.carrier → ConnectedComponents (P₁.hcomp Q₁).carrier :=
    (P₁.hgluing Q₁).continuous_inr.connectedComponentsMap
  let j₂m : ConnectedComponents P₂.carrier → ConnectedComponents (P₂.hcomp Q₂).carrier :=
    (P₂.hgluing Q₂).continuous_inl.connectedComponentsMap
  let j₂n : ConnectedComponents Q₂.carrier → ConnectedComponents (P₂.hcomp Q₂).carrier :=
    (P₂.hgluing Q₂).continuous_inr.connectedComponentsMap
  let l₁ : ConnectedComponents (P₁.hcomp Q₁).carrier →
      ConnectedComponents ((P₁.hcomp Q₁).vcomp (P₂.hcomp Q₂)).carrier :=
    GV.continuous_inl.connectedComponentsMap
  let l₂ : ConnectedComponents (P₂.hcomp Q₂).carrier →
      ConnectedComponents ((P₁.hcomp Q₁).vcomp (P₂.hcomp Q₂)).carrier :=
    GV.continuous_inr.connectedComponentsMap
  have em₁ : ∀ a, l₁ (j₁m a) = eF (kM (im₁ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have em₂ : ∀ a, l₂ (j₂m a) = eF (kM (im₂ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have en₁ : ∀ a, l₁ (j₁n a) = eF (kN (in₁ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have en₂ : ∀ a, l₂ (j₂n a) = eF (kN (in₂ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  let s : Set (A'.bordism.comp B'.bordism).carrier :=
    {w | l₁ (ConnectedComponents.mk ((P₁.hcomp Q₁).topInclusion w)) = eF c}
  have hs : IsClopen s := (isClopen_discrete {a | l₁ a = eF c}).preimage
    (ConnectedComponents.continuous_coe.comp (P₁.hcomp Q₁).topInclusion.continuous)
  have sL : A'.bordism.compLeft B'.bordism ⁻¹' s =
      {w | kM (ConnectedComponents.mk ((P₁.vgluing P₂).inl (P₁.topInclusion w))) = c} :=
    Set.ext fun w ↦ (Iff.of_eq (congrArg (fun q ↦ l₁ (ConnectedComponents.mk q) = eF c)
      ((CornerBordism.topFace P₁ Q₁).collar_zero_inl w))).trans
        ⟨fun h ↦ hinj ((em₁ (ConnectedComponents.mk (P₁.topInclusion w))).symm.trans h),
          fun h ↦ (em₁ (ConnectedComponents.mk (P₁.topInclusion w))).trans (congrArg eF h)⟩
  have sR : A'.bordism.compRight B'.bordism ⁻¹' s =
      {w | kN (ConnectedComponents.mk ((Q₁.vgluing Q₂).inl (Q₁.topInclusion w))) = c} :=
    Set.ext fun w ↦ (Iff.of_eq (congrArg (fun q ↦ l₁ (ConnectedComponents.mk q) = eF c)
      ((CornerBordism.topFace P₁ Q₁).collar_zero_inr w))).trans
        ⟨fun h ↦ hinj ((en₁ (ConnectedComponents.mk (Q₁.topInclusion w))).symm.trans h),
          fun h ↦ (en₁ (ConnectedComponents.mk (Q₁.topInclusion w))).trans (congrArg eF h)⟩
  have gd : gluingDefect (A := A.comp B) (B := A'.comp B') (C := A''.comp B'')
        (P₁.hcomp Q₁) (P₂.hcomp Q₂) (eF c) =
      (∑ᶠ d ∈ {d | kM d = c}, gluingDefect P₁ P₂ d) +
        ∑ᶠ d ∈ {d | kN d = c}, gluingDefect Q₁ Q₂ d := by
    rw [sum_gluingDefect, sum_gluingDefect, ← sL, ← sR,
      ← Bordism.maslovIndex_gluedClasses hs,
      ← SignatureBordism.relationImage_hcomp,
      ← SignatureBordism.relationPreimage_hcomp]
    rfl
  have s₁ : {a | l₁ (j₁m a) = eF c} = {a | kM (im₁ a) = c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hinj ((em₁ a).symm.trans h), fun h ↦ (em₁ a).trans (congrArg eF h)⟩
  have s₂ : {a | l₂ (j₂m a) = eF c} = {a | kM (im₂ a) = c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hinj ((em₂ a).symm.trans h), fun h ↦ (em₂ a).trans (congrArg eF h)⟩
  have t₁ : {a | l₁ (j₁n a) = eF c} = {a | kN (in₁ a) = c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hinj ((en₁ a).symm.trans h), fun h ↦ (en₁ a).trans (congrArg eF h)⟩
  have t₂ : {a | l₂ (j₂n a) = eF c} = {a | kN (in₂ a) = c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hinj ((en₂ a).symm.trans h), fun h ↦ (en₂ a).trans (congrArg eF h)⟩
  have hV₁ : ∑ᶠ d ∈ {d | l₁ d = eF c}, ((∑ᶠ a ∈ {a | j₁m a = d}, M₁.signature a) +
        ∑ᶠ a ∈ {a | j₁n a = d}, N₁.signature a) = _ :=
    (finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
      ((finsum_fibre_fibre j₁m l₁ M₁.signature _).trans
        (congrArg (fun t ↦ ∑ᶠ i ∈ t, M₁.signature i) s₁))
      ((finsum_fibre_fibre j₁n l₁ N₁.signature _).trans
        (congrArg (fun t ↦ ∑ᶠ i ∈ t, N₁.signature i) t₁)))
  have hV₂ : ∑ᶠ d ∈ {d | l₂ d = eF c}, ((∑ᶠ a ∈ {a | j₂m a = d}, M₂.signature a) +
        ∑ᶠ a ∈ {a | j₂n a = d}, N₂.signature a) = _ :=
    (finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
      ((finsum_fibre_fibre j₂m l₂ M₂.signature _).trans
        (congrArg (fun t ↦ ∑ᶠ i ∈ t, M₂.signature i) s₂))
      ((finsum_fibre_fibre j₂n l₂ N₂.signature _).trans
        (congrArg (fun t ↦ ∑ᶠ i ∈ t, N₂.signature i) t₂)))
  have hM : ∑ᶠ d ∈ {d | kM d = c}, (((∑ᶠ a ∈ {a | im₁ a = d}, M₁.signature a) +
        ∑ᶠ a ∈ {a | im₂ a = d}, M₂.signature a) - gluingDefect P₁ P₂ d) = _ :=
    (finsum_mem_sub_distrib _ _ (Set.toFinite _)).trans (congrArg (· - _)
      ((finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
        (finsum_fibre_fibre im₁ kM M₁.signature _) (finsum_fibre_fibre im₂ kM M₂.signature _))))
  have hN : ∑ᶠ d ∈ {d | kN d = c}, (((∑ᶠ a ∈ {a | in₁ a = d}, N₁.signature a) +
        ∑ᶠ a ∈ {a | in₂ a = d}, N₂.signature a) - gluingDefect Q₁ Q₂ d) = _ :=
    (finsum_mem_sub_distrib _ _ (Set.toFinite _)).trans (congrArg (· - _)
      ((finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
        (finsum_fibre_fibre in₁ kN N₁.signature _) (finsum_fibre_fibre in₂ kN N₂.signature _))))
  show ((∑ᶠ d ∈ {d | l₁ d = eF c}, ((∑ᶠ a ∈ {a | j₁m a = d}, M₁.signature a) +
        ∑ᶠ a ∈ {a | j₁n a = d}, N₁.signature a)) +
      ∑ᶠ d ∈ {d | l₂ d = eF c}, ((∑ᶠ a ∈ {a | j₂m a = d}, M₂.signature a) +
        ∑ᶠ a ∈ {a | j₂n a = d}, N₂.signature a)) -
      gluingDefect (A := A.comp B) (B := A'.comp B') (C := A''.comp B'')
        (P₁.hcomp Q₁) (P₂.hcomp Q₂) (eF c) =
    (∑ᶠ d ∈ {d | kM d = c}, (((∑ᶠ a ∈ {a | im₁ a = d}, M₁.signature a) +
        ∑ᶠ a ∈ {a | im₂ a = d}, M₂.signature a) - gluingDefect P₁ P₂ d)) +
      ∑ᶠ d ∈ {d | kN d = c}, (((∑ᶠ a ∈ {a | in₁ a = d}, N₁.signature a) +
        ∑ᶠ a ∈ {a | in₂ a = d}, N₂.signature a) - gluingDefect Q₁ Q₂ d)
  linarith [hV₁, hV₂, hM, hN, gd]

end Canon.SignatureCornerBordism

end

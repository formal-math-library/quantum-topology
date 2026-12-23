import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalAssoc
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureVertical
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureHorizontal

/-!
# Reassociation of horizontal composites with signatures

On each component of an iterated horizontal composite the signature is the sum over the components
of the three pieces in it, whichever two are glued first.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SignatureCornerBordism

variable {X Y Z U : ClosedOrientedManifold 1} {A A' : SignatureBordism X Y}
  {B B' : SignatureBordism Y Z} {C C' : SignatureBordism Z U}

/-- Horizontal composition with signatures is associative, up to the reassociation of bottoms and
tops. -/
theorem hcomp_assoc (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B')
    (P : SignatureCornerBordism C C') :
    IsEquivalent
      (((M.hcomp N).hcomp P).postcomp (C := A'.comp (B'.comp C'))
        (Bordism.Iso.assoc A'.bordism B'.bordism C'.bordism))
      ((M.hcomp (N.hcomp P)).precomp (A := (A.comp B).comp C) (B := A.comp (B.comp C))
        (Bordism.Iso.assoc A.bordism B.bordism C.bordism)) := by
  refine isEquivalent_of_via (CornerBordism.isEquivalentVia_hcomp_assoc _ _ _) fun c ↦ ?_
  let P₁ := M.bordism
  let P₂ := N.bordism
  let P₃ := P.bordism
  let F := (CornerBordism.hcompAssocDiffeomorph P₁ P₂ P₃).toHomeomorph
  change ConnectedComponents ((P₁.hcomp P₂).hcomp P₃).carrier at c
  let eF : ConnectedComponents ((P₁.hcomp P₂).hcomp P₃).carrier →
      ConnectedComponents (P₁.hcomp (P₂.hcomp P₃)).carrier :=
    F.continuous.connectedComponentsMap
  have hinj : ∀ {a b}, eF a = eF b → a = b := fun h ↦ (connectedComponentsEquiv F).injective h
  let i₁ : ConnectedComponents P₁.carrier → ConnectedComponents (P₁.hcomp P₂).carrier :=
    (P₁.hgluing P₂).continuous_inl.connectedComponentsMap
  let i₂ : ConnectedComponents P₂.carrier → ConnectedComponents (P₁.hcomp P₂).carrier :=
    (P₁.hgluing P₂).continuous_inr.connectedComponentsMap
  let j₁ : ConnectedComponents P₂.carrier → ConnectedComponents (P₂.hcomp P₃).carrier :=
    (P₂.hgluing P₃).continuous_inl.connectedComponentsMap
  let j₂ : ConnectedComponents P₃.carrier → ConnectedComponents (P₂.hcomp P₃).carrier :=
    (P₂.hgluing P₃).continuous_inr.connectedComponentsMap
  let k : ConnectedComponents (P₁.hcomp P₂).carrier →
      ConnectedComponents ((P₁.hcomp P₂).hcomp P₃).carrier :=
    ((P₁.hcomp P₂).hgluing P₃).continuous_inl.connectedComponentsMap
  let l : ConnectedComponents P₃.carrier →
      ConnectedComponents ((P₁.hcomp P₂).hcomp P₃).carrier :=
    ((P₁.hcomp P₂).hgluing P₃).continuous_inr.connectedComponentsMap
  let l' : ConnectedComponents P₁.carrier →
      ConnectedComponents (P₁.hcomp (P₂.hcomp P₃)).carrier :=
    (P₁.hgluing (P₂.hcomp P₃)).continuous_inl.connectedComponentsMap
  let k' : ConnectedComponents (P₂.hcomp P₃).carrier →
      ConnectedComponents (P₁.hcomp (P₂.hcomp P₃)).carrier :=
    (P₁.hgluing (P₂.hcomp P₃)).continuous_inr.connectedComponentsMap
  have h := CornerBordism.hcompAssocData P₁ P₂ P₃
  have e₁ : ∀ a, l' a = eF (k (i₁ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have e₂ : ∀ a, k' (j₁ a) = eF (k (i₂ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have e₃ : ∀ a, k' (j₂ a) = eF (l a) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have s₁ : {a | l' a = eF c} = {a | k (i₁ a) = c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hinj ((e₁ a).symm.trans h), fun h ↦ (e₁ a).trans (congrArg eF h)⟩
  have s₂ : {a | k' (j₁ a) = eF c} = {a | k (i₂ a) = c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hinj ((e₂ a).symm.trans h), fun h ↦ (e₂ a).trans (congrArg eF h)⟩
  have s₃ : {a | k' (j₂ a) = eF c} = {a | l a = c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hinj ((e₃ a).symm.trans h), fun h ↦ (e₃ a).trans (congrArg eF h)⟩
  have hR : ∑ᶠ d ∈ {d | k' d = eF c}, ((∑ᶠ a ∈ {a | j₁ a = d}, N.signature a) +
        ∑ᶠ a ∈ {a | j₂ a = d}, P.signature a) = _ :=
    (finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
      ((finsum_fibre_fibre j₁ k' N.signature _).trans
        (congrArg (fun t ↦ ∑ᶠ i ∈ t, N.signature i) s₂))
      ((finsum_fibre_fibre j₂ k' P.signature _).trans
        (congrArg (fun t ↦ ∑ᶠ i ∈ t, P.signature i) s₃)))
  have hL : ∑ᶠ d ∈ {d | k d = c}, ((∑ᶠ a ∈ {a | i₁ a = d}, M.signature a) +
        ∑ᶠ a ∈ {a | i₂ a = d}, N.signature a) = _ :=
    (finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
      (finsum_fibre_fibre i₁ k M.signature _) (finsum_fibre_fibre i₂ k N.signature _))
  have h₁ := congrArg (fun t ↦ ∑ᶠ i ∈ t, M.signature i) s₁
  show (∑ᶠ a ∈ {a | l' a = eF c}, M.signature a) +
      ∑ᶠ d ∈ {d | k' d = eF c}, ((∑ᶠ a ∈ {a | j₁ a = d}, N.signature a) +
        ∑ᶠ a ∈ {a | j₂ a = d}, P.signature a) =
    (∑ᶠ d ∈ {d | k d = c}, ((∑ᶠ a ∈ {a | i₁ a = d}, M.signature a) +
        ∑ᶠ a ∈ {a | i₂ a = d}, N.signature a)) + ∑ᶠ a ∈ {a | l a = c}, P.signature a
  linarith [hR, hL, h₁]

end Canon.SignatureCornerBordism

end

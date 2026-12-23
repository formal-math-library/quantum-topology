import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderComponents
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareNatural
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCylinder
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureHorizontal

/-!
# Squares of diffeomorphisms with signatures

The square of a diffeomorphism of surfaces is natural in three-manifolds with componentwise
signature structure that correspond under it with the same signatures.
-/

open Set Filter Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Bordism.Iso

variable {d : ℕ} {X X' Y Y' : ClosedOrientedManifold d}
  {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
  {hα : IsOrientationPreserving X.orientation Y.orientation α}
  {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
  {f : Bordism X X'} {g : Bordism Y Y'}

/-- The diffeomorphism under the square of a diffeomorphism: a cylinder absorbed at the target,
then the diffeomorphism, then a cylinder split off at the source. -/
def squareDiffeo (Φ : Iso (f.postcomp β hβ) (g.precomp α hα)) :
    Iso (f.comp (Bordism.cylinder β hβ)) ((Bordism.cylinder α hα).comp g) :=
  ((compCylinder f β hβ).trans Φ).trans (cylinderComp α hα g).symm

end Canon.Bordism.Iso

namespace Canon.SignatureCornerBordism

variable {X X' Y Y' : ClosedOrientedManifold 1}
  {α : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier}
  {hα : IsOrientationPreserving X.orientation Y.orientation α}
  {β : X'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
  {A A' : SignatureBordism X X'} {B B' : SignatureBordism Y Y'}

/-- The square is natural at three-manifolds that correspond under the diffeomorphisms with the
same signatures on corresponding components. -/
theorem squareDiffeo_natural
    (Φ : Bordism.Iso (A.bordism.postcomp β hβ) (B.bordism.precomp α hα))
    (Φ' : Bordism.Iso (A'.bordism.postcomp β hβ) (B'.bordism.precomp α hα))
    (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B')
    {f : ConnectedComponents M.bordism.carrier → ConnectedComponents N.bordism.carrier}
    (h : CornerBordism.IsEquivalentVia (M.bordism.postcompTarget β hβ)
      (((N.bordism.precompSource α hα).precomp Φ).postcomp Φ'.symm) f)
    (hf : ∀ c, N.signature (f c) = M.signature c) :
    IsEquivalent
      ((M.hcomp (idCylinder (SignatureBordism.cylinder β hβ))).postcomp
        (C := (SignatureBordism.cylinder α hα).comp B') Φ'.squareDiffeo)
      (((idCylinder (SignatureBordism.cylinder α hα)).hcomp N).precomp
        (A := A.comp (SignatureBordism.cylinder β hβ))
        (B := (SignatureBordism.cylinder α hα).comp B) Φ.squareDiffeo) := by
  let R := CornerBordism.refl (Bordism.cylinder β hβ)
  let L := CornerBordism.refl (Bordism.cylinder α hα)
  let G := M.bordism.hgluing R
  let G' := L.hgluing N.bordism
  let b := Φ'.trans (Bordism.Iso.cylinderComp α hα B'.bordism).symm
  let g₁ := (Equiv.ofBijective G.continuous_inl.connectedComponentsMap
    (CornerBordism.bijective_connectedComponentsMap_hcomp_cylinder β hβ M.bordism)).symm
  have hg₁ : ∀ a, g₁ (G.continuous_inl.connectedComponentsMap a) = a := fun a ↦
    Equiv.ofBijective_symm_apply_apply _ _ a
  have e₁ := ((CornerBordism.isEquivalentVia_hcomp_cylinder β hβ M.bordism).symm hg₁).reparam
    (Bordism.Iso.refl _) b
  have e₂ := h.reparam (Bordism.Iso.compCylinder A.bordism β hβ) b
  have e₃ := (CornerBordism.isEquivalentVia_cylinder_hcomp α hα N.bordism).reparam
    Φ.squareDiffeo (Bordism.Iso.cylinderComp α hα B'.bordism).symm
  let k : ConnectedComponents (M.bordism.hcomp R).carrier →
      ConnectedComponents (L.hcomp N.bordism).carrier :=
    fun c ↦ G'.continuous_inr.connectedComponentsMap (f (g₁ c))
  have hv : CornerBordism.IsEquivalentVia
      ((M.bordism.hcomp R).postcomp Φ'.squareDiffeo)
      ((L.hcomp N.bordism).precomp Φ.squareDiffeo) k := by
    obtain ⟨F₁, hF₁, hb₁, ht₁, hi₁, ho₁, hn₁⟩ := e₁
    obtain ⟨F₂, hF₂, hb₂, ht₂, hi₂, ho₂, hn₂⟩ := e₂
    obtain ⟨F₃, hF₃, hb₃, ht₃, hi₃, ho₃, hn₃⟩ := e₃
    refine ⟨(F₁.trans F₂).trans F₃,
      hF₃.comp (hF₂.comp hF₁ (F₂.mdifferentiable (by simp)) (F₁.mdifferentiable (by simp)))
        (F₃.mdifferentiable (by simp)) ((F₁.trans F₂).mdifferentiable (by simp)),
      fun w ↦ ?_, fun w ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun p ↦ ?_⟩
    · filter_upwards [hb₁ w, hb₂ w, hb₃ w] with p h₁ h₂ h₃
      obtain ⟨v, t⟩ := p
      refine (congrArg F₃ ((congrArg F₂ h₁).trans h₂)).trans (Eq.trans (congrArg F₃ ?_) h₃)
      exact congrArg (fun q ↦ N.bordism.botCollar (q, t))
        ((Bordism.Iso.cylinderComp α hα B.bordism).toDiffeomorph.apply_symm_apply _).symm
    · filter_upwards [ht₁ w, ht₂ w, ht₃ w] with p h₁ h₂ h₃
      obtain ⟨v, t⟩ := p
      refine (congrArg F₃ ((congrArg F₂ h₁).trans h₂)).trans
          ((Eq.trans (congrArg F₃ ?_) h₃).trans ?_)
      · exact congrArg (fun q ↦ N.bordism.topCollar (q, t))
          (Φ'.toDiffeomorph.apply_symm_apply _)
      · exact congrArg (fun q ↦ (L.hcomp N.bordism).topCollar (q, t))
          ((Bordism.Iso.cylinderComp α hα B'.bordism).toDiffeomorph.symm_apply_apply _)
    · filter_upwards [hi₁ x, hi₂ x, hi₃ x] with p h₁ h₂ h₃
      exact (congrArg F₃ ((congrArg F₂ h₁).trans h₂)).trans h₃
    · filter_upwards [ho₁ y, ho₂ y, ho₃ y] with p h₁ h₂ h₃
      exact (congrArg F₃ ((congrArg F₂ h₁).trans h₂)).trans h₃
    · exact (hn₃ (F₂ (F₁ p))).trans (congrArg G'.continuous_inr.connectedComponentsMap
        ((hn₂ (F₁ p)).trans (congrArg f (hn₁ p))))
  refine isEquivalent_of_via hv fun c ↦ ?_
  change ConnectedComponents (M.bordism.hcomp R).carrier at c
  obtain ⟨a, rfl⟩ :=
    (CornerBordism.bijective_connectedComponentsMap_hcomp_cylinder β hβ M.bordism).2 c
  have hl := (CornerBordism.bijective_connectedComponentsMap_hcomp_cylinder β hβ M.bordism).1
  have hr := (CornerBordism.bijective_connectedComponentsMap_cylinder_hcomp α hα N.bordism).1
  have hs : {x | G.continuous_inl.connectedComponentsMap x =
      G.continuous_inl.connectedComponentsMap a} = {a} :=
    Set.ext fun x ↦ ⟨fun h ↦ hl h, fun h ↦ congrArg _ h⟩
  have hs' : {x | G'.continuous_inr.connectedComponentsMap x =
      G'.continuous_inr.connectedComponentsMap (f a)} = {f a} :=
    Set.ext fun x ↦ ⟨fun h ↦ hr h, fun h ↦ congrArg _ h⟩
  simp only [k, hg₁]
  show (∑ᶠ x ∈ {x | G'.continuous_inl.connectedComponentsMap x =
      G'.continuous_inr.connectedComponentsMap (f a)}, (0 : ℤ)) +
    ∑ᶠ x ∈ {x | G'.continuous_inr.connectedComponentsMap x =
      G'.continuous_inr.connectedComponentsMap (f a)}, N.signature x =
    (∑ᶠ x ∈ {x | G.continuous_inl.connectedComponentsMap x =
      G.continuous_inl.connectedComponentsMap a}, M.signature x) +
    ∑ᶠ x ∈ {x | G.continuous_inr.connectedComponentsMap x =
      G.continuous_inl.connectedComponentsMap a}, (0 : ℤ)
  rw [finsum_mem_zero, finsum_mem_zero, hs, hs', finsum_mem_singleton, finsum_mem_singleton,
    zero_add, add_zero, hf]

end Canon.SignatureCornerBordism

end

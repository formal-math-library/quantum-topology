import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.LeftUnitComponents
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.RightUnitComponents
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureVertical
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordismComp
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureHorizontal

/-!
# The units of horizontal composition with signatures

An identity cylinder glued along a side has signature zero and adds no component, so absorbing it
keeps the signature of each component.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SignatureCornerBordism

variable {X Y : ClosedOrientedManifold 1} {A A' : SignatureBordism X Y}

/-- An identity cylinder glued along the side over the source changes nothing, up to the left
units on bottom and top. -/
theorem idCylinder_hcomp (M : SignatureCornerBordism A A') :
    IsEquivalent
      (((idCylinder (SignatureBordism.id X)).hcomp M).postcomp (C := A')
        (Bordism.Iso.leftUnit A'.bordism))
      (M.precomp (A := (SignatureBordism.id X).comp A) (B := A)
        (Bordism.Iso.leftUnit A.bordism)) := by
  refine IsEquivalent.symm
    (isEquivalent_of_via (CornerBordism.isEquivalentVia_leftUnit M.bordism) fun c ↦ ?_)
  let G := (CornerBordism.refl X.idCylinder).hgluing M.bordism
  change ConnectedComponents M.bordism.carrier at c
  have hs : {a | G.continuous_inr.connectedComponentsMap a =
      G.continuous_inr.connectedComponentsMap c} = {c} :=
    Set.ext fun a ↦ ⟨fun h ↦
      (CornerBordism.bijective_connectedComponentsMap_refl_hcomp M.bordism).1 h,
      fun h ↦ congrArg _ h⟩
  show (∑ᶠ a ∈ {a | G.continuous_inl.connectedComponentsMap a =
      G.continuous_inr.connectedComponentsMap c}, (0 : ℤ)) +
    ∑ᶠ b ∈ {b | G.continuous_inr.connectedComponentsMap b =
      G.continuous_inr.connectedComponentsMap c}, M.signature b = M.signature c
  rw [finsum_mem_zero, hs, finsum_mem_singleton, zero_add]

/-- An identity cylinder glued along the side over the target changes nothing, up to the right
units on bottom and top. -/
theorem hcomp_idCylinder (M : SignatureCornerBordism A A') :
    IsEquivalent
      ((M.hcomp (idCylinder (SignatureBordism.id Y))).postcomp (C := A')
        (Bordism.Iso.rightUnit A'.bordism))
      (M.precomp (A := A.comp (SignatureBordism.id Y)) (B := A)
        (Bordism.Iso.rightUnit A.bordism)) := by
  refine IsEquivalent.symm
    (isEquivalent_of_via (CornerBordism.isEquivalentVia_rightUnit M.bordism) fun c ↦ ?_)
  let G := M.bordism.hgluing (CornerBordism.refl Y.idCylinder)
  change ConnectedComponents M.bordism.carrier at c
  have hs : {a | G.continuous_inl.connectedComponentsMap a =
      G.continuous_inl.connectedComponentsMap c} = {c} :=
    Set.ext fun a ↦ ⟨fun h ↦
      (CornerBordism.bijective_connectedComponentsMap_hcomp_refl M.bordism).1 h,
      fun h ↦ congrArg _ h⟩
  show (∑ᶠ a ∈ {a | G.continuous_inl.connectedComponentsMap a =
      G.continuous_inl.connectedComponentsMap c}, M.signature a) +
    ∑ᶠ b ∈ {b | G.continuous_inr.connectedComponentsMap b =
      G.continuous_inl.connectedComponentsMap c}, (0 : ℤ) = M.signature c
  rw [finsum_mem_zero, hs, finsum_mem_singleton, add_zero]

end Canon.SignatureCornerBordism

end

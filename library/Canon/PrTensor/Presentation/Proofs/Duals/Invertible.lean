import Canon.PrTensor.Presentation.Proofs.Duals.Labels
import Canon.PrTensor.Presentation.Proofs.Duals.InverseCentring

/-!
# A centred bimodule with an inverse bimodule identifies labels

In a space presented as `BrTens` two central algebras label one morphism as soon as some centred
bimodule between them has an inverse as a bimodule of tensor categories.

* `BraidedDualizability.BrTensModel.Duals.hom_eq_of_inverse`
-/

universe v u

open CategoryTheory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular brBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A)

section Cells

variable {U V : (⊤ : SubBrTens k).Obj} {C D : (⊤ : SubBrTens k).One U V}
  {M M' : Canon.CenteredBimodule (alg C.1) (alg D.1)}
  {N : Canon.CenteredBimodule (alg D.1) (alg C.1)}

/-- A centred bimodule with an inverse on each side of that inverse identifies the labels of two
cells. -/
theorem arrLabel_eq_of_isComposite (h : M.IsComposite N (alg C.1).identityBimodule)
    (h' : N.IsComposite M' (alg D.1).identityBimodule) :
    Objects.arrLabel P C = Objects.arrLabel P D := by
  obtain ⟨p⟩ := nonempty_centeredComposite_centeredBack h
  obtain ⟨q⟩ := nonempty_centeredComposite_centeredBack h'
  rw [centeredBack_identityBimodule] at p q
  let a : (⊤ : SubBrTens k).Two C D := ⟨centeredBack M, trivial⟩
  let b : (⊤ : SubBrTens k).Two D C := ⟨centeredBack N, trivial⟩
  let a' : (⊤ : SubBrTens k).Two C D := ⟨centeredBack M', trivial⟩
  have hab : Reading.twoClass P a ≫ Reading.twoClass P b = 𝟙 _ := by
    rw [Reading.twoClass_composite P (M := a) (N := b)
      (Q := ⟨PrTensor.CenteredBimod.regular C.1, trivial⟩) p, Reading.twoClass_regular]
  have hba' : Reading.twoClass P b ≫ Reading.twoClass P a' = 𝟙 _ := by
    rw [Reading.twoClass_composite P (M := b) (N := a')
      (Q := ⟨PrTensor.CenteredBimod.regular D.1, trivial⟩) q, Reading.twoClass_regular]
  have ha : Reading.twoClass P a = Reading.twoClass P a' := by
    rw [← Category.comp_id (Reading.twoClass P a), ← hba', reassoc_of% hab]
  exact congrArg (hoPointsFunctor P.monoidal 1).map
    (hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
    (Reading.isComplete_oneHom P U V)
    ⟨Reading.twoClass P a, Reading.twoClass P b, hab, ha ▸ hba'⟩))

end Cells

variable {X Y : BrTensCat k} {C D : Canon.CentralAlgebra (br X) (br Y)}
  (M : Canon.CenteredBimodule C D)
  {N : Canon.TensorCatBimodule D.toTensorCat C.toTensorCat}
  {T₁ : Canon.BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : Canon.BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}

/-- A centred bimodule with an inverse bimodule identifies the labels of two central algebras. -/
theorem hom_eq_of_inverse (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct) : hom P C = hom P D := by
  obtain ⟨ζ, hζ⟩ := exists_inverseCentring (M := M.toTensorCatBimodule) M.centeredLeft hT₁ hT₂
  obtain ⟨ξ, hξ⟩ := exists_inverseCentring (M := M.toTensorCatBimodule) M.centeredRight hT₁ hT₂
  obtain ⟨ζ', hζ'⟩ := exists_inverseCentring (M := N) ζ hT₂ hT₁
  obtain ⟨ξ', hξ'⟩ := exists_inverseCentring (M := N) ξ hT₂ hT₁
  let N' : Canon.CenteredBimodule D C := ⟨N, ζ, ξ⟩
  let M' : Canon.CenteredBimodule C D := ⟨M.toTensorCatBimodule, ζ', ξ'⟩
  have h : M.IsComposite N' C.identityBimodule := ⟨T₁, hT₁, hζ, hξ⟩
  have h' : N'.IsComposite M' D.identityBimodule := ⟨T₂, hT₂, hζ', hξ'⟩
  let e := (algBackIso C).symm
  let f := (algBackIso D).symm
  refine arrLabel_eq_of_isComposite P (U := ⟨X, trivial⟩) (V := ⟨Y, trivial⟩)
    (C := ⟨algBack C, trivial⟩) (D := ⟨algBack D, trivial⟩)
    (M := e.source (f.target M)) (M' := e.source (f.target M')) (N := e.target (f.source N'))
    ?_ ?_
  · rw [← e.target_source_identityBimodule]
    exact e.isComposite_target (e.isComposite_source (f.isComposite_middle h))
  · rw [← f.target_source_identityBimodule]
    exact e.isComposite_middle (f.isComposite_target (f.isComposite_source h'))

end BraidedDualizability.BrTensModel.Duals

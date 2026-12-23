import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureSumHom
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCategory

/-!
# Disjoint union on classes with signatures

Disjoint union descends to classes of bordisms with corners with componentwise signature
structure and is functorial for both compositions.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignatureCornerBordism

open SignatureBordism

variable {X Y Z X' Y' Z' : ClosedOrientedManifold 1} {A A' A'' : SignatureBordism X Y}
  {B B' B'' : SignatureBordism X' Y'}

/-- Disjoint union of classes. -/
def sumHom (η : A ⟶ A') (θ : B ⟶ B') : A.sum B ⟶ A'.sum B' :=
  Quotient.map₂ SignatureCornerBordism.sum (fun _ _ h _ _ h' ↦ sum_congr h h') η θ

/-- Disjoint union respects vertical composition. -/
theorem sumHom_comp (η : A ⟶ A') (η' : A' ⟶ A'') (θ : B ⟶ B') (θ' : B' ⟶ B'') :
    sumHom (η ≫ η') (θ ≫ θ') = sumHom η θ ≫ sumHom η' θ' := by
  obtain ⟨M₁, rfl⟩ := homMk_surjective η
  obtain ⟨M₂, rfl⟩ := homMk_surjective η'
  obtain ⟨N₁, rfl⟩ := homMk_surjective θ
  obtain ⟨N₂, rfl⟩ := homMk_surjective θ'
  exact homMk_eq_iff.2 (vcomp_sum_vcomp M₁ M₂ N₁ N₂)

/-- Disjoint union respects identities. -/
theorem sumHom_id (A : SignatureBordism X Y) (B : SignatureBordism X' Y') :
    sumHom (𝟙 A) (𝟙 B) = 𝟙 (A.sum B) :=
  homMk_eq_iff.2 (idCylinder_sum A B)

/-- Disjoint union respects the classes of diffeomorphisms that match the Lagrangians. -/
theorem sumHom_isoOfDiffeomorph {φ : Bordism.Iso A.bordism A'.bordism}
    {ψ : Bordism.Iso B.bordism B'.bordism} (h : MatchesLagrangians A A' φ)
    (h' : MatchesLagrangians B B' ψ) :
    sumHom (isoOfDiffeomorph φ h).hom (isoOfDiffeomorph ψ h').hom =
      (isoOfDiffeomorph (A := A.sum B) (A' := A'.sum B') (φ.sum ψ) (h.sum h')).hom :=
  homMk_eq_iff.2 (sum_cylinder φ ψ)

/-- The identification of a composite of disjoint unions with the disjoint union of the
composites, as an isomorphism. -/
abbrev sumCompSumIso (A : SignatureBordism X Y) (U : SignatureBordism Y Z)
    (B : SignatureBordism X' Y') (R : SignatureBordism Y' Z') :
    (A.comp U).sum (B.comp R) ≅ (A.sum B).comp (U.sum R) :=
  isoOfDiffeomorph _ (matchesLagrangians_sumCompSum A U B R)

/-- Disjoint union commutes with horizontal composition, along the identification of a composite
of disjoint unions with the disjoint union of the composites. -/
theorem sumHom_hcompHom {U U' : SignatureBordism Y Z} {R R' : SignatureBordism Y' Z'}
    (η : A ⟶ A') (η' : U ⟶ U') (θ : B ⟶ B') (θ' : R ⟶ R') :
    sumHom (hcompHom η η') (hcompHom θ θ') ≫ (sumCompSumIso A' U' B' R').hom =
      (sumCompSumIso A U B R).hom ≫ hcompHom (sumHom η θ) (sumHom η' θ') := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective η'
  obtain ⟨M', rfl⟩ := homMk_surjective θ
  obtain ⟨N', rfl⟩ := homMk_surjective θ'
  rw [← Iso.eq_comp_inv, Category.assoc]
  refine (homMk_eq_iff.2 (hcomp_sum_hcomp M M' N N')).trans ?_
  have h := matchesLagrangians_sumCompSum A U B R
  have e := hom_comp_homMk h ((M.sum M').hcomp (N.sum N'))
  refine ((homMk_comp_hom _ (matchesLagrangians_sumCompSum A' U' B' R').symm).symm.trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [← e]
  rfl

end Canon.SignatureCornerBordism

end

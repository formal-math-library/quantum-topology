import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureCylinders
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureInterchange
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureHomCategory
import Mathlib.CategoryTheory.Iso

/-!
# The categories of surfaces with componentwise signature structure

Composition along a common one-manifold is functorial in both surfaces, and a diffeomorphism that
matches the Lagrangians gives an isomorphism of surfaces.

## Main definitions

* `Canon.SignatureCornerBordism.hcompHom η θ`: horizontal composition of classes;
* `Canon.SignatureBordism.isoOfDiffeomorph φ h`: the class of a mapping cylinder.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {X Y Z : ClosedOrientedManifold 1}

namespace SignatureCornerBordism

variable {A A' A'' : SignatureBordism X Y} {B B' B'' : SignatureBordism Y Z}

/-- Horizontal composition of classes: the class of the two glued along the common sides, the
signatures adding up on each component.

-/
def hcompHom (η : A ⟶ A') (θ : B ⟶ B') : A.comp B ⟶ A'.comp B' :=
  Quotient.map₂ SignatureCornerBordism.hcomp (fun _ _ h _ _ h' ↦ hcomp_congr h h') η θ

theorem hcompHom_homMk (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B') :
    hcompHom (homMk M) (homMk N) = homMk (M.hcomp N) :=
  rfl

theorem hcompHom_comp (η : A ⟶ A') (η' : A' ⟶ A'') (θ : B ⟶ B') (θ' : B' ⟶ B'') :
    hcompHom (η ≫ η') (θ ≫ θ') = hcompHom η θ ≫ hcompHom η' θ' := by
  obtain ⟨M₁, rfl⟩ := homMk_surjective η
  obtain ⟨M₂, rfl⟩ := homMk_surjective η'
  obtain ⟨N₁, rfl⟩ := homMk_surjective θ
  obtain ⟨N₂, rfl⟩ := homMk_surjective θ'
  exact homMk_eq_iff.2 (interchange M₁ M₂ N₁ N₂)

theorem hcompHom_id (A : SignatureBordism X Y) (B : SignatureBordism Y Z) :
    hcompHom (𝟙 A) (𝟙 B) = 𝟙 (A.comp B) :=
  homMk_eq_iff.2 (idCylinder_hcomp_idCylinder A B)

end SignatureCornerBordism

namespace SignatureBordism

open SignatureCornerBordism

variable {A A' A'' : SignatureBordism X Y}

/-- The isomorphism that a diffeomorphism relative to the boundary gives when it matches the
Lagrangians: the class of its mapping cylinder with signature zero.


-/
def isoOfDiffeomorph (φ : Bordism.Iso A.bordism A'.bordism) (h : MatchesLagrangians A A' φ) :
    A ≅ A' where
  hom := homMk (cylinder φ)
  inv := homMk (cylinder φ.symm)
  hom_inv_id := by
    rw [← homMk_vcomp, homMk_eq_iff.2 (cylinder_vcomp_cylinder h φ.symm), φ.trans_symm]
    rfl
  inv_hom_id := by
    rw [← homMk_vcomp, homMk_eq_iff.2 (cylinder_vcomp_cylinder h.symm φ), φ.symm_trans]
    rfl

theorem isoOfDiffeomorph_refl (A : SignatureBordism X Y) :
    (isoOfDiffeomorph (Bordism.Iso.refl A.bordism) (matchesLagrangians_refl A)).hom = 𝟙 A :=
  rfl

theorem isoOfDiffeomorph_trans {φ : Bordism.Iso A.bordism A'.bordism}
    {ψ : Bordism.Iso A'.bordism A''.bordism} (h : MatchesLagrangians A A' φ)
    (h' : MatchesLagrangians A' A'' ψ) :
    (isoOfDiffeomorph (φ.trans ψ) (h.trans h')).hom =
      (isoOfDiffeomorph φ h).hom ≫ (isoOfDiffeomorph ψ h').hom :=
  (homMk_eq_iff.2 (cylinder_vcomp_cylinder h ψ)).symm

theorem hom_comp_homMk {φ : Bordism.Iso A.bordism A'.bordism} (h : MatchesLagrangians A A' φ)
    (M : SignatureCornerBordism A' A'') :
    (isoOfDiffeomorph φ h).hom ≫ homMk M = homMk (M.precomp φ) :=
  homMk_eq_iff.2 (cylinder_vcomp h M)

theorem homMk_comp_hom {φ : Bordism.Iso A'.bordism A''.bordism} (M : SignatureCornerBordism A A')
    (h : MatchesLagrangians A' A'' φ) :
    homMk M ≫ (isoOfDiffeomorph φ h).hom = homMk (M.postcomp φ) :=
  homMk_eq_iff.2 (vcomp_cylinder M h)

theorem hcompHom_homMk_cylinder {B B' : SignatureBordism Y Z}
    {φ : Bordism.Iso A.bordism A'.bordism} {ψ : Bordism.Iso B.bordism B'.bordism}
    (h'' : MatchesLagrangians (A.comp B) (A'.comp B') (φ.comp ψ)) :
    hcompHom (A := A) (A' := A') (B := B) (B' := B') (homMk (cylinder φ)) (homMk (cylinder ψ)) =
      (isoOfDiffeomorph (A := A.comp B) (A' := A'.comp B') (φ.comp ψ) h'').hom :=
  homMk_eq_iff.2 (cylinder_hcomp_cylinder φ ψ)

end SignatureBordism

end Canon

end

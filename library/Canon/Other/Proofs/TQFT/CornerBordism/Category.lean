import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalAssoc
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalCylinder
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Interchange
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.UnitIso
import Canon.Other.Proofs.TQFT.CornerBordism.HomCategory
import Mathlib.CategoryTheory.Iso

/-!
# The categories of bordisms between two closed manifolds

Two classes of bordisms with corners are equal exactly when their representatives are equivalent.
Composition along a common object is functorial in both bordisms, and the canonical
diffeomorphisms give its constraints.

## Main definitions

* `Canon.Bordism.Iso.toCategoryIso φ`: the class of a mapping cylinder;
* `Canon.CornerBordism.hcompHom η θ`: horizontal composition of classes;
* `Canon.Bordism.associatorIso`, `leftUnitorIso`, `rightUnitorIso`: its canonical constraints.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {d : ℕ} {X Y Z U : ClosedOrientedManifold d}

namespace CornerBordism

variable {W W' W'' : Bordism X Y} {V V' V'' : Bordism Y Z}

theorem homMk_eq_iff {M M' : CornerBordism W W'} : homMk M = homMk M' ↔ IsEquivalent M M' :=
  Quotient.eq

theorem homMk_sound {M M' : CornerBordism W W'} (h : IsEquivalent M M') : homMk M = homMk M' :=
  Quotient.sound h

/-- Horizontal composition of classes: the class of the two glued along the common sides.
-/
def hcompHom (η : W ⟶ W') (θ : V ⟶ V') : W.comp V ⟶ W'.comp V' :=
  Quotient.map₂ CornerBordism.hcomp (fun _ _ h _ _ h' ↦ hcomp_congr h h') η θ

theorem hcompHom_homMk (M : CornerBordism W W') (N : CornerBordism V V') :
    hcompHom (homMk M) (homMk N) = homMk (M.hcomp N) :=
  rfl

theorem hcompHom_comp (η : W ⟶ W') (η' : W' ⟶ W'') (θ : V ⟶ V') (θ' : V' ⟶ V'') :
    hcompHom (η ≫ η') (θ ≫ θ') = hcompHom η θ ≫ hcompHom η' θ' := by
  obtain ⟨M₁, rfl⟩ := homMk_surjective η
  obtain ⟨M₂, rfl⟩ := homMk_surjective η'
  obtain ⟨N₁, rfl⟩ := homMk_surjective θ
  obtain ⟨N₂, rfl⟩ := homMk_surjective θ'
  exact homMk_sound (interchange M₁ M₂ N₁ N₂)

theorem hcompHom_id (W : Bordism X Y) (V : Bordism Y Z) :
    hcompHom (𝟙 W) (𝟙 V) = 𝟙 (W.comp V) :=
  homMk_sound (refl_hcomp_refl W V)

end CornerBordism

namespace Bordism.Iso

open CornerBordism

variable {W W' W'' : Bordism X Y}

theorem homMk_mappingCylinder_refl (W : Bordism X Y) :
    homMk (mappingCylinder_o (Iso.refl W)) = 𝟙 W :=
  rfl

theorem homMk_mappingCylinder_trans (φ : Iso W W') (ψ : Iso W' W'') :
    homMk (mappingCylinder_o (φ.trans ψ)) =
      homMk (mappingCylinder_o φ) ≫ homMk (mappingCylinder_o ψ) :=
  (homMk_sound (mappingCylinder_trans φ ψ)).symm

/-- The isomorphism of bordisms that a diffeomorphism relative to the boundary gives: the class
of its mapping cylinder.
-/
def toCategoryIso (φ : Iso W W') : W ≅ W' where
  hom := homMk (mappingCylinder_o φ)
  inv := homMk (mappingCylinder_o φ.symm)
  hom_inv_id := by
    rw [← homMk_mappingCylinder_trans, φ.trans_symm, homMk_mappingCylinder_refl]
  inv_hom_id := by
    rw [← homMk_mappingCylinder_trans, φ.symm_trans, homMk_mappingCylinder_refl]

theorem toCategoryIso_refl (W : Bordism X Y) : (Iso.refl W).toCategoryIso.hom = 𝟙 W :=
  rfl

theorem toCategoryIso_trans (φ : Iso W W') (ψ : Iso W' W'') :
    (φ.trans ψ).toCategoryIso.hom = φ.toCategoryIso.hom ≫ ψ.toCategoryIso.hom :=
  homMk_mappingCylinder_trans φ ψ

theorem hom_comp_homMk (φ : Iso W W') {W₂ : Bordism X Y} (M : CornerBordism W' W₂) :
    φ.toCategoryIso.hom ≫ homMk M = homMk (M.precomp φ) :=
  homMk_sound (mappingCylinder_vcomp φ M)

theorem homMk_comp_hom {W₀ : Bordism X Y} (M : CornerBordism W₀ W) (φ : Iso W W') :
    homMk M ≫ φ.toCategoryIso.hom = homMk (M.postcomp φ) :=
  homMk_sound (vcomp_mappingCylinder M φ)

theorem hcompHom_toCategoryIso {V V' : Bordism Y Z} (φ : Iso W W') (ψ : Iso V V') :
    hcompHom φ.toCategoryIso.hom ψ.toCategoryIso.hom = (φ.comp ψ).toCategoryIso.hom :=
  homMk_sound (mappingCylinder_hcomp φ ψ)

/-- Reassociation is natural in the three bordisms with corners. -/
theorem hcompHom_assoc {V V' : Bordism Y Z} {T T' : Bordism Z U} (η : W ⟶ W') (θ : V ⟶ V')
    (κ : T ⟶ T') :
    hcompHom (hcompHom η θ) κ ≫ (Iso.assoc W' V' T').toCategoryIso.hom =
      (Iso.assoc W V T).toCategoryIso.hom ≫ hcompHom η (hcompHom θ κ) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective θ
  obtain ⟨P, rfl⟩ := homMk_surjective κ
  rw [hcompHom_homMk, hcompHom_homMk, hcompHom_homMk, hcompHom_homMk, homMk_comp_hom,
    hom_comp_homMk]
  exact homMk_sound (hcomp_assoc M N P)

end Bordism.Iso

namespace Bordism

/-- The canonical associator of composition of bordisms: the two ways of gluing three bordisms
are isomorphic by the 2-morphism of the diffeomorphism that matches the three pieces.

-/
abbrev associatorIso (W : Bordism X Y) (V : Bordism Y Z) (T : Bordism Z U) :
    (W.comp V).comp T ≅ W.comp (V.comp T) :=
  (Iso.assoc W V T).toCategoryIso

/-- The canonical left unitor: gluing the identity cylinder in front of a bordism gives an
isomorphic bordism, by the 2-morphism of the diffeomorphism that absorbs it into the collar.

-/
abbrev leftUnitorIso (W : Bordism X Y) : X.idCylinder.comp W ≅ W :=
  (Iso.leftUnit W).toCategoryIso

/-- The canonical right unitor: gluing the identity cylinder behind a bordism gives an isomorphic
bordism, by the 2-morphism of the diffeomorphism that absorbs it into the collar.

-/
abbrev rightUnitorIso (W : Bordism X Y) : W.comp Y.idCylinder ≅ W :=
  (Iso.rightUnit W).toCategoryIso

end Bordism

end Canon

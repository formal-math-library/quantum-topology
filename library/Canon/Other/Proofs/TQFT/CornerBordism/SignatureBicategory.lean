import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Pentagon
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureAssocNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureCoherence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureUnitNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Triangle
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCategory
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The componentwise signature bordism bicategory

Closed oriented one-manifolds, surfaces with a Lagrangian for each component and classes of
three-manifolds with corners with an integer for each component form a bicategory, the
componentwise signature extension of the bicategory of bordisms with corners.

## Main definitions

* `Canon.SignatureBordismBicategory`, with its bicategory structure;
* `Canon.SignatureBordism.associatorIso`, `leftUnitorIso`, `rightUnitorIso`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open SignatureCornerBordism

variable {X Y Z U : ClosedOrientedManifold 1}

namespace SignatureBordism

/-- The associator: the cylinder with signature zero of the diffeomorphism that matches the three
pieces.


-/
abbrev associatorIso (A : SignatureBordism X Y) (B : SignatureBordism Y Z)
    (C : SignatureBordism Z U) : (A.comp B).comp C ≅ A.comp (B.comp C) :=
  isoOfDiffeomorph _ (matchesLagrangians_assoc A B C)

/-- The left unitor: the cylinder with signature zero of the diffeomorphism that absorbs the
identity cylinder into the collar.


-/
abbrev leftUnitorIso (A : SignatureBordism X Y) : (SignatureBordism.id X).comp A ≅ A :=
  isoOfDiffeomorph _ (matchesLagrangians_leftUnit A)

/-- The right unitor: the cylinder with signature zero of the diffeomorphism that absorbs the
identity cylinder into the collar.


-/
abbrev rightUnitorIso (A : SignatureBordism X Y) : A.comp (SignatureBordism.id Y) ≅ A :=
  isoOfDiffeomorph _ (matchesLagrangians_rightUnit A)

/-- Reassociation is natural in the three classes. -/
theorem hcompHom_assoc {A A' : SignatureBordism X Y} {B B' : SignatureBordism Y Z}
    {C C' : SignatureBordism Z U} (η : A ⟶ A') (θ : B ⟶ B') (κ : C ⟶ C') :
    hcompHom (hcompHom η θ) κ ≫ (associatorIso A' B' C').hom =
      (associatorIso A B C).hom ≫ hcompHom η (hcompHom θ κ) := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨N, rfl⟩ := homMk_surjective θ
  obtain ⟨P, rfl⟩ := homMk_surjective κ
  exact (homMk_comp_hom _ _).trans
    ((homMk_eq_iff.2 (SignatureCornerBordism.hcomp_assoc M N P)).trans (hom_comp_homMk _ _).symm)

/-- The left unit is natural. -/
theorem hcompHom_leftUnit {A A' : SignatureBordism X Y} (η : A ⟶ A') :
    hcompHom (𝟙 (SignatureBordism.id X)) η ≫ (leftUnitorIso A').hom =
      (leftUnitorIso A).hom ≫ η := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  exact (homMk_comp_hom _ _).trans
    ((homMk_eq_iff.2 (idCylinder_hcomp M)).trans (hom_comp_homMk _ _).symm)

/-- The right unit is natural. -/
theorem hcompHom_rightUnit {A A' : SignatureBordism X Y} (η : A ⟶ A') :
    hcompHom η (𝟙 (SignatureBordism.id Y)) ≫ (rightUnitorIso A').hom =
      (rightUnitorIso A).hom ≫ η := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  exact (homMk_comp_hom _ _).trans
    ((homMk_eq_iff.2 (hcomp_idCylinder M)).trans (hom_comp_homMk _ _).symm)

/-- Classes of cylinders with signature zero are equal when those of the cylinders are. -/
theorem isoOfDiffeomorph_eq_of {A A' : SignatureBordism X Y}
    {φ ψ : Bordism.Iso A.bordism A'.bordism}
    {h : MatchesLagrangians A A' φ} {h' : MatchesLagrangians A A' ψ}
    (e : φ.toCategoryIso.hom = ψ.toCategoryIso.hom) :
    (isoOfDiffeomorph φ h).hom = (isoOfDiffeomorph ψ h').hom :=
  homMk_eq_iff.2 (isEquivalent_of_signature_eq_zero (CornerBordism.homMk_eq_iff.1 e)
    (fun _ ↦ rfl) fun _ ↦ rfl)

/-- The two ways of reassociating four surfaces agree. -/
theorem pentagon_iso {V : ClosedOrientedManifold 1} (f : SignatureBordism X Y)
    (g : SignatureBordism Y Z) (h : SignatureBordism Z U) (i : SignatureBordism U V) :
    hcompHom (associatorIso f g h).hom (𝟙 i) ≫ (associatorIso f (g.comp h) i).hom ≫
        hcompHom (𝟙 f) (associatorIso g h i).hom =
      (associatorIso (f.comp g) h i).hom ≫ (associatorIso f g (h.comp i)).hom := by
  rw [← isoOfDiffeomorph_refl f, ← isoOfDiffeomorph_refl i]
  erw [hcompHom_homMk_cylinder (MatchesLagrangians.comp (matchesLagrangians_assoc f g h)
      (matchesLagrangians_refl i)),
    hcompHom_homMk_cylinder (MatchesLagrangians.comp (matchesLagrangians_refl f)
      (matchesLagrangians_assoc g h i)),
    ← isoOfDiffeomorph_trans, ← isoOfDiffeomorph_trans, ← isoOfDiffeomorph_trans]
  refine isoOfDiffeomorph_eq_of ?_
  exact congrArg (fun φ ↦ φ.toCategoryIso.hom)
    (Bordism.Iso.assoc_pentagon f.bordism g.bordism h.bordism i.bordism)

/-- The unitors agree with the associator. -/
theorem triangle_iso (f : SignatureBordism X Y) (g : SignatureBordism Y Z) :
    (associatorIso f (SignatureBordism.id Y) g).hom ≫ hcompHom (𝟙 f) (leftUnitorIso g).hom =
      hcompHom (rightUnitorIso f).hom (𝟙 g) := by
  rw [← isoOfDiffeomorph_refl f, ← isoOfDiffeomorph_refl g]
  erw [hcompHom_homMk_cylinder (MatchesLagrangians.comp (matchesLagrangians_refl f)
      (matchesLagrangians_leftUnit g)),
    hcompHom_homMk_cylinder (MatchesLagrangians.comp (matchesLagrangians_rightUnit f)
      (matchesLagrangians_refl g)),
    ← isoOfDiffeomorph_trans]
  refine isoOfDiffeomorph_eq_of ?_
  exact (Bordism.Iso.toCategoryIso_trans _ _).trans
    (Bordism.Iso.triangle_toCategoryIso f.bordism g.bordism)

end SignatureBordism

/-- An object of the componentwise signature bordism bicategory: a closed oriented one-manifold.


-/
structure SignatureBordismBicategory : Type 1 where
  /-- The underlying closed oriented one-manifold. -/
  manifold : ClosedOrientedManifold 1

namespace SignatureBordismBicategory

open SignatureBordism

/-- The bicategory structure: the identity is the cylinder, composition glues along the common
circles, whiskering glues along the side adding signatures, and the structural 2-morphisms are
the cylinders with signature zero of the canonical diffeomorphisms.


-/
instance bicategory : Bicategory.{1, 1} SignatureBordismBicategory where
  Hom X Y := SignatureBordism X.manifold Y.manifold
  id X := SignatureBordism.id X.manifold
  comp f g := SignatureBordism.comp f g
  homCategory X Y := SignatureBordism.category
  whiskerLeft f _ _ η := hcompHom (𝟙 f) η
  whiskerRight η h := hcompHom η (𝟙 h)
  associator f g h := associatorIso f g h
  leftUnitor f := leftUnitorIso f
  rightUnitor f := rightUnitorIso f
  whiskerLeft_id {a b c} f g := hcompHom_id f g
  whiskerLeft_comp {a b c} f {g h i} η θ := by
    rw [← hcompHom_comp, Category.comp_id]
  id_whiskerLeft {a b f g} η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom_leftUnit η
  comp_whiskerLeft {a b c e} f g {h h'} η := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← hcompHom_id f g]
    exact hcompHom_assoc (𝟙 f) (𝟙 g) η
  id_whiskerRight {a b c} f g := hcompHom_id f g
  comp_whiskerRight {a b c f g h} η θ i := by
    rw [← hcompHom_comp, Category.comp_id]
  whiskerRight_id {a b f g} η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom_rightUnit η
  whiskerRight_comp {a b c e f f'} η g h := by
    rw [Iso.eq_inv_comp, ← hcompHom_id g h]
    exact (hcompHom_assoc η (𝟙 g) (𝟙 h)).symm
  whisker_assoc {a b c e} f {g g'} η h := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom_assoc (𝟙 f) η (𝟙 h)
  whisker_exchange {a b c f g h i} η θ := by
    rw [← hcompHom_comp, ← hcompHom_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]
  pentagon {a b c e e'} f g h i := pentagon_iso f g h i
  triangle {a b c} f g := triangle_iso f g

/-- A surface with componentwise signature structure, as a 1-morphism. -/
abbrev homMk₁ {X Y : SignatureBordismBicategory} (A : SignatureBordism X.manifold Y.manifold) :
    X ⟶ Y :=
  A

/-- The 2-morphism that a three-manifold with componentwise signature structure represents.

-/
abbrev homMk₂ {X Y : SignatureBordismBicategory} {A B : X ⟶ Y}
    (M : SignatureCornerBordism A B) : A ⟶ B :=
  SignatureCornerBordism.homMk M

end SignatureBordismBicategory

end Canon

end

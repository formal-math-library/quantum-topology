import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderCoherence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareNatural

/-!
# Pasting squares from diffeomorphisms

Two squares of bordisms from diffeomorphisms, pasted along their common horizontal side, are the
square of the composite diffeomorphism over the composite diffeomorphisms of the ends, once the
vertical sides are identified with the cylinders of the composites.

## Main definitions

* `Canon.Bordism.Iso.squareTrans Φ Ψ`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold CornerBordism

variable {d : ℕ} {X X' Y Y' Z Z' : ClosedOrientedManifold d}
  {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
  {hα : IsOrientationPreserving X.orientation Y.orientation α}
  {α' : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier}
  {hα' : IsOrientationPreserving Y.orientation Z.orientation α'}
  {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
  {β' : Y'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z'.carrier}
  {hβ' : IsOrientationPreserving Y'.orientation Z'.orientation β'}

/-- The composite of a diffeomorphism over `α`, `β` and one over `α'`, `β'`, over the composite
diffeomorphisms. -/
def squareTrans {f : Bordism X X'} {g : Bordism Y Y'} {h : Bordism Z Z'}
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα))
    (Ψ : Iso (g.postcomp β' hβ') (h.precomp α' hα'))
    (hαα' : IsOrientationPreserving X.orientation Z.orientation (α.trans α'))
    (hββ' : IsOrientationPreserving X'.orientation Z'.orientation (β.trans β')) :
    Iso (f.postcomp (β.trans β') hββ') (h.precomp (α.trans α') hαα') :=
  (((postcompTrans β hβ f β' hβ' hββ').trans (Φ.postcompTarget β' hβ')).trans
    ((precompPostcomp α hα β' hβ' g).symm.trans (Ψ.precompSource α hα))).trans
    (precompTrans α hα α' hα' hαα' h).symm

/-- Pasting the squares of two diffeomorphisms gives the square of their composite, as classes. -/
theorem squareIso_squareTrans {f : Bordism X X'} {g : Bordism Y Y'} {h : Bordism Z Z'}
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα))
    (Ψ : Iso (g.postcomp β' hβ') (h.precomp α' hα'))
    (hαα' : IsOrientationPreserving X.orientation Z.orientation (α.trans α'))
    (hββ' : IsOrientationPreserving X'.orientation Z'.orientation (β.trans β')) :
    hcompHom (squareIso Φ).hom (𝟙 (Bordism.cylinder β' hβ')) ≫
      (assoc (Bordism.cylinder α hα) g (Bordism.cylinder β' hβ')).toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.cylinder α hα)) (squareIso Ψ).hom =
      (assoc f (Bordism.cylinder β hβ) (Bordism.cylinder β' hβ')).toCategoryIso.hom ≫
        hcompHom (𝟙 f) (cylinderTrans β hβ β' hβ' hββ').toCategoryIso.hom ≫
          (squareIso (squareTrans Φ Ψ hαα' hββ')).hom ≫
            hcompHom (cylinderTrans α hα α' hα' hαα').toCategoryIso.inv (𝟙 h) ≫
              (assoc (Bordism.cylinder α hα) (Bordism.cylinder α' hα') h).toCategoryIso.hom := by
  have hsym : ∀ {U V : ClosedOrientedManifold d} {W W' : Bordism U V} (Θ : Iso W W'),
      Θ.symm.toCategoryIso.hom = Θ.toCategoryIso.inv := fun _ ↦ rfl
  set D := cylinderComp α hα (h.precomp α' hα')
  set D' := cylinderComp α' hα' h
  -- the last legs are the absorption of two cylinders one after the other
  have hlast : (precompTrans α hα α' hα' hαα' h).symm.toCategoryIso.hom ≫
      (cylinderComp (α.trans α') hαα' h).symm.toCategoryIso.hom ≫
        hcompHom (cylinderTrans α hα α' hα' hαα').toCategoryIso.inv (𝟙 h) ≫
          (assoc (Bordism.cylinder α hα) (Bordism.cylinder α' hα') h).toCategoryIso.hom =
      D.toCategoryIso.inv ≫ hcompHom (𝟙 (Bordism.cylinder α hα)) D'.toCategoryIso.inv := by
    have h₁ := cylinderComp_whiskerLeft α hα α' hα' hαα' h
    have h₂ : hcompHom (𝟙 (Bordism.cylinder α hα)) D'.toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.cylinder α hα)) D'.toCategoryIso.inv = 𝟙 _ := by
      rw [← hcompHom_comp, Category.comp_id, CategoryTheory.Iso.hom_inv_id, hcompHom_id]
    have h₃ : hcompHom (cylinderTrans α hα α' hα' hαα').toCategoryIso.inv (𝟙 h) ≫
        hcompHom (cylinderTrans α hα α' hα' hαα').toCategoryIso.hom (𝟙 h) = 𝟙 _ := by
      rw [← hcompHom_comp, Category.comp_id, CategoryTheory.Iso.inv_hom_id, hcompHom_id]
    rw [CategoryTheory.Iso.eq_inv_comp, hsym, hsym]
    have h₄ := congrArg
      (fun t ↦ hcompHom (cylinderTrans α hα α' hα' hαα').toCategoryIso.inv (𝟙 h) ≫ t) h₁
    simp only [reassoc_of% h₃] at h₄
    have h₅ : (cylinderComp (α.trans α') hαα' h).toCategoryIso.inv ≫
        hcompHom (cylinderTrans α hα α' hα' hαα').toCategoryIso.inv (𝟙 h) ≫
          (assoc (Bordism.cylinder α hα) (Bordism.cylinder α' hα') h).toCategoryIso.hom ≫
            hcompHom (𝟙 (Bordism.cylinder α hα)) D'.toCategoryIso.hom ≫ D.toCategoryIso.hom =
        (precompTrans α hα α' hα' hαα' h).toCategoryIso.hom := by
      rw [h₄, CategoryTheory.Iso.inv_hom_id_assoc]
    have h₆ : (precompTrans α hα α' hα' hαα' h).toCategoryIso.inv ≫
        (cylinderComp (α.trans α') hαα' h).toCategoryIso.inv ≫
          hcompHom (cylinderTrans α hα α' hα' hαα').toCategoryIso.inv (𝟙 h) ≫
            (assoc (Bordism.cylinder α hα) (Bordism.cylinder α' hα') h).toCategoryIso.hom ≫
              hcompHom (𝟙 (Bordism.cylinder α hα)) D'.toCategoryIso.hom ≫ D.toCategoryIso.hom =
        𝟙 _ := by
      rw [h₅, CategoryTheory.Iso.inv_hom_id]
    simp only [← Category.assoc, CategoryTheory.Iso.comp_hom_eq_id] at h₆
    simp only [Category.assoc] at h₆ ⊢
    have h₈ := congrArg (fun t ↦ t ≫ hcompHom (𝟙 (Bordism.cylinder α hα)) D'.toCategoryIso.inv) h₆
    simp only [Category.assoc, h₂, Category.comp_id] at h₈
    rw [h₈, CategoryTheory.Iso.hom_inv_id_assoc]
  have hmid : hcompHom (cylinderComp α hα g).toCategoryIso.inv (𝟙 (Bordism.cylinder β' hβ')) ≫
      (assoc (Bordism.cylinder α hα) g (Bordism.cylinder β' hβ')).toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.cylinder α hα)) (compCylinder g β' hβ').toCategoryIso.hom =
      (compCylinder (g.precomp α hα) β' hβ').toCategoryIso.hom ≫
        (precompPostcomp α hα β' hβ' g).symm.toCategoryIso.hom ≫
          (cylinderComp α hα (g.postcomp β' hβ')).toCategoryIso.inv := by
    have h₁ := cylinderComp_whiskerRight α hα g β' hβ'
    have h₂ : hcompHom (cylinderComp α hα g).toCategoryIso.inv (𝟙 (Bordism.cylinder β' hβ')) ≫
        hcompHom (cylinderComp α hα g).toCategoryIso.hom (𝟙 (Bordism.cylinder β' hβ')) = 𝟙 _ := by
      rw [← hcompHom_comp, Category.comp_id, CategoryTheory.Iso.inv_hom_id, hcompHom_id]
    rw [hsym, ← Category.assoc _ _ (cylinderComp α hα (g.postcomp β' hβ')).toCategoryIso.inv,
      CategoryTheory.Iso.eq_comp_inv, CategoryTheory.Iso.eq_comp_inv]
    simp only [Category.assoc]
    rw [← h₁, reassoc_of% h₂]
  have hΦ := compCylinder_natural β' hβ' Φ
  have hΨ : hcompHom (𝟙 (Bordism.cylinder α hα)) Ψ.toCategoryIso.hom =
      (cylinderComp α hα (g.postcomp β' hβ')).toCategoryIso.hom ≫
        (Ψ.precompSource α hα).toCategoryIso.hom ≫ D.toCategoryIso.inv := by
    rw [← Category.assoc, CategoryTheory.Iso.eq_comp_inv]
    exact cylinderComp_natural α hα Ψ
  have hfirst := compCylinder_whiskerRight f β hβ β' hβ' hββ'
  have split₁ : hcompHom ((compCylinder f β hβ).toCategoryIso.hom ≫ Φ.toCategoryIso.hom ≫
      (cylinderComp α hα g).toCategoryIso.inv) (𝟙 (Bordism.cylinder β' hβ')) =
      hcompHom (compCylinder f β hβ).toCategoryIso.hom (𝟙 (Bordism.cylinder β' hβ')) ≫
        hcompHom Φ.toCategoryIso.hom (𝟙 (Bordism.cylinder β' hβ')) ≫
          hcompHom (cylinderComp α hα g).toCategoryIso.inv (𝟙 (Bordism.cylinder β' hβ')) := by
    rw [← hcompHom_comp, ← hcompHom_comp]
    simp
  have split₂ : hcompHom (𝟙 (Bordism.cylinder α hα)) ((compCylinder g β' hβ').toCategoryIso.hom ≫
      Ψ.toCategoryIso.hom ≫ D'.toCategoryIso.inv) =
      hcompHom (𝟙 (Bordism.cylinder α hα)) (compCylinder g β' hβ').toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.cylinder α hα)) Ψ.toCategoryIso.hom ≫
          hcompHom (𝟙 (Bordism.cylinder α hα)) D'.toCategoryIso.inv := by
    rw [← hcompHom_comp, ← hcompHom_comp]
    simp
  rw [squareIso_hom, squareIso_hom, squareIso_hom, split₁, split₂]
  simp only [Category.assoc]
  rw [reassoc_of% hmid, hΨ]
  simp only [Category.assoc, CategoryTheory.Iso.inv_hom_id_assoc]
  rw [reassoc_of% hΦ, reassoc_of% hfirst]
  simp only [squareTrans, toCategoryIso_trans, Category.assoc]
  rw [← hsym (cylinderComp (α.trans α') hαα' h), hlast]

end Canon.Bordism.Iso

namespace Canon.BordismBicategory

open Bordism.Iso

variable {d : ℕ} {a a' b b' c c' : BordismBicategory d}
  {α : a.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ b.manifold.carrier}
  {hα : IsOrientationPreserving a.manifold.orientation b.manifold.orientation α}
  {α' : b.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ c.manifold.carrier}
  {hα' : IsOrientationPreserving b.manifold.orientation c.manifold.orientation α'}
  {β : a'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ b'.manifold.carrier}
  {hβ : IsOrientationPreserving a'.manifold.orientation b'.manifold.orientation β}
  {β' : b'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ c'.manifold.carrier}
  {hβ' : IsOrientationPreserving b'.manifold.orientation c'.manifold.orientation β'}
  {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}

/-- The squares of two diffeomorphisms pasted along their common horizontal side are the square of
the composite, conjugated by the composition of cylinders. -/
theorem paste_squareIso (Φ : Bordism.Iso (Bordism.postcomp f β hβ) (Bordism.precomp α hα g))
    (Ψ : Bordism.Iso (Bordism.postcomp g β' hβ') (Bordism.precomp α' hα' h))
    (hαα' : IsOrientationPreserving a.manifold.orientation c.manifold.orientation (α.trans α'))
    (hββ' : IsOrientationPreserving a'.manifold.orientation c'.manifold.orientation
      (β.trans β')) :
    BicatSquare.paste (B := BordismBicategory d) (a := a) (a' := a') (b := b) (b' := b') (c := c)
        (c' := c') (u := Bordism.cylinder α hα) (v := Bordism.cylinder β hβ)
        (u' := Bordism.cylinder α' hα') (v' := Bordism.cylinder β' hβ') (f := f) (g := g) (h := h)
        (squareIso Φ) (squareIso Ψ) =
      whiskerLeftIso (B := BordismBicategory d) (a := a) (b := a') (c := c') f
          (cylinderTrans β hβ β' hβ' hββ').toCategoryIso ≪≫
        squareIso (squareTrans Φ Ψ hαα' hββ') ≪≫
          (whiskerRightIso (B := BordismBicategory d) (a := a) (b := c) (c := c')
            (cylinderTrans α hα α' hα' hαα').toCategoryIso h).symm := by
  refine CategoryTheory.Iso.ext ?_
  refine Eq.trans (b := (Bordism.Iso.assoc f (Bordism.cylinder β hβ)
      (Bordism.cylinder β' hβ')).toCategoryIso.inv ≫
    CornerBordism.hcompHom (squareIso Φ).hom (𝟙 (Bordism.cylinder β' hβ')) ≫
      (Bordism.Iso.assoc (Bordism.cylinder α hα) g (Bordism.cylinder β' hβ')).toCategoryIso.hom ≫
        CornerBordism.hcompHom (𝟙 (Bordism.cylinder α hα)) (squareIso Ψ).hom ≫
          (Bordism.Iso.assoc (Bordism.cylinder α hα) (Bordism.cylinder α' hα')
            h).toCategoryIso.inv) rfl ?_
  rw [reassoc_of% squareIso_squareTrans Φ Ψ hαα' hββ', CategoryTheory.Iso.inv_hom_id_assoc,
    CategoryTheory.Iso.hom_inv_id, Category.comp_id]
  rfl

end Canon.BordismBicategory

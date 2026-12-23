import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquarePaste
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumUnitor
import Canon.Other.Proofs.TQFT.CornerBordism.Cylinders

/-!
# Mates of squares of diffeomorphisms

The mate of the square of a diffeomorphism, on the inverses of the two cylinders, is the square of
the inverse diffeomorphism.

## Main statements

* `Canon.BordismBicategory.mate_squareIso`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open CornerBordism

variable {d : ℕ}

namespace Bordism.Iso

variable {X X' Y Y' : ClosedOrientedManifold d}

/-- Squares of the same map over diffeomorphisms with the same values differ by the identity
between the cylinders. -/
theorem squareIso_cylinderCongr {α α₁ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {hα : IsOrientationPreserving X.orientation Y.orientation α}
    {hα₁ : IsOrientationPreserving X.orientation Y.orientation α₁}
    {β β₁ : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
    {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
    {hβ₁ : IsOrientationPreserving X'.orientation Y'.orientation β₁}
    {f : Bordism X X'} {g : Bordism Y Y'} (ha : ∀ x, α x = α₁ x) (hb : ∀ x, β x = β₁ x)
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα))
    (Φ₁ : Iso (f.postcomp β₁ hβ₁) (g.precomp α₁ hα₁))
    (h : ∀ w, Φ.toDiffeomorph w = Φ₁.toDiffeomorph w) :
    hcompHom (𝟙 f) (cylinderCongr hβ hβ₁ hb).toCategoryIso.hom ≫ (squareIso Φ₁).hom =
      (squareIso Φ).hom ≫ hcompHom (cylinderCongr hα hα₁ ha).toCategoryIso.hom (𝟙 g) := by
  obtain rfl : α = α₁ := Diffeomorph.ext ha
  obtain rfl : β = β₁ := Diffeomorph.ext hb
  obtain rfl : Φ = Φ₁ := Iso.ext h
  rw [show cylinderCongr hβ hβ₁ hb = Iso.refl _ from Iso.ext fun _ ↦ rfl,
    show cylinderCongr hα hα₁ ha = Iso.refl _ from Iso.ext fun _ ↦ rfl,
    toCategoryIso_refl, toCategoryIso_refl, hcompHom_id, hcompHom_id, Category.id_comp,
    Category.comp_id]

end Bordism.Iso

namespace BordismBicategory

open Bordism.Iso

variable {a a' b b' : BordismBicategory d}

/-- The mate of the square of a diffeomorphism is the square of the inverse diffeomorphism. -/
theorem mate_squareIso {α : a.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ b.manifold.carrier}
    {hα : IsOrientationPreserving a.manifold.orientation b.manifold.orientation α}
    {β : a'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ b'.manifold.carrier}
    {hβ : IsOrientationPreserving a'.manifold.orientation b'.manifold.orientation β}
    {f : a ⟶ a'} {g : b ⟶ b'}
    (Φ : Bordism.Iso (Bordism.postcomp f β hβ) (Bordism.precomp α hα g)) :
    BicatSquare.mate (e := cylinderEquivalence α hα) (e' := cylinderEquivalence β hβ)
        (f := f) (g := g) (squareIso Φ) =
      squareIso (invertSquare Φ) := by
  refine (BicatSquare.eq_mate_of_isCompatible (e := cylinderEquivalence α hα)
    (e' := cylinderEquivalence β hβ) (f := f) (g := g) (s := squareIso Φ)
    (t := squareIso (invertSquare Φ)) ?_).symm
  suffices h : BicatSquare.IsCompatible (BicatSquare.id f)
      (BicatSquare.paste (u := (cylinderEquivalence α hα).hom)
        (v := (cylinderEquivalence β hβ).hom) (u' := (cylinderEquivalence α hα).inv)
        (v' := (cylinderEquivalence β hβ).inv) (f := f) (g := g) (h := f) (squareIso Φ)
        (squareIso (invertSquare Φ)))
      (cylinderEquivalence α hα).unit (cylinderEquivalence β hβ).unit by
    rw [BicatSquare.IsCompatible, ← cancel_epi (f ◁ (cylinderEquivalence β hβ).unit.hom),
      reassoc_of% h, Iso.symm_hom, whiskerLeft_hom_inv_assoc, Iso.symm_hom, hom_inv_whiskerRight,
      Category.comp_id]
  let Φ₀ : Bordism.Iso (Bordism.postcomp f (Diffeomorph.refl (𝓡 d) a'.manifold.carrier ∞)
      (isOrientationPreserving_id _))
      (Bordism.precomp (Diffeomorph.refl (𝓡 d) a.manifold.carrier ∞)
        (isOrientationPreserving_id _) f) :=
    ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  have hST := squareIso_cylinderCongr (fun x ↦ (α.symm_apply_apply x).symm)
    (fun x ↦ (β.symm_apply_apply x).symm) Φ₀
    (squareTrans Φ (invertSquare Φ) (IsOrientationPreserving.trans_diffeomorph hα
      hα.symm_diffeomorph) (IsOrientationPreserving.trans_diffeomorph hβ hβ.symm_diffeomorph))
    fun w ↦ (Φ.toDiffeomorph.symm_apply_apply w).symm
  have hid : BicatSquare.id (B := BordismBicategory d) f = squareIso Φ₀ :=
    (squareIso_refl f Φ₀ fun _ ↦ rfl).symm
  have hp := paste_squareIso (a := a) (a' := a') (b := b) (b' := b') (c := a) (c' := a') Φ
    (invertSquare Φ) (IsOrientationPreserving.trans_diffeomorph hα hα.symm_diffeomorph)
    (IsOrientationPreserving.trans_diffeomorph hβ hβ.symm_diffeomorph)
  unfold BicatSquare.IsCompatible
  erw [hp, hid]
  set T := cylinderTrans α hα α.symm hα.symm_diffeomorph
    (IsOrientationPreserving.trans_diffeomorph hα hα.symm_diffeomorph)
  set T' := cylinderTrans β hβ β.symm hβ.symm_diffeomorph
    (IsOrientationPreserving.trans_diffeomorph hβ hβ.symm_diffeomorph)
  set c := cylinderCongr (φ := Diffeomorph.refl (𝓡 d) a.manifold.carrier ∞)
    (φ' := α.trans α.symm) (isOrientationPreserving_id _)
    (IsOrientationPreserving.trans_diffeomorph hα hα.symm_diffeomorph)
    fun x ↦ (α.symm_apply_apply x).symm
  set c' := cylinderCongr (φ := Diffeomorph.refl (𝓡 d) a'.manifold.carrier ∞)
    (φ' := β.trans β.symm) (isOrientationPreserving_id _)
    (IsOrientationPreserving.trans_diffeomorph hβ hβ.symm_diffeomorph)
    fun x ↦ (β.symm_apply_apply x).symm
  show hcompHom (𝟙 f) (c'.toCategoryIso.hom ≫ T'.toCategoryIso.inv) ≫
      hcompHom (𝟙 f) T'.toCategoryIso.hom ≫ _ ≫ hcompHom T.toCategoryIso.inv (𝟙 f) =
    (squareIso Φ₀).hom ≫ hcompHom (c.toCategoryIso.hom ≫ T.toCategoryIso.inv) (𝟙 f)
  rw [← Category.assoc (hcompHom _ _), ← hcompHom_comp, Category.assoc,
    CategoryTheory.Iso.inv_hom_id, Category.comp_id, Category.comp_id, reassoc_of% hST,
    ← hcompHom_comp, Category.comp_id]

end BordismBicategory

end Canon

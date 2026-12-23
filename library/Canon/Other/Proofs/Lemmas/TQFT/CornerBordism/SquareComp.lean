import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderCoherence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareNatural

/-!
# Composition of squares of diffeomorphisms of bordisms

The square of a diffeomorphism of bordisms over diffeomorphisms of their ends is natural in
diffeomorphisms of bordisms, and two such squares compose to the square of the glued
diffeomorphism.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff
open Filter

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold CornerBordism

variable {d : ℕ}

section Natural

variable {X X' Y Y' : ClosedOrientedManifold d}
  {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
  {hα : IsOrientationPreserving X.orientation Y.orientation α}
  {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}

/-- The square is natural in diffeomorphisms that commute with the diffeomorphisms. -/
theorem squareIso_natural_iso {f f₁ : Bordism X X'} {g g₁ : Bordism Y Y'}
    (Φ : Iso (f.postcomp β hβ) (g.precomp α hα)) (Φ₁ : Iso (f₁.postcomp β hβ) (g₁.precomp α hα))
    (u : Iso f f₁) (v : Iso g g₁)
    (h : ∀ w, Φ₁.toDiffeomorph (u.toDiffeomorph w) = v.toDiffeomorph (Φ.toDiffeomorph w)) :
    hcompHom u.toCategoryIso.hom (𝟙 (Bordism.cylinder β hβ)) ≫ (squareIso Φ₁).hom =
      (squareIso Φ).hom ≫ hcompHom (𝟙 (Bordism.cylinder α hα)) v.toCategoryIso.hom := by
  have hN : (cylinderComp α hα g).toCategoryIso.inv ≫
      hcompHom (𝟙 (Bordism.cylinder α hα)) v.toCategoryIso.hom =
        (v.precompSource α hα).toCategoryIso.hom ≫ (cylinderComp α hα g₁).toCategoryIso.inv := by
    rw [CategoryTheory.Iso.inv_comp_eq, ← Category.assoc, CategoryTheory.Iso.eq_comp_inv]
    exact cylinderComp_natural α hα v
  have he : (u.postcompTarget β hβ).trans Φ₁ = Φ.trans (v.precompSource α hα) := Iso.ext h
  have hm := congrArg (fun i ↦ i.toCategoryIso.hom) he
  simp only [toCategoryIso_trans] at hm
  rw [squareIso_hom, squareIso_hom, reassoc_of% compCylinder_natural β hβ u, reassoc_of% hm,
    Category.assoc, Category.assoc, hN]

end Natural

section Glue

variable {X Y Y₁ Z : ClosedOrientedManifold d} (β : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
  (hβ : IsOrientationPreserving Y.orientation Y₁.orientation β)

/-- A diffeomorphism of the seam moves from the second of two glued bordisms to the first. -/
def seamShift (W : Bordism X Y) (V : Bordism Y₁ Z) :
    Iso (W.comp (V.precomp β hβ)) ((W.postcomp β hβ).comp V) :=
  have h : CollarGluing.IsReparam (W.gluing (V.precomp β hβ)) ((W.postcomp β hβ).gluing V) β :=
    ⟨fun p ↦ congrArg (fun y ↦ W.outCollar (y, p.2)) (β.symm_apply_apply p.1).symm, fun _ ↦ rfl⟩
  { toDiffeomorph := h.diffeomorph
    isOrientationPreserving := h.isOrientationPreserving_diffeomorph
      (a₁ := W.isOrientationPreserving_gluing₁ (V.precomp β hβ))
      (a₂ := W.isOrientationReversing_gluing₂ (V.precomp β hβ))
      (b₁ := (W.postcomp β hβ).isOrientationPreserving_gluing₁ V)
      (b₂ := (W.postcomp β hβ).isOrientationReversing_gluing₂ V)
    inCollar_eq := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
    outCollar_eq := fun _ ↦ Eventually.of_forall fun _ ↦ rfl }

/-- Absorbing a cylinder between two bordisms into the first or into the second differs by the
move of its diffeomorphism across the seam. -/
theorem triangle_seamShift (W : Bordism X Y) (V : Bordism Y₁ Z) :
    (assoc W (Bordism.cylinder β hβ) V).toCategoryIso.hom ≫
        hcompHom (𝟙 W) (cylinderComp β hβ V).toCategoryIso.hom ≫
          (seamShift β hβ W V).toCategoryIso.hom =
      hcompHom (compCylinder W β hβ).toCategoryIso.hom (𝟙 V) := by
  let S := seamShift β hβ W V
  let T := (seamShift β hβ (W.comp Y.idCylinder) V).trans
    ((compCylinderShift W β hβ).symm.comp (Iso.refl V))
  let V₀ := V.precomp β hβ
  have e₁ : T.trans (assoc W (Bordism.cylinder β hβ) V) =
      (assoc W Y.idCylinder V₀).trans ((Iso.refl W).comp (cylinderShift β hβ V)) := by
    refine Iso.ext fun z ↦ ?_
    rcases ((W.comp Y.idCylinder).gluing V₀).exists_inl_or_inr z with ⟨q, rfl⟩ | ⟨w, rfl⟩
    · rcases (W.gluing Y.idCylinder).exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rfl
  have e₂ : T.trans ((compCylinder W β hβ).comp (Iso.refl V)) =
      ((rightUnit W).comp (Iso.refl V₀)).trans S := by
    refine Iso.ext fun z ↦ ?_
    rcases ((W.comp Y.idCylinder).gluing V₀).exists_inl_or_inr z with ⟨q, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  have h₁ := congrArg (fun i ↦ i.toCategoryIso.hom) e₁
  have h₂ := congrArg (fun i ↦ i.toCategoryIso.hom) e₂
  simp only [toCategoryIso_trans, ← hcompHom_toCategoryIso, toCategoryIso_refl] at h₁ h₂
  have ht := triangle_toCategoryIso W V₀
  rw [← hcompHom_toCategoryIso, ← hcompHom_toCategoryIso, toCategoryIso_refl,
    toCategoryIso_refl] at ht
  have hK : hcompHom (𝟙 W) (cylinderShift β hβ V).toCategoryIso.hom ≫
      hcompHom (𝟙 W) (cylinderComp β hβ V).toCategoryIso.hom =
        hcompHom (𝟙 W) (leftUnit V₀).toCategoryIso.hom := by
    rw [← hcompHom_comp, Category.comp_id, cylinderComp, toCategoryIso_trans]
    exact congrArg (hcompHom (𝟙 W)) ((cylinderShift β hβ V).toCategoryIso.hom_inv_id_assoc _)
  rw [← cancel_epi T.toCategoryIso.hom, reassoc_of% h₁, reassoc_of% hK, h₂, reassoc_of% ht]

end Glue

section Comp

variable {X X' X'' Y Y' Y'' : ClosedOrientedManifold d}
  {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
  {hα : IsOrientationPreserving X.orientation Y.orientation α}
  {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
  {γ : X''.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y''.carrier}
  {hγ : IsOrientationPreserving X''.orientation Y''.orientation γ}
  {f : Bordism X X'} {f' : Bordism X' X''} {g : Bordism Y Y'} {g' : Bordism Y' Y''}

/-- Two diffeomorphisms of bordisms over diffeomorphisms of their ends, glued along the common
object. -/
def glueSquare (Φ : Iso (f.postcomp β hβ) (g.precomp α hα))
    (Ψ : Iso (f'.postcomp γ hγ) (g'.precomp β hβ)) :
    Iso ((f.comp f').postcomp γ hγ) ((g.comp g').precomp α hα) :=
  (postcompShift f f' γ hγ).trans (((Iso.refl f).comp Ψ).trans
    ((seamShift β hβ f g').trans ((Φ.comp (Iso.refl g')).trans (precompShift α hα g g'))))

/-- Squares of diffeomorphisms compose to the square of the glued diffeomorphism. -/
theorem comp_squareIso (Φ : Iso (f.postcomp β hβ) (g.precomp α hα))
    (Ψ : Iso (f'.postcomp γ hγ) (g'.precomp β hβ)) :
    (assoc f f' (Bordism.cylinder γ hγ)).toCategoryIso.hom ≫
        hcompHom (𝟙 f) (squareIso Ψ).hom ≫
          (assoc f (Bordism.cylinder β hβ) g').toCategoryIso.inv ≫
            hcompHom (squareIso Φ).hom (𝟙 g') ≫
              (assoc (Bordism.cylinder α hα) g g').toCategoryIso.hom =
      (squareIso (glueSquare Φ Ψ)).hom := by
  have hS : hcompHom (𝟙 f) (cylinderComp β hβ g').toCategoryIso.inv ≫
      (assoc f (Bordism.cylinder β hβ) g').toCategoryIso.inv ≫
        hcompHom (compCylinder f β hβ).toCategoryIso.hom (𝟙 g') =
      (seamShift β hβ f g').toCategoryIso.hom := by
    rw [← triangle_seamShift β hβ f g', Iso.inv_hom_id_assoc, ← Category.assoc, ← hcompHom_comp,
      Category.comp_id, Iso.inv_hom_id, hcompHom_id, Category.id_comp]
  have hK : hcompHom (cylinderComp α hα g).toCategoryIso.inv (𝟙 g') ≫
      (assoc (Bordism.cylinder α hα) g g').toCategoryIso.hom =
      (precompShift α hα g g').toCategoryIso.hom ≫
        (cylinderComp α hα (g.comp g')).toCategoryIso.inv := by
    rw [CategoryTheory.Iso.eq_comp_inv, Category.assoc, cylinderComp_comp, ← Category.assoc,
      ← hcompHom_comp, Category.comp_id, Iso.inv_hom_id, hcompHom_id, Category.id_comp]
  have split₁ : hcompHom (𝟙 f) (squareIso Ψ).hom =
      hcompHom (𝟙 f) (compCylinder f' γ hγ).toCategoryIso.hom ≫
        hcompHom (𝟙 f) Ψ.toCategoryIso.hom ≫
          hcompHom (𝟙 f) (cylinderComp β hβ g').toCategoryIso.inv := by
    simp only [← hcompHom_comp, Category.comp_id, squareIso_hom]
  have split₂ : hcompHom (squareIso Φ).hom (𝟙 g') =
      hcompHom (compCylinder f β hβ).toCategoryIso.hom (𝟙 g') ≫
        hcompHom Φ.toCategoryIso.hom (𝟙 g') ≫
          hcompHom (cylinderComp α hα g).toCategoryIso.inv (𝟙 g') := by
    simp only [← hcompHom_comp, Category.comp_id, squareIso_hom]
  rw [split₁, split₂]
  simp only [Category.assoc]
  rw [reassoc_of% hS, hK, reassoc_of% compCylinder_comp f f' γ hγ, squareIso_hom, glueSquare]
  simp only [toCategoryIso_trans, ← hcompHom_toCategoryIso, toCategoryIso_refl, Category.assoc]

end Comp

end Canon.Bordism.Iso

namespace Canon.BordismBicategory

open Bordism.Iso

variable {d : ℕ} {A A' A'' B B' B'' : BordismBicategory d}

/-- The composite of two squares of diffeomorphisms is the square of the glued one. -/
theorem bicatSquare_comp {α : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {hα : IsOrientationPreserving A.manifold.orientation B.manifold.orientation α}
    {β : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier}
    {hβ : IsOrientationPreserving A'.manifold.orientation B'.manifold.orientation β}
    {γ : A''.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B''.manifold.carrier}
    {hγ : IsOrientationPreserving A''.manifold.orientation B''.manifold.orientation γ}
    {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'} {g' : B' ⟶ B''}
    (Φ : Bordism.Iso (Bordism.postcomp f β hβ) (Bordism.precomp α hα g))
    (Ψ : Bordism.Iso (Bordism.postcomp f' γ hγ) (Bordism.precomp β hβ g')) :
    (BicatSquare.comp (u := homMk₁ (Bordism.cylinder α hα))
        (v := homMk₁ (Bordism.cylinder β hβ)) (w := homMk₁ (Bordism.cylinder γ hγ))
        (squareIso Φ) (squareIso Ψ)).hom = (squareIso (glueSquare Φ Ψ)).hom := by
  rw [← comp_squareIso Φ Ψ]
  simp only [BicatSquare.comp, CategoryTheory.Iso.trans_hom]
  rfl

end Canon.BordismBicategory

end

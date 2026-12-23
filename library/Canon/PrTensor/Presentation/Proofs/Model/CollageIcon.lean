import Canon.PrTensor.Presentation.Proofs.Model.CollageHom

/-!
# Composition and inversion of icons

An icon between morphisms of collages of coded presentable categories is invertible as soon as its
components are, and icons compose horizontally.

## Main definitions

* `BraidedDualizability.TensModel.CollageHom.isoMk`: an icon with invertible components as an
  isomorphism.
* `BraidedDualizability.TensModel.CollageHom.hcomp`: horizontal composition.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

namespace CollageHom

variable {B B' B'' : Collage k P}

@[ext]
theorem hom_ext {F G : CollageHom B B'} {η θ : F ⟶ G} (h : ∀ i j e, η.app i j e = θ.app i j e) :
    η = θ :=
  Icon.ext (funext fun i ↦ funext fun j ↦ funext fun e ↦ h i j e)

/-- An icon whose components are isomorphisms, as an isomorphism. -/
def isoMk {F G : CollageHom B B'} (η : F ⟶ G) (inv : ∀ i j h, G.app i j h ⟶ F.app i j h)
    (hom_inv : ∀ i j h, η.app i j h ≫ inv i j h = 𝟙 _)
    (inv_hom : ∀ i j h, inv i j h ≫ η.app i j h = 𝟙 _) : F ≅ G where
  hom := η
  inv :=
    { app := inv
      μ_comm := fun {i j l} h h' X Y ↦ by
        have : IsIso ((η.app i l (h.trans h')).app (B.mul h h' X Y)) :=
          ⟨_, NatTrans.congr_app (hom_inv _ _ _) _, NatTrans.congr_app (inv_hom _ _ _) _⟩
        rw [← cancel_mono ((η.app i l (h.trans h')).app (B.mul h h' X Y)), Category.assoc,
          ← NatTrans.comp_app, inv_hom, NatTrans.id_app, Category.comp_id]
        have e := η.μ_comm h h' X Y
        have x := B'.exchange h h' ((η.app i j h).app X) ((inv j l h').app Y)
        simp only [Collage.mulLeft, Collage.mulRight] at e x ⊢
        simp only [Category.assoc]
        rw [e, reassoc_of% x, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← NatTrans.comp_app,
          inv_hom, NatTrans.id_app, CategoryTheory.Functor.map_id, NatTrans.id_app,
              Category.id_comp,
          ← Functor.map_comp_assoc, ← NatTrans.comp_app, inv_hom, NatTrans.id_app,
              CategoryTheory.Functor.map_id,
          Category.id_comp]
      ε_comm := fun i ↦ by
        rw [← η.ε_comm i, Category.assoc, ← NatTrans.comp_app, hom_inv, NatTrans.id_app,
          Category.comp_id] }
  hom_inv_id := hom_ext hom_inv
  inv_hom_id := hom_ext inv_hom

/-- Horizontal composition of icons. -/
def hcomp {F F' : CollageHom B B'} {G G' : CollageHom B' B''} (η : F ⟶ F') (θ : G ⟶ G') :
    F.comp G ⟶ F'.comp G' where
  app i j h := η.app i j h ◫ θ.app i j h
  μ_comm {i j l} h h' X Y := by
    have e₁ := θ.μ_comm h h' ((F.app i j h).obj X) ((F.app j l h').obj Y)
    have x := B''.exchange h h' ((G'.app i j h).map ((η.app i j h).app X))
      ((θ.app j l h').app ((F.app j l h').obj Y))
    have n₁ := G'.μ_naturality_left h h' ((η.app i j h).app X) ((F.app j l h').obj Y)
    have n₂ := G'.μ_naturality_right h h' ((F'.app i j h).obj X) ((η.app j l h').app Y)
    have e₂ := congrArg ((G'.app i l (h.trans h')).map ·) (η.μ_comm h h' X Y)
    have n₃ := (θ.app i l (h.trans h')).naturality (F.μ h h' X Y).hom
    dsimp [Collage.mulLeft, Collage.mulRight, comp] at e₁ e₂ x n₁ n₂ n₃ ⊢
    simp only [NatTrans.hcomp_app, Functor.map_comp, NatTrans.comp_app, Category.assoc] at e₂ ⊢
    erw [reassoc_of% n₂, ← reassoc_of% x, reassoc_of% n₁, ← e₂, ← reassoc_of% e₁,
      reassoc_of% n₃]
  ε_comm i := by
    have n := (θ.app i i le_rfl).naturality (F.ε i).hom
    dsimp [comp] at n ⊢
    erw [Category.assoc, ← Category.assoc ((G.app i i le_rfl).map _), n, Category.assoc,
      ← Functor.map_comp, η.ε_comm, ← Category.assoc, θ.ε_comm]

end CollageHom

end BraidedDualizability.TensModel

end

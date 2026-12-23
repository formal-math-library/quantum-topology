import Canon.PrTensor.Presentation.Proofs.Model.Trifunctor

/-!
# Cocontinuous functors of four variables on four bases

Isomorphisms between functors of four variables which are cocontinuous linear in each variable
may be given on four bases, naturally in each variable, and are known there.

## Main results

* `BraidedDualizability.TensModel.IsBase.trifunctor_hom_ext`: transformations of trifunctors
  agree if they agree on bases.
* `BraidedDualizability.TensModel.IsBase.exists_quadrifunctorIso`: isomorphisms extend from bases.
-/

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {k : Type u} [Field k]

namespace IsBase

variable {E₁ : Type u₁} [Category.{v₁} E₁] {E₂ : Type u₂} [Category.{v₂} E₂]
  {E₃ : Type u₃} [Category.{v₃} E₃] {E₄ : Type u₄} [Category.{v₄} E₄]
  {X₁ X₂ X₃ X₄ L : Type (u + 1)}
  [Category.{u} X₁] [Preadditive X₁] [Linear k X₁] [Category.{u} X₂] [Preadditive X₂] [Linear k X₂]
  [Category.{u} X₃] [Preadditive X₃] [Linear k X₃] [Category.{u} X₄] [Preadditive X₄] [Linear k X₄]
  [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {b₁ : E₁ ⥤ X₁} {b₂ : E₂ ⥤ X₂} {b₃ : E₃ ⥤ X₃} {b₄ : E₄ ⥤ X₄}

/-- Transformations of trifunctors which agree on three bases are equal. -/
theorem trifunctor_hom_ext (h₁ : IsBase k b₁) (h₂ : IsBase k b₂) (h₃ : IsBase k b₃)
    {T T' : X₁ ⥤ X₂ ⥤ X₃ ⥤ L} (hT : IsCocontinuousTrilinear k T)
    (hT' : IsCocontinuousTrilinear k T') {η θ : T ⟶ T'}
    (e : ∀ x y z, ((η.app (b₁.obj x)).app (b₂.obj y)).app (b₃.obj z) =
      ((θ.app (b₁.obj x)).app (b₂.obj y)).app (b₃.obj z)) : η = θ := by
  refine NatTrans.ext (funext fun A ↦ NatTrans.ext (funext fun B ↦
    NatTrans.ext (funext fun C ↦ ?_)))
  refine h₁.app_eq (hT.first B C) (hT'.first B C) (fun A ↦ ((η.app A).app B).app C)
    (fun A ↦ ((θ.app A).app B).app C)
    (fun f ↦ congr_app (congr_app (η.naturality f) B) C)
    (fun f ↦ congr_app (congr_app (θ.naturality f) B) C) (fun x ↦ ?_) A
  refine h₂.app_eq (hT.second _ C) (hT'.second _ C) (fun B ↦ ((η.app _).app B).app C)
    (fun B ↦ ((θ.app _).app B).app C)
    (fun g ↦ congr_app ((η.app _).naturality g) C)
    (fun g ↦ congr_app ((θ.app _).naturality g) C) (fun y ↦ ?_) B
  exact congr_app (h₃.natTrans_ext (hT.third _ _) (hT'.third _ _) fun z ↦ e x y z) C

/-- Isomorphisms on four bases, natural in each variable, extend to an isomorphism of functors of
four variables which are cocontinuous linear in each. -/
theorem exists_quadrifunctorIso (h₁ : IsBase k b₁) (h₂ : IsBase k b₂) (h₃ : IsBase k b₃)
    (h₄ : IsBase k b₄) {T T' : X₁ ⥤ X₂ ⥤ X₃ ⥤ X₄ ⥤ L}
    (hT : ∀ A, IsCocontinuousTrilinear k (T.obj A))
    (hT' : ∀ A, IsCocontinuousTrilinear k (T'.obj A))
    (hT₁ : ∀ B C D, IsCocontinuousLinear k (((T.flip.obj B).flip.obj C).flip.obj D))
    (hT₁' : ∀ B C D, IsCocontinuousLinear k (((T'.flip.obj B).flip.obj C).flip.obj D))
    (φ : ∀ x y z w, (((T.obj (b₁.obj x)).obj (b₂.obj y)).obj (b₃.obj z)).obj (b₄.obj w) ≅
      (((T'.obj (b₁.obj x)).obj (b₂.obj y)).obj (b₃.obj z)).obj (b₄.obj w))
    (n₁ : ∀ {x x'} (f : x ⟶ x') y z w,
      (((T.map (b₁.map f)).app _).app _).app _ ≫ (φ x' y z w).hom =
        (φ x y z w).hom ≫ (((T'.map (b₁.map f)).app _).app _).app _)
    (n₂ : ∀ x {y y'} (g : y ⟶ y') z w,
      (((T.obj _).map (b₂.map g)).app _).app _ ≫ (φ x y' z w).hom =
        (φ x y z w).hom ≫ (((T'.obj _).map (b₂.map g)).app _).app _)
    (n₃ : ∀ x y {z z'} (e : z ⟶ z') w,
      (((T.obj _).obj _).map (b₃.map e)).app _ ≫ (φ x y z' w).hom =
        (φ x y z w).hom ≫ (((T'.obj _).obj _).map (b₃.map e)).app _)
    (n₄ : ∀ x y z {w w'} (o : w ⟶ w'),
      (((T.obj _).obj _).obj _).map (b₄.map o) ≫ (φ x y z w').hom =
        (φ x y z w).hom ≫ (((T'.obj _).obj _).obj _).map (b₄.map o)) :
    ∃ η : T ≅ T', ∀ x y z w,
      (((η.hom.app (b₁.obj x)).app (b₂.obj y)).app (b₃.obj z)).app (b₄.obj w) =
        (φ x y z w).hom := by
  choose i hi using fun x ↦ h₂.exists_trifunctorIso h₃ h₄ (hT (b₁.obj x)) (hT' (b₁.obj x))
    (φ x) (fun g z w ↦ n₂ x g z w) (fun y _ _ e w ↦ n₃ x y e w) (fun y z _ _ o ↦ n₄ x y z o)
  have hn : ∀ {x x'} (f : x ⟶ x'),
      T.map (b₁.map f) ≫ (i x').hom = (i x).hom ≫ T'.map (b₁.map f) := fun {x x'} f ↦
    trifunctor_hom_ext h₂ h₃ h₄ (hT _) (hT' _) fun y z w ↦ by
      simp only [NatTrans.comp_app]
      rw [hi, hi]
      exact n₁ f y z w
  choose j hj using fun B C D ↦ h₁.exists_natIso (hT₁ B C D) (hT₁' B C D)
    (NatIso.ofComponents (fun x ↦ (((i x).app B).app C).app D)
      fun f ↦ congr_app (congr_app (congr_app (hn f) B) C) D)
  refine ⟨NatIso.ofComponents (fun A ↦ NatIso.ofComponents (fun B ↦ NatIso.ofComponents (fun C ↦
      NatIso.ofComponents (fun D ↦ (j B C D).app A) fun {D D'} o ↦ ?_)
      fun {C C'} e ↦ NatTrans.ext (funext fun D ↦ ?_))
      fun {B B'} g ↦ NatTrans.ext (funext fun C ↦ NatTrans.ext (funext fun D ↦ ?_)))
      fun {A A'} f ↦ NatTrans.ext (funext fun B ↦ NatTrans.ext (funext fun C ↦
        NatTrans.ext (funext fun D ↦ (j B C D).hom.naturality f))), fun x y z w ↦ ?_⟩
  · exact h₁.app_eq (hT₁ B C D) (hT₁' B C D')
      (fun A ↦ (((T.obj A).obj B).obj C).map o ≫ (j B C D').hom.app A)
      (fun A ↦ (j B C D).hom.app A ≫ (((T'.obj A).obj B).obj C).map o)
      (fun f ↦ by
        have := (j B C D').hom.naturality f
        dsimp at this ⊢
        rw [← NatTrans.naturality_assoc, this, Category.assoc])
      (fun f ↦ by
        have := (j B C D).hom.naturality f
        dsimp at this ⊢
        rw [reassoc_of% this, Category.assoc, NatTrans.naturality])
      (fun x ↦ by
        rw [hj, hj]
        exact (((i x).hom.app B).app C).naturality o) A
  · exact h₁.app_eq (hT₁ B C D) (hT₁' B C' D)
      (fun A ↦ (((T.obj A).obj B).map e).app D ≫ (j B C' D).hom.app A)
      (fun A ↦ (j B C D).hom.app A ≫ (((T'.obj A).obj B).map e).app D)
      (fun f ↦ by
        have := (j B C' D).hom.naturality f
        dsimp at this ⊢
        rw [← NatTrans.comp_app_assoc, ← NatTrans.naturality, NatTrans.comp_app_assoc, this,
          Category.assoc])
      (fun f ↦ by
        have := (j B C D).hom.naturality f
        dsimp at this ⊢
        rw [reassoc_of% this, Category.assoc, ← NatTrans.comp_app, ← NatTrans.naturality,
          NatTrans.comp_app])
      (fun x ↦ by
        rw [hj, hj]
        exact congr_app (((i x).hom.app B).naturality e) D) A
  · exact h₁.app_eq (hT₁ B C D) (hT₁' B' C D)
      (fun A ↦ (((T.obj A).map g).app C).app D ≫ (j B' C D).hom.app A)
      (fun A ↦ (j B C D).hom.app A ≫ (((T'.obj A).map g).app C).app D)
      (fun f ↦ by
        have := (j B' C D).hom.naturality f
        dsimp at this ⊢
        rw [← NatTrans.comp_app_assoc, ← NatTrans.comp_app, ← NatTrans.naturality,
          NatTrans.comp_app, NatTrans.comp_app_assoc, this, Category.assoc])
      (fun f ↦ by
        have := (j B C D).hom.naturality f
        dsimp at this ⊢
        rw [reassoc_of% this, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
          ← NatTrans.naturality, NatTrans.comp_app, NatTrans.comp_app])
      (fun x ↦ by
        rw [hj, hj]
        exact congr_app (congr_app ((i x).hom.naturality g) C) D) A
  · change (j (b₂.obj y) (b₃.obj z) (b₄.obj w)).hom.app (b₁.obj x) = _
    rw [hj]
    exact hi x y z w

end IsBase

end BraidedDualizability.TensModel

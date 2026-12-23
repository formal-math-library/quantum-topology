import Canon.PrTensor.Presentation.Proofs.Model.LevelString

/-!
# Invertible morphisms and transport of strings

Morphisms of strings with invertible components are isomorphisms; a string can be moved along
isomorphisms of its edges; strings compared by identity icons coincide.

## Main definitions

* `BraidedDualizability.TensModel.LevelString.isoMk`: a morphism with invertible components as an
  isomorphism.
* `BraidedDualizability.TensModel.LevelString.transport`: a string moved along isomorphisms of its
  edges.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {R : Type} [Preorder R]

namespace LevelHom

variable {L L' L'' : LevelData k m P}

/-- The component of an identity icon. -/
theorem cellApp_id (F : LevelHom L L') (S : Fin m → Bool) {i j : P} (h : i ≤ j)
    (X : (L.collage S).Cell i j h) : Icon.cellApp (𝟙 F) S h X = 𝟙 _ := rfl

/-- The component of a horizontal composite. -/
theorem cellApp_hcomp {F F' : LevelHom L L'} {G G' : LevelHom L' L''} (η : F ⟶ F') (θ : G ⟶ G')
    (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    Icon.cellApp (hcomp η θ) S h X =
      Icon.cellApp θ S h (((F.hom S).app i j h).obj X) ≫
        ((G'.hom S).app i j h).map (Icon.cellApp η S h X) := rfl

/-- The horizontal composite of identity icons is an identity. -/
theorem hcomp_id (F : LevelHom L L') (G : LevelHom L' L'') : hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) :=
  hom_ext_cell fun S i j h X ↦ by
    rw [cellApp_hcomp, cellApp_id, cellApp_id, cellApp_id]
    exact (congrArg (𝟙 _ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- Horizontal composition of icons respects composition. -/
theorem hcomp_comp {F F' F'' : LevelHom L L'} {G G' G'' : LevelHom L' L''} (η : F ⟶ F')
    (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    hcomp η θ ≫ hcomp η' θ' = hcomp (η ≫ η') (θ ≫ θ') :=
  hom_ext_cell fun S i j h X ↦ by
    change (_ ≫ ((G'.hom S).app i j h).map _) ≫ _ ≫ ((G''.hom S).app i j h).map _ =
      (_ ≫ _) ≫ ((G''.hom S).app i j h).map (_ ≫ _)
    have n := ((θ'.app S).app i j h).naturality (Icon.cellApp η S h X)
    erw [Functor.map_comp, Category.assoc, reassoc_of% n, Category.assoc]

/-- Horizontal composition of isomorphisms. -/
@[simps hom]
def hcompIso {F F' : LevelHom L L'} {G G' : LevelHom L' L''} (η : F ≅ F') (θ : G ≅ G') :
    F.comp G ≅ F'.comp G' where
  hom := hcomp η.hom θ.hom
  inv := hcomp η.inv θ.inv
  hom_inv_id := by rw [hcomp_comp, η.hom_inv_id, θ.hom_inv_id, hcomp_id]
  inv_hom_id := by rw [hcomp_comp, η.inv_hom_id, θ.inv_hom_id, hcomp_id]

/-- An icon whose components are isomorphisms, as an isomorphism. -/
def isoMk {F G : LevelHom L L'} (η : F ⟶ G) (e : ∀ S, IsIso (η.app S)) : F ≅ G where
  hom := η
  inv :=
    { app := fun S ↦ have := e S; inv (η.app S)
      ν_comm := fun {T U W} s {i j} h X Y ↦ by
        have hi : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (Z : (L.collage S).Cell i j h),
            Icon.cellApp η S h Z ≫ (have := e S; (inv (η.app S)).app i j h).app Z = 𝟙 _ ∧
            (have := e S; (inv (η.app S)).app i j h).app Z ≫ Icon.cellApp η S h Z = 𝟙 _ :=
          fun S i j h Z ↦ by
            have := e S
            exact ⟨congrArg (fun a ↦ (CollageHom.Icon.app a i j h).app Z)
                (IsIso.hom_inv_id (η.app S)),
              congrArg (fun a ↦ (CollageHom.Icon.app a i j h).app Z)
                (IsIso.inv_hom_id (η.app S))⟩
        have := e W
        have : IsIso (Icon.cellApp η W h (L.times s h X Y)) := ⟨_, (hi W h _).1, (hi W h _).2⟩
        rw [← cancel_mono (Icon.cellApp η W h (L.times s h X Y)), Category.assoc, (hi W h _).2,
          Category.comp_id, Category.assoc]
        rw [η.ν_comm s h X Y, CollageProduct.map_comp_assoc, (hi T h X).2, (hi U h Y).2,
          CollageProduct.map_id, Category.id_comp]
      oneIso_comm := fun {S} hS {i j} h ↦ by
        have := e S
        rw [← η.oneIso_comm hS h, Category.assoc]
        exact (congrArg ((F.oneIso hS h).hom ≫ ·)
          (congrArg (fun a ↦ (CollageHom.Icon.app a i j h).app ((L.one hS).cell i j h))
            (IsIso.hom_inv_id (η.app S)))).trans (Category.comp_id _) }
  hom_inv_id := hom_ext fun S ↦ have := e S; IsIso.hom_inv_id (η.app S)
  inv_hom_id := hom_ext fun S ↦ have := e S; IsIso.inv_hom_id (η.app S)

/-- The identity is a unit on the left, by an icon with identity components. -/
def idCompIso (F : LevelHom L L') : (LevelHom.id L).comp F ≅ F where
  hom :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.leftUnitor _).hom
          μ_comm := by
            simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
  inv :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.leftUnitor _).inv
          μ_comm := by
            simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

/-- The identity is a unit on the right, by an icon with identity components. -/
def compIdIso (F : LevelHom L L') : F.comp (LevelHom.id L') ≅ F where
  hom :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.rightUnitor _).hom
          μ_comm := by
            simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
  inv :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.rightUnitor _).inv
          μ_comm := by
            simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, LevelHom.id, CollageHom.comp, CollageHom.id] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

end LevelHom

section aux

variable {B C D : Type*} [Category B] [Category C] [Category D]

/-- Associativity transported along isomorphisms of functors, at one object. -/
private theorem transport_assoc (f₂ g₂ : B ⥤ C) (f₃ g₃ : C ⥤ D) (f₂₃ g₂₃ : B ⥤ D)
    (θ₂₃ : f₂ ⋙ f₃ ⟶ f₂₃) (e₂ : f₂ ≅ g₂) (e₃ : f₃ ≅ g₃) (e₂₃ : f₂₃ ≅ g₂₃)
    {b b' : B} (e₁ : b ≅ b') {c c' : C} (t₁₂ : f₂.obj b ⟶ c) (e₁₂ : c ≅ c')
    {d d' : D} (t : f₃.obj c ⟶ d) (t' : f₂₃.obj b ⟶ d) (u : d ⟶ d')
    (h : f₃.map t₁₂ ≫ t = θ₂₃.app b ≫ t') :
    g₃.map ((e₂.inv.app b' ≫ f₂.map e₁.inv) ≫ t₁₂ ≫ e₁₂.hom) ≫
        (e₃.inv.app c' ≫ f₃.map e₁₂.inv) ≫ t ≫ u =
      ((e₃.inv.app (g₂.obj b') ≫ f₃.map (e₂.inv.app b')) ≫ θ₂₃.app b' ≫ e₂₃.hom.app b') ≫
        (e₂₃.inv.app b' ≫ f₂₃.map e₁.inv) ≫ t' ≫ u := by
  simp only [Category.assoc, Functor.map_comp, NatTrans.naturality_assoc,
    Iso.hom_inv_id_app_assoc]
  rw [← f₃.map_comp_assoc e₁₂.hom, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% h]
  have n := θ₂₃.naturality e₁.inv
  simp only [Functor.comp_map] at n
  rw [reassoc_of% n]

/-- Left units transported along isomorphisms of functors, at one object. -/
private theorem transport_id_comp (f g : B ⥤ C) (e : f ≅ g) {b b' b'' : B} (i₁ : b ⟶ b')
    (e₁ : b' ≅ b'') (t : f.obj b' ⟶ f.obj b) (h : f.map i₁ ≫ t = 𝟙 _) :
    g.map (i₁ ≫ e₁.hom) ≫ (e.inv.app b'' ≫ f.map e₁.inv) ≫ t ≫ e.hom.app b = 𝟙 _ := by
  simp only [Category.assoc, Functor.map_comp, NatTrans.naturality_assoc]
  rw [← f.map_comp_assoc e₁.hom, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% h, Iso.inv_hom_id_app]

/-- Right units transported along isomorphisms of functors, at one object. -/
private theorem transport_comp_id (f g : C ⥤ C) (e : f ≅ g) (ι : 𝟭 C ⟶ f) {c c' : C}
    (e₁ : c ≅ c') (t : f.obj c ⟶ c) (h : ι.app c ≫ t = 𝟙 _) :
    (ι.app c' ≫ e.hom.app c') ≫ (e.inv.app c' ≫ f.map e₁.inv) ≫ t ≫ e₁.hom = 𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  have n := ι.naturality e₁.inv
  simp only [Functor.id_map] at n
  rw [← reassoc_of% n, reassoc_of% h, Iso.inv_hom_id]
  rfl

end aux

namespace LevelString

variable {V : R → LevelData k m P}

/-- The icon of a morphism of strings at an edge from a point to itself is forced. -/
theorem app_refl {x y : LevelString V} (η : x ⟶ y) (β : R) :
    η.app (le_refl β) = (x.idIso β).inv ≫ (y.idIso β).hom := by
  rw [← η.idIso_comm β, Iso.inv_hom_id_assoc]

/-- Over a point there is at most one morphism of strings. -/
theorem subsingleton_hom [Subsingleton R] (x y : LevelString V) : Subsingleton (x ⟶ y) :=
  ⟨fun η θ ↦ hom_ext fun {β γ} h ↦ by
    obtain rfl := Subsingleton.elim β γ
    exact (app_refl η β).trans (app_refl θ β).symm⟩

/-- A morphism of strings whose components are isomorphisms is an isomorphism. -/
def isoMk {x y : LevelString V} (η : x ⟶ y) (e : ∀ {β γ : R} (h : β ≤ γ), IsIso (η.app h)) :
    x ≅ y where
  hom := η
  inv :=
    { app := fun h ↦ have := e h; inv (η.app h)
      isIso_diag := fun h ↦ have := e h; LevelHom.isIsoDiag_of_isIso _
      idIso_comm := fun β ↦ by
        have := e (le_refl β)
        rw [← η.idIso_comm β, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      compIso_comm := fun h h' ↦ by
        have := e h
        have := e h'
        have := e (h.trans h')
        rw [← cancel_mono (η.app (h.trans h')), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          Category.assoc, η.compIso_comm h h', ← Category.assoc, LevelHom.hcomp_comp,
          IsIso.inv_hom_id, IsIso.inv_hom_id, LevelHom.hcomp_id, Category.id_comp] }
  hom_inv_id := hom_ext fun h ↦ have := e h; IsIso.hom_inv_id (η.app h)
  inv_hom_id := hom_ext fun h ↦ have := e h; IsIso.inv_hom_id (η.app h)

/-- Over a point every morphism of strings is invertible. -/
theorem isIso_hom [Subsingleton R] {x y : LevelString V} (η : x ⟶ y) : IsIso η :=
  (isoMk η fun {β γ} h ↦ by
    obtain rfl := Subsingleton.elim β γ
    rw [show η.app h = η.app (le_refl β) from rfl, app_refl η β]
    infer_instance).isIso_hom

/-- The isomorphism of functors on cells of an isomorphism of morphisms of levels. -/
def cellIso {L L' : LevelData k m P} {F G : LevelHom L L'} (e : F ≅ G) (S : Fin m → Bool)
    {i j : P} (h : i ≤ j) : (F.hom S).app i j h ≅ (G.hom S).app i j h where
  hom := (e.hom.app S).app i j h
  inv := (e.inv.app S).app i j h
  hom_inv_id := congrArg (fun q : LevelHom.Icon F F ↦ (q.app S).app i j h) e.hom_inv_id
  inv_hom_id := congrArg (fun q : LevelHom.Icon G G ↦ (q.app S).app i j h) e.inv_hom_id

/-- A string transported along isomorphisms of its edges. -/
def transport (x : LevelString V) (M : ∀ {β γ : R}, β ≤ γ → LevelHom (V β) (V γ))
    (e : ∀ {β γ : R} (h : β ≤ γ), x.map h ≅ M h) : LevelString V where
  map := M
  idIso β := x.idIso β ≪≫ e (le_refl β)
  compIso h h' := LevelHom.hcompIso (e h).symm (e h').symm ≪≫ x.compIso h h' ≪≫ e (h.trans h')
  assoc {_ _ _ _} h h' h'' S {i j} a X :=
    transport_assoc _ _ _ _ _ _ ((LevelHom.Icon.app (x.compIso h' h'').hom S).app i j a)
      (cellIso (e h') S a) (cellIso (e h'') S a) (cellIso (e (h'.trans h'')) S a)
      ((cellIso (e h) S a).app X) _ ((cellIso (e (h.trans h')) S a).app X) _ _ _
      (x.assoc h h' h'' S a X)
  id_comp {β _} h S {_ _} a X :=
    transport_id_comp _ _ (cellIso (e h) S a) _ ((cellIso (e (le_refl β)) S a).app X) _
      (x.id_comp h S a X)
  comp_id {_ γ} h S {i j} a X :=
    transport_comp_id _ _ (cellIso (e (le_refl γ)) S a)
      ((LevelHom.Icon.app (x.idIso γ).hom S).app i j a) ((cellIso (e h) S a).app X) _
      (x.comp_id h S a X)

/-- A string is isomorphic to its transports. -/
def transportIso (x : LevelString V) (M : ∀ {β γ : R}, β ≤ γ → LevelHom (V β) (V γ))
    (e : ∀ {β γ : R} (h : β ≤ γ), x.map h ≅ M h) : x ≅ x.transport M e :=
  isoMk
    { app := fun h ↦ (e h).hom
      isIso_diag := fun h ↦ @LevelHom.isIsoDiag_of_isIso _ _ _ _ _ _ _ _ _ _ (e h).isIso_hom
      idIso_comm := fun _ ↦ rfl
      compIso_comm := fun h h' ↦ by
        change _ = LevelHom.hcomp (e h).hom (e h').hom ≫
          LevelHom.hcomp (e h).inv (e h').inv ≫ (x.compIso h h').hom ≫ (e (h.trans h')).hom
        rw [← Category.assoc (LevelHom.hcomp _ _), LevelHom.hcomp_comp, Iso.hom_inv_id,
          Iso.hom_inv_id, LevelHom.hcomp_id, Category.id_comp]
        rfl }
    fun h ↦ (e h).isIso_hom

/-- Strings are equal when an icon between them is made of the identities. -/
theorem eq_of_app {x y : LevelString V} (w : ∀ {β γ : R} (h : β ≤ γ), x.map h = y.map h)
    (η : x ⟶ y) (hη : ∀ {β γ : R} (h : β ≤ γ), η.app h = eqToHom (w h)) : x = y := by
  obtain ⟨xm, xi, xc, _, _, _⟩ := x
  obtain ⟨ym, yi, yc, _, _, _⟩ := y
  have : @xm = @ym := funext fun β ↦ funext fun γ ↦ funext fun h ↦ w h
  subst this
  have hi : xi = yi := funext fun β ↦ Iso.ext <| by
    have := η.idIso_comm β
    rwa [hη, eqToHom_refl, Category.comp_id] at this
  have hc : @xc = @yc := by
    funext β γ δ h h'
    refine Iso.ext ?_
    have := η.compIso_comm h h'
    rwa [hη, hη, hη, eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id,
      LevelHom.hcomp_id, Category.id_comp] at this
  subst hi
  subst hc
  rfl

end LevelString

end BraidedDualizability.TensModel

end

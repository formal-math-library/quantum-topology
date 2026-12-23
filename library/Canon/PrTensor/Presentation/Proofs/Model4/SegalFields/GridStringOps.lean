import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridString

/-!
# Operations on strings of morphisms of grids

A morphism of strings is an isomorphism when its icons are, and over a point every morphism of
strings is one. A string can be transported along isomorphisms of its edges.

## Main definitions

* `BraidedDualizability.BrTensModel.GridString.isoMk`: isomorphisms of strings from the edges.
* `BraidedDualizability.BrTensModel.GridString.transport`: transport along isomorphisms of edges.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {R : Type}
  [Preorder R]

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

namespace GridString

variable {V : R → GridData k m P Q}

/-- The icon of a morphism of strings at an edge from a point to itself is forced. -/
theorem app_refl {x y : GridString V} (η : x ⟶ y) (β : R) :
    η.app (le_refl β) = (x.idIso β).inv ≫ (y.idIso β).hom := by
  rw [← η.idIso_comm β, Iso.inv_hom_id_assoc]

/-- Over a point there is at most one morphism of strings. -/
theorem subsingleton_hom [Subsingleton R] (x y : GridString V) : Subsingleton (x ⟶ y) :=
  ⟨fun η θ ↦ hom_ext fun {β γ} h ↦ by
    obtain rfl := Subsingleton.elim β γ
    exact (app_refl η β).trans (app_refl θ β).symm⟩

/-- A morphism of strings whose components are isomorphisms is an isomorphism. -/
def isoMk {x y : GridString V} (η : x ⟶ y) (e : ∀ {β γ : R} (h : β ≤ γ), IsIso (η.app h)) :
    x ≅ y where
  hom := η
  inv :=
    { app := fun h ↦ have := e h; inv (η.app h)
      isIso_diag := fun h ↦ have := e h; GridHom.isIsoDiag_of_isIso _
      idIso_comm := fun β ↦ by
        have := e (le_refl β)
        rw [← η.idIso_comm β, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      compIso_comm := fun h h' ↦ by
        have := e h
        have := e h'
        have := e (h.trans h')
        rw [← cancel_mono (η.app (h.trans h')), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          Category.assoc, η.compIso_comm h h', ← Category.assoc, GridHom.hcomp_comp,
          IsIso.inv_hom_id, IsIso.inv_hom_id, GridHom.hcomp_id, Category.id_comp] }
  hom_inv_id := hom_ext fun h ↦ have := e h; IsIso.hom_inv_id (η.app h)
  inv_hom_id := hom_ext fun h ↦ have := e h; IsIso.inv_hom_id (η.app h)

/-- Over a point every morphism of strings is invertible. -/
theorem isIso_hom [Subsingleton R] {x y : GridString V} (η : x ⟶ y) : IsIso η :=
  (isoMk η fun {β γ} h ↦ by
    obtain rfl := Subsingleton.elim β γ
    rw [show η.app h = η.app (le_refl β) from rfl, app_refl η β]
    infer_instance).isIso_hom

/-- The isomorphism of functors on cells of an isomorphism of morphisms of grids. -/
def cellIso {L L' : GridData k m P Q} {F G : GridHom L L'} (e : F ≅ G) (S : Fin m → Bool)
    {p q : Q} (g : p ≤ q)
    {i j : P} (h : i ≤ j) : F.box S g h ≅ G.box S g h where
  hom := ((e.hom.app S).app _ _ g).app i j h
  inv := ((e.inv.app S).app _ _ g).app i j h
  hom_inv_id := congrArg (fun q : GridHom.Icon F F ↦ ((q.app S).app _ _ g).app i j h) e.hom_inv_id
  inv_hom_id := congrArg (fun q : GridHom.Icon G G ↦ ((q.app S).app _ _ g).app i j h) e.inv_hom_id

/-- A string transported along isomorphisms of its edges. -/
def transport (x : GridString V) (M : ∀ {β γ : R}, β ≤ γ → GridHom (V β) (V γ))
    (e : ∀ {β γ : R} (h : β ≤ γ), x.map h ≅ M h) : GridString V where
  map := M
  idIso β := x.idIso β ≪≫ e (le_refl β)
  compIso h h' := GridHom.hcompIso (e h).symm (e h').symm ≪≫ x.compIso h h' ≪≫ e (h.trans h')
  assoc {_ _ _ _} h h' h'' S {p q} g {i j} a X :=
    transport_assoc _ _ _ _ _ _ (((GridHom.Icon.app (x.compIso h' h'').hom S).app p q g).app i j a)
      (cellIso (e h') S g a) (cellIso (e h'') S g a) (cellIso (e (h'.trans h'')) S g a)
      ((cellIso (e h) S g a).app X) _ ((cellIso (e (h.trans h')) S g a).app X) _ _ _
      (x.assoc h h' h'' S g a X)
  id_comp {β _} h S {_ _} g {_ _} a X :=
    transport_id_comp _ _ (cellIso (e h) S g a) _ ((cellIso (e (le_refl β)) S g a).app X) _
      (x.id_comp h S g a X)
  comp_id {_ γ} h S {p q} g {i j} a X :=
    transport_comp_id _ _ (cellIso (e (le_refl γ)) S g a)
      (((GridHom.Icon.app (x.idIso γ).hom S).app p q g).app i j a) ((cellIso (e h) S g a).app X) _
      (x.comp_id h S g a X)

/-- A string is isomorphic to its transports. -/
def transportIso (x : GridString V) (M : ∀ {β γ : R}, β ≤ γ → GridHom (V β) (V γ))
    (e : ∀ {β γ : R} (h : β ≤ γ), x.map h ≅ M h) : x ≅ x.transport M e :=
  isoMk
    { app := fun h ↦ (e h).hom
      isIso_diag := fun h ↦ @GridHom.isIsoDiag_of_isIso _ _ _ _ _ _ _ _ _ _ _ _ (e h).isIso_hom
      idIso_comm := fun _ ↦ rfl
      compIso_comm := fun h h' ↦ by
        change _ = GridHom.hcomp (e h).hom (e h').hom ≫
          GridHom.hcomp (e h).inv (e h').inv ≫ (x.compIso h h').hom ≫ (e (h.trans h')).hom
        rw [← Category.assoc (GridHom.hcomp _ _), GridHom.hcomp_comp, Iso.hom_inv_id,
          Iso.hom_inv_id, GridHom.hcomp_id, Category.id_comp]
        rfl }
    fun h ↦ (e h).isIso_hom

/-- Strings are equal when an icon between them is made of the identities. -/
theorem eq_of_app {x y : GridString V} (w : ∀ {β γ : R} (h : β ≤ γ), x.map h = y.map h)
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
      GridHom.hcomp_id, Category.id_comp] at this
  subst hi
  subst hc
  rfl

end GridString

end BraidedDualizability.BrTensModel

end

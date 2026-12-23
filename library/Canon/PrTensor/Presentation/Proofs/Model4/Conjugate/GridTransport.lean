import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.LiftBoxes
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom
import Canon.PrTensor.Presentation.Proofs.Model.LevelHomTransport

/-!
# Transport of morphisms of grids along natural isomorphisms

A family of natural isomorphisms out of the functors of a morphism of grids transports the whole
structure and gives an isomorphic morphism; an icon with identity components shows that two
morphisms are equal. Isomorphisms of the restrictions to families of boxes that agree on overlaps
lift to the morphism with exact restrictions.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom.transport`: a morphism with replaced functors.

## Main results

* `BraidedDualizability.BrTensModel.GridHom.exists_lift_boxes`: isomorphisms on families of boxes
  lift.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridHom

section

variable {L L' : GridData k m P Q} (F : GridHom L L')
  (G : ∀ S p q (g : p ≤ q) i j (h : i ≤ j),
    (L.plane S).Cell i j h p q g ⥤ (L'.plane S).Cell i j h p q g)
  (e : ∀ S p q g i j h, ((F.hom S).row p q g).app i j h ≅ G S p q g i j h)

/-- The row of a transported morphism of grids. -/
abbrev transportLevel (p q : Q) (g : p ≤ q) : LevelHom (L.level p q g) (L'.level p q g) :=
  (F.row p q g).transportFunctors (fun S ↦ G S p q g) fun S ↦ e S p q g

/-- The column of a transported morphism of grids. -/
abbrev transportColLevel (i j : P) (h : i ≤ j) :
    LevelHom (L.colLevel i j h) (L'.colLevel i j h) :=
  (F.col i j h).transportFunctors (fun S p q g ↦ G S p q g i j h)
    fun S p q g ↦ e S p q g i j h

/-- A morphism of grids transported along isomorphisms of its functors. -/
def transport : GridHom L L' where
  hom S := (F.hom S).transport (G S) (e S)
  ν {_ _ _} s {p q} g {_ _} h X Y := (F.transportLevel G e p q g).ν s h X Y
  oneIso {_} hS {p q} g {_ _} h := (F.transportLevel G e p q g).oneIso hS h
  ν_naturality {_ _ _} s {p q} g {_ _} h := (F.transportLevel G e p q g).ν_naturality s h
  ν_comp {_ _ _} s {p q} g {_ _ _} h h' := (F.transportLevel G e p q g).ν_comp s h h'
  ν_unit {_ _ _} s {p q} g := (F.transportLevel G e p q g).ν_unit s
  ν_vcomp {_ _ _} s {_ _ _} g g' {i j} h := (F.transportColLevel G e i j h).ν_comp s g g'
  ν_vunit {_ _ _} s p {i j} h := (F.transportColLevel G e i j h).ν_unit s p
  oneIso_comp {_} hS {p q} g {_ _ _} h h' := (F.transportLevel G e p q g).oneIso_comp hS h h'
  oneIso_unit {_} hS {p q} g := (F.transportLevel G e p q g).oneIso_unit hS
  oneIso_vcomp {_} hS {_ _ _} g g' {i j} h := (F.transportColLevel G e i j h).oneIso_comp hS g g'
  oneIso_vunit {_} hS p {i j} h := (F.transportColLevel G e i j h).oneIso_unit hS p
  ν_α {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {p q} g {_ _} h := (F.transportLevel G e p q g).ν_α h₁ h₂ h₃ h₄ h
  ν_σ {_ _ _} h₁ h₂ {p q} g {_ _} h := (F.transportLevel G e p q g).ν_σ h₁ h₂ h
  ν_υ {_ _} hE h₁ {p q} g {_ _} h := (F.transportLevel G e p q g).ν_υ hE h₁ h

/-- The icon from a morphism of grids to its transport. -/
def transportIcon : F ⟶ F.transport G e where
  app S := ((F.hom S).transportIso (G S) (e S)).hom
  ν_comm {_ _ _} s {p q} g {_ _} h X Y :=
    ((F.row p q g).transportFunctorsIso (fun S ↦ G S p q g) fun S ↦ e S p q g).hom.ν_comm s h X Y
  oneIso_comm {_} hS {p q} g {_ _} h :=
    ((F.row p q g).transportFunctorsIso (fun S ↦ G S p q g)
      fun S ↦ e S p q g).hom.oneIso_comm hS h

/-- A morphism of grids is isomorphic to its transports. -/
def transportIso : F ≅ F.transport G e :=
  isoMk (F.transportIcon G e) fun S ↦ ((F.hom S).transportIso (G S) (e S)).isIso_hom

/-- Morphisms of grids compared by an icon with identity components are equal. -/
theorem eq_of_icon {F F' : GridHom L L'}
    (w : ∀ S p q g i j h,
      ((F.hom S).row p q g).app i j h = ((F'.hom S).row p q g).app i j h) (η : F ⟶ F')
    (hη : ∀ S p q g i j h, ((η.app S).app p q g).app i j h = eqToHom (w S p q g i j h)) :
    F = F' := by
  have hh : F.hom = F'.hom :=
    funext fun S ↦ PlaneHom.eq_of_icon _ (w S) (η.app S) (hη S)
  obtain ⟨Fh, Fν, Fo⟩ := F
  obtain ⟨Gh, Gν, Go⟩ := F'
  cases hh
  have e₁ : @Fν = @Gν := by
    funext T U W s p q g i j h X Y
    refine Iso.ext ?_
    have := η.ν_comm s g h X Y
    simpa [hη, TensModel.bimap, PlaneHom.Icon.cellApp] using this
  have e₂ : @Fo = @Go := by
    funext S hS p q g i j h
    refine Iso.ext ?_
    have := η.oneIso_comm hS g h
    simpa [hη, PlaneHom.Icon.cellApp] using this
  cases e₁
  cases e₂
  rfl

end

/-- The components at one colour of an isomorphism of morphisms of grids. -/
def colourIso {L L' : GridData k m P Q} {F F' : GridHom L L'} (η : F ≅ F')
    (S : Fin m → Bool) : F.hom S ≅ F'.hom S where
  hom := η.hom.app S
  inv := η.inv.app S
  hom_inv_id := congrArg (fun t : F ⟶ F ↦ t.app S) η.hom_inv_id
  inv_hom_id := congrArg (fun t : F' ⟶ F' ↦ t.app S) η.inv_hom_id

variable {ι : Type} {P' Q' : ι → Type} [∀ t, Preorder (P' t)] [∀ t, Preorder (Q' t)]
  {L L' : GridData k m P Q} (F : GridHom L L') (f : ∀ t, P' t →o P) (e : ∀ t, Q' t →o Q)
  (G : ∀ t, GridHom (L.pullback (ColourMap.id m) (f t) (e t))
    (L'.pullback (ColourMap.id m) (f t) (e t)))
  (φ : ∀ t, F.pullback (ColourMap.id m) (f t) (e t) ≅ G t)

/-- Isomorphisms of restrictions of a morphism of grids to families of boxes agree on overlaps. -/
def AgreeOnBoxes : Prop :=
  ∀ S, (F.hom S).AgreeOnBoxes f e (fun t ↦ (G t).hom S) fun t ↦ colourIso (φ t) S

/-- Isomorphisms of restrictions to families of boxes agreeing on overlaps lift to the
morphism. -/
theorem exists_lift_boxes (hφ : F.AgreeOnBoxes f e G φ) :
    ∃ (F' : GridHom L L') (v : F ≅ F'), ∀ t, F'.pullback (ColourMap.id m) (f t) (e t) = G t ∧
      HEq ((pullbackFunctor (ColourMap.id m) (f t) (e t)).map v.hom) (φ t).hom := by
  choose A v hv using fun S ↦ PlaneHom.exists_box_choice (F.hom S) f e (fun t ↦ (G t).hom S)
    (fun t ↦ colourIso (φ t) S) (hφ S)
  refine ⟨F.transport A v, F.transportIso A v, fun t ↦ ?_⟩
  have hb : ∀ S p q (g : p ≤ q) i j (h : i ≤ j),
      PlaneHom.boxIso (colourIso ((pullbackFunctor (ColourMap.id m) (f t) (e t)).mapIso
        (F.transportIso A v)) S) g h =
        v S (e t p) (e t q) ((e t).monotone g) (f t i) (f t j) ((f t).monotone h) :=
    fun S p q g i j h ↦ Iso.ext rfl
  have w : ∀ S p q (g : p ≤ q) i j (h : i ≤ j),
      ((((F.transport A v).pullback (ColourMap.id m) (f t) (e t)).hom S).row p q g).app i j h =
        (((G t).hom S).row p q g).app i j h :=
    fun S p q g i j h ↦ eq_of_heq (hv S _ _ _ _ _ _ t i j h p q g rfl rfl rfl rfl).1
  have hw : (F.transport A v).pullback (ColourMap.id m) (f t) (e t) = G t :=
    eq_of_icon w ((pullbackFunctor (ColourMap.id m) (f t) (e t)).map (F.transportIso A v).inv ≫
        (φ t).hom)
      fun S p q g i j h ↦ PlaneHom.inv_comp_eq_eqToHom (w S p q g i j h)
        (p := PlaneHom.boxIso (colourIso ((pullbackFunctor (ColourMap.id m) (f t) (e t)).mapIso
          (F.transportIso A v)) S) g h)
        (r := PlaneHom.boxIso (colourIso (φ t) S) g h)
        ((heq_of_eq (hb S p q g i j h)).trans (hv S _ _ ((e t).monotone g) _ _
          ((f t).monotone h) t i j h p q g rfl rfl rfl rfl).2)
  refine ⟨hw, ?_⟩
  have key : ∀ (H : GridHom (L.pullback (ColourMap.id m) (f t) (e t))
      (L'.pullback (ColourMap.id m) (f t) (e t)))
      (ψ : F.pullback (ColourMap.id m) (f t) (e t) ⟶ H), H = G t →
      (∀ S p q (g : p ≤ q) i j (h : i ≤ j),
        HEq (((ψ.app S).app p q g).app i j h) ((((φ t).hom.app S).app p q g).app i j h)) →
      HEq ψ (φ t).hom := by
    rintro H ψ rfl hψ
    exact heq_of_eq (hom_ext fun S ↦ PlaneHom.hom_ext fun p q g ↦
      CollageHom.hom_ext fun i j h ↦ eq_of_heq (hψ S p q g i j h))
  exact key _ _ hw fun S p q g i j h ↦ PlaneHom.heq_hom (w S p q g i j h)
    (p := PlaneHom.boxIso (colourIso ((pullbackFunctor (ColourMap.id m) (f t) (e t)).mapIso
      (F.transportIso A v)) S) g h)
    (r := PlaneHom.boxIso (colourIso (φ t) S) g h)
    ((heq_of_eq (hb S p q g i j h)).trans (hv S _ _ ((e t).monotone g) _ _
      ((f t).monotone h) t i j h p q g rfl rfl rfl rfl).2)

end GridHom

end BraidedDualizability.BrTensModel

end

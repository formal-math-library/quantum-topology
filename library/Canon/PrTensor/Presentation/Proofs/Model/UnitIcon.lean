import Canon.PrTensor.Presentation.Proofs.Model.LevelHom
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Icons over the empty colour

A unit cell that generates freely is a base of its category: natural families between cocontinuous
linear functors out of it are known at that cell. So an icon between two morphisms of level
diagrams is forced over an empty colour, where it exists, and it then commutes with the
comparisons of products having an empty factor.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}

/-- Natural families out of the category of a unit cell which agree at the cell are equal. -/
theorem LevelData.IsUnitCollage.app_eq (hL : L.IsUnitCollage) {S : Fin m → Bool}
    (hS : IsColourEmpty S) {i j : P} (h : i ≤ j)
    {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
    [IsLocallyPresentable.{u} A] {G G' : (L.collage S).Cell i j h ⥤ A}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (f g : ∀ X, G.obj X ⟶ G'.obj X)
    (hf : ∀ {X Y} (v : X ⟶ Y), G.map v ≫ f Y = f X ≫ G'.map v)
    (hg : ∀ {X Y} (v : X ⟶ Y), G.map v ≫ g Y = g X ≫ G'.map v)
    (w : f ((L.one hS).cell i j h) = g ((L.one hS).cell i j h))
    (X : (L.collage S).Cell i j h) : f X = g X :=
  congr_app (((hL hS i j h).app_bijective A G G' hG hG').1
    (a₁ := ⟨f, fun _ _ v ↦ hf v⟩) (a₂ := ⟨g, fun _ _ v ↦ hg v⟩) w) X

/-- A morphism at a unit cell extends to cocontinuous linear functors out of its category. -/
theorem LevelData.IsUnitCollage.exists_natTrans (hL : L.IsUnitCollage) {S : Fin m → Bool}
    (hS : IsColourEmpty S) {i j : P} (h : i ≤ j)
    {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
    [IsLocallyPresentable.{u} A] {G G' : (L.collage S).Cell i j h ⥤ A}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (f : G.obj ((L.one hS).cell i j h) ⟶ G'.obj ((L.one hS).cell i j h)) :
    ∃ η : G ⟶ G', η.app ((L.one hS).cell i j h) = f := by
  exact ((hL hS i j h).app_bijective A G G' hG hG').2 f

/-- An isomorphism at a unit cell extends to cocontinuous linear functors out of its category. -/
theorem LevelData.IsUnitCollage.exists_natIso (hL : L.IsUnitCollage) {S : Fin m → Bool}
    (hS : IsColourEmpty S) {i j : P} (h : i ≤ j)
    {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
    [IsLocallyPresentable.{u} A] {G G' : (L.collage S).Cell i j h ⥤ A}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (f : G.obj ((L.one hS).cell i j h) ≅ G'.obj ((L.one hS).cell i j h)) :
    ∃ η : G ≅ G', η.hom.app ((L.one hS).cell i j h) = f.hom := by
  obtain ⟨η, hη⟩ := hL.exists_natTrans hS h hG hG' f.hom
  obtain ⟨θ, hθ⟩ := hL.exists_natTrans hS h hG' hG f.inv
  exact ⟨⟨η, θ, ((hL hS i j h).app_bijective A G G hG hG).1 (by simp [hη, hθ]),
    ((hL hS i j h).app_bijective A G' G' hG' hG').1 (by simp [hη, hθ])⟩, hη⟩

namespace LevelHom

variable {F G : LevelHom L L'}

/-- Icons over an empty colour of a unit collage are equal once they agree at the cells. -/
theorem app_ext_of_isUnitCollage (hL : L.IsUnitCollage) {S : Fin m → Bool} (hS : IsColourEmpty S)
    {α β : F.hom S ⟶ G.hom S}
    (h : ∀ i j e, (α.app i j e).app ((L.one hS).cell i j e) =
      (β.app i j e).app ((L.one hS).cell i j e)) : α = β :=
  CollageHom.hom_ext fun i j e ↦ NatTrans.ext <| funext fun X ↦
    hL.app_eq hS e ((F.hom S).cocontinuous i j e) ((G.hom S).cocontinuous i j e)
      (α.app i j e).app (β.app i j e).app (fun v ↦ (α.app i j e).naturality v)
      (fun v ↦ (β.app i j e).naturality v) (h i j e) X

/-- Some icon over an empty colour of a unit collage commutes with the comparisons of units. -/
theorem exists_unit_icon (hL : L.IsUnitCollage) {S : Fin m → Bool} (hS : IsColourEmpty S)
    (F G : LevelHom L L') : ∃ η : F.hom S ⟶ G.hom S, ∀ (i j : P) (h : i ≤ j),
      (F.oneIso hS h).hom ≫ (η.app i j h).app ((L.one hS).cell i j h) = (G.oneIso hS h).hom := by
  choose η hη using fun (i j : P) (h : i ≤ j) ↦ hL.exists_natTrans hS h
    ((F.hom S).cocontinuous i j h) ((G.hom S).cocontinuous i j h)
    ((F.oneIso hS h).inv ≫ (G.oneIso hS h).hom)
  have hone : ∀ (i j : P) (h : i ≤ j),
      (F.oneIso hS h).hom ≫ (η i j h).app ((L.one hS).cell i j h) = (G.oneIso hS h).hom :=
    fun i j h ↦ by rw [hη, Iso.hom_inv_id_assoc]
  refine ⟨{ app := η, μ_comm := fun {i j l} h h' X Y ↦ ?_, ε_comm := fun i ↦ ?_ }, hone⟩
  · refine hL.app_eq hS h
      (((F.hom S).cocontinuous i j h).comp
        ((L'.collage S).cocontinuous_right h h' (((F.hom S).app j l h').obj Y)))
      (((L.collage S).cocontinuous_right h h' Y).comp ((G.hom S).cocontinuous i l _))
      (fun X ↦ ((F.hom S).μ h h' X Y).hom ≫ (η i l (h.trans h')).app ((L.collage S).mul h h' X Y))
      (fun X ↦ (L'.collage S).mulRight h h' ((η i j h).app X) _ ≫
        (L'.collage S).mulLeft h h' _ ((η j l h').app Y) ≫ ((G.hom S).μ h h' X Y).hom)
      (fun {X X₁} f ↦ ?_) (fun {X X₁} f ↦ ?_) ?_ X
    · change (L'.collage S).mulRight h h' (((F.hom S).app i j h).map f) _ ≫ _ =
        _ ≫ ((G.hom S).app i l _).map ((L.collage S).mulRight h h' f Y)
      rw [reassoc_of% (F.hom S).μ_naturality_left h h' f Y, NatTrans.naturality, Category.assoc]
    · change (L'.collage S).mulRight h h' (((F.hom S).app i j h).map f) _ ≫ _ =
        _ ≫ ((G.hom S).app i l _).map ((L.collage S).mulRight h h' f Y)
      rw [← (L'.collage S).mulRight_comp_assoc, NatTrans.naturality,
        (L'.collage S).mulRight_comp_assoc, ← reassoc_of% (L'.collage S).exchange h h',
        (G.hom S).μ_naturality_left]
      simp only [Category.assoc]
    refine hL.app_eq hS h'
      (((F.hom S).cocontinuous j l h').comp ((L'.collage S).cocontinuous_left h h' _))
      (((L.collage S).cocontinuous_left h h' _).comp ((G.hom S).cocontinuous i l _))
      (fun Y ↦ ((F.hom S).μ h h' _ Y).hom ≫
        (η i l (h.trans h')).app ((L.collage S).mul h h' ((L.one hS).cell i j h) Y))
      (fun Y ↦ (L'.collage S).mulRight h h' ((η i j h).app ((L.one hS).cell i j h)) _ ≫
        (L'.collage S).mulLeft h h' _ ((η j l h').app Y) ≫ ((G.hom S).μ h h' _ Y).hom)
      (fun {Y Y₁} f ↦ ?_) (fun {Y Y₁} f ↦ ?_) ?_ Y
    · change (L'.collage S).mulLeft h h' _ (((F.hom S).app j l h').map f) ≫ _ =
        _ ≫ ((G.hom S).app i l _).map ((L.collage S).mulLeft h h' _ f)
      rw [reassoc_of% (F.hom S).μ_naturality_right h h' _ f, NatTrans.naturality, Category.assoc]
    · change (L'.collage S).mulLeft h h' _ (((F.hom S).app j l h').map f) ≫ _ =
        _ ≫ ((G.hom S).app i l _).map ((L.collage S).mulLeft h h' _ f)
      rw [← reassoc_of% (L'.collage S).exchange h h', ← (L'.collage S).mulLeft_comp_assoc,
        NatTrans.naturality, (L'.collage S).mulLeft_comp_assoc,
        reassoc_of% (L'.collage S).exchange h h', reassoc_of% (L'.collage S).exchange h h',
        (G.hom S).μ_naturality_right]
      simp only [Category.assoc]
    have hmul : IsIso ((L'.collage S).mulHom h h' (F.oneIso hS h).hom (F.oneIso hS h').hom) :=
      ⟨(L'.collage S).mulHom h h' (F.oneIso hS h).inv (F.oneIso hS h').inv,
        by rw [(L'.collage S).mulHom_comp]; simp, by rw [(L'.collage S).mulHom_comp]; simp⟩
    have eF := F.oneIso_comp hS h h'
    have eG := G.oneIso_comp hS h h'
    rw [← cancel_epi ((L'.collage S).mulHom h h' (F.oneIso hS h).hom (F.oneIso hS h').hom),
      ← Category.assoc ((L'.collage S).mulRight h h' _ _), ← Collage.mulHom,
      (L'.collage S).mulHom_comp_assoc, hone, hone,
      ← cancel_mono (((G.hom S).app i l (h.trans h')).map ((L.one hS).compIso h h').hom)]
    simp only [Category.assoc, ← NatTrans.naturality, ← reassoc_of% eF, hone, eG]
  · have eF := F.oneIso_unit hS i
    have eG := G.oneIso_unit hS i
    rw [← cancel_mono (((G.hom S).app i i le_rfl).map ((L.one hS).unitIso i).hom), Category.assoc,
      ← NatTrans.naturality, ← reassoc_of% eF, hone, eG]

variable (η : ∀ T : Fin m → Bool, F.hom T ⟶ G.hom T)

/-- Components over an empty colour that commute with the comparisons of units commute with the
comparisons of products from the left. -/
theorem ν_comm_of_isColourEmpty_left (hL : L.IsUnitCollage) {E S : Fin m → Bool}
    (hE : IsColourEmpty E) (s : IsColourSum E S S) {i j : P} (h : i ≤ j)
    (hη : (F.oneIso hE h).hom ≫ ((η E).app i j h).app ((L.one hE).cell i j h) =
      (G.oneIso hE h).hom)
    (X : (L.collage E).Cell i j h) (Y : (L.collage S).Cell i j h) :
    (F.ν s h X Y).hom ≫ ((η S).app i j h).app (L.times s h X Y) =
      (L'.prod s).map h (((η E).app i j h).app X) (((η S).app i j h).app Y) ≫
        (G.ν s h X Y).hom := by
  refine hL.app_eq hE h
    (((F.hom E).cocontinuous i j h).comp
      ((L'.prod s).cocontinuous_right i j h (((F.hom S).app i j h).obj Y)))
    (((L.prod s).cocontinuous_right i j h Y).comp ((G.hom S).cocontinuous i j h))
    (fun X ↦ (F.ν s h X Y).hom ≫ ((η S).app i j h).app (L.times s h X Y))
    (fun X ↦ (L'.prod s).map h (((η E).app i j h).app X) (((η S).app i j h).app Y) ≫
      (G.ν s h X Y).hom)
    (fun {X X₁} f ↦ ?_) (fun {X X₁} f ↦ ?_) ?_ X
  · change (((L'.prod s).functor i j h).map _).app _ ≫ _ =
      _ ≫ ((G.hom S).app i j h).map ((((L.prod s).functor i j h).map f).app Y)
    simp only [CollageProduct.map_app]
    rw [← CategoryTheory.Functor.map_id ((F.hom S).app i j h), reassoc_of% F.ν_naturality s h f,
      NatTrans.naturality, Category.assoc]
  · change (((L'.prod s).functor i j h).map _).app _ ≫ _ =
      _ ≫ ((G.hom S).app i j h).map ((((L.prod s).functor i j h).map f).app Y)
    simp only [CollageProduct.map_app, Category.assoc]
    rw [← G.ν_naturality s h f (𝟙 Y), CollageProduct.map_comp_assoc,
      CollageProduct.map_comp_assoc, NatTrans.naturality, Category.id_comp,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hmap : IsIso ((L'.prod s).map h (F.oneIso hE h).hom (𝟙 (((F.hom S).app i j h).obj Y))) :=
    ⟨(L'.prod s).map h (F.oneIso hE h).inv (𝟙 _), by rw [(L'.prod s).map_comp]; simp,
      by rw [(L'.prod s).map_comp]; simp⟩
  rw [← cancel_epi ((L'.prod s).map h (F.oneIso hE h).hom (𝟙 (((F.hom S).app i j h).obj Y))),
    ← cancel_mono (((G.hom S).app i j h).map (L.υ hE s h Y).hom)]
  simp only [Category.assoc, ← NatTrans.naturality]
  rw [reassoc_of% (F.ν_υ hE s h Y), (L'.prod s).map_comp_assoc, hη, Category.id_comp]
  have e : (L'.prod s).map h (G.oneIso hE h).hom (((η S).app i j h).app Y) =
      (L'.prod s).map h (𝟙 _) (((η S).app i j h).app Y) ≫
        (L'.prod s).map h (G.oneIso hE h).hom (𝟙 _) := by
    rw [(L'.prod s).map_comp, Category.id_comp, Category.comp_id]
  rw [e, Category.assoc, G.ν_υ hE s h Y, L'.υ_naturality hE s h]

/-- Components over an empty colour that commute with the comparisons of units commute with the
comparisons of products from the right. -/
theorem ν_comm_of_isColourEmpty_right (hL : L.IsUnitCollage) {E S : Fin m → Bool}
    (hE : IsColourEmpty E) (s : IsColourSum S E S) {i j : P} (h : i ≤ j)
    (hη : (F.oneIso hE h).hom ≫ ((η E).app i j h).app ((L.one hE).cell i j h) =
      (G.oneIso hE h).hom)
    (Y : (L.collage S).Cell i j h) (X : (L.collage E).Cell i j h) :
    (F.ν s h Y X).hom ≫ ((η S).app i j h).app (L.times s h Y X) =
      (L'.prod s).map h (((η S).app i j h).app Y) (((η E).app i j h).app X) ≫
        (G.ν s h Y X).hom := by
  rw [← cancel_mono (((G.hom S).app i j h).map (L.σ s s.symm h Y X).hom), Category.assoc,
    ← NatTrans.naturality, reassoc_of% (F.ν_σ s s.symm h Y X),
    ν_comm_of_isColourEmpty_left η hL hE s.symm h hη X Y,
    ← reassoc_of% (L'.σ_naturality s s.symm h (((η S).app i j h).app Y)
      (((η E).app i j h).app X)), Category.assoc, G.ν_σ s s.symm h Y X]

end LevelHom

end BraidedDualizability.TensModel

end

import Canon.PrTensor.Presentation.Proofs.Model.LevelHomInverse

/-!
# Transport of morphisms along natural isomorphisms

A family of natural isomorphisms out of the functors of a morphism, of collages or of level
diagrams, transports the whole structure and produces an isomorphic morphism. An icon with
identity components shows that two morphisms are equal.

## Main definitions

* `BraidedDualizability.TensModel.CollageHom.transport`: a morphism of collages with replaced
  functors.
* `BraidedDualizability.TensModel.LevelHom.transportFunctors`: the same for level diagrams.
-/

universe u

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

namespace CollageHom

variable {B B' : Collage k P} (F : CollageHom B B')
  (G : ∀ i j h, B.Cell i j h ⥤ B'.Cell i j h) (e : ∀ i j h, F.app i j h ≅ G i j h)

/-- A morphism of collages transported along isomorphisms of its functors. -/
def transport : CollageHom B B' where
  app := G
  cocontinuous i j h := by
    obtain ⟨_, _, _⟩ := F.cocontinuous i j h
    exact ⟨Functor.additive_of_iso (e i j h),
      ⟨fun {X Y} f r ↦ by
        rw [← NatIso.naturality_1 (e i j h) (r • f), Functor.map_smul, Linear.smul_comp,
          Linear.comp_smul, NatIso.naturality_1]⟩,
      preservesColimits_of_natIso (e i j h)⟩
  isEquivalence i :=
    have := F.isEquivalence i
    Functor.isEquivalence_of_iso (e i i le_rfl)
  μ h h' X Y :=
    B'.mulIso h h' ((e _ _ h).app X).symm ((e _ _ h').app Y).symm ≪≫ F.μ h h' X Y ≪≫
      (e _ _ (h.trans h')).app _
  ε i := F.ε i ≪≫ (e i i le_rfl).app _
  μ_naturality_left {i j l} h h' {X X'} f Y := by
    simp only [Iso.trans_hom, Iso.app_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.app_inv,
      ← Collage.mulHom_id_right]
    rw [Collage.mulHom_comp_assoc, (e i j h).inv.naturality f, Category.id_comp,
      ← Category.comp_id ((e j l h').inv.app Y), ← (F.app j l h').map_id,
      ← Collage.mulHom_comp_assoc, reassoc_of% (F.μ_naturality h h' f (𝟙 Y)),
      (e i l (h.trans h')).hom.naturality]
    simp
  μ_naturality_right {i j l} h h' X {Y Y'} g := by
    simp only [Iso.trans_hom, Iso.app_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.app_inv,
      ← Collage.mulHom_id_left]
    rw [Collage.mulHom_comp_assoc, (e j l h').inv.naturality g, Category.id_comp,
      ← Category.comp_id ((e i j h).inv.app X), ← (F.app i j h).map_id,
      ← Collage.mulHom_comp_assoc, reassoc_of% (F.μ_naturality h h' (𝟙 X) g),
      (e i l (h.trans h')).hom.naturality]
    simp
  μ_assoc {i j l p} h h' h'' X Y Z := by
    simp only [Iso.trans_hom, Iso.app_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.app_inv,
      ← Collage.mulHom_id_right, ← Collage.mulHom_id_left, Category.assoc]
    have a := F.μ_assoc h h' h'' X Y Z
    simp only [← Collage.mulHom_id_right, ← Collage.mulHom_id_left] at a
    rw [← (e i p ((h.trans h').trans h'')).hom.naturality, Collage.mulHom_comp_assoc,
      Category.id_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id,
      ← Category.comp_id ((e l p h'').inv.app Z), ← Collage.mulHom_comp_assoc, reassoc_of% a,
      reassoc_of% (B'.assoc_naturality h h' h'' _ _ _), Collage.mulHom_comp_assoc,
      Collage.mulHom_comp_assoc, Category.id_comp, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id, Category.comp_id]
    simp
  μ_lu {i j} h X := by
    simp only [Iso.trans_hom, Iso.app_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.app_inv,
      ← Collage.mulHom_id_right, Category.assoc]
    have a := F.μ_lu h X
    simp only [← Collage.mulHom_id_right, Iso.app_hom] at a
    rw [← (e i j h).hom.naturality, Collage.mulHom_comp_assoc, Category.id_comp, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id, ← Category.id_comp (F.ε i).hom,
      ← Category.comp_id ((e i j h).inv.app X), ← Collage.mulHom_comp_assoc, reassoc_of% a,
      Collage.mulHom_id_left]
    erw [reassoc_of% (B'.lu_naturality h ((e i j h).inv.app X)), Iso.inv_hom_id_app,
      Category.comp_id]
    rfl
  μ_ru {i j} h X := by
    simp only [Iso.trans_hom, Iso.app_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.app_inv,
      ← Collage.mulHom_id_left, Category.assoc]
    have a := F.μ_ru h X
    simp only [← Collage.mulHom_id_left, Iso.app_hom] at a
    rw [← (e i j h).hom.naturality, Collage.mulHom_comp_assoc, Category.id_comp, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id, ← Category.id_comp (F.ε j).hom,
      ← Category.comp_id ((e i j h).inv.app X), ← Collage.mulHom_comp_assoc, reassoc_of% a,
      Collage.mulHom_id_right]
    erw [reassoc_of% (B'.ru_naturality h ((e i j h).inv.app X)), Iso.inv_hom_id_app,
      Category.comp_id]
    rfl

/-- A morphism of collages is isomorphic to its transports. -/
def transportIso : F ≅ F.transport G e :=
  isoMk
    { app := fun i j h ↦ (e i j h).hom
      μ_comm := fun h h' X Y ↦ by
        simp only [transport, Iso.trans_hom, Iso.app_hom, Collage.mulIso_hom, Iso.symm_hom,
          Iso.app_inv]
        rw [← Category.assoc (B'.mulRight _ _ _ _)]
        change _ = B'.mulHom h h' _ _ ≫ _
        rw [Collage.mulHom_comp_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app, Collage.mulHom_id,
          Category.id_comp]
      ε_comm := fun _ ↦ rfl }
    (fun i j h ↦ (e i j h).inv) (fun i j h ↦ (e i j h).hom_inv_id)
    fun i j h ↦ (e i j h).inv_hom_id

/-- Morphisms of collages compared by an icon with identity components are equal. -/
theorem eq_of_icon {F G : CollageHom B B'} (w : ∀ i j h, F.app i j h = G.app i j h) (η : F ⟶ G)
    (hη : ∀ i j h, η.app i j h = eqToHom (w i j h)) : F = G := by
  obtain ⟨Fa, Fr, Fe, Fμ, Fε, _, _, _, _, _⟩ := F
  obtain ⟨Ga, Gr, Ge, Gμ, Gε, _, _, _, _, _⟩ := G
  have : Fa = Ga := funext fun i ↦ funext fun j ↦ funext fun h ↦ w i j h
  subst this
  refine ext_of_comparisons rfl (fun {i j l} h h' X Y ↦ heq_of_eq (Iso.ext ?_))
    fun i ↦ heq_of_eq (Iso.ext ?_)
  · have := η.μ_comm h h' X Y
    simpa [hη, Collage.mulRight, Collage.mulLeft] using this
  · have := η.ε_comm i
    simpa [hη] using this

end CollageHom

namespace LevelHom

variable {L L' : LevelData k m P} (F : LevelHom L L')
  (G : ∀ S i j h, (L.collage S).Cell i j h ⥤ (L'.collage S).Cell i j h)
  (e : ∀ S i j h, (F.hom S).app i j h ≅ G S i j h)

/-- A morphism of level diagrams transported along isomorphisms of its functors. -/
def transportFunctors : LevelHom L L' where
  hom S := (F.hom S).transport (G S) (e S)
  ν {T U W} s {i j} h X Y :=
    (L'.prod s).mapIso h ((e T i j h).app X).symm ((e U i j h).app Y).symm ≪≫ F.ν s h X Y ≪≫
      (e W i j h).app _
  oneIso {S} hS {i j} h := F.oneIso hS h ≪≫ (e S i j h).app _
  ν_naturality {T U W} s {i j} h {X X'} f {Y Y'} g := by
    change (L'.prod s).map h ((G T i j h).map f) ((G U i j h).map g) ≫
        (L'.prod s).map h ((e T i j h).inv.app X') ((e U i j h).inv.app Y') ≫
          (F.ν s h X' Y').hom ≫ (e W i j h).hom.app _ =
      ((L'.prod s).map h ((e T i j h).inv.app X) ((e U i j h).inv.app Y) ≫
        (F.ν s h X Y).hom ≫ (e W i j h).hom.app _) ≫ (G W i j h).map ((L.prod s).map h f g)
    simp only [Category.assoc]
    rw [CollageProduct.map_comp_assoc, (e T i j h).inv.naturality f,
      (e U i j h).inv.naturality g, ← CollageProduct.map_comp_assoc,
      reassoc_of% (F.ν_naturality s h f g), ← (e W i j h).hom.naturality]
  ν_comp {T U W} s {i j l} h h' X Y X' Y' := by
    change ((L'.prod s).interchange h h' _ _ _ _).hom ≫
        (L'.prod s).map (h.trans h')
          ((L'.collage T).mulHom h h' ((e T i j h).inv.app X) ((e T j l h').inv.app X') ≫
            ((F.hom T).μ h h' X X').hom ≫ (e T i l (h.trans h')).hom.app _)
          ((L'.collage U).mulHom h h' ((e U i j h).inv.app Y) ((e U j l h').inv.app Y') ≫
            ((F.hom U).μ h h' Y Y').hom ≫ (e U i l (h.trans h')).hom.app _) ≫
          (L'.prod s).map (h.trans h') ((e T i l (h.trans h')).inv.app _)
              ((e U i l (h.trans h')).inv.app _) ≫
            (F.ν s (h.trans h') _ _).hom ≫ (e W i l (h.trans h')).hom.app _ =
      (L'.collage W).mulHom h h'
          ((L'.prod s).map h ((e T i j h).inv.app X) ((e U i j h).inv.app Y) ≫
            (F.ν s h X Y).hom ≫ (e W i j h).hom.app _)
          ((L'.prod s).map h' ((e T j l h').inv.app X') ((e U j l h').inv.app Y') ≫
            (F.ν s h' X' Y').hom ≫ (e W j l h').hom.app _) ≫
        ((L'.collage W).mulHom h h' ((e W i j h).inv.app _) ((e W j l h').inv.app _) ≫
          ((F.hom W).μ h h' _ _).hom ≫ (e W i l (h.trans h')).hom.app _) ≫
            (G W i l (h.trans h')).map ((L.prod s).interchange h h' X Y X' Y').hom
    simp only [Category.assoc]
    rw [CollageProduct.map_comp_assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app, Category.comp_id, Category.comp_id,
      ← CollageProduct.map_comp_assoc, ← reassoc_of% ((L'.prod s).interchange_naturality h h'
        ((e T i j h).inv.app X) ((e U i j h).inv.app Y) ((e T j l h').inv.app X')
        ((e U j l h').inv.app Y')),
      reassoc_of% (F.ν_comp s h h' X Y X' Y'), Collage.mulHom_comp_assoc,
      Collage.mulHom_comp_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [(e W i l (h.trans h')).hom.naturality]
  ν_unit {T U W} s i := by
    change _ ≫ (L'.prod s).map le_rfl (((F.hom T).ε i).hom ≫ (e T i i le_rfl).hom.app _)
        (((F.hom U).ε i).hom ≫ (e U i i le_rfl).hom.app _) ≫
        (L'.prod s).map le_rfl ((e T i i le_rfl).inv.app _) ((e U i i le_rfl).inv.app _) ≫
          (F.ν s le_rfl _ _).hom ≫ (e W i i le_rfl).hom.app _ =
      (((F.hom W).ε i).hom ≫ (e W i i le_rfl).hom.app _) ≫
        (G W i i le_rfl).map ((L.prod s).unitIso i).hom
    rw [CollageProduct.map_comp_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app,
      Iso.hom_inv_id_app, Category.comp_id, Category.comp_id, reassoc_of% (F.ν_unit s i),
      Category.assoc, (e W i i le_rfl).hom.naturality]
  oneIso_comp {S} hS {i j l} h h' := by
    change _ ≫ (F.oneIso hS (h.trans h')).hom ≫ (e S i l (h.trans h')).hom.app _ =
      (L'.collage S).mulHom h h'
        ((F.oneIso hS h).hom ≫ (e S i j h).hom.app _)
        ((F.oneIso hS h').hom ≫ (e S j l h').hom.app _) ≫
      ((L'.collage S).mulHom h h' ((e S i j h).inv.app _) ((e S j l h').inv.app _) ≫
        ((F.hom S).μ h h' _ _).hom ≫ (e S i l (h.trans h')).hom.app _) ≫
          (G S i l (h.trans h')).map ((L.one hS).compIso h h').hom
    simp only [Category.assoc]
    rw [Collage.mulHom_comp_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app,
      Iso.hom_inv_id_app, Category.comp_id, Category.comp_id,
      reassoc_of% (F.oneIso_comp hS h h'), (e S i l (h.trans h')).hom.naturality]
  oneIso_unit {S} hS i := by
    change _ ≫ (F.oneIso hS le_rfl).hom ≫ (e S i i le_rfl).hom.app _ =
      (((F.hom S).ε i).hom ≫ (e S i i le_rfl).hom.app _) ≫
        (G S i i le_rfl).map ((L.one hS).unitIso i).hom
    rw [reassoc_of% (F.oneIso_unit hS i), Category.assoc, (e S i i le_rfl).hom.naturality]
  ν_α {T U V TU UV W} h₁ h₂ h₃ h₄ {i j} h X Y Z := by
    change (L'.prod h₂).map h
          ((L'.prod h₁).map h ((e T i j h).inv.app X) ((e U i j h).inv.app Y) ≫
            (F.ν h₁ h X Y).hom ≫ (e TU i j h).hom.app _) (𝟙 ((G V i j h).obj Z)) ≫
        ((L'.prod h₂).map h ((e TU i j h).inv.app _) ((e V i j h).inv.app Z) ≫
          (F.ν h₂ h _ Z).hom ≫ (e W i j h).hom.app _) ≫
          (G W i j h).map (L.α h₁ h₂ h₃ h₄ h X Y Z).hom =
      (L'.α h₁ h₂ h₃ h₄ h _ _ _).hom ≫
        (L'.prod h₄).map h (𝟙 ((G T i j h).obj X))
          ((L'.prod h₃).map h ((e U i j h).inv.app Y) ((e V i j h).inv.app Z) ≫
            (F.ν h₃ h Y Z).hom ≫ (e UV i j h).hom.app _) ≫
        (L'.prod h₄).map h ((e T i j h).inv.app X) ((e UV i j h).inv.app _) ≫
          (F.ν h₄ h X _).hom ≫ (e W i j h).hom.app _
    simp only [Category.assoc]
    rw [← (e W i j h).hom.naturality, CollageProduct.map_comp_assoc,
      CollageProduct.map_comp_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.id_comp, Category.comp_id]
    rw [← Category.comp_id ((e V i j h).inv.app Z), ← CollageProduct.map_comp_assoc,
      reassoc_of% (F.ν_α h₁ h₂ h₃ h₄ h X Y Z), reassoc_of% (L'.α_naturality h₁ h₂ h₃ h₄ h _ _ _),
      CollageProduct.map_comp_assoc, Category.comp_id, Category.comp_id]
  ν_σ {T U W} h₁ h₂ {i j} h X Y := by
    change ((L'.prod h₁).map h ((e T i j h).inv.app X) ((e U i j h).inv.app Y) ≫
          (F.ν h₁ h X Y).hom ≫ (e W i j h).hom.app _) ≫
        (G W i j h).map (L.σ h₁ h₂ h X Y).hom =
      (L'.σ h₁ h₂ h _ _).hom ≫
        (L'.prod h₂).map h ((e U i j h).inv.app Y) ((e T i j h).inv.app X) ≫
          (F.ν h₂ h Y X).hom ≫ (e W i j h).hom.app _
    simp only [Category.assoc]
    rw [← (e W i j h).hom.naturality, reassoc_of% (F.ν_σ h₁ h₂ h X Y),
      reassoc_of% (L'.σ_naturality h₁ h₂ h _ _)]
  ν_υ {E S} hE h₁ {i j} h X := by
    change (L'.prod h₁).map h ((F.oneIso hE h).hom ≫ (e E i j h).hom.app _)
          (𝟙 ((G S i j h).obj X)) ≫
        ((L'.prod h₁).map h ((e E i j h).inv.app _) ((e S i j h).inv.app X) ≫
          (F.ν h₁ h _ X).hom ≫ (e S i j h).hom.app _) ≫
          (G S i j h).map (L.υ hE h₁ h X).hom = (L'.υ hE h₁ h ((G S i j h).obj X)).hom
    simp only [Category.assoc]
    rw [← (e S i j h).hom.naturality, CollageProduct.map_comp_assoc, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id, Category.id_comp,
      ← Category.id_comp (F.oneIso hE h).hom, ← Category.comp_id ((e S i j h).inv.app X),
      ← CollageProduct.map_comp_assoc, reassoc_of% (F.ν_υ hE h₁ h X),
      reassoc_of% (L'.υ_naturality hE h₁ h _), Iso.inv_hom_id_app, Category.comp_id]

/-- A morphism of level diagrams is isomorphic to its transports. -/
def transportFunctorsIso : F ≅ F.transportFunctors G e :=
  isoMk
    { app := fun S ↦ ((F.hom S).transportIso (G S) (e S)).hom
      ν_comm := fun {T U W} s {i j} h X Y ↦ by
        change _ ≫ (e W i j h).hom.app _ = (L'.prod s).map h _ _ ≫
          (L'.prod s).map h ((e T i j h).inv.app X) ((e U i j h).inv.app Y) ≫ _ ≫ _
        erw [CollageProduct.map_comp_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
          CollageProduct.map_id, Category.id_comp]
        rfl
      oneIso_comm := fun {S} hS {i j} h ↦ rfl }
    fun S ↦ ((F.hom S).transportIso (G S) (e S)).isIso_hom

omit G e in
/-- Morphisms of level diagrams compared by an icon with identity components are equal. -/
theorem eq_of_icon {F F' : LevelHom L L'}
    (w : ∀ S i j h, (F.hom S).app i j h = (F'.hom S).app i j h) (η : F ⟶ F')
    (hη : ∀ S i j h, (η.app S).app i j h = eqToHom (w S i j h)) : F = F' := by
  have hh : F.hom = F'.hom :=
    funext fun S ↦ CollageHom.eq_of_icon (w S) (η.app S) (hη S)
  obtain ⟨Fh, Fν, Fo, _, _, _, _, _, _, _, _⟩ := F
  obtain ⟨Gh, Gν, Go, _, _, _, _, _, _, _, _⟩ := F'
  cases hh
  have e₁ : @Fν = @Gν := by
    funext T U W s i j h X Y
    refine Iso.ext ?_
    have := η.ν_comm s h X Y
    simpa [hη] using this
  have e₂ : @Fo = @Go := by
    funext S hS i j h
    refine Iso.ext ?_
    have := η.oneIso_comm hS h
    simpa [hη] using this
  cases e₁
  cases e₂
  rfl

end LevelHom

end BraidedDualizability.TensModel

end

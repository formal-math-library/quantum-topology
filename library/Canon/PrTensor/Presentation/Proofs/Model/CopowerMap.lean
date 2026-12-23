import Canon.PrTensor.Presentation.Proofs.Model.CopowerExchange

/-!
# Linear functors and copowers

A linear functor carries copowers to copowers. The comparison is natural and commutes with the
comparisons of copowers, and for the functors of a morphism of collages with composition.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect

open Canon

universe u

variable {k : Type u} [Field k]

namespace Copower

variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D]
  (G : C ⥤ D) (hG : IsCocontinuousLinear k G) (c : Copower k C) (d : Copower k D)

/-- The image of the family of a copower, as a linear family. -/
def mapFamily (V : (code k).Obj) (X : C) : Elem V →ₗ[k] (G.obj X ⟶ G.obj (c.obj V X)) :=
  haveI := hG.additive
  haveI := hG.linear
  G.mapLinearMap k ∘ₗ c.ι V X

/-- The image of the family of a copower on an element. -/
@[simp]
theorem mapFamily_apply (V : (code k).Obj) (X : C) (v : Elem V) :
    mapFamily G hG c V X v = G.map (c.ι V X v) :=
  rfl

/-- A cocontinuous linear functor carries copowers to copowers. -/
def mapIso (V : (code k).Obj) (X : C) : d.obj V (G.obj X) ≅ G.obj (c.obj V X) where
  hom := d.desc (mapFamily G hG c V X)
  inv := ((c.bijective_map hG V X _).2 (d.ι V (G.obj X))).choose
  hom_inv_id := d.hom_ext fun v ↦ by
    rw [ι_desc_assoc, mapFamily_apply, Category.comp_id]
    exact LinearMap.congr_fun ((c.bijective_map hG V X _).2 (d.ι V (G.obj X))).choose_spec v
  inv_hom_id := (c.bijective_map hG V X _).1 (LinearMap.ext fun v ↦ by
    have h := LinearMap.congr_fun ((c.bijective_map hG V X _).2 (d.ι V (G.obj X))).choose_spec v
    simp only [LinearMap.comp_apply, Linear.rightComp_apply] at h ⊢
    rw [reassoc_of% h, ι_desc, mapFamily_apply]
    exact (Category.comp_id _).symm)

/-- The comparison on the family. -/
@[reassoc (attr := simp)]
theorem ι_mapIso_hom (V : (code k).Obj) (X : C) (v : Elem V) :
    d.ι V (G.obj X) v ≫ (mapIso G hG c d V X).hom = G.map (c.ι V X v) := by
  simp [mapIso]

/-- The comparison is natural. -/
theorem mapIso_naturality {V V' : (code k).Obj} (a : V ⟶ V') {X X' : C} (g : X ⟶ X') :
    bimap d.act a (G.map g) ≫ (mapIso G hG c d V' X').hom =
      (mapIso G hG c d V X).hom ≫ G.map (bimap c.act a g) :=
  d.hom_ext fun v ↦ by
    simp only [ι_bimap_assoc, ι_mapIso_hom, ι_mapIso_hom_assoc, ← Functor.map_comp, ι_bimap]

variable (c' : Copower k C) (d' : Copower k D)

/-- The comparison commutes with associativity. -/
theorem mapIso_assocIso (V W : (code k).Obj) (X : C) :
    bimap d.act (𝟙 (V ⊗ W)) (𝟙 (G.obj X)) ≫ (mapIso G hG c d (V ⊗ W) X).hom ≫
        G.map (assocIso c c c V W X).hom =
      (assocIso d d d V W (G.obj X)).hom ≫ bimap d.act (𝟙 V) (mapIso G hG c d W X).hom ≫
        (mapIso G hG c d V (c.obj W X)).hom :=
  d.hom_ext₂ fun v w ↦ by
    simp [← Functor.map_comp]

/-- The comparisons commute with commutation. -/
theorem mapIso_commIso (V W : (code k).Obj) (X : C) :
    bimap d'.act.flip (mapIso G hG c d V X).hom (𝟙 W) ≫
        (mapIso G hG c' d' W (c.obj V X)).hom ≫ G.map (commIso c c' c c' V W X).hom =
      (commIso d d' d d' V W (G.obj X)).hom ≫ bimap d.act (𝟙 V) (mapIso G hG c' d' W X).hom ≫
        (mapIso G hG c d V (c'.obj W X)).hom := by
  rw [bimap_flip]
  refine d'.hom_ext fun w ↦ d.hom_ext fun v ↦ ?_
  simp [← Functor.map_comp]

/-- The comparison commutes with reversed associativity. -/
theorem mapIso_revAssocIso (V W : (code k).Obj) (X : C) :
    bimap d.act.flip (mapIso G hG c d V X).hom (𝟙 W) ≫ (mapIso G hG c d W (c.obj V X)).hom ≫
        G.map (revAssocIso c c c V W X).hom =
      (revAssocIso d d d V W (G.obj X)).hom ≫ bimap d.act.flip (𝟙 (G.obj X)) (𝟙 (V ⊗ W)) ≫
        (mapIso G hG c d (V ⊗ W) X).hom := by
  rw [bimap_flip, bimap_flip]
  refine d.hom_ext fun w ↦ d.hom_ext fun v ↦ ?_
  simp [← Functor.map_comp]

/-- The comparisons commute with comparisons of copowers. -/
theorem mapIso_compareIso (V : (code k).Obj) (X : C) :
    (mapIso G hG c d V X).hom ≫ G.map (compareIso c c' V X).hom =
      (compareIso d d' V (G.obj X)).hom ≫ (mapIso G hG c' d' V X).hom :=
  d.hom_ext fun v ↦ by
    simp [← Functor.map_comp]

/-- The comparison commutes with the unit comparisons. -/
theorem mapIso_unitIso (X : C) :
    bimap d.act (𝟙 (𝟙_ (code k).Obj)) (𝟙 (G.obj X)) ≫ (mapIso G hG c d _ X).hom ≫
        G.map (c.unitIso X).hom =
      (d.unitIso (G.obj X)).hom :=
  d.hom_ext_unit (by simp [← Functor.map_comp])

/-- The comparisons of two functors commute with a transformation between them. -/
theorem mapIso_natTrans {G' : C ⥤ D} (hG' : IsCocontinuousLinear k G') (η : G ⟶ G')
    (V : (code k).Obj) (X : C) :
    (mapIso G hG c d V X).hom ≫ η.app (c.obj V X) =
      bimap d.act (𝟙 V) (η.app X) ≫ (mapIso G' hG' c d V X).hom :=
  d.hom_ext fun v ↦ by
    simp only [ι_mapIso_hom_assoc, ι_bimap_assoc, Category.comp_id, ι_mapIso_hom]
    exact η.naturality _

/-- The comparison on the identity of the unit, after a morphism into an image. -/
theorem mapIso_unit {Y : D} {X : C} (ε : Y ⟶ G.obj X) :
    d.ι (𝟙_ (code k).Obj) Y (𝟙 _) ≫ bimap d.act (𝟙 (𝟙_ (code k).Obj)) ε ≫
        (mapIso G hG c d _ X).hom =
      ε ≫ G.map (c.ι (𝟙_ (code k).Obj) X (𝟙 _)) := by
  simp

end Copower

open BraidedDualizability.TensModel.UnitVect.Copower

variable {P : Type} [Preorder P] {B B' : Collage k P}

/-- The comparison for a morphism of collages commutes with composition. -/
theorem mapIso_comp (F : CollageHom B B') (c : ∀ (i j : P) (h : i ≤ j), Copower k (B.Cell i j h))
    (d : ∀ (i j : P) (h : i ≤ j), Copower k (B'.Cell i j h)) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (V V' : (code k).Obj) (X : B.Cell i j h) (X' : B.Cell j l h') :
    (copowerInterchange B' d h h' V ((F.app i j h).obj X) V' ((F.app j l h').obj X')).hom ≫
        bimap (d i l (h.trans h')).act (𝟙 (V ⊗ V')) (F.μ h h' X X').hom ≫
          (mapIso (F.app i l (h.trans h')) (F.cocontinuous _ _ _) (c i l (h.trans h'))
            (d i l (h.trans h')) (V ⊗ V') (B.mul h h' X X')).hom =
      B'.mulHom h h'
          (mapIso (F.app i j h) (F.cocontinuous _ _ _) (c i j h) (d i j h) V X).hom
          (mapIso (F.app j l h') (F.cocontinuous _ _ _) (c j l h') (d j l h') V' X').hom ≫
        (F.μ h h' _ _).hom ≫
          (F.app i l (h.trans h')).map (copowerInterchange B c h h' V X V' X').hom := by
  refine (isSpanning_mulHom B' d h h' V V' _ _).hom_ext fun ⟨v, v'⟩ ↦ ?_
  rw [mulHom_ι_copowerInterchange_assoc, ι_bimap_assoc, ι_mapIso_hom, B'.mulHom_comp_assoc,
    ι_mapIso_hom, ι_mapIso_hom, F.μ_naturality_assoc, ← Functor.map_comp,
    mulHom_ι_copowerInterchange, Category.comp_id]

end BraidedDualizability.TensModel.UnitVect

end

import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon

/-!
# Inverting morphisms of collages

If every functor of a morphism of collages of coded presentable categories is an equivalence,
then the inverse equivalences form a morphism in the opposite direction, and the two composites
are isomorphic to identities by icons whose components are the units and counits.

## Main definitions

* `BraidedDualizability.TensModel.CollageHom.inverse`: the inverse of a morphism all of whose
  functors are equivalences.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel.CollageHom

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}
  (F : CollageHom B B') [∀ i j h, (F.app i j h).IsEquivalence]

/-- The inverse functor at a pair of points. -/
abbrev invApp (i j : P) (h : i ≤ j) : B'.Cell i j h ⥤ B.Cell i j h :=
  (F.app i j h).inv

/-- The counit at a pair of points. -/
abbrev counitAt {i j : P} (h : i ≤ j) (X : B'.Cell i j h) :
    (F.app i j h).obj ((F.invApp i j h).obj X) ≅ X :=
  (F.app i j h).asEquivalence.counitIso.app X

/-- The comparison of the inverse, seen through the morphism. -/
def invμImage {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B'.Cell i j h) (Y : B'.Cell j l h') :
    (F.app i l (h.trans h')).obj (B.mul h h' ((F.invApp i j h).obj X) ((F.invApp j l h').obj Y)) ≅
      B'.mul h h' X Y :=
  (F.μ h h' _ _).symm ≪≫
    ((B'.comp h h').mapIso (F.counitAt h X)).app
      ((F.app j l h').obj ((F.invApp j l h').obj Y)) ≪≫
      ((B'.comp h h').obj X).mapIso (F.counitAt h' Y)

/-- The comparison for composition of the inverse. -/
def invμ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B'.Cell i j h) (Y : B'.Cell j l h') :
    B.mul h h' ((F.invApp i j h).obj X) ((F.invApp j l h').obj Y) ≅
      (F.invApp i l (h.trans h')).obj (B'.mul h h' X Y) :=
  (F.app i l (h.trans h')).preimageIso
    (F.invμImage h h' X Y ≪≫ (F.counitAt (h.trans h') (B'.mul h h' X Y)).symm)

/-- The comparison for units of the inverse. -/
def invε (i : P) : B.unit i ≅ (F.invApp i i le_rfl).obj (B'.unit i) :=
  (F.app i i le_rfl).preimageIso ((F.ε i).symm ≪≫ (F.counitAt le_rfl (B'.unit i)).symm)

/-- The image of the inverse comparison of products. -/
theorem map_invμ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B'.Cell i j h)
    (Y : B'.Cell j l h') :
    (F.app i l (h.trans h')).map (F.invμ h h' X Y).hom ≫
        (F.counitAt (h.trans h') (B'.mul h h' X Y)).hom =
      (F.μ h h' _ _).inv ≫
        B'.mulRight h h' (F.counitAt h X).hom ((F.app j l h').obj ((F.invApp j l h').obj Y)) ≫
          B'.mulLeft h h' X (F.counitAt h' Y).hom := by
  rw [invμ, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The image of the inverse comparison of units. -/
theorem map_invε (i : P) :
    (F.app i i le_rfl).map (F.invε i).hom ≫ (F.counitAt le_rfl (B'.unit i)).hom =
      (F.ε i).inv := by
  simp only [invε, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The counits are natural. -/
theorem counit_naturality {i j : P} (h : i ≤ j) {X X' : B'.Cell i j h} (f : X ⟶ X') :
    (F.app i j h).map ((F.invApp i j h).map f) ≫ (F.counitAt h X').hom =
      (F.counitAt h X).hom ≫ f :=
  (F.app i j h).asEquivalence.counitIso.hom.naturality f

/-- The inverse morphism. -/
def inverse : CollageHom B' B where
  app := F.invApp
  cocontinuous i j h := by
    obtain ⟨_, _, _⟩ := F.cocontinuous i j h
    have : (F.app i j h).asEquivalence.functor.Additive := ‹(F.app i j h).Additive›
    have : (F.app i j h).asEquivalence.functor.Linear k := ‹(F.app i j h).Linear k›
    exact ⟨inferInstanceAs (F.app i j h).asEquivalence.inverse.Additive,
      inferInstanceAs ((F.app i j h).asEquivalence.inverse.Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (F.app i j h).asEquivalence.inverse)⟩
  isEquivalence i := inferInstanceAs (F.app i i le_rfl).inv.IsEquivalence
  μ h h' := F.invμ h h'
  ε := F.invε
  μ_naturality_left {i j l} h h' {X X'} f Y := by
    apply (F.app i l (h.trans h')).map_injective
    rw [← cancel_mono (F.counitAt (h.trans h') (B'.mul h h' X' Y)).hom, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, F.map_invμ h h' X' Y,
      F.counit_naturality, reassoc_of% (F.map_invμ h h' X Y)]
    rw [← cancel_epi (F.μ h h' ((F.invApp i j h).obj X) ((F.invApp j l h').obj Y)).hom,
      ← reassoc_of%
        (F.μ_naturality_left h h' ((F.invApp i j h).map f) ((F.invApp j l h').obj Y)),
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, B'.exchange]
    simp only [Collage.mulRight, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    rw [F.counit_naturality h f]
  μ_naturality_right {i j l} h h' X {Y Y'} g := by
    apply (F.app i l (h.trans h')).map_injective
    rw [← cancel_mono (F.counitAt (h.trans h') (B'.mul h h' X Y')).hom, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, F.map_invμ h h' X Y',
      F.counit_naturality, reassoc_of% (F.map_invμ h h' X Y)]
    rw [← cancel_epi (F.μ h h' ((F.invApp i j h).obj X) ((F.invApp j l h').obj Y)).hom,
      ← reassoc_of%
        (F.μ_naturality_right h h' ((F.invApp i j h).obj X) ((F.invApp j l h').map g)),
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      reassoc_of% (B'.exchange h h' (F.counitAt h X).hom
        ((F.app j l h').map ((F.invApp j l h').map g)))]
    simp only [Collage.mulLeft, ← Functor.map_comp]
    rw [F.counit_naturality h' g]
  μ_assoc {i j l p} h h' h'' X Y Z := by
    apply (F.app i p ((h.trans h').trans h'')).map_injective
    let GX := (F.invApp i j h).obj X
    let GY := (F.invApp j l h').obj Y
    let GZ := (F.invApp l p h'').obj Z
    rw [← cancel_mono (F.counitAt ((h.trans h').trans h'')
      (B'.mul h (h'.trans h'') X (B'.mul h' h'' Y Z))).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.counit_naturality, reassoc_of% (F.map_invμ (h.trans h') h'' (B'.mul h h' X Y) Z)]
    erw [F.map_invμ h (h'.trans h'') X (B'.mul h' h'' Y Z)]
    rw [← cancel_epi (F.μ (h.trans h') h'' (B.mul h h' GX GY) GZ).hom,
      ← reassoc_of% (F.μ_naturality_left (h.trans h') h'' (F.invμ h h' X Y).hom GZ),
      Iso.hom_inv_id_assoc,
      ← cancel_epi (B'.mulRight (h.trans h') h'' (F.μ h h' GX GY).hom ((F.app l p h'').obj GZ))]
    erw [reassoc_of% (F.μ_assoc h h' h'' GX GY GZ),
      ← reassoc_of% (F.μ_naturality_right h (h'.trans h'') GX (F.invμ h' h'' Y Z).hom)]
    erw [Iso.hom_inv_id_assoc]
    erw [reassoc_of% (B'.exchange h (h'.trans h'') (F.counitAt h X).hom
      ((F.app j p (h'.trans h'')).map (F.invμ h' h'' Y Z).hom))]
    erw [reassoc_of% (B'.exchange h (h'.trans h'') (F.counitAt h X).hom (F.μ h' h'' GY GZ).hom)]
    simp only [Collage.mulLeft, Collage.mulRight, ← Functor.map_comp]
    erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp]
    simp only [Category.assoc]
    erw [F.map_invμ h h' X Y, F.map_invμ h' h'' Y Z, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    have n₁ := B'.assoc_naturality_left h h' h'' (F.counitAt h X).hom
      ((F.app j l h').obj GY) ((F.app l p h'').obj GZ)
    have n₂ := B'.assoc_naturality_middle h h' h'' X (F.counitAt h' Y).hom
      ((F.app l p h'').obj GZ)
    have n₃ := B'.assoc_naturality_right h h' h'' X Y (F.counitAt h'' Z).hom
    simp only [Collage.mulLeft, Collage.mulRight, Functor.map_comp, NatTrans.comp_app,
      Category.assoc]
    erw [n₃, reassoc_of% n₂, reassoc_of% n₁]
  μ_lu {i j} h X := by
    apply (F.app i j h).map_injective
    let GX := (F.invApp i j h).obj X
    rw [← cancel_mono (F.counitAt h X).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.counit_naturality]
    erw [reassoc_of% (F.map_invμ le_rfl h (B'.unit i) X)]
    rw [← cancel_epi (F.μ le_rfl h (B.unit i) GX).hom,
      ← cancel_epi (B'.mulRight le_rfl h (F.ε i).hom ((F.app i j h).obj GX)),
      reassoc_of% (F.μ_lu h GX)]
    erw [← reassoc_of% (F.μ_naturality_left le_rfl h (F.invε i).hom GX), Iso.hom_inv_id_assoc]
    simp only [Collage.mulLeft, Collage.mulRight, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Category.assoc, F.map_invε,
      Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    exact B'.lu_naturality h (F.counitAt h X).hom
  μ_ru {i j} h X := by
    apply (F.app i j h).map_injective
    let GX := (F.invApp i j h).obj X
    rw [← cancel_mono (F.counitAt h X).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.counit_naturality]
    erw [reassoc_of% (F.map_invμ h le_rfl X (B'.unit j))]
    rw [← cancel_epi (F.μ h le_rfl GX (B.unit j)).hom,
      ← cancel_epi (B'.mulLeft h le_rfl ((F.app i j h).obj GX) (F.ε j).hom),
      reassoc_of% (F.μ_ru h GX)]
    erw [← reassoc_of% (F.μ_naturality_right h le_rfl GX (F.invε j).hom), Iso.hom_inv_id_assoc,
      reassoc_of% (B'.exchange h le_rfl (F.counitAt h X).hom
        ((F.app j j le_rfl).map (F.invε j).hom)),
      reassoc_of% (B'.exchange h le_rfl (F.counitAt h X).hom (F.ε j).hom)]
    simp only [Collage.mulLeft, Collage.mulRight, ← Functor.map_comp_assoc]
    erw [F.map_invε, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact B'.ru_naturality h (F.counitAt h X).hom

/-- The inverse composed after the morphism is isomorphic to the identity. -/
def compInverse : F.comp F.inverse ≅ CollageHom.id B :=
  isoMk
    { app := fun i j h ↦ (F.app i j h).asEquivalence.unitIso.inv
      μ_comm := fun {i j l} h h' X Y ↦ by
        apply (F.app i l (h.trans h')).map_injective
        have hu : ∀ {a b : P} (e : a ≤ b) (Z : B.Cell a b e),
            (F.app a b e).map ((F.app a b e).asEquivalence.unitIso.inv.app Z) =
              (F.counitAt e ((F.app a b e).obj Z)).hom :=
          fun e Z ↦ ((F.app _ _ e).asEquivalence.counit_app_functor Z).symm
        simp only [comp, inverse, id, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
          Category.assoc, Iso.refl_hom]
        erw [hu, F.counit_naturality, reassoc_of% (F.map_invμ h h' ((F.app i j h).obj X)
          ((F.app j l h').obj Y))]
        rw [← cancel_epi (F.μ h h' ((F.invApp i j h).obj ((F.app i j h).obj X))
          ((F.invApp j l h').obj ((F.app j l h').obj Y))).hom, Iso.hom_inv_id_assoc]
        erw [← reassoc_of% (F.μ_naturality_left h h'
            ((F.app i j h).asEquivalence.unitIso.inv.app X)
            ((F.invApp j l h').obj ((F.app j l h').obj Y))),
          ← reassoc_of% (F.μ_naturality_right h h' X
            ((F.app j l h').asEquivalence.unitIso.inv.app Y))]
        erw [hu, hu, CategoryTheory.Functor.map_id, Category.comp_id]
        rfl
      ε_comm := fun i ↦ by
        apply (F.app i i le_rfl).map_injective
        simp only [comp, inverse, id, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
          Category.assoc, Iso.refl_hom]
        erw [← (F.app i i le_rfl).asEquivalence.counit_app_functor, F.counit_naturality,
          reassoc_of% (F.map_invε i), Iso.inv_hom_id, CategoryTheory.Functor.map_id] }
    (fun i j h ↦ (F.app i j h).asEquivalence.unitIso.hom)
    (fun _ _ _ ↦ Iso.inv_hom_id _) fun _ _ _ ↦ Iso.hom_inv_id _

/-- The inverse composed before the morphism is isomorphic to the identity. -/
def inverseComp : F.inverse.comp F ≅ CollageHom.id B' :=
  isoMk
    { app := fun i j h ↦ (F.app i j h).asEquivalence.counitIso.hom
      μ_comm := fun {i j l} h h' X Y ↦ by
        simp only [comp, inverse, id, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
          Iso.refl_hom]
        erw [F.map_invμ h h' X Y, Iso.hom_inv_id_assoc, Category.comp_id]
        rfl
      ε_comm := fun i ↦ by
        simp only [comp, inverse, id, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
          Iso.refl_hom]
        erw [F.map_invε i, Iso.hom_inv_id] }
    (fun i j h ↦ (F.app i j h).asEquivalence.counitIso.inv)
    (fun _ _ _ ↦ Iso.hom_inv_id _) fun _ _ _ ↦ Iso.inv_hom_id _

end BraidedDualizability.TensModel.CollageHom

end

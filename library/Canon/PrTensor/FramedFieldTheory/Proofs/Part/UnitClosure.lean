/-
Composites and whiskerings of 2-morphisms with adjointable lifts.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.SpanAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.UnitLifts

/-!
# Composites of cells with adjointable lifts

In the homotopy bicategory of a complete 3-fold Segal space the 2-morphisms between marks of
objects whose underlying cells have adjointable lifts contain the invertible ones and are closed
under composition and under whiskering with 1-morphisms.

* `BraidedDualizability.FFT.hasAdjointCellLift_of_isIso`, `HasAdjointCellLift.comp`
* `BraidedDualizability.FFT.HasAdjointCellLift.whiskerLeft`,
  `HasAdjointCellLift.whiskerRight`
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.FFT

open Reading FramedPart

section Arrows

variable {V : NUpleSimplicialSpace.{v} 2} (hV : IsCompleteNFoldSegal V)

include hV

/-- Conjugating by invertible classes keeps adjoints of arrows. -/
theorem hasAdjointCells_of_conj {x y x' y' : V.Obj} {f : (V.homSpace x y).Obj}
    {f' : (V.homSpace x' y').Obj} (i : hoCat.mk x' ≅ hoCat.mk x) (j : hoCat.mk y ≅ hoCat.mk y')
    (e : hoCat.homMk f' = i.hom ≫ hoCat.homMk f ≫ j.hom)
    (hf : HasAdjointCells (V.cells 1) (cellOfArrowTwo f)) :
    HasAdjointCells (V.cells 1) (cellOfArrowTwo f') := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hV.1.isSegalSpace_zeroSlice i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hV.1.isSegalSpace_zeroSlice j.hom
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hV.1.isSegalSpace_zeroSlice (hoCat.homMk f ≫ j.hom)
  have : IsIso (hoCat.homMk a) := by rw [ha]; infer_instance
  have : IsIso (hoCat.homMk b) := by rw [hb]; infer_instance
  exact hasAdjointCells_of_comp_eqTwo hV (f := a) (g := c) (by rw [ha, hc, e])
    (hasAdjointCells_of_isIsoTwo hV a) (hasAdjointCells_of_comp_eqTwo hV (f := f) (g := b)
      (by rw [hb, hc]) hf (hasAdjointCells_of_isIsoTwo hV b))

omit hV

/-- A functor on pairs agreeing with the third leg of a pair span keeps adjoints of arrows. -/
theorem hasAdjointCells_of_pairMap {P A B : NUpleSimplicialSpace.{v} 2} {α : P ⟶ A} {β : P ⟶ B}
    (h : IsPairSpan α β) (hV : IsCompleteNFoldSegal V) {γ : P ⟶ V}
    {G : hoCat A × hoCat B ⥤ hoCat V}
    (κ : Functor.prod' (hoCat.map α) (hoCat.map β) ⋙ G ≅ hoCat.map γ) {p p' : A.Obj}
    {q q' : B.Obj} {r r' : V.Obj} {u : (A.homSpace p p').Obj} {v : (B.homSpace q q').Obj}
    {w : (V.homSpace r r').Obj} (e : hoCat.mk r ≅ G.obj (hoCat.mk p, hoCat.mk q))
    (e' : G.obj (hoCat.mk p', hoCat.mk q') ≅ hoCat.mk r')
    (hw : hoCat.homMk w = e.hom ≫ G.map (Prod.mkHom (hoCat.homMk u) (hoCat.homMk v)) ≫ e'.hom)
    (hu : HasAdjointCells (A.cells 1) (cellOfArrowTwo u))
    (hv : HasAdjointCells (B.cells 1) (cellOfArrowTwo v)) :
    HasAdjointCells (V.cells 1) (cellOfArrowTwo w) := by
  obtain ⟨t, ⟨a⟩, ⟨b⟩⟩ := exists_obj_prod _ _ h.isEquivalence (hoCat.mk p) (hoCat.mk q)
  obtain ⟨t', ⟨a'⟩, ⟨b'⟩⟩ := exists_obj_prod _ _ h.isEquivalence (hoCat.mk p') (hoCat.mk q')
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 t
  obtain ⟨t', rfl⟩ := hoCat.mk_bijective.2 t'
  obtain ⟨U, hU₁, hU₂, hU⟩ := exists_lift_prod _ _ κ h.isEquivalence a b a' b'
    (hoCat.homMk u) (hoCat.homMk v)
  obtain ⟨U, rfl⟩ := hoCat.exists_homMk_eq h.segal.isSegalSpace_zeroSlice U
  rw [hoCat.map_map_homMk] at hU₁ hU₂ hU
  let K := G.mapIso (a.prod b).symm ≪≫ κ.app (hoCat.mk t)
  let K' := G.mapIso (a'.prod b').symm ≪≫ κ.app (hoCat.mk t')
  refine hasAdjointCells_of_conj hV (e.symm.symm ≪≫ K) (e'.symm ≪≫ K').symm
    (hw.trans ((congrArg (fun g => e.hom ≫ g ≫ e'.hom) hU).trans
      (conj_trans_eq e.symm e' K K' _)))
    (h.hasAdjointCells_arrow γ U
      (hasAdjointCells_of_conj h.fst_complete a a'.symm hU₁ hu)
      (hasAdjointCells_of_conj h.snd_complete b b'.symm hU₂ hv))

end Arrows

/-- The image of a morphism equal to an identity is an identity. -/
theorem map_eq_id_of_eq {C D : Type*} [Category C] [Category D] (M : C ⥤ D) {a : C} {f : a ⟶ a}
    (h : f = 𝟙 a) : M.map f = 𝟙 (M.obj a) := by
  rw [h, CategoryTheory.Functor.map_id]

/-- A left whiskering of a conjugate, through an endomorphism equal to an identity. -/
theorem whiskerLeft_conj_eq {B : Type*} [Bicategory B] {x y z : B} {P p : x ⟶ y}
    {F G a b : y ⟶ z} (k : P ≅ p) {one : p ⟶ p} (h : one = 𝟙 p) (i : F ≅ a) (j : G ≅ b)
    (m : a ⟶ b) :
    P ◁ (i.hom ≫ m ≫ j.inv) =
      (Bicategory.whiskerLeftIso P i ≪≫ Bicategory.whiskerRightIso k _).hom ≫
        (one ▷ a ≫ p ◁ m) ≫
        (Bicategory.whiskerLeftIso P j ≪≫ Bicategory.whiskerRightIso k _).symm.hom := by
  subst h
  simp [← Bicategory.whisker_exchange_assoc]

/-- A right whiskering of a conjugate, through an endomorphism equal to an identity. -/
theorem whiskerRight_conj_eq {B : Type*} [Bicategory B] {x y z : B} {Q q : y ⟶ z}
    {F G a b : x ⟶ y} (k : Q ≅ q) {one : q ⟶ q} (h : one = 𝟙 q) (i : F ≅ a) (j : G ≅ b)
    (m : a ⟶ b) :
    (i.hom ≫ m ≫ j.inv) ▷ Q =
      (Bicategory.whiskerRightIso i Q ≪≫ Bicategory.whiskerLeftIso _ k).hom ≫
        (m ▷ q ≫ b ◁ one) ≫
        (Bicategory.whiskerRightIso j Q ≪≫ Bicategory.whiskerLeftIso _ k).symm.hom := by
  subst h
  simp [Bicategory.whisker_exchange_assoc]

/-- A morphism natural to the image of a conjugated morphism is a conjugate of the image. -/
theorem eq_conj_map {C D : Type*} [Category C] [Category D] (M : C ⥤ D) {r a a' r' : C}
    {f : a ⟶ a'} {w : r ⟶ r'} (ρ : r ≅ a) (ρ' : a' ≅ r') (hw : w = ρ.hom ≫ f ≫ ρ'.hom)
    {X X' : D} (i : M.obj a ≅ X) (i' : M.obj a' ≅ X') {θ : X ⟶ X'}
    (h : M.map f ≫ i'.hom = i.hom ≫ θ) :
    θ = (i.symm ≪≫ (M.mapIso ρ).symm).hom ≫ M.map w ≫ ((M.mapIso ρ').symm ≪≫ i').hom := by
  subst hw
  simp [h]

/-- Conjugates of the images of two morphisms compose to the conjugate of the image of their
composite. -/
theorem conj_map_comp {C D : Type*} [Category C] [Category D] (M : C ⥤ D) {a b c : C} {u : a ⟶ b}
    {v : b ⟶ c} {w : a ⟶ c} (h : w = u ≫ v) {F G K : D} (i : F ≅ M.obj a) (j : G ≅ M.obj b)
    (l : K ≅ M.obj c) :
    (i.hom ≫ M.map u ≫ j.inv) ≫ j.hom ≫ M.map v ≫ l.inv = i.hom ≫ M.map w ≫ l.symm.hom := by
  simp [h]

variable {H : NUpleSimplicialSpace.{v} (1 + 2)} (hH : IsCompleteNFoldSegal H) {x y z : H.Obj}

/-- Composing with isomorphisms keeps the property. -/
theorem hasAdjointCellLift_conj_iff {F G F' G' : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y}
    (i : F' ≅ F) (θ : F ⟶ G) (j : G ≅ G') :
    HasAdjointCellLift (underlyingCell (i.hom ≫ θ ≫ j.hom)) ↔
      HasAdjointCellLift (underlyingCell θ) := by
  rw [underlyingCell_conj (hr := isSegalSpace_oneCells_row hH.1.1)
    (hc := isSegalSpace_oneCells_column hH.1.1) (isCompleteSegalSpace_oneCells_one hH)]

/-- Every 2-morphism is the 2-morphism of an arrow between arrows, between isomorphisms. -/
theorem exists_markedHom_map_eq {F G : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y}
    (θ : F ⟶ G) {a b : (H.homSpace x y).Obj}
    (i : F ≅ (markedHom (n := 1) hH x y).obj (hoCat.mk a))
    (j : G ≅ (markedHom (n := 1) hH x y).obj (hoCat.mk b)) :
    ∃ u : ((H.homSpace x y).homSpace a b).Obj,
      θ = i.hom ≫ (markedHom (n := 1) hH x y).map (hoCat.homMk u) ≫ j.inv := by
  have := full_markedHom (n := 1) hH x y
  obtain ⟨φ, hφ⟩ := (markedHom (n := 1) hH x y).map_surjective (i.inv ≫ θ ≫ j.hom)
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hH x y).1.isSegalSpace_zeroSlice φ
  exact ⟨u, by rw [hφ]; simp⟩

/-- Every 1-morphism between marks of objects is that of an arrow, up to isomorphism. -/
theorem exists_arrow_iso_markedHom (F : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y) :
    ∃ a : (H.homSpace x y).Obj, Nonempty (F ≅ (markedHom (n := 1) hH x y).obj (hoCat.mk a)) := by
  have := essSurj_markedHom (n := 1) hH x y
  obtain ⟨a, ha⟩ := hoCat.mk_bijective.2 ((markedHom (n := 1) hH x y).objPreimage F)
  exact ⟨a, ⟨((markedHom (n := 1) hH x y).mapIso (eqToIso ha) ≪≫
    (markedHom (n := 1) hH x y).objObjPreimageIso F).symm⟩⟩

/-- Invertible 2-morphisms have the property. -/
theorem hasAdjointCellLift_of_isIso {F G : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y}
    (θ : F ⟶ G) [IsIso θ] : HasAdjointCellLift (underlyingCell θ) := by
  obtain ⟨a, ⟨i⟩⟩ := exists_arrow_iso_markedHom hH F
  have e : θ = i.hom ≫ (markedHom (n := 1) hH x y).map
      (hoCat.homMk ((H.homSpace x y).idHom a)) ≫ (i.symm ≪≫ asIso θ).hom := by
    rw [hoCat.homMk_idHom, CategoryTheory.Functor.map_id]
    simp
  rw [e, hasAdjointCellLift_conj_iff, hasAdjointCellLift_markedHom_iff]
  have : IsIso (hoCat.homMk ((H.homSpace x y).idHom a)) := by
    rw [hoCat.homMk_idHom]; infer_instance
  exact hasAdjointCells_of_isIsoTwo (isCompleteNFoldSegal_homSpace hH x y) _

/-- Composites keep the property. -/
theorem HasAdjointCellLift.comp {F G K : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y}
    {θ : F ⟶ G} {θ' : G ⟶ K} (h : HasAdjointCellLift (underlyingCell θ))
    (h' : HasAdjointCellLift (underlyingCell θ')) :
    HasAdjointCellLift (underlyingCell (θ ≫ θ')) := by
  obtain ⟨a, ⟨i⟩⟩ := exists_arrow_iso_markedHom hH F
  obtain ⟨b, ⟨j⟩⟩ := exists_arrow_iso_markedHom hH G
  obtain ⟨c, ⟨l⟩⟩ := exists_arrow_iso_markedHom hH K
  obtain ⟨u, rfl⟩ := exists_markedHom_map_eq hH θ i j
  obtain ⟨v, rfl⟩ := exists_markedHom_map_eq hH θ' j l
  rw [← Iso.symm_hom, hasAdjointCellLift_conj_iff, hasAdjointCellLift_markedHom_iff] at h h'
  obtain ⟨w, hw⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hH x y).1.isSegalSpace_zeroSlice
    (hoCat.homMk u ≫ hoCat.homMk v)
  have e : (i.hom ≫ (markedHom (n := 1) hH x y).map (hoCat.homMk u) ≫ j.inv) ≫
      j.hom ≫ (markedHom (n := 1) hH x y).map (hoCat.homMk v) ≫ l.inv =
      i.hom ≫ (markedHom (n := 1) hH x y).map (hoCat.homMk w) ≫ l.symm.hom :=
    conj_map_comp _ hw i j l
  rw [e, hasAdjointCellLift_conj_iff, hasAdjointCellLift_markedHom_iff]
  exact hasAdjointCells_of_comp_eqTwo (isCompleteNFoldSegal_homSpace hH x y) hw.symm h h'

/-- The horizontal composite of the 2-morphisms of two arrows between arrows with adjoints has
the property. -/
theorem hasAdjointCellLift_hcomp {p p' : (H.homSpace x y).Obj} {q q' : (H.homSpace y z).Obj}
    (u : ((H.homSpace x y).homSpace p p').Obj) (v : ((H.homSpace y z).homSpace q q').Obj)
    (hu : HasAdjointCells ((H.homSpace x y).cells 1) (cellOfArrowTwo u))
    (hv : HasAdjointCells ((H.homSpace y z).cells 1) (cellOfArrowTwo v)) :
    HasAdjointCellLift (underlyingCell
      ((markedHom (n := 1) hH x y).map (hoCat.homMk u) ▷
          (markedHom (n := 1) hH y z).obj (hoCat.mk q) ≫
        (markedHom (n := 1) hH x y).obj (hoCat.mk p') ◁
          (markedHom (n := 1) hH y z).map (hoCat.homMk v))) := by
  let K := compFunctor (n := 1) hH x y z
  obtain ⟨r, hr⟩ := hoCat.mk_bijective.2 (K.obj (hoCat.mk p, hoCat.mk q))
  obtain ⟨r', hr'⟩ := hoCat.mk_bijective.2 (K.obj (hoCat.mk p', hoCat.mk q'))
  obtain ⟨w, hw⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hH x z).1.isSegalSpace_zeroSlice
    ((eqToIso hr).hom ≫ K.map (Prod.mkHom (hoCat.homMk u) (hoCat.homMk v)) ≫
      (eqToIso hr'.symm).hom)
  have n := markedCompIso_natural (n := 1) hH (hoCat.homMk u) (hoCat.homMk v)
  rw [eq_conj_map (markedHom (n := 1) hH x z) (eqToIso hr) (eqToIso hr'.symm) hw
    (markedCompIsoApp (n := 1) hH (hoCat.mk p) (hoCat.mk q))
    (markedCompIsoApp (n := 1) hH (hoCat.mk p') (hoCat.mk q')) n,
    hasAdjointCellLift_conj_iff, hasAdjointCellLift_markedHom_iff]
  exact hasAdjointCells_of_pairMap (isPairSpan_comp (n := 1) hH x y z)
    (isCompleteNFoldSegal_homSpace hH x z) (compFunctorIso (n := 1) hH x y z)
    (eqToIso hr) (eqToIso hr'.symm) hw hu hv

/-- Whiskering on the left by a 1-morphism keeps the property. -/
theorem HasAdjointCellLift.whiskerLeft (P : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y)
    {F G : markedObj (n := 1) hH y ⟶ markedObj (n := 1) hH z} {θ : F ⟶ G}
    (h : HasAdjointCellLift (underlyingCell θ)) :
    HasAdjointCellLift (underlyingCell (P ◁ θ)) := by
  obtain ⟨p, ⟨k⟩⟩ := exists_arrow_iso_markedHom hH P
  obtain ⟨a, ⟨i⟩⟩ := exists_arrow_iso_markedHom hH F
  obtain ⟨b, ⟨j⟩⟩ := exists_arrow_iso_markedHom hH G
  obtain ⟨u, rfl⟩ := exists_markedHom_map_eq hH θ i j
  rw [← Iso.symm_hom, hasAdjointCellLift_conj_iff, hasAdjointCellLift_markedHom_iff] at h
  have e : P ◁ (i.hom ≫ (markedHom (n := 1) hH y z).map (hoCat.homMk u) ≫ j.inv) =
      (Bicategory.whiskerLeftIso P i ≪≫ Bicategory.whiskerRightIso k _).hom ≫
        ((markedHom (n := 1) hH x y).map (hoCat.homMk ((H.homSpace x y).idHom p)) ▷
            (markedHom (n := 1) hH y z).obj (hoCat.mk a) ≫
          (markedHom (n := 1) hH x y).obj (hoCat.mk p) ◁
            (markedHom (n := 1) hH y z).map (hoCat.homMk u)) ≫
        (Bicategory.whiskerLeftIso P j ≪≫ Bicategory.whiskerRightIso k _).symm.hom :=
    whiskerLeft_conj_eq k
      (map_eq_id_of_eq (markedHom (n := 1) hH x y) (hoCat.homMk_idHom _)) i j _
  rw [e, hasAdjointCellLift_conj_iff]
  have : IsIso (hoCat.homMk ((H.homSpace x y).idHom p)) := by
    rw [hoCat.homMk_idHom]; infer_instance
  exact hasAdjointCellLift_hcomp hH _ u
    (hasAdjointCells_of_isIsoTwo (isCompleteNFoldSegal_homSpace hH x y) _) h

/-- Whiskering on the right by a 1-morphism keeps the property. -/
theorem HasAdjointCellLift.whiskerRight {F G : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y}
    {θ : F ⟶ G} (h : HasAdjointCellLift (underlyingCell θ))
    (Q : markedObj (n := 1) hH y ⟶ markedObj (n := 1) hH z) :
    HasAdjointCellLift (underlyingCell (θ ▷ Q)) := by
  obtain ⟨q, ⟨k⟩⟩ := exists_arrow_iso_markedHom hH Q
  obtain ⟨a, ⟨i⟩⟩ := exists_arrow_iso_markedHom hH F
  obtain ⟨b, ⟨j⟩⟩ := exists_arrow_iso_markedHom hH G
  obtain ⟨u, rfl⟩ := exists_markedHom_map_eq hH θ i j
  rw [← Iso.symm_hom, hasAdjointCellLift_conj_iff, hasAdjointCellLift_markedHom_iff] at h
  have e : (i.hom ≫ (markedHom (n := 1) hH x y).map (hoCat.homMk u) ≫ j.inv) ▷ Q =
      (Bicategory.whiskerRightIso i Q ≪≫ Bicategory.whiskerLeftIso _ k).hom ≫
        ((markedHom (n := 1) hH x y).map (hoCat.homMk u) ▷
            (markedHom (n := 1) hH y z).obj (hoCat.mk q) ≫
          (markedHom (n := 1) hH x y).obj (hoCat.mk b) ◁
            (markedHom (n := 1) hH y z).map (hoCat.homMk ((H.homSpace y z).idHom q))) ≫
        (Bicategory.whiskerRightIso j Q ≪≫ Bicategory.whiskerLeftIso _ k).symm.hom :=
    whiskerRight_conj_eq k
      (map_eq_id_of_eq (markedHom (n := 1) hH y z) (hoCat.homMk_idHom _)) i j _
  rw [e, hasAdjointCellLift_conj_iff]
  have : IsIso (hoCat.homMk ((H.homSpace y z).idHom q)) := by
    rw [hoCat.homMk_idHom]; infer_instance
  exact hasAdjointCellLift_hcomp hH u _ h
    (hasAdjointCells_of_isIsoTwo (isCompleteNFoldSegal_homSpace hH y z) _)

end BraidedDualizability.FFT

end

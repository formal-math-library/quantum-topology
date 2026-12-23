/-
Duals in the part of a Tens on good cells of framed pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointsFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.LabelLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartObjects

/-!
# Duals in the part on good cells of framed pointed objects

The map to the Tens from the part on good cells of framed pointed objects is faithful on
categories of points: a change of objects is bijective on morphisms and parts are injective. It
reaches every framed pointing in a complete space and every good morphism between them. So all
objects of the part are in exact pairings.

* `BraidedDualizability.FramedPointing.exists_toTens_map_eq`: good morphisms lift.
* `BraidedDualizability.FramedPointing.exists_exactPairing_framedPart`: the pairings.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.HoPoint PrTensor
  CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart BraidedDualizability.FramedPart

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram

variable {k : Type u} [Field k] {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (e : (((firstDirection T).obj (0 : ℕ)) _⦋0⦌) _⦋0⦌) {hT : IsSymmetricMonoidal T}
  {L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
    (segalDiagram_hoPointsDiagram hT).monoidalCategory}

/-- A pointing at `⟨1⟩` with framed point is framed. -/
theorem isFramedAt_of_isFramed {E : gammaLevel (hoPointsDiagram hT) 0}
    {S : gammaLevel (hoPointsDiagram hT) 1} (p : LabelData.zeroImage E 1 ⟶ S)
    (h : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
      L.IsFramed ((Pointings.unitOne E).hom ≫ p)) :
    LabelData.IsFramedAt (segalDiagram_hoPointsDiagram hT) L p := by
  refine LabelData.isFramedAt_of_projections _ fun β => ?_
  rw [segalMorphism_one_eq_id]
  refine isFramed_of_arrow_eq ?_ h
  have key : ∀ (G : gammaLevel (hoPointsDiagram hT) 1 ⥤ gammaLevel (hoPointsDiagram hT) 1)
      (h : G = 𝟭 _) {Z : gammaLevel (hoPointsDiagram hT) 1}
      {U : gammaLevel (hoPointsDiagram hT) 1} (u : U ⟶ G.obj Z) (q : Z ⟶ S),
      arrow ((u ≫ eqToHom (Functor.congr_obj h Z)) ≫ q) = arrow (u ≫ G.map q) := by
    rintro _ rfl Z U u q
    exact congrArg arrow (congrArg (· ≫ q) (Category.comp_id u))
  exact key _ (gammaPr_id 1) _ p

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (j : C ⟶ pointedSpace T e) (ι : D ⟶ C)

/-- The functor of the map to the Tens is that of the parts and of the change of objects. -/
theorem toTens_eq (hC : IsSymmetricMonoidal C) (hD : IsSymmetricMonoidal D)
    (hR : IsSymmetricMonoidal (pointedSpace T e)) :
    Pointings.toTens (hT := hT) (π := j ≫ repointedι T (targetMap T e)) hD ι 1 =
      HoPoint.map (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
          (hZ' := isSegalSpace_firstSlice hC (1 : ℕ)) (lineMap ι (1 : ℕ)) ⋙
        HoPoint.map (hZ' := isSegalSpace_firstSlice hR (1 : ℕ)) (lineMap j (1 : ℕ)) ⋙
          HoPoint.map (hZ' := isSegalSpace_firstSlice hT (1 : ℕ))
            (lineMap (repointedι T (targetMap T e)) (1 : ℕ)) :=
  (HoPoint.map_comp (hZ' := isSegalSpace_firstSlice hC (1 : ℕ)) (lineMap ι (1 : ℕ))
    (lineMap j (1 : ℕ) ≫ lineMap (repointedι T (targetMap T e)) (1 : ℕ))).trans
      (congrArg (_ ⋙ ·) (HoPoint.map_comp (hZ' := isSegalSpace_firstSlice hR (1 : ℕ)) _ _))

variable (hC : IsSymmetricMonoidal C) (hD : IsSymmetricMonoidal D)
  [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)]
  (h : ∀ (m : ℕ) (a : ((line C m) _⦋0⦌) _⦋0⦌),
    IsFramedObject e hT L (pointedBelow e j a))
  (hj : ∀ m K, IsComponentInclusion ((j.app m).app K))
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ (pointingsOver e hT L j h).goodPart m K)

include hC hj hι in
/-- The functor to the Tens is faithful. -/
theorem faithful_toTens :
    (Pointings.toTens (hT := hT) (π := j ≫ repointedι T (targetMap T e)) hD ι 1).Faithful := by
  have hR : IsSymmetricMonoidal (pointedSpace T e) := isSymmetricMonoidal_pointedSpace e hT
  rw [toTens_eq e j ι hC hD hR]
  have := faithful_map_of_componentInclusion (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hC (1 : ℕ)) (φ := lineMap ι (1 : ℕ)) fun l => (hι _ _).1
  have := faithful_map_of_componentInclusion (hZ := isSegalSpace_firstSlice hC (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hR (1 : ℕ)) (φ := lineMap j (1 : ℕ)) fun l => hj _ _
  have := kanComplex_pointings e hT (1 : ℕ)
  have : (HoPoint.map (hZ := isSegalSpace_firstSlice hR (1 : ℕ))
      (hZ' := isSegalSpace_firstSlice hT (1 : ℕ))
      (lineMap (repointedι T (targetMap T e)) (1 : ℕ))).Faithful :=
    ⟨fun {p q} _ _ w => (bijective_map_repointedι
      (fun K => (hT.1 _).1.kanComplex_obj 0 K.unop) p q).1 w⟩
  exact @Functor.Faithful.comp _ _ _ _ _ _ _ _ ‹_›
    (@Functor.Faithful.comp _ _ _ _ _ _ _ _ ‹_› ‹_›)

/-- The arrows of the images along a composite are those of the images of the images. -/
theorem arrow_map_lineMap_comp {A B U : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (hA : IsSymmetricMonoidal A) (hB : IsSymmetricMonoidal B) (hU : IsSymmetricMonoidal U)
    (φ : A ⟶ B) (ψ : B ⟶ U) {m : ℕ} {p q : gammaLevel (hoPointsDiagram hA) m} (f : p ⟶ q) :
    arrow ((HoPoint.map (hZ := isSegalSpace_firstSlice hA m)
        (hZ' := isSegalSpace_firstSlice hU m) (lineMap (φ ≫ ψ) m)).map f) =
      arrow ((HoPoint.map (hZ' := isSegalSpace_firstSlice hU m) (lineMap ψ m)).map
        ((HoPoint.map (hZ := isSegalSpace_firstSlice hA m) (hZ' := isSegalSpace_firstSlice hB m)
          (lineMap φ m)).map f)) :=
  (HoArrow.map_map (lineMap φ m) (lineMap ψ m) (arrow f)).symm

/-- A vertex of the shape of 1-cells is one of its two ends. -/
theorem exists_eq_comp_const (v : zeroIndex 3 ⟶ Pointings.cellShape 2) :
    ∃ (w : zeroIndex 3 ⟶ firstIndex 0) (i : Fin 2),
      v = w ≫ (sliceFunctor 0 (zeroIndex 3)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
  refine ⟨fun i => eqToHom (firstIndex_zero_apply i).symm, (v 0).toOrderHom 0, funext fun l => ?_⟩
  by_cases hl : l = 0
  · subst hl
    exact SimplexCategory.eq_const_of_zero (v 0)
  · have : Subsingleton (zeroIndex 3 l ⟶ Pointings.cellShape 2 l) := by
      rw [show Pointings.cellShape 2 l = ⦋0⦌ by simp [Pointings.cellShape, sliceFunctor, hl]]
      infer_instance
    exact this.elim _ _

omit [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)] in
/-- A vertex over an object of the part is in it. -/
theorem mem_range_map {m : SegalGamma} {L' : SimplexCategory} (w : zeroIndex 3 ⟶ firstIndex 0)
    (a : ((C.obj m).obj (op (firstIndex 0))) _⦋0⦌) (δ : op L' ⟶ op ⦋0⦌)
    (z : ((line (pointedSpace T e) m).obj (op L')) _⦋0⦌)
    (ha : ((j.app m).app (op (firstIndex 0))).app (op ⦋0⦌) a =
      ((line (pointedSpace T e) m).map δ).app (op ⦋0⦌) z)
    (v : zeroIndex 3 ⟶ (sliceFunctor 0 (zeroIndex 3)).obj L')
    (hv : v = w ≫ (sliceFunctor 0 (zeroIndex 3)).map δ.unop) :
    (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈
      Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌)) := by
  subst hv
  refine ⟨((C.obj m).map w.op).app (op ⦋0⦌) a, ?_⟩
  have h₁ : ((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (((C.obj m).map w.op).app (op ⦋0⦌) a) = (((pointedSpace T e).obj m).map w.op).app (op ⦋0⦌)
        (((j.app m).app (op (firstIndex 0))).app (op ⦋0⦌) a) :=
    congrArg (fun f => f.app (op ⦋0⦌) a) ((j.app m).naturality w.op)
  have h₂ := congrArg (fun f => f.app (op ⦋0⦌) z) (((pointedSpace T e).obj m).map_comp
    ((sliceFunctor 0 (zeroIndex 3)).map δ.unop).op w.op)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact congrArg ((((pointedSpace T e).obj m).map w.op).app (op ⦋0⦌)) ha

omit [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)] in
/-- A point with all vertices of its ends in the part is in it. -/
theorem mem_range_of_ends
    (hvert : ∀ m K (z : (((pointedSpace T e).obj m).obj K) _⦋0⦌),
      (∀ v : zeroIndex 3 ⟶ K.unop, (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈
        Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌))) →
      z ∈ Set.range (((j.app m).app K).app (op ⦋0⦌)))
    (m : ℕ) (z : ((line (pointedSpace T e) m) _⦋1⦌) _⦋0⦌)
    (hz : ∀ i : Fin 2, ((line (pointedSpace T e) m).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) z ∈
        Set.range (((lineMap j m).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    z ∈ Set.range (((lineMap j m).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  refine hvert m _ z fun v => ?_
  let S := sliceFunctor (0 : Fin 3) (zeroIndex 3)
  obtain ⟨w, i, hv⟩ := exists_eq_comp_const v
  obtain ⟨a, ha⟩ := hz i
  exact mem_range_map e j w a ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) z ha v hv

include hC h hj hι in
/-- **Good morphisms lift to the part.** -/
theorem exists_toTens_map_eq
    (hvert : ∀ m K (z : (((pointedSpace T e).obj m).obj K) _⦋0⦌),
      (∀ v : zeroIndex 3 ⟶ K.unop, (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈
        Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌))) →
      z ∈ Set.range (((j.app m).app K).app (op ⦋0⦌)))
    {x y : gammaLevel (hoPointsDiagram hD) 1}
    (f : (Pointings.toTens (hT := hT) (π := j ≫ repointedι T (targetMap T e)) hD ι 1).obj x ⟶
      (Pointings.toTens (hT := hT) (π := j ≫ repointedι T (targetMap T e)) hD ι 1).obj y)
    (hf : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
      L.IsGood ((pointingsOver e hT L j h).point (Pointings.under hD ι x))
        ((pointingsOver e hT L j h).point (Pointings.under hD ι y)) f) :
    ∃ g,
      (Pointings.toTens (hT := hT) (π := j ≫ repointedι T (targetMap T e)) hD ι 1).map g = f := by
  let := (segalDiagram_hoPointsDiagram hT).monoidalCategory
  let ϖ := pointingsOver e hT L j h
  have hR : IsSymmetricMonoidal (pointedSpace T e) := isSymmetricMonoidal_pointedSpace e hT
  have kR : ∀ l : ℕ, SSet.KanComplex ((line (pointedSpace T e) (1 : ℕ)) _⦋l⦌) :=
    (isSegalSpace_firstSlice hR (1 : ℕ)).1
  let Fι := HoPoint.map (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hC (1 : ℕ)) (lineMap ι (1 : ℕ))
  let Fj := HoPoint.map (hZ := isSegalSpace_firstSlice hC (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hR (1 : ℕ)) (lineMap j (1 : ℕ))
  let Fr := HoPoint.map (hZ := isSegalSpace_firstSlice hR (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hT (1 : ℕ))
    (lineMap (repointedι T (targetMap T e)) (1 : ℕ))
  have hA : ∀ K, SSet.KanComplex ((T.obj (1 : ℕ)).obj K) :=
    fun K => (hT.1 _).1.kanComplex_obj 0 K.unop
  have := kanComplex_pointings e hT (1 : ℕ)
  obtain ⟨f₂, hf₂⟩ := (bijective_map_repointedι hA (hZ' := isSegalSpace_firstSlice hT (1 : ℕ))
    (Fj.obj (Fι.obj x)) (Fj.obj (Fι.obj y))).2 f
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective (f₂ : SSet.π₀ (mapSpace _ _ _))
  obtain ⟨hs, ht'⟩ := mem_range_ends (φ := lineMap j (1 : ℕ)) (fun l => hj _ _) t
  obtain ⟨f₁, hf₁⟩ := exists_mapπ₀_eq (φ := lineMap j (1 : ℕ)) (fun l => hj _ _) t
    (mem_range_of_ends e j hvert 1 _ (Fin.forall_fin_two.2 ⟨hs, ht'⟩))
  have hFf : Fr.map (Fj.map f₁) = f :=
    (congrArg (fun w => Fr.map w) (hf₁.trans ht)).trans hf₂
  have himg : arrow ((HoPoint.map (hZ := isSegalSpace_firstSlice hC (1 : ℕ))
      (hZ' := isSegalSpace_firstSlice hT (1 : ℕ))
      (lineMap (j ≫ repointedι T (targetMap T e)) (1 : ℕ))).map f₁) = arrow f :=
    (arrow_map_lineMap_comp hC hR hT j (repointedι T (targetMap T e)) f₁).trans
      (congrArg arrow hFf)
  obtain ⟨g, hg⟩ := ϖ.exists_map_eq_of_isGoodAt hC ι hι hD (x := x) (y := y) f₁ <| by
    refine LabelData.isGoodAt_of_projections _ (ϖ.framed _) fun β => ?_
    rw [segalMorphism_one_eq_id]
    refine isGood_of_arrow_eq (ϖ.arrow_point _) (ϖ.arrow_point _) ?_ hf
    have key : ∀ (G : gammaLevel (hoPointsDiagram hT) 1 ⥤ gammaLevel (hoPointsDiagram hT) 1)
        (_ : G = 𝟭 _) {S U : gammaLevel (hoPointsDiagram hT) 1} (φ : S ⟶ U),
        arrow φ = arrow (G.map φ) := by
      rintro _ rfl S U φ
      rfl
    exact himg.symm.trans (key _ (gammaPr_id 1) _)
  refine ⟨g, arrow_injective ((arrow_map_lineMap_comp hD hC hT ι
    (j ≫ repointedι T (targetMap T e)) g).trans (Eq.trans ?_ himg))⟩
  exact congrArg (fun u => arrow ((HoPoint.map (hZ := isSegalSpace_firstSlice hC (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hT (1 : ℕ))
    (lineMap (j ≫ repointedι T (targetMap T e)) (1 : ℕ))).map u)) hg

include hC h hj hι in
/-- **Exact pairings in the part on good cells of framed pointed objects.** -/
theorem exists_exactPairing_framedPart
    (hc : IsCompleteSegalSpace ((firstDirection T).obj (1 : ℕ)))
    (hvert : ∀ m K (z : (((pointedSpace T e).obj m).obj K) _⦋0⦌),
      (∀ v : zeroIndex 3 ⟶ K.unop, (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈
        Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌))) →
      z ∈ Set.range (((j.app m).app K).app (op ⦋0⦌)))
    (hmem : ∀ (m : ℕ) (z : (pointedObjects T e m) _⦋0⦌),
      z ∈ Set.range (((j.app m).app (op (firstIndex 0))).app (op ⦋0⦌)) ↔
        IsFramedObject e hT L z) :
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram hD) 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := (segalDiagram_hoPointsDiagram hT).monoidalCategory
  let ϖ := pointingsOver e hT L j h
  have := faithful_toTens e j ι hC hD h hj hι
  refine ϖ.exists_exactPairing_part hC hD ι (fun m K => (hι m K).2) (fun {z} p hp => ?_)
    fun {x y} f hf => ?_
  · obtain ⟨w, i, hw⟩ := exists_pointedObject e hT hc p
    have hframed : IsFramedObject e hT L w := by
      refine LabelData.IsFramedAt.congr _ (isFramedAt_of_isFramed p hp) i.symm ?_
      rw [← hw, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨a, rfl⟩ := (hmem 1 w).2 hframed
    have ha : a ∈ ϖ.goodPart (1 : ℕ) (op (firstIndex 0)) := fun v => by
      obtain rfl : v = (sliceFunctor 0 (zeroIndex 3)).map (SimplexCategory.σ (0 : Fin 1)) :=
        hom_firstIndex_zero_ext _ _
      exact ϖ.isGoodCell_σ a
    obtain ⟨d, rfl⟩ := ((hι (1 : ℕ) _).2 a).2 ha
    exact ⟨⟨d⟩, i, hw⟩
  · exact exists_toTens_map_eq e j ι hC hD h hj hι hvert f hf

end BraidedDualizability.FramedPointing

end

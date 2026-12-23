/-
Adjoints of the 1-cells of the part on good cells of framed pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PartChain
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.ArrowClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.FramedObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.LabelLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartArrows

/-!
# Adjoints of the part on good cells

In a presented Tens an arrow is good between framed points when, in frames, it is a bimodule
category of `RigidTens`; its adjoints are then good. The part on good cells is full and injective
on 2-cells over Tens and holds every good arrow between its objects, so its 1-cells have adjoints.

* `BraidedDualizability.FramedPointing.exists_good_adjoints`: good arrows have good adjoints.
* `BraidedDualizability.FramedPointing.admitsAdjointCells_goodPart`: the 1-cells of the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.6.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.HoPoint
  HigherCat.NUpleSimplicialSpace PrTensor PrTensorLemmas CobordismLow.DualLink
  BraidedDualizability.FramedPart BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram

variable {k : Type u} [Field k]

/-- At `⟨1⟩` a morphism is good exactly when it is good as it stands. -/
theorem isGoodAt_one_iff {P : SegalGamma ⥤ Cat.{v, v}} {hP : SegalDiagram P} {E : gammaLevel P 0}
    {L : @LabelData k _ (gammaLevel P 1) _ hP.monoidalCategory} {S S' O O' : gammaLevel P 1}
    {p : LabelData.zeroImage E 1 ⟶ S} {q : LabelData.zeroImage E 1 ⟶ S'} {f : S ⟶ S'}
    (hp : LabelData.IsFramedAt hP L p) (eS : (gammaPr P (𝟙 _)).obj S = O)
    (eS' : (gammaPr P (𝟙 _)).obj S' = O') (F : O ⟶ O')
    (hF : (gammaPr P (𝟙 _)).map f ≫ eqToHom eS' = eqToHom eS ≫ F) :
    LabelData.IsGoodAt hP L p q f ↔
      letI := hP.monoidalCategory
      L.IsGood (LabelData.pointAt hP p (𝟙 _) ≫ eqToHom eS)
        (LabelData.pointAt hP q (𝟙 _) ≫ eqToHom eS') F := by
  let := hP.monoidalCategory
  subst eS eS'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hF ⊢
  subst hF
  refine ⟨fun h => h _, fun h => LabelData.isGoodAt_of_projections hP hp fun β => ?_⟩
  have key : ∀ g : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ), g = 𝟙 _ →
      L.IsGood (LabelData.pointAt hP p g) (LabelData.pointAt hP q g) ((gammaPr P g).map f) := by
    rintro _ rfl
    exact h
  exact key _ (segalMorphism_one_eq_id β)

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (P : TensPresentation k T)
  (L : @LabelData k _ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) _
    (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory)
  (hobj : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ C, L.obj C = TensBridge.label P C)
  (hhom : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ {C D : TensCat k} (M : BimodCatB C D), L.hom M =
      eqToHom (hobj C) ≫ TensBridge.labelHom P M ≫ eqToHom (hobj D).symm)

include hhom

/-- **Good arrows have good adjoints.** -/
theorem exists_good_adjoints {E : gammaLevel (hoPointsDiagram P.monoidal.1) 0}
    {x y : (T.obj (1 : ℕ)).Obj} (c : ((T.obj (1 : ℕ)).homSpace x y).Obj)
    {S S' : gammaLevel (hoPointsDiagram P.monoidal.1) 1}
    (hS : (hoPointsFunctor P.monoidal 1).obj (hoCat.mk x) = S)
    (hS' : (hoPointsFunctor P.monoidal 1).obj (hoCat.mk y) = S')
    {p : LabelData.zeroImage E 1 ⟶ S} {q : LabelData.zeroImage E 1 ⟶ S'} {g : S ⟶ S'}
    (hg : LabelData.IsGoodAt (segalDiagram_hoPointsDiagram P.monoidal.1) L p q g)
    (hc : arrow g = lineClass c) :
    (∃ c' : ((T.obj (1 : ℕ)).homSpace y x).Obj,
      (∀ g' : S' ⟶ S, arrow g' = lineClass c' →
        LabelData.IsGoodAt (segalDiagram_hoPointsDiagram P.monoidal.1) L q p g') ∧
      Nonempty ((markedHom P.complete x y).obj (hoCat.mk c) ⊣
        (markedHom P.complete y x).obj (hoCat.mk c'))) ∧
    ∃ c' : ((T.obj (1 : ℕ)).homSpace y x).Obj,
      (∀ g' : S' ⟶ S, arrow g' = lineClass c' →
        LabelData.IsGoodAt (segalDiagram_hoPointsDiagram P.monoidal.1) L q p g') ∧
      Nonempty ((markedHom P.complete y x).obj (hoCat.mk c') ⊣
        (markedHom P.complete x y).obj (hoCat.mk c)) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  subst hS hS'
  let Φ := hoPointsFunctor P.monoidal 1
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  obtain rfl : g = Φ.map (hoCat.homMk c) :=
    arrow_injective (hc.trans (arrow_hoPointsFunctor_map_homMk P.monoidal c).symm)
  have hid : gammaPr (hoPointsDiagram P.monoidal.1)
      (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor ((hoPointsDiagram P.monoidal.1).map_id _)
  have hgood := fun {a b : gammaLevel (hoPointsDiagram P.monoidal.1) 1}
      {p₁ : LabelData.zeroImage E 1 ⟶ a} {q₁ : LabelData.zeroImage E 1 ⟶ b}
      (hp₁ : LabelData.IsFramedAt (segalDiagram_hoPointsDiagram P.monoidal.1) L p₁) (F : a ⟶ b) =>
    isGoodAt_one_iff (q := q₁) (f := F) hp₁ (Functor.congr_obj hid a) (Functor.congr_obj hid b) F
      (by simp [Functor.congr_hom hid F])
  obtain ⟨a, b, M, hM, h⟩ := (hgood (hg.source _) _).1 hg
  let α := Φ.preimageIso (eqToIso (hobj a.cat).symm ≪≫ a.iso)
  let β := Φ.preimageIso (eqToIso (hobj b.cat).symm ≪≫ b.iso)
  have hα : Φ.map α.hom = eqToHom (hobj a.cat).symm ≫ a.iso.hom := by simp [α]
  have hβ : Φ.map β.hom = eqToHom (hobj b.cat).symm ≫ b.iso.hom := by simp [β]
  have e : α.hom ≫ hoCat.homMk c = hoCat.homMk (P.one M) ≫ β.hom := by
    apply Φ.map_injective
    rw [Φ.map_comp, Φ.map_comp, hα, hβ, Category.assoc, h, hhom]
    simp [TensBridge.labelHom, Φ]
  have back : ∀ (c' : ((T.obj (1 : ℕ)).homSpace y x).Obj) (N : BimodCatB b.cat a.cat),
      IsRigidTensOneCell N → β.hom ≫ hoCat.homMk c' = hoCat.homMk (P.one N) ≫ α.hom →
      ∀ g' : Φ.obj (hoCat.mk y) ⟶ Φ.obj (hoCat.mk x), arrow g' = lineClass c' →
        LabelData.IsGoodAt (segalDiagram_hoPointsDiagram P.monoidal.1) L q p g' := by
    intro c' N hN e' g' hg'
    obtain rfl : g' = Φ.map (hoCat.homMk c') :=
      arrow_injective (hg'.trans (arrow_hoPointsFunctor_map_homMk P.monoidal c').symm)
    refine (hgood (hg.target _) _).2 ⟨b, a, N, hN, ?_⟩
    have e'' := congrArg Φ.map e'
    rw [Φ.map_comp, Φ.map_comp, hα, hβ, Category.assoc] at e''
    rw [hhom, Category.assoc, Category.assoc, ← e'']
    simp
  obtain ⟨⟨c₁, N₁, hN₁, e₁, A₁⟩, c₂, N₂, hN₂, e₂, A₂⟩ :=
    RigidTensField.exists_adjunctions_of_good P α β c M hM e
  exact ⟨⟨c₁, back c₁ N₁ hN₁ e₁, A₁⟩, c₂, back c₂ N₂ hN₂ e₂, A₂⟩

omit hhom

/-- A map into the shape of 2-cells from a shape without second direction factors through one of
the two ends. -/
theorem exists_end_factor {K : Fin 3 → SimplexCategory} (hK : K 1 = ⦋0⦌)
    (v : K ⟶ (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌)) :
    ∃ (i : Fin 2) (w : K ⟶ (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)),
      w ≫ (cellIndexFunctor 1 3).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
        v := by
  have h : ∀ f : K 1 ⟶ ⦋1⦌, ∃ (i : Fin 2) (w : K 1 ⟶ ⦋0⦌),
      w ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i = f := by
    rw [hK]
    exact fun f => ⟨f.toOrderHom 0, 𝟙 _,
      (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero f).symm⟩
  obtain ⟨i, w, hw⟩ := h (v 1)
  refine ⟨i, Fin.cases (v 0) (Fin.cases w (Fin.cases (v 2) finZeroElim)), funext fun l => ?_⟩
  fin_cases l
  · exact Category.comp_id (v 0)
  · exact hw
  · exact Category.comp_id (v 2)

/-- A component inclusion onto the points all whose restrictions of a shape without second
direction are in a given set is full on cells. -/
theorem fullOnCells_of_shape {X X' : NUpleSimplicialSpace.{v} 3} (φ : X' ⟶ X)
    (hφ : ∀ K, IsComponentInclusion (φ.app K)) {K₀ : Fin 3 → SimplexCategory}
    (hK₀ : K₀ 1 = ⦋0⦌) (Q : Set ((X.obj (op K₀)) _⦋0⦌))
    (hQ : ∀ K z, z ∈ Set.range ((φ.app K).app (op ⦋0⦌)) ↔
      ∀ v : K₀ ⟶ K.unop, (X.map v.op).app (op ⦋0⦌) z ∈ Q) :
    FullOnCells (Bridge.cellsMap 1 φ) := by
  refine fullOnCells_of_componentInclusion (fun _ _ => hφ _) fun z hz => (hQ _ z).2 fun v => ?_
  obtain ⟨i, w, rfl⟩ := exists_end_factor hK₀ v
  rw [op_comp, Functor.map_comp]
  exact (hQ _ _).1 (hz i) w

/-- Restrictions of points in an image are in the image. -/
theorem mem_range_app_map {X X' : NUpleSimplicialSpace.{v} 3} (φ : X' ⟶ X)
    {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') {z : (X.obj K) _⦋0⦌}
    (hz : z ∈ Set.range ((φ.app K).app (op ⦋0⦌))) :
    (X.map f).app (op ⦋0⦌) z ∈ Set.range ((φ.app K').app (op ⦋0⦌)) := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨(X'.map f).app (op ⦋0⦌) c, congrArg (fun t => t.app (op ⦋0⦌) c) (φ.naturality f)⟩

/-- The edge of an image of an arrow. -/
theorem edgeClass_map_mk {Z Z' : SimplicialObject SSet.{v}} (φ : Z ⟶ Z') {x y : (Z _⦋0⦌) _⦋0⦌}
    (t : (mapSpace Z x y) _⦋0⦌) :
    (HoArrow.map φ (⟨x, y, SSet.π₀.mk t⟩ : HoArrow Z)).edgeClass =
      SSet.π₀.mk ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) t)) :=
  ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ t)).trans (SSet.mapπ₀_mk _ _)).trans
    (congrArg SSet.π₀.mk (fst_map_app _ _ _ _ _ t))

/-- Images of arrows of the part on good cells are good. -/
theorem Pointings.isGoodAt_map_part {C T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {hT : IsSymmetricMonoidal T}
    {L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
      (segalDiagram_hoPointsDiagram hT).monoidalCategory}
    {π : C ⟶ T} {E : gammaLevel (hoPointsDiagram hT) 0}
    [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)] (ϖ : Pointings hT L π E) (hC : IsSymmetricMonoidal C)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (hD : IsSymmetricMonoidal D) (ι : D ⟶ C) {m : ℕ}
    (hι : ∀ z, z ∈ Set.range (((ι.app m).app (op (Pointings.cellShape 2))).app (op ⦋0⦌)) →
      z ∈ ϖ.goodPart m (op (Pointings.cellShape 2)))
    {p q : gammaLevel (hoPointsDiagram hD) m} (f : p ⟶ q) :
    LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L
      (ϖ.pt (((lineMap ι m).app (op ⦋0⦌)).app (op ⦋0⦌) p.point))
      (ϖ.pt (((lineMap ι m).app (op ⦋0⦌)).app (op ⦋0⦌) q.point))
      ((HoPoint.map (hZ := isSegalSpace_firstSlice hC m) (hZ' := isSegalSpace_firstSlice hT m)
        (lineMap π m)).map ((HoPoint.map (hZ := isSegalSpace_firstSlice hD m)
          (hZ' := isSegalSpace_firstSlice hC m) (lineMap ι m)).map f)) := by
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective (f : SSet.π₀ (mapSpace (line D m) p.point q.point))
  let e : ((line D m) _⦋1⦌) _⦋0⦌ := (hoPullback.fst _ _).app (op ⦋0⦌) t
  let z := ((lineMap ι m).app (op ⦋1⦌)).app (op ⦋0⦌) e
  refine (ϖ.isGoodAt_map_iff hC _ (z := z) ?_).2 ?_
  · refine (edgeClass_map_mk (lineMap ι m) t).symm.trans ?_
    rw [ht]
    rfl
  · have hz := hι z ⟨e, rfl⟩ (𝟙 (Pointings.cellShape 2))
    have hid : ((C.obj m).map (𝟙 (Pointings.cellShape 2)).op).app (op ⦋0⦌) z = z :=
      congrArg (fun g => g.app (op ⦋0⦌) z) ((C.obj m).map_id (op (Pointings.cellShape 2)))
    rwa [hid] at hz

/-- Arrows between objects of a part on vertices are arrows of the part. -/
theorem exists_hoArrow_lift {C R : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (j : C ⟶ R)
    {m : SegalGamma} (hj : ∀ K, IsComponentInclusion ((j.app m).app K))
    (hjv : ∀ K (z : ((R.obj m).obj K) _⦋0⦌),
      (∀ v : zeroIndex 3 ⟶ K.unop, ((R.obj m).map v.op).app (op ⦋0⦌) z ∈
        Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌))) →
      z ∈ Set.range (((j.app m).app K).app (op ⦋0⦌)))
    {p q : ((line C m) _⦋0⦌) _⦋0⦌} (a : HoArrow (line R m))
    (hs : a.src = ((lineMap j m).app (op ⦋0⦌)).app (op ⦋0⦌) p)
    (ht : a.tgt = ((lineMap j m).app (op ⦋0⦌)).app (op ⦋0⦌) q) :
    ∃ k, HoArrow.map (lineMap j m) (⟨p, q, k⟩ : HoArrow (line C m)) = a := by
  obtain ⟨x, y, c⟩ := a
  change x = _ at hs
  change y = _ at ht
  subst hs ht
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨ends₀, ends₁⟩ := mem_range_ends (φ := lineMap j m) (fun _ => hj _) t
  obtain ⟨k, hk⟩ := exists_mapπ₀_eq (φ := lineMap j m) (fun _ => hj _) t
    (hjv _ _ fun v => by
      obtain ⟨i, w, rfl⟩ := exists_vertex_factor (0 : Fin 3) (zeroIndex 3)
        (T := Fin 2) (a := fun _ => ⦋0⦌) (fun i => SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        (fun x => ⟨x.toOrderHom 0, 𝟙 _,
          (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero x).symm⟩) v
      rw [op_comp, Functor.map_comp]
      fin_cases i
      · exact mem_range_app_map (j.app m) w.op ends₀
      · exact mem_range_app_map (j.app m) w.op ends₁)
  exact ⟨k, congrArg (fun c => (⟨_, _, c⟩ : HoArrow (line R m))) hk⟩

/-- The image of the source of a class under two maps of first directions. -/
theorem src_lineClass_eq {X Y Z : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) {x y : (X.obj (1 : ℕ)).Obj}
    (r : ((Z.obj (1 : ℕ)).homSpace (objMap (ψ.app (1 : ℕ)) (objMap (φ.app (1 : ℕ)) x))
      (objMap (ψ.app (1 : ℕ)) (objMap (φ.app (1 : ℕ)) y))).Obj) :
    (lineClass r).src = ((lineMap ψ (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((lineMap φ (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌) (linePoint x)) ∧
      (lineClass r).tgt = ((lineMap ψ (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((lineMap φ (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌) (linePoint y)) :=
  ⟨((congrArg _ (lineMap_linePoint φ x)).trans (lineMap_linePoint ψ _)).symm,
    ((congrArg _ (lineMap_linePoint φ y)).trans (lineMap_linePoint ψ _)).symm⟩

variable (e : (((firstDirection T).obj (0 : ℕ)) _⦋0⦌) _⦋0⦌)

omit P L in
/-- Every arrow between images under the change of objects is an image, up to paths. -/
theorem exists_repointed_arrow (hT : IsSymmetricMonoidal T)
    {x y : ((pointedSpace T e).obj (1 : ℕ)).Obj}
    (c : ((T.obj (1 : ℕ)).homSpace (objMap ((repointedι T (targetMap T e)).app (1 : ℕ)) x)
      (objMap ((repointedι T (targetMap T e)).app (1 : ℕ)) y)).Obj) :
    ∃ r : (((pointedSpace T e).obj (1 : ℕ)).homSpace x y).Obj,
      HoArrow.map (lineMap (repointedι T (targetMap T e)) (1 : ℕ)) (lineClass r) = lineClass c := by
  have : SSet.KanComplex ((pointings T e).obj (1 : ℕ)) := kanComplex_pointings e hT (1 : ℕ)
  obtain ⟨r₀, hr⟩ := (isWeakEquivalence_homSpaceMap_repointedι (g := targetMap T e)
    (j := ((1 : ℕ) : SegalGamma)) (fun K => (hT.1 (1 : ℕ)).1.kanComplex_obj 0 K.unop)
    x y (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk c)
  obtain ⟨r, rfl⟩ := SSet.π₀.mk_surjective r₀
  rw [SSet.mapπ₀_mk] at hr
  exact ⟨r, (lineClass_map _ r).trans (congrArg (fun k => HoArrow.map _ (⟨_, _, k⟩ :
    HoArrow (T.obj (1 : ℕ)).zeroSlice)) hr)⟩

/-- A part of a change of objects is injective on cells, at a dimension written as a successor. -/
theorem injectiveOnCells_part_repointedι {N : ℕ} (hN : 0 < N)
    {A C D : SegalGamma ⥤ NUpleSimplicialSpace.{v} (N + 1)} {Q : SegalGamma ⥤ SSet.{v}}
    {g : Q ⟶ A ⋙ objectSpace N} {ι : D ⟶ C} {j : C ⟶ repointed A g} {m : SegalGamma}
    [SSet.KanComplex (Q.obj m)] (hA : IsNUpleSegal (A.obj m)) (hC : IsNUpleSegal (C.obj m))
    (hι : ∀ K, IsComponentInclusion ((ι.app m).app K))
    (hj : ∀ K, IsComponentInclusion ((j.app m).app K)) :
    InjectiveOnCells (Bridge.cellsMap 1 ((ι ≫ j ≫ repointedι A g).app m)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact injectiveOnCells_cellsMap_comp_comp _ _ _ hι hC
    (injectiveOnCells_of_componentInclusion (fun _ _ => hj _)
      fun a => (isNUpleSegal_repointed hA).isSegalSpace_cells_row (by omega) a)
    (injectiveOnCells_cellsMap_repointedι hA)

/-- A map fully on cells twice followed by a change of objects is full on cells. -/
theorem fullOnCells_comp_repointedι {N : ℕ} (hN : 0 < N)
    {A C D : SegalGamma ⥤ NUpleSimplicialSpace.{v} (N + 1)} {Q : SegalGamma ⥤ SSet.{v}}
    {g : Q ⟶ A ⋙ objectSpace N} {ι : D ⟶ C} {j : C ⟶ repointed A g} {m : SegalGamma}
    [SSet.KanComplex (Q.obj m)] (hA : IsNUpleSegal (A.obj m))
    (hι : FullOnCells (Bridge.cellsMap 1 (ι.app m)))
    (hj : FullOnCells (Bridge.cellsMap 1 (j.app m))) :
    FullOnCells (Bridge.cellsMap 1 ((ι ≫ j ≫ repointedι A g).app m)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, cellsMap_comp, cellsMap_comp]
  exact hι.comp (hj.comp (bijectiveOnCells_cellsMap_repointedι hA).fullOnCells)

variable {e} {C : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {j : C ⟶ pointedSpace T e}
  [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)]
  (h : ∀ (m : ℕ) (a : ((line C m) _⦋0⦌) _⦋0⦌),
    IsFramedObject e P.monoidal.1 L (pointedBelow e j a))
  (hC : IsSymmetricMonoidal C) (hj : ∀ m K, IsComponentInclusion ((j.app m).app K))
  (hjv : ∀ m K (z : (((pointedSpace T e).obj m).obj K) _⦋0⦌),
    (∀ v : zeroIndex 3 ⟶ K.unop, (((pointedSpace T e).obj m).map v.op).app (op ⦋0⦌) z ∈
      Set.range (((j.app m).app (op (zeroIndex 3))).app (op ⦋0⦌))) →
    z ∈ Set.range (((j.app m).app K).app (op ⦋0⦌)))
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {ι : D ⟶ C}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ (pointingsOver e P.monoidal.1 L j h).goodPart m K)
  (hD : IsSymmetricMonoidal D)

include hC hj hι in
/-- The part is injective on cells over Tens. -/
theorem injectiveOnCells_goodPart :
    InjectiveOnCells (Bridge.cellsMap 1
      ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ))) := by
  have : SSet.KanComplex ((pointings T e).obj (1 : ℕ)) :=
    kanComplex_pointings e P.monoidal.1 (1 : ℕ)
  exact injectiveOnCells_part_repointedι (N := 2) Nat.two_pos (P.monoidal.1.1 _).1 (hC.1 _).1
    (fun K => (hι _ K).1) fun K => hj _ K

include hj hjv hι in
/-- The part is full on cells over Tens. -/
theorem fullOnCells_goodPart :
    FullOnCells (Bridge.cellsMap 1 ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ))) := by
  have : SSet.KanComplex ((pointings T e).obj (1 : ℕ)) :=
    kanComplex_pointings e P.monoidal.1 (1 : ℕ)
  have h₁ := fullOnCells_of_shape (ι.app (1 : ℕ)) (fun K => (hι _ K).1)
    (K₀ := Pointings.cellShape 2) rfl {z | (pointingsOver e P.monoidal.1 L j h).IsGoodCell z}
    fun K z => (hι _ K).2 z
  have h₂ := fullOnCells_of_shape (j.app (1 : ℕ)) (fun K => hj _ K) (K₀ := zeroIndex 3) rfl
    (Set.range (((j.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)))
    fun K z => ⟨fun hz v => mem_range_app_map _ v.op hz, hjv _ K z⟩
  exact fullOnCells_comp_repointedι (N := 2) Nat.two_pos (P.monoidal.1.1 _).1 h₁ h₂

include hC hj hjv hι hD

/-- An arrow of Tens good between two objects of the part is, up to isomorphism, the image of an
arrow of the part. -/
theorem exists_arrow_iso_of_good {x y : (D.obj (1 : ℕ)).Obj}
    (c' : ((T.obj (1 : ℕ)).homSpace
      (objMap ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ)) y)
      (objMap ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ)) x)).Obj)
    (hgood : ∀ g', arrow g' = lineClass c' → LabelData.IsGoodAt
      (segalDiagram_hoPointsDiagram P.monoidal.1) L
      ((pointingsOver e P.monoidal.1 L j h).pt
        (((lineMap ι (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌) (linePoint y)))
      ((pointingsOver e P.monoidal.1 L j h).pt
        (((lineMap ι (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌) (linePoint x))) g') :
    ∃ w : ((D.obj (1 : ℕ)).homSpace y x).Obj,
      Nonempty ((markedHom P.complete _ _).obj (hoCat.mk (objMap (homSpaceMap
          ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ)) y x) w)) ≅
        (markedHom P.complete _ _).obj (hoCat.mk c')) := by
  let ϖ := pointingsOver e P.monoidal.1 L j h
  obtain ⟨r, hr⟩ := exists_repointed_arrow e P.monoidal.1
    (x := objMap (j.app (1 : ℕ)) (objMap (ι.app (1 : ℕ)) y))
    (y := objMap (j.app (1 : ℕ)) (objMap (ι.app (1 : ℕ)) x)) c'
  obtain ⟨k, hk⟩ := exists_hoArrow_lift j (fun K => hj _ K) (fun K z => hjv _ K z)
    (p := ((lineMap ι (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌) (linePoint y))
    (q := ((lineMap ι (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌) (linePoint x)) (lineClass r)
    (src_lineClass_eq ι j r).1 (src_lineClass_eq ι j r).2
  have hπ : HoArrow.map (lineMap (j ≫ repointedι T (targetMap T e)) (1 : ℕ))
      (⟨_, _, k⟩ : HoArrow (line C (1 : ℕ))) = lineClass c' :=
    (HoArrow.map_map (lineMap j (1 : ℕ))
      (lineMap (repointedι T (targetMap T e)) (1 : ℕ)) _).symm.trans
      ((congrArg (HoArrow.map _) hk).trans hr)
  obtain ⟨fD, hfD⟩ := ϖ.exists_map_eq_of_isGoodAt hC ι hι hD (x := ⟨linePoint y⟩)
    (y := ⟨linePoint x⟩) k (hgood _ hπ)
  obtain ⟨w, hw⟩ := exists_lineClass_eq (arrow fD) (x := y) (y := x) rfl rfl
  have hw' : HoArrow.map (lineMap ι (1 : ℕ)) (arrow fD) = ⟨_, _, k⟩ := congrArg arrow hfD
  have hF : lineClass (objMap (homSpaceMap
      ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ)) y x) w) = lineClass c' :=
    (lineClass_map (ι ≫ j ≫ repointedι T (targetMap T e)) w).symm.trans
      ((congrArg (HoArrow.map _) hw).trans ((HoArrow.map_map (lineMap ι (1 : ℕ))
        (lineMap (j ≫ repointedι T (targetMap T e)) (1 : ℕ)) _).symm.trans
        ((congrArg (HoArrow.map _) hw').trans hπ)))
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  exact ⟨w, RigidTensField.nonempty_iso_markedHom_of_homMk_eq P.complete
    ((hoPointsFunctor P.monoidal 1).map_injective (arrow_injective
      ((arrow_hoPointsFunctor_map_homMk P.monoidal _).trans (hF.trans
        (arrow_hoPointsFunctor_map_homMk P.monoidal c').symm))))⟩

include hhom in
/-- **Adjoints of the 1-cells of the part on good cells.** -/
theorem admitsAdjointCells_goodPart : AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 1) := by
  let ϖ := pointingsOver e P.monoidal.1 L j h
  refine admitsAdjointCells_one_of_markedHom P.complete (hD.1 _) _
    (injectiveOnCells_goodPart P L h hC hj hι) (fullOnCells_goodPart P L h hj hjv hι)
    fun x y u => ?_
  obtain ⟨f, hfu⟩ := HoPoint.exists_arrow_eq (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
    (lineClass u) (p := ⟨linePoint x⟩) (q := ⟨linePoint y⟩) rfl rfl
  let Mι := HoPoint.map (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hC (1 : ℕ)) (lineMap ι (1 : ℕ))
  let Mπ := HoPoint.map (hZ := isSegalSpace_firstSlice hC (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice P.monoidal.1 (1 : ℕ))
    (lineMap (j ≫ repointedι T (targetMap T e)) (1 : ℕ))
  have hg := ϖ.isGoodAt_map_part hC hD ι (fun z => ((hι _ _).2 z).1) f
  have harr : arrow (Mπ.map (Mι.map f)) = lineClass (objMap (homSpaceMap
      ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ)) x y) u) :=
    (congrArg (fun a => HoArrow.map _ (HoArrow.map _ a)) hfu).trans
      ((HoArrow.map_map _ _ _).trans (lineClass_map (ι ≫ j ≫ repointedι T (targetMap T e)) u))
  obtain ⟨⟨c₁, hc₁, ⟨A₁⟩⟩, c₂, hc₂, ⟨A₂⟩⟩ := exists_good_adjoints P L hobj hhom
    (objMap (homSpaceMap ((ι ≫ j ≫ repointedι T (targetMap T e)).app (1 : ℕ)) x y) u)
    (S := Mπ.obj (Mι.obj ⟨linePoint x⟩)) (S' := Mπ.obj (Mι.obj ⟨linePoint y⟩))
    (congrArg HoPoint.mk (lineMap_linePoint (ι ≫ j ≫ repointedι T (targetMap T e)) x).symm)
    (congrArg HoPoint.mk (lineMap_linePoint (ι ≫ j ≫ repointedι T (targetMap T e)) y).symm)
    hg harr
  obtain ⟨w₁, ⟨i₁⟩⟩ := exists_arrow_iso_of_good P L h hC hj hjv hι hD c₁ hc₁
  obtain ⟨w₂, ⟨i₂⟩⟩ := exists_arrow_iso_of_good P L h hC hj hjv hι hD c₂ hc₂
  exact ⟨⟨w₁, ⟨A₁.ofIsoRight i₁.symm⟩⟩, w₂, ⟨A₂.ofIsoLeft i₂.symm⟩⟩

end BraidedDualizability.FramedPointing

end

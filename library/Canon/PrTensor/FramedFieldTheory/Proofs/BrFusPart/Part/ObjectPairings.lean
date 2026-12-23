/-
Exact pairings of the objects of the part of a pointed space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.LabelledMorphisms
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedFrames
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodFolds
import Canon.PrTensor.Presentation.Proofs.Duals.LabelledInverse

/-!
# Duals of the objects of the part of a pointed space

Let `R` contain the reverses of its objects and the algebras on them, and let `D` be the part of
the pointed space on valid 1-cells. Its objects carry points, multiplicative under the comparisons
of products, their frames reach every object of `R`, and labelled morphisms lift between frames.
So every object of `D` is in an exact pairing.

* `BraidedDualizability.RigidField.arrow_pointAt_objectPoint`: images of points.
* `BraidedDualizability.RigidField.exists_iso_of_π₀_eq`: objects with points in one component.
* `BraidedDualizability.RigidField.exists_exactPairing_pointedPart`: the pairings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.HoPoint HigherCat.NUpleSimplicialSpace HigherCat.SegalDiagram PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal
open BraidedDualizability.FramedPointing (line lineMap lineAct hoPointsMap)
open BraidedDualizability.TensBridge.LabelData (zeroImage unitAt pointAt tensorPoint
  tensorPoint_fold)
open scoped Bicategory

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hD : IsSymmetricMonoidal D)
  {ι : D ⟶ pointed P hP R}

/-- Morphisms carried by a faithful functor to mutually inverse ones, seen from fixed
isomorphisms, are inverse. -/
theorem exists_iso_of_comp_map {C C' : Type*} [Category C] [Category C'] (G : C ⥤ C') [G.Faithful]
    {x y : C} {o : C'} (i : o ≅ G.obj x) (j : o ≅ G.obj y) (f : x ⟶ y) (g : y ⟶ x)
    (hf : i.hom ≫ G.map f = j.hom) (hg : j.hom ≫ G.map g = i.hom) :
    ∃ s : x ≅ y, s.hom = f :=
  ⟨⟨f, g, G.map_injective (by rw [G.map_comp, G.map_id, ← cancel_epi i.hom, reassoc_of% hf, hg,
      Category.comp_id]),
    G.map_injective (by rw [G.map_comp, G.map_id, ← cancel_epi j.hom, reassoc_of% hg, hf,
      Category.comp_id])⟩, rfl⟩

/-- A morphism moved along two isomorphisms and carried. -/
theorem comp_map_comp_carry {C C' : Type*} [Category C] [Category C'] (G : C ⥤ C') {z z' x : C}
    {o c : C'} {p : o ⟶ G.obj z} (t : z ≅ x) {s : z ≅ z'} {q : o ⟶ G.obj z'} {a : o ⟶ c}
    (h : G.obj z' = c) (hs : p ≫ G.map s.hom = q) (hq : a ≫ eqToHom h.symm = q) :
    (p ≫ G.map t.hom) ≫ G.map (t.symm ≪≫ s).hom ≫ eqToHom h = a := by
  subst h hq
  simpa using hs

/-- A morphism lifted between moved isomorphisms, moved back. -/
theorem map_conj_eq {C C' : Type*} [Category C] [Category C'] (G : C ⥤ C') {z z' x y : C}
    {o o' : C'} (i : o ≅ G.obj x) (j : o' ≅ G.obj y) (t : z ≅ x) (t' : z' ≅ y) {f : z ⟶ z'}
    {E : o ⟶ o'}
    (hf : (i ≪≫ G.mapIso t.symm).hom ≫ G.map f = E ≫ (j ≪≫ G.mapIso t'.symm).hom) :
    G.map (t.inv ≫ f ≫ t'.hom) = i.inv ≫ E ≫ j.hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc] at hf
  rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, G.map_comp, G.map_comp, reassoc_of% hf]
  simp [← G.map_comp]

/-- A morphism followed by an equality has its arrow. -/
theorem arrow_comp_eqToHom_eq {Z : SimplicialObject SSet.{u + 1}} {hZ : IsSegalSpace Z}
    {p q q' : HoPoint hZ} (f : p ⟶ q) (h : q = q') : arrow (f ≫ eqToHom h) = arrow f := by
  subst h
  simp

variable (ι) in
/-- **The image of the point of an object is the point of the image.** -/
theorem arrow_pointAt_objectPoint {m : ℕ} (g : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌) :
    arrow (pointAt (segalDiagram_hoPointsDiagram P.monoidal.1) (objectPoint hD ι b) g) =
      arrow (pointOf hD ι (((lineAct D g).app (op ⦋0⦌)).app (op ⦋0⦌) b)) := by
  refine FramedPointing.arrow_comp_congr ?_ (arrow_objectPoint_map hD ι b g)
  simp only [unitAt, FramedPointing.Pointings.unitOne, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, Category.assoc, eqToHom_trans]
  exact (arrow_comp_eqToHom_eq _ _).trans (arrow_comp_eqToHom_eq _ _).symm

variable (ι) in
/-- The point of the image of an object is the image of its point. -/
theorem pointAt_objectPoint {m : ℕ} (g : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (W : gammaLevel (hoPointsDiagram hD) m) :
    pointAt (segalDiagram_hoPointsDiagram P.monoidal.1) (objectPoint hD ι W.point) g ≫
        eqToHom (gammaFunctor_obj
          (hoPointsMap hD P.monoidal.1 (ι ≫
              repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))) g W).symm =
      pointOf hD ι ((gammaPr (hoPointsDiagram hD) g).obj W).point :=
  arrow_injective ((arrow_comp_eqToHom_eq _ _).trans (arrow_pointAt_objectPoint hD ι g W.point))

variable (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
  ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
    z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)
  (hR : DualLabels.HasBopCells R) (hL : PartLaws P hP R (topSet A))

include hι hR hL in
/-- Objects with points in one component are isomorphic, point to point. -/
theorem exists_iso_of_π₀_eq {b b' : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌}
    (h : SSet.π₀.mk (objectNew (pointSpaceTarget P hP R) ι b) =
      SSet.π₀.mk (objectNew (pointSpaceTarget P hP R) ι b')) :
    ∃ s : (⟨b⟩ : gammaLevel (hoPointsDiagram hD) 1) ≅ ⟨b'⟩,
      pointOf hD ι b ≫ (gammaFunctor
        (hoPointsMap hD P.monoidal.1 (ι ≫
            repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))) 1).map s.hom =
          pointOf hD ι b' := by
  let G := gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
      repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))) 1
  have := faithful_part hι hL hD
  obtain ⟨X, v, ⟨hv⟩⟩ := exists_objectFrame (ι := ι) b
  obtain ⟨v', ⟨hv'⟩⟩ := exists_frame_of_π₀_eq
    (π₀_mk_app_eq ((pointSpaceι P hP R).app (1 : ℕ)) h) v hv
  obtain ⟨f, hf⟩ := exists_map_eq_of_label hι hR hL hD v hv v' hv'
    (⟨CentralAlg.regular X.1, R.one_regular X.2⟩ : R.One X X)
  obtain ⟨f', hf'⟩ := exists_map_eq_of_label hι hR hL hD v' hv' v hv
    (⟨CentralAlg.regular X.1, R.one_regular X.2⟩ : R.One X X)
  have hone := Objects.arrLabel_regular P (⟨X.1, trivial⟩ : (⊤ : SubBrTens k).Obj)
  replace hf : (objectFrameIso hD ι b v).hom ≫ G.map f = (objectFrameIso hD ι b' v').hom :=
    hf.trans ((congrArg (· ≫ _) hone).trans (Category.id_comp _))
  replace hf' : (objectFrameIso hD ι b' v').hom ≫ G.map f' = (objectFrameIso hD ι b v).hom :=
    hf'.trans ((congrArg (· ≫ _) hone).trans (Category.id_comp _))
  obtain ⟨s, rfl⟩ := exists_iso_of_comp_map G _ _ f f' hf hf'
  exact ⟨s, (congrArg (· ≫ G.map s.hom) (comp_objectFrameIso hD ι b v hv)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hf))).trans (comp_objectFrameIso hD ι b' v' hv').symm))⟩

include hι hR in
/-- Every component of the points has an object of the part. -/
theorem exists_objectNew_eq {m : ℕ} (q : ((pointSpace P hP R).obj m) _⦋0⦌) :
    ∃ b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk (objectNew (pointSpaceTarget P hP R) ι b) = SSet.π₀.mk q := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_part_objectNew hι hR (m : SegalGamma)).bijective_mapπ₀.2
    (SSet.π₀.mk q)
  obtain ⟨b, rfl⟩ := c.mk_surjective
  exact ⟨b, (SSet.mapπ₀_mk _ b).symm.trans hc⟩

include hι hR hL in
/-- Two objects are the projections of an object at `⟨2⟩`, up to the components of their
points. -/
theorem exists_objectNew_pair (b b' : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌) :
    ∃ w : ((line D (2 : ℕ)) _⦋0⦌) _⦋0⦌, ∀ β : Fin 2,
      SSet.π₀.mk (objectNew (pointSpaceTarget P hP R) ι
        (((lineAct D (SegalGamma.segalMorphism 2 β)).app (op ⦋0⦌)).app (op ⦋0⦌) w)) =
      SSet.π₀.mk (![objectNew (pointSpaceTarget P hP R) ι b,
        objectNew (pointSpaceTarget P hP R) ι b'] β) := by
  let Q := pointSpace P hP R
  let q := ![objectNew (pointSpaceTarget P hP R) ι b, objectNew (pointSpaceTarget P hP R) ι b']
  let t := SSet.yonedaEquiv (Limits.Pi.lift fun β : Fin 2 =>
    (SSet.const (q β) : Δ[0] ⟶ Q.obj (1 : ℕ)))
  obtain ⟨c, hc⟩ := (isWeakEquivalence_pointSpace P hP R P.monoidal.1 hL.points_segal 2
    ).bijective_mapπ₀.2 (SSet.π₀.mk t)
  obtain ⟨q₂, rfl⟩ := c.mk_surjective
  obtain ⟨w, hw⟩ := exists_objectNew_eq hι hR q₂
  refine ⟨w, fun β => ?_⟩
  rw [objectNew_map (pointSpaceTarget P hP R) ι (SegalGamma.segalMorphism 2 β) w]
  refine (π₀_mk_app_eq _ hw).trans ?_
  refine ((congrArg SSet.π₀.mk ?_).trans
    (π₀_mk_app_eq (Limits.Pi.π (fun _ : Fin 2 => Q.obj (1 : ℕ)) β)
      ((SSet.mapπ₀_mk _ q₂).symm.trans hc))).trans (congrArg SSet.π₀.mk ?_)
  · exact (congrArg (fun f : Q.obj (2 : ℕ) ⟶ Q.obj (1 : ℕ) => f.app (op ⦋0⦌) q₂)
      (Limits.Pi.lift_π (fun β : Fin 2 => Q.map (SegalGamma.segalMorphism 2 β)) β)).symm
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Limits.Pi.lift_π]
    exact SSet.yonedaEquiv_const _

include hι hR in
/-- Every object of `R` frames an object of the part. -/
theorem exists_objectFrame_of_obj (hL : PartLaws P hP R (topSet A)) (X : R.Obj) :
    ∃ (b : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌) (v : Bicategory.Equivalence
        (labelObj P (markedComparison P.complete) (labelIndex P X))
        (⟨pointEnd (objectVertex ι b)⟩ : levelHomotopyBicat P.complete.1.1)),
      Nonempty (labelHom P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) (labelIndex P X)) ≫ v.hom ≅
          unitArr P hP (objectVertex ι b)) := by
  obtain ⟨z, v, ⟨hv⟩⟩ := exists_framed_vertex P hP X
  have hz : IsPointAt P hP R z := isPointAt_one hL.points_segal
    ⟨{ obj := labelIndex P X, mem := X.2, equiv := v, iso := hv }⟩
  obtain ⟨b, hb⟩ := exists_objectNew_eq hι hR (pointVertex P hP R z hz)
  have hq : ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (pointVertex P hP R z hz) = z :=
    componentsFunctorι_componentsVertex (map_mem_pointSet P hP R) z _
  exact ⟨b, exists_frame_of_π₀_eq (((congrArg SSet.π₀.mk hq).symm).trans
    (π₀_mk_app_eq ((pointSpaceι P hP R).app (1 : ℕ)) hb.symm)) v hv⟩

variable (ι) in
/-- The point of the unit is the comparison of the units. -/
theorem pointOf_unit :
    pointOf hD ι (segalDiagram_hoPointsDiagram hD).unitObj.point =
      (unitComparison (hoPointsMap hD P.monoidal.1 (ι ≫
          repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
        (segalDiagram_hoPointsDiagram hD) (segalDiagram_hoPointsDiagram P.monoidal.1)).hom := by
  let hPd := segalDiagram_hoPointsDiagram P.monoidal.1
  let E := unitPoint P e
  let α := hoPointsMap hD P.monoidal.1 (ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))
  let W := (segalDiagram_hoPointsDiagram hD).lift (Fin.elim0 : Fin 0 → _)
  have hE : E = zeroImage E 0 := by
    rw [zeroImage, SegalGamma.hom_zero_ext (SegalGamma.unitHom ((0 : ℕ) : SegalGamma))
      (@CategoryStruct.id SegalGamma _ (0 : ℕ))]
    exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((hoPointsDiagram P.monoidal.1).map_id _)) E).symm
  have h₁ : pointAt hPd (objectPoint hD ι W.point) gammaFromZero =
      (gammaPr (hoPointsDiagram P.monoidal.1) gammaFromZero).map
        ((hPd.zeroIso (hPd.lift Fin.elim0) E).hom ≫ eqToHom hE ≫ objectPoint hD ι W.point) := by
    simp [pointAt, unitAt, eqToHom_map]
    rfl
  refine (pointAt_objectPoint hD ι gammaFromZero W).symm.trans ?_
  rw [h₁, hPd.zero_hom_ext ((hPd.zeroIso (hPd.lift Fin.elim0) E).hom ≫ eqToHom hE ≫
    objectPoint hD ι W.point) (hPd.zeroIso (hPd.lift Fin.elim0) ((gammaFunctor α 0).obj W)).hom]
  rfl

include hι hR hL in
/-- The product of two points is a point. -/
theorem exists_point_tensor (b b' : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌)
    {x y : gammaLevel (hoPointsDiagram hD) 1} (t : (⟨b⟩ : gammaLevel (hoPointsDiagram hD) 1) ≅ x)
    (t' : (⟨b'⟩ : gammaLevel (hoPointsDiagram hD) 1) ≅ y) :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    let α := hoPointsMap hD P.monoidal.1 (ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))
    ∃ (b'' : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌)
      (T : (⟨b''⟩ : gammaLevel (hoPointsDiagram hD) 1) ≅
        (segalDiagram_hoPointsDiagram hD).tensorFunctor.obj (x, y)),
      pointOf hD ι b'' ≫ (gammaFunctor α 1).map T.hom =
        tensorPoint (pointOf hD ι b ≫ (gammaFunctor α 1).map t.hom)
            (pointOf hD ι b' ≫ (gammaFunctor α 1).map t'.hom) ≫
          (tensorComparison α (segalDiagram_hoPointsDiagram hD)
            (segalDiagram_hoPointsDiagram P.monoidal.1) x y).hom := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let := (segalDiagram_hoPointsDiagram hD).monoidalCategory
  intro α
  let hPd := segalDiagram_hoPointsDiagram P.monoidal.1
  let hQ := segalDiagram_hoPointsDiagram hD
  let G := gammaFunctor α 1
  obtain ⟨w, hw⟩ := exists_objectNew_pair hι hR hL b b'
  let W : gammaLevel (hoPointsDiagram hD) 2 := ⟨w⟩
  obtain ⟨s, hs⟩ := exists_iso_of_π₀_eq hD hι hR hL (hw 0).symm
  obtain ⟨s', hs'⟩ := exists_iso_of_π₀_eq hD hι hR hL (hw 1).symm
  let ix : x ≅ (gammaPr (hoPointsDiagram hD) (SegalGamma.segalMorphism 2 0)).obj W := t.symm ≪≫ s
  let iy : y ≅ (gammaPr (hoPointsDiagram hD) (SegalGamma.segalMorphism 2 1)).obj W := t'.symm ≪≫ s'
  let T := hQ.foldIso split₂ ix iy
  refine ⟨((gammaPr (hoPointsDiagram hD) gammaFold).obj W).point, T.symm, ?_⟩
  let p := pointOf hD ι b ≫ G.map t.hom
  let r := pointOf hD ι b' ≫ G.map t'.hom
  have hp : p ≫ carry α ix.hom =
      pointAt hPd (objectPoint hD ι w) (SegalGamma.segalMorphism 2 0) :=
    comp_map_comp_carry G t _ hs (pointAt_objectPoint hD ι _ W)
  have hr : r ≫ carry α iy.hom =
      pointAt hPd (objectPoint hD ι w) (SegalGamma.segalMorphism 2 1) :=
    comp_map_comp_carry G t' _ hs' (pointAt_objectPoint hD ι _ W)
  have key : tensorPoint p r ≫ hPd.fold split₂ (carry α ix.hom) (carry α iy.hom) =
      pointAt hPd (objectPoint hD ι w) gammaFold := by
    refine Eq.trans ?_ (tensorPoint_fold hPd split₂ (objectPoint hD ι w))
    rw [← hp, ← hr]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ((hPd.map_comp_fold split₂ _ _ _ _).trans ?_)
    refine Eq.trans ?_ (hPd.map_comp_fold split₂ _ _ _ _).symm
    rw [Category.comp_id, Category.comp_id]
  have hT : tensorPoint p r ≫ (tensorComparison α hQ hPd x y).hom ≫ G.map T.hom =
      pointOf hD ι ((gammaPr (hoPointsDiagram hD) gammaFold).obj W).point := by
    refine (congrArg (tensorPoint p r ≫ ·)
      (tensorComparison_fold α hQ hPd split₂ ix.hom iy.hom)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans
        (pointAt_objectPoint hD ι gammaFold W)))
  exact (congrArg (· ≫ G.map T.inv) hT).symm.trans ((Category.assoc _ _ _).trans
    (congrArg (tensorPoint p r ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg ((tensorComparison α hQ hPd x y).hom ≫ ·) (G.mapIso T).hom_inv_id).trans
        (Category.comp_id _)))))

include hι hR hL in
/-- **Exact pairings of the objects of the part.** -/
theorem exists_exactPairing_pointedPart :
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram hD) 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).symmetricCategory
  let := (segalDiagram_hoPointsDiagram hD).monoidalCategory
  let := (segalDiagram_hoPointsDiagram hD).symmetricCategory
  let α := hoPointsMap hD P.monoidal.1 (ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))
  let := monoidalGammaFunctor α (segalDiagram_hoPointsDiagram hD)
    (segalDiagram_hoPointsDiagram P.monoidal.1)
  have := faithful_part hι hL hD
  let G := gammaFunctor α 1
  let L := DualLabels.Labels.ofPresentation P (R := R) (fun _ => trivial)
  let ν := unitLabel P hP
  let Pt : ∀ x, ((segalDiagram_hoPointsDiagram P.monoidal.1).unitObj ⟶ G.obj x) → Prop :=
    fun x p => ∃ (b : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌)
      (t : (⟨b⟩ : gammaLevel (hoPointsDiagram hD) 1) ≅ x), pointOf hD ι b ≫ G.map t.hom = p
  intro x
  refine L.exists_exactPairing_of_pointedFrames hR ν G Pt (Iso.refl _) (fun {x} a ha => ?_)
    (fun x => ?_) (fun X => ?_) ?_ ?_ (fun {x y p r} hp hr => ?_)
    (fun {x y X Y i j} hx hy E => ?_) (BrTensModel.Duals.exists_inverse_zigzags P hR) x
  · rw [G.map_injective (ha.trans (G.map_id x).symm)]
    infer_instance
  · obtain ⟨X, v, ⟨hv⟩⟩ := exists_objectFrame (ι := ι) x.point
    refine ⟨X, objectFrameIso hD ι x.point v, x.point, Iso.refl _, ?_⟩
    exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
      (comp_objectFrameIso hD ι x.point v hv)
  · obtain ⟨b, v, ⟨hv⟩⟩ := exists_objectFrame_of_obj hι hR hL X
    refine ⟨⟨b⟩, objectFrameIso hD ι b v, b, Iso.refl _, ?_⟩
    exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
      (comp_objectFrameIso hD ι b v hv)
  · obtain ⟨i⟩ := nonempty_pointLabel_vect_iso (P := P) (C₀ := markedComparison P.complete)
    have h := markedClass_eq_homMk (P.monoidal.2 (1 : ℕ)) rfl rfl rfl
      (Iso.refl (labelHom P (markedComparison P.complete)
        (pointLabel P (markedComparison P.complete) (vectObj P (markedComparison P.complete)))))
    exact (congrArg (hoPointsFunctor P.monoidal 1).map (h.symm.trans
      ((markedClass_congr (P.monoidal.2 (1 : ℕ)) rfl rfl i).trans
        (markedClass_id (P.monoidal.2 (1 : ℕ)) rfl)))).trans (CategoryTheory.Functor.map_id _ _)
  · refine ⟨(segalDiagram_hoPointsDiagram hD).unitObj.point, Iso.refl _, ?_⟩
    exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
      (pointOf_unit hD ι)
  · obtain ⟨b, t, rfl⟩ := hp
    obtain ⟨b', t', rfl⟩ := hr
    obtain ⟨b'', T, h⟩ := exists_point_tensor hD hι hR hL b b' t t'
    exact ⟨b'', T, h.trans (Category.id_comp _).symm⟩
  · obtain ⟨b, t, hb⟩ := hx
    obtain ⟨b', t', hb'⟩ := hy
    have frame : ∀ {b : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌} {x : gammaLevel (hoPointsDiagram hD) 1}
        {X : R.Obj} (t : (⟨b⟩ : gammaLevel (hoPointsDiagram hD) 1) ≅ x) (i : L.obj X ≅ G.obj x),
        pointOf hD ι b ≫ G.map t.hom = ν.hom ≫ L.point hR X ≫ i.hom →
          pointOf hD ι b = ν.hom ≫ labelPoint P X ≫ (i ≪≫ G.mapIso t.symm).hom := by
      intro b x X t i h
      exact ((Iso.eq_comp_inv (G.mapIso t)).2 h).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    obtain ⟨v, ⟨hv⟩, hvi⟩ := exists_frame_of_objectPoint_eq hD ι b (i ≪≫ G.mapIso t.symm)
      (frame t i hb)
    obtain ⟨v', ⟨hv'⟩, hvj⟩ := exists_frame_of_objectPoint_eq hD ι b' (j ≪≫ G.mapIso t'.symm)
      (frame t' j hb')
    obtain ⟨f, hf⟩ := exists_map_eq_of_label hι hR hL hD v hv v' hv' E
    rw [hvi, hvj] at hf
    exact ⟨t.inv ≫ f ≫ t'.hom, map_conj_eq G i j t t' hf⟩

end BraidedDualizability.RigidField

end

/-
Exact pairings of the objects of the part on good cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Decomposition
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.GammaFunctor
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodFolds
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartArrows
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartDuals

/-!
# Objects of the part on good cells have duals

The map from the part on good cells gives a monoidal functor of the categories on points. Its
images carry framed points, all its values on morphisms are good, and so are its comparisons.
When it is faithful and every framed point is that of an object, every object of the part is in
an exact pairing.

* `BraidedDualizability.FramedPointing.hoPointsMap`: the map of diagrams of categories on points.
* `BraidedDualizability.FramedPointing.Pointings.isGood_map`: images of morphisms are good.
* `BraidedDualizability.FramedPointing.Pointings.exists_exactPairing_part`: the pairings.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.HoPoint PrTensor
  CobordismLow.DualLink CategoryTheory.Prod
open HigherCat.SegalDiagram (pr_comp split₂)

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram FramedPart

variable {n : ℕ} {T C D : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)}

/-- The map of diagrams of categories on points of a natural map. -/
def hoPointsMap (hD : IsSymmetricMonoidal D) (hT : IsSymmetricMonoidal T) (φ : D ⟶ T) :
    hoPointsDiagram hD ⟶ hoPointsDiagram hT where
  app m := (HoPoint.map (hZ := isSegalSpace_firstSlice hD m)
    (hZ' := isSegalSpace_firstSlice hT m) (lineMap φ m)).toCatHom
  naturality m m' g := Cat.Hom.ext (((HoPoint.map_comp (hZ' := isSegalSpace_firstSlice hD m')
    (lineAct D g) (lineMap φ m')).symm.trans
      (congrArg (fun ψ => HoPoint.map ψ) (lineAct_comp_lineMap φ g))).trans
        (HoPoint.map_comp (hZ' := isSegalSpace_firstSlice hT m) (lineMap φ m) (lineAct T g)))

variable {k : Type u} [Field k] {hT : IsSymmetricMonoidal T}
  {L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
    (segalDiagram_hoPointsDiagram hT).monoidalCategory}

/-- The functor of an identity is the identity. -/
theorem gammaPr_id (m : ℕ) :
    gammaPr (hoPointsDiagram hT) (@CategoryStruct.id SegalGamma _ m) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor ((hoPointsDiagram hT).map_id _)

/-- Goodness depends only on the arrows. -/
theorem isGood_of_arrow_eq {S S' U U' : gammaLevel (hoPointsDiagram hT) 1}
    {p : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ S}
    {p' : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ S'}
    {q : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ U}
    {q' : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ U'} {f : S ⟶ U} {f' : S' ⟶ U'}
    (hp : arrow p = arrow p') (hq : arrow q = arrow q') (hf : arrow f = arrow f')
    (h : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory; L.IsGood p q f) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory; L.IsGood p' q' f' := by
  obtain rfl : S = S' := congrArg HoPoint.mk (congrArg (·.tgt) hp)
  obtain rfl : U = U' := congrArg HoPoint.mk (congrArg (·.tgt) hq)
  obtain rfl := arrow_injective hp
  obtain rfl := arrow_injective hq
  obtain rfl := arrow_injective hf
  exact h

/-- Framedness depends only on the arrow. -/
theorem isFramed_of_arrow_eq {S S' : gammaLevel (hoPointsDiagram hT) 1}
    {p : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ S}
    {p' : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ S'} (hp : arrow p = arrow p')
    (h : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory; L.IsFramed p) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory; L.IsFramed p' := by
  obtain rfl : S = S' := congrArg HoPoint.mk (congrArg (·.tgt) hp)
  obtain rfl := arrow_injective hp
  exact h

/-- A good morphism followed by an equality of its end is good. -/
theorem isGood_comp_eqToHom {R S U : gammaLevel (hoPointsDiagram hT) 1}
    {p : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ R}
    {q : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ S}
    {q' : (segalDiagram_hoPointsDiagram hT).unitObj ⟶ U} (e : S = U)
    (hq : arrow q = arrow q') :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    (∀ {f : R ⟶ S}, L.IsGood p q f → L.IsGood p q' (f ≫ eqToHom e)) ∧
      ∀ {f : S ⟶ R}, L.IsGood q p f → L.IsGood q' p (eqToHom e.symm ≫ f) := by
  subst e
  obtain rfl := arrow_injective hq
  exact ⟨fun h => by simpa using h, fun h => by simpa using h⟩

variable {π : C ⟶ T} {E : gammaLevel (hoPointsDiagram hT) 0}
  [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)]

namespace Pointings

variable (ϖ : Pointings hT L π E)

variable (E) in
/-- The unit as the image of the object at `⟨0⟩` at `⟨1⟩`. -/
def unitOne : (segalDiagram_hoPointsDiagram hT).unitObj ≅ LabelData.zeroImage E 1 :=
  LabelData.unitAt (segalDiagram_hoPointsDiagram hT) E (@CategoryStruct.id SegalGamma _ (1 : ℕ)) ≪≫
    eqToIso (Functor.congr_obj (gammaPr_id 1) _)

/-- The point of the unit of an object at `⟨1⟩`. -/
def point (a : ((line C (1 : ℕ)) _⦋0⦌) _⦋0⦌) :
    (segalDiagram_hoPointsDiagram hT).unitObj ⟶ below hT π a :=
  (unitOne E).hom ≫ ϖ.pt a

/-- The arrow of the point is that of the image of the pointing. -/
theorem arrow_point (a : ((line C (1 : ℕ)) _⦋0⦌) _⦋0⦌) :
    arrow (ϖ.point a) = arrow (LabelData.pointAt (segalDiagram_hoPointsDiagram hT) (ϖ.pt a)
      (@CategoryStruct.id SegalGamma _ (1 : ℕ))) := by
  have key : ∀ (G : gammaLevel (hoPointsDiagram hT) 1 ⥤ gammaLevel (hoPointsDiagram hT) 1)
      (h : G = 𝟭 _) {Z S : gammaLevel (hoPointsDiagram hT) 1}
      {U : gammaLevel (hoPointsDiagram hT) 1} (u : U ⟶ G.obj Z) (q : Z ⟶ S),
      arrow ((u ≫ eqToHom (Functor.congr_obj h Z)) ≫ q) = arrow (u ≫ G.map q) := by
    rintro _ rfl Z S U u q
    exact congrArg arrow (congrArg (· ≫ q) (Category.comp_id u))
  exact key _ (gammaPr_id 1) _ (ϖ.pt a)

/-- The point of an image is the image of the pointing. -/
theorem arrow_pointAt {m : ℕ} (g : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (a : ((line C m) _⦋0⦌) _⦋0⦌) :
    arrow (LabelData.pointAt (segalDiagram_hoPointsDiagram hT) (ϖ.pt a) g) =
      arrow (ϖ.point (((lineAct C g).app (op ⦋0⦌)).app (op ⦋0⦌) a)) := by
  let hP := segalDiagram_hoPointsDiagram hT
  have key : ∀ {S S' : gammaLevel (hoPointsDiagram hT) 1} {q : LabelData.zeroImage E 1 ⟶ S}
      {q' : LabelData.zeroImage E 1 ⟶ S'} (_ : arrow q = arrow q'),
      arrow (LabelData.pointAt hP q (@CategoryStruct.id SegalGamma _ (1 : ℕ))) =
        arrow (LabelData.pointAt hP q' (@CategoryStruct.id SegalGamma _ (1 : ℕ))) := by
    intro S S' q q' hq
    obtain rfl : S = S' := congrArg HoPoint.mk (congrArg (·.tgt) hq)
    rw [arrow_injective hq]
  rw [arrow_point, ← key (ϖ.map g a), LabelData.pointAt_push]
  refine Eq.trans ?_ ((congrArg arrow (Category.id_comp _)).symm.trans
    (arrow_eqToHom_comp_comp_eqToHom rfl _ _)).symm
  exact congrArg (fun g' => arrow (LabelData.pointAt hP (ϖ.pt a) g')) (Category.comp_id g).symm

/-- The points are framed. -/
theorem isFramed_point (a : ((line C (1 : ℕ)) _⦋0⦌) _⦋0⦌) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory; L.IsFramed (ϖ.point a) :=
  isFramed_of_arrow_eq (ϖ.arrow_point a).symm (ϖ.framed a _)

variable (hC : IsSymmetricMonoidal C) (hD : IsSymmetricMonoidal D) (ι : D ⟶ C)
  (hι : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ z ∈ ϖ.goodPart m K)

/-- The object below an object of the part. -/
abbrev under {m : ℕ} (W : gammaLevel (hoPointsDiagram hD) m) : ((line C m) _⦋0⦌) _⦋0⦌ :=
  ((lineMap ι m).app (op ⦋0⦌)).app (op ⦋0⦌) W.point

/-- The functor to the Tens of the part at `⟨m⟩`. -/
abbrev toTens (m : ℕ) : gammaLevel (hoPointsDiagram hD) m ⥤ gammaLevel (hoPointsDiagram hT) m :=
  gammaFunctor (hoPointsMap hD hT (ι ≫ π)) m

include hC hι in
/-- Images of morphisms of the part are good. -/
theorem isGood_map {x y : gammaLevel (hoPointsDiagram hD) 1} (f : x ⟶ y) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    L.IsGood (ϖ.point (under hD ι x)) (ϖ.point (under hD ι y)) ((toTens hD ι 1).map f) := by
  let := (segalDiagram_hoPointsDiagram hT).monoidalCategory
  let f' := (HoPoint.map (hZ := isSegalSpace_firstSlice hD (1 : ℕ))
    (hZ' := isSegalSpace_firstSlice hC (1 : ℕ)) (lineMap ι (1 : ℕ))).map f
  obtain ⟨e, he⟩ := SSet.π₀.mk_surjective (arrow f).edgeClass
  let z := ((lineMap ι (1 : ℕ)).app (op ⦋1⦌)).app (op ⦋0⦌) e
  have hz : SSet.π₀.mk z = (arrow f').edgeClass :=
    (SSet.mapπ₀_mk _ e).symm.trans ((congrArg (SSet.mapπ₀ _) he).trans
      ((congrArg HoArrow.edgeClass (arrow_map _ f)).trans (edgeClass_map _ _)).symm)
  have hgood : ϖ.IsGoodCell z := by
    have hv := (hι _ _ z).1 ⟨e, rfl⟩ (𝟙 _)
    exact (congrArg (fun t : (C.obj (1 : ℕ)).obj (op (cellShape n)) ⟶ _ =>
      ϖ.IsGoodCell (m := 1) (t.app (op ⦋0⦌) z)) ((C.obj (1 : ℕ)).map_id _)).mp hv
  refine isGood_of_arrow_eq (ϖ.arrow_point _).symm (ϖ.arrow_point _).symm ?_
    ((ϖ.isGoodAt_map_iff hC f' hz).2 hgood (@CategoryStruct.id SegalGamma _ (1 : ℕ)))
  have key : ∀ (G : gammaLevel (hoPointsDiagram hT) 1 ⥤ gammaLevel (hoPointsDiagram hT) 1)
      (_ : G = 𝟭 _) {S U : gammaLevel (hoPointsDiagram hT) 1} (φ : S ⟶ U),
      arrow (G.map φ) = arrow φ := by
    rintro _ rfl S U φ
    rfl
  refine (key _ (gammaPr_id 1) _).trans ((arrow_map _ f').trans
    ((congrArg (HoArrow.map _) (arrow_map _ f)).trans ((HoArrow.map_map _ _ _).trans ?_)))
  exact (arrow_map (hZ' := isSegalSpace_firstSlice hT (1 : ℕ)) (lineMap (ι ≫ π) (1 : ℕ)) f).symm

variable {m : ℕ} (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (W : gammaLevel (hoPointsDiagram hD) m)

/-- The point of an image of an object of the part. -/
theorem arrow_point_under :
    arrow (ϖ.point (under hD ι ((gammaPr (hoPointsDiagram hD) g).obj W))) =
      arrow (LabelData.pointAt (segalDiagram_hoPointsDiagram hT) (ϖ.pt (under hD ι W)) g) :=
  ((ϖ.arrow_pointAt g (under hD ι W)).trans (congrArg (fun a => arrow (ϖ.point a))
    (congrArg (fun ψ => (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) W.point)
      (lineAct_comp_lineMap ι g)).symm)).symm

include hC hι in
/-- A carried morphism into an image is good to the image of the pointing. -/
theorem isGood_carry {x : gammaLevel (hoPointsDiagram hD) 1}
    (i : x ≅ (gammaPr (hoPointsDiagram hD) g).obj W) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    let j := (toTens hD ι 1).mapIso i ≪≫
      eqToIso (gammaFunctor_obj (hoPointsMap hD hT (ι ≫ π)) g W)
    L.IsGood (ϖ.point (under hD ι x))
        (LabelData.pointAt (segalDiagram_hoPointsDiagram hT) (ϖ.pt (under hD ι W)) g) j.hom ∧
      L.IsGood (LabelData.pointAt (segalDiagram_hoPointsDiagram hT) (ϖ.pt (under hD ι W)) g)
        (ϖ.point (under hD ι x)) j.inv :=
  ⟨(isGood_comp_eqToHom (gammaFunctor_obj (hoPointsMap hD hT (ι ≫ π)) g W)
      (ϖ.arrow_point_under hD ι g W)).1 (ϖ.isGood_map hC hD ι hι i.hom),
    (isGood_comp_eqToHom (gammaFunctor_obj (hoPointsMap hD hT (ι ≫ π)) g W)
      (ϖ.arrow_point_under hD ι g W)).2 (ϖ.isGood_map hC hD ι hι i.inv)⟩

include hC hι in
/-- The comparisons of products are good. -/
theorem isGood_tensorComparison (x y : gammaLevel (hoPointsDiagram hD) 1) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    let c := tensorComparison (hoPointsMap hD hT (ι ≫ π)) (segalDiagram_hoPointsDiagram hD)
      (segalDiagram_hoPointsDiagram hT) x y
    L.IsGood (LabelData.tensorPoint (ϖ.point (under hD ι x)) (ϖ.point (under hD ι y)))
        (ϖ.point (under hD ι (x ⊗ y))) c.hom ∧
      L.IsGood (ϖ.point (under hD ι (x ⊗ y)))
        (LabelData.tensorPoint (ϖ.point (under hD ι x)) (ϖ.point (under hD ι y))) c.inv := by
  let := (segalDiagram_hoPointsDiagram hT).monoidalCategory
  let := (segalDiagram_hoPointsDiagram hD).monoidalCategory
  let hQ := segalDiagram_hoPointsDiagram hD
  let W := hQ.lift ![x, y]
  obtain ⟨hi, hi'⟩ := ϖ.isGood_carry hC hD ι hι _ W (hQ.fstIso x y)
  obtain ⟨hj, hj'⟩ := ϖ.isGood_carry hC hD ι hι _ W (hQ.sndIso x y)
  obtain ⟨hF, hF'⟩ := LabelData.isGood_foldIso (segalDiagram_hoPointsDiagram hT) split₂
    (ϖ.framed (under hD ι W)) _ _ hi hi' hj hj'
  obtain ⟨hG, hG'⟩ :=
    ϖ.isGood_carry hC hD ι hι _ W (hQ.foldIso split₂ (hQ.fstIso x y) (hQ.sndIso x y))
  exact ⟨hF.comp hG', hG.comp hF'⟩

/-- The point of the unit is the comparison of the units. -/
theorem point_unit :
    ϖ.point (under hD ι (segalDiagram_hoPointsDiagram hD).unitObj) =
      (unitComparison (hoPointsMap hD hT (ι ≫ π)) (segalDiagram_hoPointsDiagram hD)
        (segalDiagram_hoPointsDiagram hT)).hom := by
  let hP := segalDiagram_hoPointsDiagram hT
  let W := (segalDiagram_hoPointsDiagram hD).lift (Fin.elim0 : Fin 0 → _)
  have hE : E = LabelData.zeroImage E 0 := by
    rw [LabelData.zeroImage,
      SegalGamma.hom_zero_ext (SegalGamma.unitHom ((0 : ℕ) : SegalGamma))
        (@CategoryStruct.id SegalGamma _ (0 : ℕ))]
    exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor ((hoPointsDiagram hT).map_id _)) E).symm
  have h₁ : LabelData.pointAt hP (ϖ.pt (under hD ι W)) gammaFromZero =
      (gammaPr (hoPointsDiagram hT) gammaFromZero).map
        ((hP.zeroIso (hP.lift Fin.elim0) E).hom ≫ eqToHom hE ≫ ϖ.pt (under hD ι W)) := by
    simp [LabelData.pointAt, LabelData.unitAt, eqToHom_map]
  refine arrow_injective ((ϖ.arrow_point_under hD ι gammaFromZero W).trans
    ((congrArg arrow h₁).trans ?_))
  rw [hP.zero_hom_ext ((hP.zeroIso (hP.lift Fin.elim0) E).hom ≫ eqToHom hE ≫
    ϖ.pt (under hD ι W)) (hP.zeroIso (hP.lift Fin.elim0)
      ((toTens hD ι 0).obj W)).hom]
  exact ((congrArg arrow (Category.id_comp _)).symm.trans (arrow_eqToHom_comp_comp_eqToHom rfl
    (gammaFunctor_obj (hoPointsMap hD hT (ι ≫ π)) gammaFromZero W).symm
    ((gammaPr (hoPointsDiagram hT) gammaFromZero).map
      (hP.zeroIso (hP.lift Fin.elim0) ((toTens hD ι 0).obj W)).hom))).symm

include hC hι in
/-- **Exact pairings in the part.** When the functor to the Tens is faithful and every framed
point is that of an object, every object of the part is in an exact pairing. -/
theorem exists_exactPairing_part
    [(toTens (hT := hT) (π := π) hD ι 1).Faithful]
    (hobj : letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
      ∀ {z : gammaLevel (hoPointsDiagram hT) 1} (p : LabelData.zeroImage E 1 ⟶ z),
        L.IsFramed ((unitOne E).hom ≫ p) →
        ∃ (x : gammaLevel (hoPointsDiagram hD) 1) (i : (toTens hD ι 1).obj x ≅ z),
          ϖ.pt (under hD ι x) ≫ i.hom = p)
    (hlift : ∀ {x y : gammaLevel (hoPointsDiagram hD) 1}
      (f : (toTens hD ι 1).obj x ⟶ (toTens hD ι 1).obj y),
      (letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory;
        L.IsGood (ϖ.point (under hD ι x)) (ϖ.point (under hD ι y)) f) →
      ∃ g, (toTens hD ι 1).map g = f) :
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram hD) 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := (segalDiagram_hoPointsDiagram hT).monoidalCategory
  let := (segalDiagram_hoPointsDiagram hD).monoidalCategory
  let := monoidalGammaFunctor (hoPointsMap hD hT (ι ≫ π)) (segalDiagram_hoPointsDiagram hD)
    (segalDiagram_hoPointsDiagram hT)
  intro x
  refine LabelData.exists_exactPairing_of_framed (L := L) (toTens hD ι 1)
    (fun x => ϖ.point (under hD ι x)) (ϖ.point_unit hD ι)
    (fun x y => (ϖ.isGood_tensorComparison hC hD ι hι x y).1)
    (fun x y => (ϖ.isGood_tensorComparison hC hD ι hι x y).2)
    (fun x => ϖ.isFramed_point _) (fun {z} p hp => ?_) hlift x
  obtain ⟨y, i, hi⟩ := hobj ((unitOne E).inv ≫ p) (by rwa [Iso.hom_inv_id_assoc])
  exact ⟨y, i, (Category.assoc _ _ _).trans ((congrArg ((unitOne E).hom ≫ ·) hi).trans
    ((unitOne E).hom_inv_id_assoc p))⟩

end Pointings

end BraidedDualizability.FramedPointing

end

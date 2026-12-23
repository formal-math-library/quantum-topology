import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Adjunction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Reflect
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.ZigzagCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Transformation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedEvaluation

/-!
# Transformations from compatible equivalences at the positive point

Let `f` be an equivalence between the values of two homomorphisms out of the oriented presentation
at the positive point. A lift of `f` to the duals gives squares at the two elbows. If it respects
the trivialisations, these squares commute with the cusps, hence by the swallowtail and the cusp
flips with all eight generating 2-morphisms, so `f` is the component of a transformation. Hence
evaluation at the positive point is an equivalence on categories of 1-morphisms.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory

/-- A square with an invertible second side splits off from a pasting. -/
theorem BicatSquare.exists_paste_eq {C : Type u} [Bicategory.{w, v} C] {a a' b b' c c' : C}
    {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c} {v' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} {v₀ : c' ⟶ b'} (i : WeakInverse v' v₀) (t : BicatSquare u' v' g h)
    (R : BicatSquare (u ≫ u') (v ≫ v') f h) :
    ∃ s : BicatSquare u v f g, BicatSquare.paste s t = R := by
  have := HomFunctor.isEquivalence_postcomp a i
  let X : (f ≫ v) ≫ v' ≅ (u ≫ g) ≫ v' :=
    α_ f v v' ≪≫ R ≪≫ α_ u u' h ≪≫ whiskerLeftIso u t.symm ≪≫ (α_ u g v').symm
  refine ⟨(Bicategory.postcomp a v').preimageIso X, Iso.ext ?_⟩
  have e : (Bicategory.postcomp a v').preimage X.hom ▷ v' = X.hom :=
    (Bicategory.postcomp a v').map_preimage X.hom
  change (α_ f v v').inv ≫ (Bicategory.postcomp a v').preimage X.hom ▷ v' ≫ (α_ u g v').hom ≫
    u ◁ t.hom ≫ (α_ u u' h).inv = R.hom
  rw [e]
  simp [X]

namespace Bord2.Oriented

open SymmetricMonoidalBicategoryData SymmetricMonoidalComputad Bord2.ElbowCells
  SymmetricMonoidalPresentation.Free SymmetricMonoidalPresentation.Free.Components ArrowPair

variable {C : Type u} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism presentation.Free C}
  {f : H.obj universalData.plus ⟶ K.obj universalData.plus}
  (L : SerreData.EvalLift f (H.imageSerreData plusSerreData) (K.imageSerreData plusSerreData))

/-- The components at the generating objects. -/
def pointApp : ∀ x : Point, H.obj (⟨.of x⟩ : presentation.Free) ⟶ K.obj ⟨.of x⟩
  | .plus => f
  | .minus => L.dualMap

/-- The components at all objects. -/
abbrev liftComponents : Components H.toSymmetricMonoidalHomomorphismData
    K.toSymmetricMonoidalHomomorphismData :=
  componentsOfGenerators (pointApp L)

/-- Squares at the elbows whose images are the squares of the lift. -/
theorem exists_squares :
    ∃ σ : ∀ {x y : Word Point} (e : Elbow x y), (liftComponents L).SquareAt (ofHom e),
      Hom.square (((liftComponents L).pairData σ).imageEv universalData.ev) = L.evSquare ∧
      Hom.square (((liftComponents L).pairData σ).imageCoev universalData.coev) =
        L.evRightSquare := by
  let D := liftComponents L
  let χ := WeakInverse.ofEquivalence (H.tensorComparison universalData.plus universalData.minus)
  let χ' := (WeakInverse.ofEquivalence
    (K.tensorComparison universalData.plus universalData.minus)).symm
  obtain ⟨se, hse⟩ := BicatSquare.exists_paste_eq
    (WeakInverse.ofEquivalence K.unitComparison).symm D.unitSquare.mate
    (BicatSquare.solveLeft χ (D.tensorCell universalData.plus universalData.minus) L.evSquare)
  obtain ⟨sc', hsc'⟩ := BicatSquare.exists_paste_eq χ'
    (D.tensorCell universalData.plus universalData.minus).mate L.evRightSquare
  refine ⟨fun e => match e with
    | .ev => se
    | .coev => BicatSquare.solveLeft (WeakInverse.ofEquivalence H.unitComparison) D.unitSquare sc',
    ?_, ?_⟩
  · change BicatSquare.paste (D.tensorCell universalData.plus universalData.minus)
      (BicatSquare.paste se D.unitSquare.mate) = L.evSquare
    rw [hse]
    exact BicatSquare.paste_solveLeft χ _ L.evSquare
  · change BicatSquare.paste (BicatSquare.paste D.unitSquare
      (BicatSquare.solveLeft (WeakInverse.ofEquivalence H.unitComparison) D.unitSquare sc'))
      (D.tensorCell universalData.plus universalData.minus).mate = L.evRightSquare
    exact (congrArg (fun s => BicatSquare.paste s _)
      (BicatSquare.paste_solveLeft _ _ sc')).trans hsc'

variable {σ : ∀ {x y : Word presentation.Obj} (e : presentation.Hom x y),
    (liftComponents L).SquareAt (ofHom e)}
  (hev : Hom.square (((liftComponents L).pairData σ).imageEv universalData.ev) = L.evSquare)
  (hcoev :
    Hom.square (((liftComponents L).pairData σ).imageCoev universalData.coev) = L.evRightSquare)

set_option maxHeartbeats 2000000 in
-- Compatibility of the comparison of Serre automorphisms is found by instance search.
set_option synthInstance.maxHeartbeats 400000 in
-- The pasting is long.
set_option synthInstance.maxSize 4000 in
include hev hcoev in
/-- If the lift respects the trivialisations, the squares commute with the cusp of the positive
point. -/
theorem isSquareCompatible_cuspPlus
    (hL : BicatSquare.IsCompatible (serreSquare L).symm (BicatSquare.id f)
      (H.imageSerreIso plusSerreData ≪≫ H.map₂Iso plusTrivialisation ≪≫
        H.mapId universalData.plus)
      (K.imageSerreIso plusSerreData ≪≫ K.map₂Iso plusTrivialisation ≪≫
        K.mapId universalData.plus)) :
    (liftComponents L).IsSquareCompatible σ universalData.cuspPlus.hom := by
  let F := (liftComponents L).pairData σ
  have e : Hom.square (serreAutomorphism (F.imageSerreData plusSerreData)) =
      (serreSquare L).symm := by
    rw [serreSquare_symm]
    unfold serrePasting
    rw [← hev, ← hcoev]
    rfl
  have h : IsCompatiblePair ((F.imageSerreIso plusSerreData).hom ≫
      F.map₂ plusTrivialisation.hom ≫ (F.mapId universalData.plus).hom) := by
    rw [← e] at hL
    exact ⟨hL⟩
  have : IsCompatibleData F := inferInstanceAs (IsCompatibleData ((liftComponents L).pairData σ))
  have := isCompatiblePair_imageSerreIso ((liftComponents L).pairData σ) plusSerreData
  rw [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at h
  have h' : (liftComponents L).IsSquareCompatible σ
      ((serreZigzagIso plusSerreData).hom ≫ plusCuspIso.hom) := ⟨h⟩
  exact (IsSquareCompatible.comp_left_iff (hη := IsSquareCompatible.serreZigzag_cell _) _ _).mp h'

set_option maxHeartbeats 2000000 in
-- The unit of the image adjunction is a long pasting.
include hev hcoev in
/-- The squares commute with the saddle joining two strands. -/
theorem isSquareCompatible_saddle_inv :
    (liftComponents L).IsSquareCompatible σ universalData.saddle.inv := by
  let F := (liftComponents L).pairData σ
  have h : IsCompatiblePair (F.imageSerreData plusSerreData).adj.unit := ⟨by
    have e := BicatSquare.unit_of_mateEquiv L.isMate
    rw [← hev, ← hcoev] at e
    exact e⟩
  have : IsCompatibleData F := inferInstanceAs (IsCompatibleData ((liftComponents L).pairData σ))
  dsimp only [F, SymmetricMonoidalHomomorphismData.imageSerreData, Bicategory.Adjunction.comp,
    Bicategory.Adjunction.compUnit, Pseudofunctor.mapAdjunction, bicategoricalComp] at h
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at h
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc,
    id_whiskerRight, Category.id_comp, Category.comp_id,
    IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at h
  exact ⟨(h.of_whiskerLeft (((liftComponents L).pairData σ).tensorComparison _ _).counit
    ).of_whiskerRight (((liftComponents L).pairData σ).tensorComparison _ _).counit⟩

omit L in
open ClassCategory MonoidalCategory in
/-- Inserting the ends of a coevaluation and folding the first of them onto a turned evaluation
is an identity if the zigzag of the two is. -/
theorem nonempty_insert_foldRight {B : Type*} [Bicategory B] [SymmetricMonoidalBicategory B]
    {a b : B} {e : tensorObj b a ⟶ unit} {c : unit ⟶ tensorObj a b}
    (h : zigzagFst e c ≅ 𝟙 b) :
    Nonempty (((SymmetricMonoidalBicategoryData.rightUnitor (tensorObj a b)).hom ≫
      tensorHom (𝟙 (tensorObj a b)) c ≫
        (SymmetricMonoidalBicategoryData.associator (tensorObj a b) a b).inv) ≫
      tensorHom (foldRight e) (𝟙 b) ≅ 𝟙 (tensorObj a b)) := by
  refine nonempty_iso ?_
  let x : ClassCategory B := ⟨a⟩
  let y : ClassCategory B := ⟨b⟩
  let e₀ : y ⊗ x ⟶ 𝟙_ _ := cls e
  let c₀ : 𝟙_ _ ⟶ x ⊗ y := cls c
  have hz : (ρ_ y).inv ≫ y ◁ c₀ ≫ (α_ y x y).inv ≫ e₀ ▷ y ≫ (λ_ y).hom = 𝟙 y := cls_eq h
  change ((ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ c₀ ≫ (α_ (x ⊗ y) x y).inv) ≫
      ((α_ x y x).hom ≫ x ◁ e₀ ≫ (ρ_ x).hom) ▷ y = 𝟙 (x ⊗ y)
  calc _ = x ◁ ((ρ_ y).inv ≫ y ◁ c₀ ≫ (α_ y x y).inv ≫ e₀ ▷ y ≫ (λ_ y).hom) := by monoidal
    _ = _ := by rw [hz, MonoidalCategory.whiskerLeft_id]

/-- The zigzag of the negative point through the turned evaluation is an identity. -/
abbrev cuspMinusTurnedIso :
    zigzagFst (braiding universalData.minus universalData.plus ≫ universalData.ev)
      universalData.coev ≅ 𝟙 universalData.minus :=
  (zigzagFlip (braiding _ _ ≫ universalData.ev) universalData.coev).symm ≪≫
    zigzagSndCongr (evBraidTwice universalData.ev).symm (Iso.refl _) ≪≫
    ⟨universalData.cuspMinus.hom, universalData.cuspMinus.inv,
      isCoherent_universalData.cuspMinus_hom_inv, isCoherent_universalData.cuspMinus_inv_hom⟩

set_option maxHeartbeats 2000000 in
-- The two sides of the cusp flip are long pastings.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pastings is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Squares commuting with the saddle joining two strands and with the cusp of the positive point
commute with the saddle separating them. -/
theorem isSquareCompatible_saddle_hom
    [(liftComponents L).IsSquareCompatible σ universalData.cuspPlus.hom]
    [(liftComponents L).IsSquareCompatible σ universalData.saddle.inv] :
    (liftComponents L).IsSquareCompatible σ universalData.saddle.hom := by
  have e := isCoherent_universalData.cuspFlipPlus
  have : (liftComponents L).IsSquareCompatible σ universalData.cuspPlus.inv :=
    IsSquareCompatible.inv plusCuspIso
  dsimp only [ElbowCells.flipCuspSaddle, ElbowCells.flipSaddleCusp, ElbowCells.ofFirst,
    CellPair.congr, saddleTurn, bicategoricalComp] at e
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc, id_whiskerRight,
    Category.id_comp, Category.comp_id] at e
  have h := (congrArg ((liftComponents L).IsSquareCompatible σ) e).mpr inferInstance
  have : IsIso universalData.cuspPlus.inv := plusCuspIso.isIso_inv
  dsimp only [CellPair.hom, CellPair.inv] at h
  simp only [← Category.assoc, IsSquareCompatible.comp_right_iff] at h
  simp only [IsSquareCompatible.comp_left_iff] at h
  obtain ⟨i⟩ := nonempty_insert_foldRight (e := braiding _ _ ≫ universalData.ev)
    (c := universalData.coev)
    cuspMinusTurnedIso
  exact IsSquareCompatible.of_tensor_whiskerRight universalData.coev _
    (k₀ := 𝟙 _) ⟨i.symm ≪≫ (ρ_ _).symm, λ_ _ ≪≫ i⟩ h

set_option maxHeartbeats 2000000 in
-- The swallowtail is a long pasting.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Squares commuting with the cusp of the positive point commute with that of the negative
point, by the swallowtail. -/
theorem isSquareCompatible_cuspMinus
    [(liftComponents L).IsSquareCompatible σ universalData.cuspPlus.hom] :
    (liftComponents L).IsSquareCompatible σ universalData.cuspMinus.hom := by
  have e := isCoherent_universalData.swallowtailEv
  have : (liftComponents L).IsSquareCompatible σ universalData.cuspPlus.inv :=
    IsSquareCompatible.inv plusCuspIso
  have : IsIso universalData.cuspPlus.inv := plusCuspIso.isIso_inv
  dsimp only [ElbowCells.swallowtailEv, ElbowCells.ofFirst, CellPair.hom, CellPair.inv] at e
  simp only [Bicategory.comp_whiskerRight, Category.assoc] at e
  have h := (congrArg ((liftComponents L).IsSquareCompatible σ) e).mpr inferInstance
  simp only [← Category.assoc, IsSquareCompatible.comp_right_iff] at h
  simp only [IsSquareCompatible.comp_left_iff] at h
  let β := braiding universalData.minus universalData.plus
  let η := universalData.cuspMinus.hom
  have n :=
    SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (B := presentation.Free)
    η (𝟙 (𝟙 universalData.plus))
  rw [← Iso.eq_comp_inv, Category.assoc] at n
  have h' : (liftComponents L).IsSquareCompatible σ
      (tensorHom₂ η (𝟙 (𝟙 universalData.plus)) ▷ (β ≫ universalData.ev)) := by
    rw [whiskerRight_comp, n]
    simp only [comp_whiskerRight, whisker_assoc]
    infer_instance
  let k := SymmetricMonoidalBicategoryData.leftUnitor universalData.minus
  let r := ((SymmetricMonoidalBicategoryData.rightUnitor universalData.minus).hom ≫
    tensorHom (𝟙 universalData.minus) universalData.coev ≫
      (SymmetricMonoidalBicategoryData.associator universalData.minus universalData.plus
        universalData.minus).inv) ≫
      tensorHom (β ≫ universalData.ev) (𝟙 universalData.minus)
  let i : r ≅ k.inv :=
    (ρ_ r).symm ≪≫ whiskerLeftIso r k.unit ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        cuspMinusTurnedIso) k.inv ≪≫
        λ_ _
  exact IsSquareCompatible.of_tensor_whiskerRight universalData.coev _
    (k₀ := k.hom) ⟨k.counit.symm ≪≫ whiskerRightIso i.symm _, whiskerLeftIso _ i ≪≫ k.unit.symm⟩ h'

/-- The cells of the universal data are the generating 2-morphisms. -/
theorem universalModel_hom₂ {a b : Word Point} {p q : Sentence Elbow a b} (η : Cell p q) :
    HEq ((universalModel (P := presentation)).hom₂ η)
      (ofHom₂ (P := presentation) (a := ⟨a⟩) (b := ⟨b⟩) η) := by
  cases η <;>
    exact heq_of_eq (cell_eq fun M _ _ I => by
      dsimp [SymmetricMonoidalPresentation.fromNormalise,
        SymmetricMonoidalPresentation.toNormalise, SymmetricMonoidalPresentation.normalise,
        Interpretation.eval₂, Interpretation.evalHom]
      simp [HomFunctor.tensorHom₂_id]
      rfl)

include hev hcoev in
/-- Squares from a lift respecting the trivialisations commute with the eight generating
2-morphisms. -/
theorem isNaturalAtGenerators
    (hL : BicatSquare.IsCompatible (serreSquare L).symm (BicatSquare.id f)
      (H.imageSerreIso plusSerreData ≪≫ H.map₂Iso plusTrivialisation ≪≫
        H.mapId universalData.plus)
      (K.imageSerreIso plusSerreData ≪≫ K.map₂Iso plusTrivialisation ≪≫
        K.mapId universalData.plus)) :
    (liftComponents L).IsNaturalAtGenerators σ := by
  have cuspPlus := isSquareCompatible_cuspPlus L hev hcoev hL
  have saddleInv := isSquareCompatible_saddle_inv L hev hcoev
  have saddleHom := isSquareCompatible_saddle_hom L (σ := σ)
  have cuspMinus := isSquareCompatible_cuspMinus L (σ := σ)
  have cuspPlusBirth := IsSquareCompatible.inv (D := liftComponents L) (σ := σ) plusCuspIso
  have cuspMinusBirth : (liftComponents L).IsSquareCompatible σ universalData.cuspMinus.inv :=
    IsSquareCompatible.inv ⟨universalData.cuspMinus.hom, universalData.cuspMinus.inv,
      isCoherent_universalData.cuspMinus_hom_inv, isCoherent_universalData.cuspMinus_inv_hom⟩
  have : (liftComponents L).IsSquareCompatible σ
      (universalData.evAdjunction isCoherent_universalData).unit :=
    isSquareCompatible_saddle_inv L hev hcoev
  have : (liftComponents L).IsSquareCompatible σ
      (universalData.coevAdjunction isCoherent_universalData).counit :=
    isSquareCompatible_saddle_hom L (σ := σ)
  have cap : (liftComponents L).IsSquareCompatible σ universalData.cap :=
    IsSquareCompatible.counit_of_unit (universalData.evAdjunction isCoherent_universalData)
      (D := liftComponents L) (σ := σ)
  have cup : (liftComponents L).IsSquareCompatible σ universalData.cup :=
    IsSquareCompatible.unit_of_counit (universalData.coevAdjunction isCoherent_universalData)
      (D := liftComponents L) (σ := σ)
  rintro ⟨a⟩ ⟨b⟩ f g η
  refine (show (liftComponents L).IsSquareCompatible σ (ofHom₂ η) from ?_).isCompatiblePair.commutes
  cases η
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .circleBirth))).mp cup
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .circleDeath))).mp cap
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .saddle))).mp saddleHom
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .saddle'))).mp saddleInv
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspPlusDeath))).mp cuspPlus
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspPlusBirth))).mp cuspPlusBirth
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspMinusDeath))).mp cuspMinus
  · exact (congrArg ((liftComponents L).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspMinusBirth))).mp cuspMinusBirth

/-- An equivalence at the positive point with a lift respecting the trivialisations is the component
of a transformation. -/
theorem exists_transformation
    (hL : BicatSquare.IsCompatible (serreSquare L).symm (BicatSquare.id f)
      (H.imageSerreIso plusSerreData ≪≫ H.map₂Iso plusTrivialisation ≪≫
        H.mapId universalData.plus)
      (K.imageSerreIso plusSerreData ≪≫ K.map₂Iso plusTrivialisation ≪≫
        K.mapId universalData.plus)) :
    ∃ θ : SymmetricMonoidalTransformation H K, θ.app universalData.plus = f := by
  obtain ⟨σ, hev, hcoev⟩ := exists_squares L
  exact ⟨(liftComponents L).transformation σ (isNaturalAtGenerators L hev hcoev hL), rfl⟩

open SymmetricMonoidalHomomorphism in
/-- Every compatible equivalence between values at the positive point comes from a
transformation. -/
theorem exists_app_eq {X Y : SymmetricMonoidalHomomorphism presentation.Free C}
    (g : (evaluation C).obj X ⟶ (evaluation C).obj Y) :
    ∃ θ : SymmetricMonoidalTransformation X Y, θ.app universalData.plus = g.map := by
  obtain ⟨l, hl⟩ := g.isCompatible
  obtain ⟨L⟩ := SerreData.exists_lift (X.imageSerreData plusSerreData)
    (Y.imageSerreData plusSerreData) g.isEquivalence
  have hl' : BicatSquare.IsCompatible (serreSquare l).symm (BicatSquare.id g.map)
      (X.trivialisationImage ((evaluation C).obj X).isFullyDualizable plusTrivialisation)
      (Y.trivialisationImage ((evaluation C).obj Y).isFullyDualizable plusTrivialisation) := hl
  have h :=
    (isCompatible_serreSquare_changeLift plusSerreData _ _ g.isEquivalence l L).symm.trans hl'
  refine exists_transformation L ?_
  have e : ∀ {T : Type v} [Category.{w} T] {a b c d : T} (p : a ≅ b) (q : b ≅ c) (r : c ≅ d),
      p.symm ≪≫ (p ≪≫ q) ≪≫ r = q ≪≫ r := fun p q r => by simp
  simp only [trivialisationImage, serreComparison] at h
  exact ((congrArg₂ (BicatSquare.IsCompatible (serreSquare L).symm (BicatSquare.id g.map))
    (e _ _ _) (e _ _ _))).mp h

/-- Evaluation at the positive point is an equivalence of categories of 1-morphisms. -/
theorem isEquivalence_mapFunctor_evaluation
    (X Y : SymmetricMonoidalHomomorphism presentation.Free C) :
    ((evaluation C).mapFunctor X Y).IsEquivalence where
  faithful := (full_faithful_evaluation X Y).2
  full := (full_faithful_evaluation X Y).1
  essSurj := ⟨fun g => (exists_app_eq g).elim fun θ h =>
    ⟨θ, ⟨CalabiYauObject.Hom.mkIso (eqToIso h)⟩⟩⟩

end Bord2.Oriented

end Canon

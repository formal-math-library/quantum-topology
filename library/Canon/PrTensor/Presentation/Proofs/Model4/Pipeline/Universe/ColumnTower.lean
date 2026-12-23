import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Direction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TrivialCores
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringTuples

/-!
# Classifications of tuples of strings

Along the lengths of strings the classification of strings on `m` points is, in every degree, the
power of that on one point: the iterated fibre product of the latter over no point receives it by
a trivial fibration, and the classification of strings on no point is contractible.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace SimplicialSpace

open Canon.SimplicialSpace

/-- Taking vertices of levels preserves fibre products. -/
theorem isPullback_levelVerticesMap {P X₁ X₂ X₀ : SimplicialSpace.{w}} {p₁ : P ⟶ X₁} {p₂ : P ⟶ X₂}
    {q₁ : X₁ ⟶ X₀} {q₂ : X₂ ⟶ X₀} (sq : IsPullback p₁ p₂ q₁ q₂) :
    IsPullback (levelVerticesMap p₁) (levelVerticesMap p₂) (levelVerticesMap q₁)
      (levelVerticesMap q₂) :=
  sq.map ((Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{w} (Type w)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌)))

/-- Taking vertices of levels preserves monomorphisms. -/
instance mono_levelVerticesMap {X Y : SimplicialSpace.{w}} (F : X ⟶ Y) [Mono F] :
    Mono (levelVerticesMap F) :=
  inferInstanceAs (Mono (((Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{w} (Type w)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌))).map F))

/-- Vertices of a commutative square commute. -/
theorem levelVerticesMap_comm {X Y Y' Z : SimplicialSpace.{w}} {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X ⟶ Y'}
    {G' : Y' ⟶ Z} (e : F ≫ G = F' ≫ G') :
    levelVerticesMap F ≫ levelVerticesMap G = levelVerticesMap F' ≫ levelVerticesMap G' :=
  (Functor.whiskerRight_comp F G _).symm.trans
    ((congrArg levelVerticesMap e).trans (Functor.whiskerRight_comp F' G' _))

/-- A discrete fibration over a discretely fibrant Segal space with contractible levels gives a Kan
fibration of cores of vertices. -/
theorem fibration_coreMap_of_contractible {Z Z' : SimplicialSpace.{w}} {F : Z ⟶ Z'}
    (hF : IsDiscreteFibration F) (hd : Z.IsDiscretelyFibrant) (hd' : Z'.IsDiscretelyFibrant)
    (hZ : Z.IsSegalSpace) (hZ' : Z'.IsSegalSpace)
    (hw : ∀ b, IsWeakEquivalence (terminal.from (Z'.obj b))) :
    Fibration (SSet.coreMap (levelVerticesMap F)) := by
  have := hd.quasicategory_levelVertices hZ
  have := hd'.quasicategory_levelVertices hZ'
  have := hF.innerFibration_levelVerticesMap hd hd' hZ hZ'
  exact SSet.fibration_coreMap (hd'.hasEquivalenceHornFillers_levelVertices hZ')
    (hF.hasEquivalenceHornLifts_levelVerticesMap hd hd' hZ hZ')
    (hasLiftingProperty_invertibleArrowsOver_of_contractible hF hd hd' hZ hZ' hw)

end SimplicialSpace

/-- Images of cores in a commutative square are respected. -/
theorem image_core_le_preimage {R R' S S' : SSet.{w}} {r : R ⟶ R'} {f : S ⟶ S'} {d : R ⟶ S}
    {d' : R' ⟶ S'} (c : d ≫ f = r ≫ d') : R.core.image d ≤ (R'.core.image d').preimage f := by
  rintro m _ ⟨x, hx, rfl⟩
  exact ⟨r.app m x, SSet.core_le_preimage r m hx,
    (ConcreteCategory.congr_hom (NatTrans.congr_app c m) x).symm⟩

/-- The image of a core consists of equivalences. -/
theorem image_core_le_core {R S : SSet.{w}} (d : R ⟶ S) : R.core.image d ≤ S.core := by
  rintro m _ ⟨x, hx, rfl⟩
  exact SSet.core_le_preimage d m hx

/-- The image of a Kan core along a monomorphism is a Kan complex. -/
theorem kanComplex_image_core {R S : SSet.{w}} (d : R ⟶ S) [Mono d]
    [SSet.KanComplex (R.core : SSet.{w})] :
    SSet.KanComplex ((R.core.image d : S.Subcomplex) : SSet.{w}) :=
  kanComplex_of_iso (@asIso _ _ _ _ _
    (isIso_restrictMap_image d R.core fun _ x hx ↦ ⟨x, hx, rfl⟩))

/-- Over a contractible base the fibre product along a Kan fibration with a space equivalent to
a power is the next power. -/
theorem isWeakEquivalence_piLift_succ {P K B Z : SSet.{w}} [SSet.KanComplex K] [SSet.KanComplex B]
    [SSet.KanComplex Z] {p₁ : P ⟶ K} {p₂ : P ⟶ B} {f : K ⟶ Z} {g : B ⟶ Z} [Fibration f]
    (pb : IsPullback p₁ p₂ f g) (hZ : IsWeakEquivalence (terminal.from Z)) {m : ℕ}
    (φ : Fin (m + 1) → (P ⟶ K)) (ψ : Fin m → (B ⟶ K)) (hψ : IsWeakEquivalence (Pi.lift ψ))
    (h₁ : φ (Fin.last m) = p₁) (h₂ : ∀ i : Fin m, φ i.castSucc = p₂ ≫ ψ i) :
    IsWeakEquivalence (Pi.lift φ) := by
  have h₃ := (IsWeakEquivalence.of_isIso pb.isoPullback.hom).comp
    ((isWeakEquivalence_pullback_toProd f g hZ).comp
      ((IsWeakEquivalence.of_isIso (𝟙 K)).tensorHom hψ))
  let L := fun _ : Fin (m + 1) ↦ K
  have := isIso_piSucc L
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (lift (Pi.π L (Fin.last m)) (Pi.lift fun i : Fin m ↦ Pi.π L i.castSucc)))).1
      ((congrArg IsWeakEquivalence ?_).mp h₃)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (Pi.hom_ext _ _ fun j ↦ ?_)
  · simp [L, h₁]
  · simp [L, h₂, reassoc_of% pb.isoPullback_hom_snd]

namespace TensorMoritaDiagram

open MultiSimplicialSpace
open SimplicialSpace (levelVertices levelVerticesMap)

variable (a : ℕ) (c : SimplexCategory)

/-- Forgetting the chains. -/
def collapseChains : (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3) ⟶ ![⦋a⦌, ⦋0⦌, ⦋0⦌] :=
  Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (SimplexCategory.const _ _ 0) fun i ↦ i.elim0))

/-- Chains of length `0` as degenerate chains. -/
abbrev collapseIndex (m : ℕ) : cellIndex m a ⦋0⦌ ⟶ cellIndex m a c :=
  (𝟙 _, (collapseChains a c).op)

instance (m : ℕ) : IsSplitMono (collapseIndex a c m) :=
  IsSplitMono.mk' ⟨(𝟙 _, (show (![⦋a⦌, ⦋0⦌, ⦋0⦌] : MultiSimplex 3) ⟶ ![⦋a⦌, ⦋0⦌, c] from
    Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (SimplexCategory.const _ _ 0) fun i
        ↦ i.elim0))).op),
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun l ↦ by
      fin_cases l
      · exact Category.id_comp (obj := SimplexCategory) _
      · rfl
      · exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))⟩

/-- Forgetting points commutes with forgetting chains. -/
theorem pointsIndex_collapseIndex {m m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m') :
    pointsIndex g a ⦋0⦌ ≫ collapseIndex a c m' = collapseIndex a c m ≫ pointsIndex g a c := by
  have chains : firstIndexMap (𝟙 (⦋a⦌ : SimplexCategory)) c ≫ collapseChains a c =
      collapseChains a c ≫ firstIndexMap (𝟙 (⦋a⦌ : SimplexCategory)) ⦋0⦌ := by
    funext l
    fin_cases l <;> exact (Category.id_comp (obj := SimplexCategory) _).trans
      (Category.comp_id (obj := SimplexCategory) _).symm
  exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj chains.symm)

variable (X : GammaSpace.{w} 3)

/-- The degeneracy of chains on an iterated fibre product, over that on strings on no point. -/
noncomputable def towerCollapse : ∀ m,
    {D : (tupleTower a ⦋0⦌ X m).1 ⟶ (tupleTower a c X m).1 //
      (tupleTower a ⦋0⦌ X m).2 ≫ (X.directionFamily 1).map (collapseIndex a c 0) =
        D ≫ (tupleTower a c X m).2}
  | 0 => ⟨(X.directionFamily 1).map (collapseIndex a c 0),
      (Category.id_comp _).trans (Category.comp_id _).symm⟩
  | m + 1 => ⟨pullback.map _ _ _ _ ((X.directionFamily 1).map (collapseIndex a c 1))
      (towerCollapse m).1 ((X.directionFamily 1).map (collapseIndex a c 0))
      (by rw [← Functor.map_comp, ← Functor.map_comp, pointsIndex_collapseIndex])
      (towerCollapse m).2, by
      refine Eq.trans ?_ ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (towerCollapse m).2)⟩

/-- The comparison with the iterated fibre product respects degeneracy of chains. -/
theorem tupleMap_towerCollapse : ∀ m, (tupleMap a ⦋0⦌ X m).1 ≫ (towerCollapse a c X m).1 =
    (X.directionFamily 1).map (collapseIndex a c m) ≫ (tupleMap a c X m).1
  | 0 => by
    show (X.directionFamily 1).map _ ≫ (X.directionFamily 1).map _ = _ ≫ (X.directionFamily 1).map _
    rw [← Functor.map_comp, ← Functor.map_comp, pointsIndex_collapseIndex]
  | m + 1 => by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      rw [← Functor.map_comp, ← Functor.map_comp, pointsIndex_collapseIndex]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
      rw [Category.assoc, tupleMap_towerCollapse m, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, pointsIndex_collapseIndex]

/-- The points of an iterated fibre product respect degeneracy of chains. -/
theorem towerCollapse_tupleProj : ∀ m (i : Fin m),
    (towerCollapse a c X m).1 ≫ tupleProj a c X m i =
      tupleProj a ⦋0⦌ X m i ≫ (X.directionFamily 1).map (collapseIndex a c 1)
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      refine (congrArg (_ ≫ ·) (tupleProj_last a c X m)).trans ?_
      exact (pullback.lift_fst _ _ _).trans (congrArg (· ≫ _) (tupleProj_last a ⦋0⦌ X m)).symm
    | cast i =>
      refine (congrArg (_ ≫ ·) (tupleProj_castSucc a c X m i)).trans ?_
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (tupleProj_castSucc a ⦋0⦌ X m i)).symm
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (towerCollapse_tupleProj m i)).trans
        (Category.assoc _ _ _).symm)

theorem mono_towerCollapse : ∀ m, Mono (towerCollapse a c X m).1
  | 0 => inferInstanceAs (Mono ((X.directionFamily 1).map (collapseIndex a c 0)))
  | m + 1 => by
    have := mono_towerCollapse m
    refine ⟨fun u v e ↦ pullback.hom_ext ?_ ?_⟩
    · refine (cancel_mono ((X.directionFamily 1).map (collapseIndex a c 1))).1 ?_
      exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((e =≫ pullback.fst _ _).trans
          ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (pullback.lift_fst _ _ _)).trans
            (Category.assoc _ _ _).symm)))))
    · refine (cancel_mono (towerCollapse a c X m).1).1 ?_
      exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((e =≫ pullback.snd _ _).trans
          ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (pullback.lift_snd _ _ _)).trans
            (Category.assoc _ _ _).symm)))))

instance (m : ℕ) : Mono (towerCollapse a c X m).1 := mono_towerCollapse a c X m

/-- The vertices along strings on `m` points. -/
abbrev cellVertices (m : ℕ) : SSet.{w} :=
  levelVertices ((X.directionFamily 1).obj (cellIndex m a c))

/-- The objects along strings on `m` points. -/
abbrev cellObjects (m : ℕ) : (cellVertices a c X m).Subcomplex :=
  (cellVertices a ⦋0⦌ X m).core.image
    (levelVerticesMap ((X.directionFamily 1).map (collapseIndex a c m)))

/-- The objects along an iterated fibre product. -/
noncomputable abbrev towerObjects (m : ℕ) : (levelVertices (tupleTower a c X m).1).Subcomplex :=
  (levelVertices (tupleTower a ⦋0⦌ X m).1).core.image (levelVerticesMap (towerCollapse a c X m).1)

theorem cellObjects_le_points {m m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m') :
    cellObjects a c X m ≤ (cellObjects a c X m').preimage
      (levelVerticesMap ((X.directionFamily 1).map (pointsIndex g a c))) :=
  image_core_le_preimage (SimplicialSpace.levelVerticesMap_comm (by
    rw [← Functor.map_comp, ← Functor.map_comp, pointsIndex_collapseIndex]))

theorem cellObjects_le_tupleMap (m : ℕ) :
    cellObjects a c X m ≤ (towerObjects a c X m).preimage (levelVerticesMap (tupleMap a c X m).1) :=
  image_core_le_preimage
    (SimplicialSpace.levelVerticesMap_comm (tupleMap_towerCollapse a c X m).symm)

theorem towerObjects_le_tupleProj (m : ℕ) (i : Fin m) :
    towerObjects a c X m ≤ (cellObjects a c X 1).preimage
        (levelVerticesMap (tupleProj a c X m i)) :=
  image_core_le_preimage (SimplicialSpace.levelVerticesMap_comm (towerCollapse_tupleProj a c X m i))

variable {X}

/-- Strings on `m` points are discretely fibrant along their lengths. -/
theorem isDiscretelyFibrant_cell (hX : IsInjectivelyFibrant X) (m : ℕ) :
    SimplicialSpace.IsDiscretelyFibrant ((X.directionFamily 1).obj (cellIndex m a c)) :=
  isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _

variable {P : TensorMoritaDiagram.{w}} {η : P.stringSpace ⟶ X} (hs : P.IsSegalDiagram)
  (h : P.IsStringDiagram) (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η)

include hs h hX hη

/-- The comparison with the iterated fibre product is a trivial fibration on vertices. -/
theorem rlp_levelVerticesMap_tupleMap (m : ℕ) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp (levelVerticesMap (tupleMap a c X m).1) :=
  SimplicialSpace.rlp_levelVerticesMap
    (.of_isInjectiveFibration (isInjectiveFibration_tupleMap a c hX m))
    (isDiscretelyFibrant_cell a c hX m) (isDiscretelyFibrant_tupleTower a c hX m)
    (isSegalSpace_cell h hX hη m a c) (isSegalSpace_tupleTower a c hX h hη m)
    (surjective_tupleMap a c hX hs h hη m) (rlp_relativeRestriction_tupleMap a c hX hs h hη m)

/-- Classifications of tuples: the comparison with the iterated fibre product is a trivial
fibration. -/
theorem rlp_pinned_tupleMap (m : ℕ) (b : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp
      ((pinnedDiagramMap _ (cellObjects_le_tupleMap a c X m)).app b) := by
  have hd := isDiscretelyFibrant_tupleTower a ⦋0⦌ hX m
  have sd := isSegalSpace_tupleTower a ⦋0⦌ hX h hη m
  have := hd.quasicategory_levelVertices sd
  have hc := isDiscretelyFibrant_cell a ⦋0⦌ hX m
  have : SSet.Quasicategory (cellVertices a ⦋0⦌ X m) :=
    hc.quasicategory_levelVertices (isSegalSpace_cell h hX hη m a ⦋0⦌)
  refine rlp_pinnedDiagramMap_app _ _ (rlp_levelVerticesMap_tupleMap a c hs h hX hη m) ?_ b
  exact rlp_restrictMap_map_image _
    (SimplicialSpace.levelVerticesMap_comm (tupleMap_towerCollapse a c X m).symm)
    (SSet.core_le_preimage _) (cellObjects_le_tupleMap a c X m)
    (SSet.rlp_coreMap (hd.hasEquivalenceHornFillers_levelVertices sd) _
      (rlp_levelVerticesMap_tupleMap a ⦋0⦌ hs h hX hη m))

omit hs in
/-- Classifications of strings have Kan values. -/
theorem kanComplex_pinned_cell (m : ℕ) (b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((pinnedDiagram (cellObjects a c X m)).obj b) := by
  have hd := fun c ↦ isDiscretelyFibrant_cell a c hX m
  have sd := fun c ↦ isSegalSpace_cell h hX hη m a c
  have : ∀ c, SSet.Quasicategory (cellVertices a c X m) := fun c ↦
    (hd c).quasicategory_levelVertices (sd c)
  have := SSet.kanComplex_core ((hd ⦋0⦌).hasEquivalenceHornFillers_levelVertices (sd ⦋0⦌))
  have := kanComplex_image_core (levelVerticesMap ((X.directionFamily 1).map (collapseIndex a c m)))
  exact kanComplex_pinnedMaps ((hd c).hasEquivalenceHornFillers_levelVertices (sd c))
    (image_core_le_core _) _

omit hs in
/-- Classifications of iterated fibre products have Kan values. -/
theorem kanComplex_pinned_tower (m : ℕ) (b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((pinnedDiagram (towerObjects a c X m)).obj b) := by
  have hd := fun c ↦ isDiscretelyFibrant_tupleTower a c hX m
  have sd := fun c ↦ isSegalSpace_tupleTower a c hX h hη m
  have : ∀ c, SSet.Quasicategory (levelVertices (tupleTower a c X m).1) := fun c ↦
    (hd c).quasicategory_levelVertices (sd c)
  have := SSet.kanComplex_core ((hd ⦋0⦌).hasEquivalenceHornFillers_levelVertices (sd ⦋0⦌))
  have := kanComplex_image_core (levelVerticesMap (towerCollapse a c X m).1)
  exact kanComplex_pinnedMaps ((hd c).hasEquivalenceHornFillers_levelVertices (sd c))
    (image_core_le_core _) _

/-- The classification of strings on no point is contractible. -/
theorem isWeakEquivalence_terminal_pinned (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (terminal.from ((pinnedDiagram (cellObjects a c X 0)).obj b)) := by
  let Z := fun c ↦ (X.directionFamily 1).obj (cellIndex 0 a c)
  let V := levelVertices SimplicialSpace.point.{w}
  let f := fun c ↦ levelVerticesMap (SimplicialSpace.isTerminalPoint.from (Z c))
  have hV : IsTerminal V := IsTerminal.ofUniqueHom
    (fun C ↦ ({ app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl } : C ⟶ V))
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hd := fun c ↦ isDiscretelyFibrant_cell a c hX 0
  have hw : ∀ c b, IsWeakEquivalence (terminal.from ((Z c).obj b)) := fun c b ↦
    isWeakEquivalence_terminal_levelZero hs h hX hη
      ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj b.unop)
  have sd := fun c ↦ isSegalSpace_cell h hX hη 0 a c
  have hr := fun c ↦ SimplicialSpace.rlp_levelVertices_of_contractible (hd c) (sd c) (hw c)
  have : SSet.Quasicategory (levelVertices (Z ⦋0⦌)) := (hd ⦋0⦌).quasicategory_levelVertices (sd ⦋0⦌)
  have hp := (isCompleteSegalSpace_const _ (kanComplex_discreteSSet PUnit.{w + 1})).toIsSegalSpace
  have : SSet.Quasicategory V :=
    SimplicialSpace.isDiscretelyFibrant_point.quasicategory_levelVertices hp
  let T := (V.core).image (𝟙 V)
  have h₁ : cellObjects a c X 0 ≤ T.preimage (f c) :=
    image_core_le_preimage (r := f ⦋0⦌) (hV.hom_ext _ _)
  have hP := rlp_pinnedDiagramMap_app (f c) h₁ (hr c) (rlp_restrictMap_map_image _ (r := f ⦋0⦌)
    (hV.hom_ext _ _) (SSet.core_le_preimage _) h₁ (SSet.rlp_coreMap
      (SimplicialSpace.isDiscretelyFibrant_point.hasEquivalenceHornFillers_levelVertices hp) _
      (hr ⦋0⦌))) b
  have hT : (⊤ : V.Subcomplex) ≤ T := by
    intro m x _
    refine ⟨x, ?_, rfl⟩
    have : IsIso (terminal.from V) := isIso_of_isTerminal hV terminalIsTerminal _
    have : IsIso (terminal.from (⊤_ SSet.{w})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    have : SSet.KanComplex (⊤_ SSet.{w}) := inferInstance
    have : SSet.KanComplex V := kanComplex_of_iso (asIso (terminal.from V)).symm
    have : SSet.KanComplex ((⊤ : V.Subcomplex) : SSet.{w}) :=
      kanComplex_of_iso (SSet.Subcomplex.topIso V).symm
    exact SSet.le_core_of_isKan ⊤ m trivial
  have hQ : IsTerminal ((pinnedDiagram T).obj b) := IsTerminal.ofUniqueHom
    (fun C ↦ SSet.Subcomplex.lift (MonoidalClosed.curry (hV.from _)) (by
      rintro m _ ⟨x, rfl⟩
      exact (mem_pinnedMaps_iff T _ _).2 fun p ↦ hT m trivial))
    fun C u ↦ (cancel_mono (pinnedMaps T _).ι).1
      (MonoidalClosed.uncurry_injective (hV.hom_ext _ _))
  have : IsIso (terminal.from ((pinnedDiagram T).obj b)) :=
    isIso_of_isTerminal hQ terminalIsTerminal _
  rw [Subsingleton.elim (terminal.from ((pinnedDiagram (cellObjects a c X 0)).obj b))
    ((pinnedDiagramMap (f c) h₁).app b ≫ terminal.from _)]
  exact (IsWeakEquivalence.of_rlp hP).comp (.of_isIso _)

/-- The classification of an iterated fibre product is the power. -/
theorem isWeakEquivalence_pinned_tupleProj (m : ℕ) (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i ↦
      (pinnedDiagramMap _ (towerObjects_le_tupleProj a c X m i)).app b) := by
  let K₁ := (pinnedDiagram (cellObjects a c X 1)).obj b
  induction m with
  | zero =>
    have : IsIso (terminal.from (∏ᶜ fun _ : Fin 0 ↦ K₁)) :=
      ⟨Pi.lift fun i : Fin 0 ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0, terminal.hom_ext _ _⟩
    refine (IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso (terminal.from (∏ᶜ fun _ : Fin 0 ↦ K₁)))).1 ?_
    rw [Subsingleton.elim (_ ≫ terminal.from _) (terminal.from _)]
    exact isWeakEquivalence_terminal_pinned a c hs h hX hη b
  | succ m ih =>
    let q := fun c ↦ (X.directionFamily 1).map (pointsIndex (forgetAll 1) a c)
    let t := fun c ↦ (tupleTower a c X m).2
    have pbV := fun c ↦ SimplicialSpace.isPullback_levelVerticesMap
      (IsPullback.of_hasPullback (q c) (t c))
    have hd := fun m c ↦ isDiscretelyFibrant_cell a c hX m
    have sd := fun m c ↦ isSegalSpace_cell h hX hη m a c
    have hw : ∀ b, IsWeakEquivalence
        (terminal.from (((X.directionFamily 1).obj (cellIndex 0 a ⦋0⦌)).obj b)) := fun b ↦
      isWeakEquivalence_terminal_levelZero hs h hX hη
        ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, ⦋0⦌] : MultiSimplex 3)).obj b.unop)
    have : ∀ m c, SSet.Quasicategory (cellVertices a c X m) := fun m c ↦
      (hd m c).quasicategory_levelVertices (sd m c)
    have : SSet.KanComplex ((cellVertices a ⦋0⦌ X 1).core : SSet.{w}) :=
      SSet.kanComplex_core ((hd 1 ⦋0⦌).hasEquivalenceHornFillers_levelVertices (sd 1 ⦋0⦌))
    have hq := fun c ↦ SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (GammaSpace.isInjectiveFibration_map hX (pointsIndex (forgetAll 1) a c)
        (injective_restrictIndex_indexMap c (forgetAll 1) (𝟙 _)))
    have hq₀ := SimplicialSpace.fibration_coreMap_of_contractible (hq ⦋0⦌) (hd 1 _) (hd 0 _)
      (sd 1 _) (sd 0 _) hw
    have : Fibration (SSet.coreMap (levelVerticesMap (t ⦋0⦌))) :=
      SimplicialSpace.fibration_coreMap_of_contractible
        (.of_isInjectiveFibration (isInjectiveFibration_tupleTower a ⦋0⦌ hX m))
        (isDiscretelyFibrant_tupleTower a _ hX m) (hd 0 _) (isSegalSpace_tupleTower a _ hX h hη m)
        (sd 0 _) hw
    have cq : (X.directionFamily 1).map (collapseIndex a c 1) ≫ q c =
        q ⦋0⦌ ≫ (X.directionFamily 1).map (collapseIndex a c 0) := by
      rw [← Functor.map_comp, ← Functor.map_comp, pointsIndex_collapseIndex]
    have hT : towerObjects a c X (m + 1) =
        (cellObjects a c X 1).preimage (levelVerticesMap (pullback.fst (q c) (t c))) ⊓
          (towerObjects a c X m).preimage (levelVerticesMap (pullback.snd (q c) (t c))) := by
      exact ((preimage_image_inf_eq_image (pbV ⦋0⦌) (pbV c)
        (d := levelVerticesMap (towerCollapse a c X (m + 1)).1)
        (SimplicialSpace.levelVerticesMap_comm (pullback.lift_fst _ _ _))
        (SimplicialSpace.levelVerticesMap_comm (pullback.lift_snd _ _ _))
        (SimplicialSpace.levelVerticesMap_comm cq)
        (SimplicialSpace.levelVerticesMap_comm (towerCollapse a c X m).2.symm)).trans
          (congrArg (fun U ↦ SSet.Subcomplex.image U _)
            (SSet.core_eq_preimage_inf (pbV ⦋0⦌)).symm)).symm
    have h₁ := hT.le.trans inf_le_left
    have h₂ := hT.le.trans inf_le_right
    have k₁ := image_core_le_preimage (r := levelVerticesMap (q ⦋0⦌))
      (SimplicialSpace.levelVerticesMap_comm cq)
    have k₂ := image_core_le_preimage (r := levelVerticesMap (t ⦋0⦌))
      (SimplicialSpace.levelVerticesMap_comm (towerCollapse a c X m).2.symm)
    have pb := isPullback_pinnedDiagramMap_app (pbV c) hT h₁ h₂ k₁ k₂ b
    have := kanComplex_pinned_cell a c h hX hη 1 b
    have := kanComplex_pinned_cell a c h hX hη 0 b
    have := kanComplex_pinned_tower a c h hX hη m b
    have : SSet.InnerFibration (levelVerticesMap (q c)) :=
      (hq c).innerFibration_levelVerticesMap (hd 1 c) (hd 0 c) (sd 1 c) (sd 0 c)
    have : Fibration ((pinnedDiagramMap (levelVerticesMap (q c)) k₁).app b) :=
      fibration_pinnedDiagramMap_app ((hd 0 c).hasEquivalenceHornFillers_levelVertices (sd 0 c))
        ((hq c).hasEquivalenceHornLifts_levelVerticesMap (hd 1 c) (hd 0 c) (sd 1 c) (sd 0 c))
        (image_core_le_core _) k₁ ((SSet.modelCategoryQuillen.fibration_iff _).2
            (rlp_restrictMap_map_image J
          (SimplicialSpace.levelVerticesMap_comm cq) (SSet.core_le_preimage _) k₁
          ((SSet.modelCategoryQuillen.fibration_iff _).1 hq₀))) b
    refine isWeakEquivalence_piLift_succ pb (isWeakEquivalence_terminal_pinned a c hs h hX hη b)
      _ _ ih ?_ fun j ↦ ?_
    · exact congrArg (NatTrans.app · b) (pinnedDiagramMap_congr
        (congrArg levelVerticesMap (tupleProj_last a c X m)) _ _)
    · refine Eq.trans ?_ (congrArg (NatTrans.app · b) (pinnedDiagramMap_comp _ _ h₂
        (towerObjects_le_tupleProj a c X m j)
        (le_preimage_comp h₂ (towerObjects_le_tupleProj a c X m j))))
      exact congrArg (NatTrans.app · b) (pinnedDiagramMap_congr
        ((congrArg levelVerticesMap (tupleProj_castSucc a c X m j)).trans
          (Functor.whiskerRight_comp _ _ _)) _ _)

/-- The classification of strings on `m` points is the power of that on one point. -/
theorem isWeakEquivalence_pinned_points (m : ℕ) (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i ↦
      (pinnedDiagramMap _ (cellObjects_le_points a c X (SegalGamma.proj m i))).app b) := by
  refine (congrArg IsWeakEquivalence ?_).mp
    ((IsWeakEquivalence.of_rlp (rlp_pinned_tupleMap a c hs h hX hη m b)).comp
      (isWeakEquivalence_pinned_tupleProj a c hs h hX hη m b))
  refine Pi.hom_ext _ _ fun i ↦ ?_
  rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← NatTrans.comp_app,
    ← pinnedDiagramMap_comp _ _ (cellObjects_le_tupleMap a c X m)
      (towerObjects_le_tupleProj a c X m i)
      (le_preimage_comp (cellObjects_le_tupleMap a c X m) (towerObjects_le_tupleProj a c X m i))]
  exact congrArg (NatTrans.app · b) (pinnedDiagramMap_congr
    ((Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg levelVerticesMap (tupleMap_proj a c m i))) _ _)

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe

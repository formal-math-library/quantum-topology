/-
The rows of markings of a change of objects and their functor to pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FixedRows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkRows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFamilies
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingClass

/-!
# Rows of markings of a change of objects

The markings of the simplices of the levels `(a, 0, …, 0)` of a change of objects are labelled at
their vertices by the new objects, by fibrations, and carry marked families of pointed simplices.
With constant labels the edges out of the base are constant, so the homotopy category of the
fixed rows has a functor to pointed objects.

## Main definitions and results

* `BraidedDualizability.FramedPart.readingRow`, `rowLabels`, `readingFamiliesRow`
* `fixedFamilies`, `isConstant_fixedFamilies`, `fixedEdgeFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hY : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {e : levelPoint Y 0}
  {W Z : SimplicialObject SSet.{u}}

/-- Marked families pulled back along a map of simplicial spaces. -/
def MarkedFamilies.comap (M : MarkedFamilies hY hc e Z) (φ : W ⟶ Z) :
    MarkedFamilies hY hc e W where
  family z := M.family ((φ.app _).app _ z)
  isImage {a a' d d'} θ κ z := by
    have key : ∀ y, y = (Z.map θ.op).app _ ((Z _⦋a⦌).map κ.op ((φ.app _).app _ z)) →
        (M.family ((φ.app _).app _ z)).IsImage (M.family y) (𝟙 Y) (SSet.stdSimplex.map κ) θ := by
      rintro _ rfl
      exact M.isImage θ κ _
    refine key _ ?_
    rw [← NatTrans.comp_app_apply, φ.naturality, NatTrans.comp_app_apply,
      NatTrans.naturality_apply]
  marking z := M.marking ((φ.app _).app _ z)
  marking_map {a a' d d'} θ κ z := by
    have key : ∀ y, y = (Z.map θ.op).app _ ((Z _⦋a⦌).map κ.op ((φ.app _).app _ z)) →
        ∀ h : (M.family ((φ.app _).app _ z)).IsImage (M.family y) (𝟙 Y)
          (SSet.stdSimplex.map κ) θ,
        PointedChain.Hom.mapMarking
            (FamilyObj.toChain.map (X := familyObj hY hc (M.family ((φ.app _).app _ z)))
              (Y := familyObj hY hc (M.family y))
              ⟨𝟙 Y, SSet.stdSimplex.map κ, θ, h⟩) (M.marking ((φ.app _).app _ z)) =
          M.marking y := by
      rintro _ rfl h
      exact M.marking_map θ κ _
    refine key _ ?_ _
    rw [← NatTrans.comp_app_apply, φ.naturality, NatTrans.comp_app_apply,
      NatTrans.naturality_apply]

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

open FFT (MarkedFamilies)

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  (m : SegalGamma)

/-- The row of markings. -/
abbrev readingRow : SimplicialObject SSet.{u} :=
  markRow (markings (readingMarks (τ := τ) hA)) m

/-- The projection to the rows of homotopy fibre products. -/
abbrev readingProj : readingRow (τ := τ) hA m ⟶ Prod.sectR m SimplexCategoryᵒᵖ ⋙ pointedRow τ :=
  Functor.whiskerLeft (Prod.sectR m SimplexCategoryᵒᵖ)
    (markingsProj (readingMarks hA) ≫ rowComparison τ)

/-- The new objects at the vertices, as labels. -/
def rowLabels : readingRow (τ := τ) hA m ⟶ vertexPower.flip.obj (Q.obj m) where
  app a := (readingProj hA m).app a ≫
    hoPullback.snd (vertexLegAt A m a (op (zeroIndex (n + 1))))
      ((vertexPower.obj a).map (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1)))))
  naturality a b φ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((readingProj hA m).naturality φ)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((pointedRow_map_snd (τ := τ) (𝟙 m) φ).trans
          (congrArg (_ ≫ ·) ?_))).trans (Category.assoc _ _ _).symm)))
    rw [Q.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

/-- The relabelling of the levels of the change of objects is invertible. -/
theorem isIso_rowComparison (a : SimplexCategoryᵒᵖ) : IsIso ((rowComparison τ).app (m, a)) := by
  have := isIso_relabelFirst n (zeroIndex (n + 1))
  show IsIso ((((repointedLevels A (pointingTarget τ)).obj m).obj a).map
    (relabelFirst n (zeroIndex (n + 1))).op)
  infer_instance

section SectR

universe w v

variable {J : Type w} [Category.{v} J] {M R P : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : M ⟶ R)
  (c : R ⟶ P) {j : J} {a : SimplexCategoryᵒᵖ}

/-- A fibration followed by an isomorphism and a fibration, read in a row. -/
theorem fibration_whiskerLeft_sectR_comp {T : SSet.{u}}
    {s : (Prod.sectR j SimplexCategoryᵒᵖ ⋙ P).obj a ⟶ T} (hp : Fibration (p.app (j, a)))
    (hc : IsIso (c.app (j, a))) (hs : Fibration s) :
    Fibration ((Functor.whiskerLeft (Prod.sectR j SimplexCategoryᵒᵖ) (p ≫ c)).app a ≫ s) := by
  have : Fibration ((Functor.whiskerLeft (Prod.sectR j SimplexCategoryᵒᵖ) (p ≫ c)).app a) := by
    show Fibration (p.app (j, a) ≫ c.app (j, a))
    infer_instance
  infer_instance

/-- A composite of isomorphisms, read in a row. -/
theorem isIso_whiskerLeft_sectR_comp (hp : IsIso (p.app (j, a))) (hc : IsIso (c.app (j, a))) :
    IsIso ((Functor.whiskerLeft (Prod.sectR j SimplexCategoryᵒᵖ) (p ≫ c)).app a) := by
  show IsIso (p.app (j, a) ≫ c.app (j, a))
  infer_instance

variable {L : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (F : (simplices L).Elements ⥤ Type u)

/-- What holds of a marked simplex moved along an operator holds of the simplex of the row moved
along it. -/
theorem markRow_moved_rec (i : J) {a a' d d' : ℕ} {θ : ⦋a'⦌ ⟶ ⦋a⦌} {κ : ⦋d'⦌ ⟶ ⦋d⦌}
    {z : ((markRow (markings F) i) _⦋a⦌) _⦋d⦌}
    {motive : ((markRow (markings F) i) _⦋a'⦌) _⦋d'⦌ → Prop}
    (h : motive ⟨(simplices L).map (Prod.mkHom (Prod.mkHom (𝟙 i) θ.op) κ.op) z.1,
      moveMark F (Prod.mkHom (Prod.mkHom (𝟙 i) θ.op) κ.op) rfl z.2⟩) :
    motive (((markRow (markings F) i).map θ.op).app _
      (((markRow (markings F) i) _⦋a⦌).map κ.op z)) := by
  refine (congrArg motive ?_).mp h
  refine Eq.trans ?_ (ConcreteCategory.congr_hom ((markedSimplices F).map_comp
    (Prod.mkHom (𝟙 ((i, op ⦋a⦌) : J × SimplexCategoryᵒᵖ)) κ.op)
    (Prod.mkHom (Prod.mkHom (𝟙 i) θ.op) (𝟙 (op ⦋d'⦌)))) z)
  refine (congrArg (fun t => (markedSimplices F).map t z) (Prod.ext ?_ ?_)).symm
  · exact Category.id_comp _
  · exact Category.comp_id _

end SectR

include hA in
/-- Vertices have unique markings. -/
theorem isIso_markingsProj_zero :
    IsIso ((markingsProj (readingMarks (τ := τ) hA)).app (m, op ⦋0⦌)) := by
  refine (isCovering_markingsProj (isTransported_readingMarks hA) _).isIso_of_bijective
    ⟨?_, fun z => ?_⟩
  · rintro ⟨z, u⟩ ⟨z', u'⟩ (e' : z = z')
    subst e'
    obtain ⟨hu⟩ := nonempty_unique_readingMarks hA m z
    exact congrArg (Sigma.mk z) (hu.uniq u |>.trans (hu.uniq u').symm)
  · obtain ⟨hu⟩ := nonempty_unique_readingMarks (τ := τ) hA m z
    exact ⟨⟨z, hu.default⟩, rfl⟩

include hA in
/-- The projection of a row is invertible on objects. -/
theorem isIso_readingProj_zero : IsIso ((readingProj (τ := τ) hA m).app (op ⦋0⦌)) :=
  isIso_whiskerLeft_sectR_comp (markingsProj (readingMarks hA)) (rowComparison τ)
    (isIso_markingsProj_zero hA m) (isIso_rowComparison m (op ⦋0⦌))

include hA in
/-- The labels are fibrations. -/
theorem fibration_rowLabels (a : SimplexCategoryᵒᵖ) :
    Fibration ((rowLabels (τ := τ) hA m).app a) := by
  have hK : ∀ K, SSet.KanComplex ((A.obj m).obj K) := fun K => (hA m).kanComplex_obj 0 K.unop
  have : SSet.KanComplex ((((splitFirst (n + 1)).obj (A.obj m)).obj a).obj
      (op (zeroIndex (n + 1)))) := hK (op ((consFunctor (n + 1)).obj (a.unop, zeroIndex (n + 1))))
  have : SSet.KanComplex ((vertexPower.obj a).obj
      ((((splitFirst (n + 1)).obj (A.obj m)).obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1))))) :=
    have : SSet.KanComplex ((((splitFirst (n + 1)).obj (A.obj m)).obj (op ⦋0⦌)).obj
        (op (zeroIndex (n + 1)))) := hK (op ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1))))
    kanComplex_vertexPower _ _
  have : Fibration (hoPullback.snd (vertexLegAt A m a (op (zeroIndex (n + 1))))
      ((vertexPower.obj a).map (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1)))))) :=
    fibration_hoPullback_snd _ _
  exact fibration_whiskerLeft_sectR_comp (markingsProj (readingMarks hA)) (rowComparison τ)
    (isCovering_markingsProj (isTransported_readingMarks hA) (m, a)).fibration
    (isIso_rowComparison m a) this

include hA in
/-- The labels of objects are an equivalence. -/
theorem isWeakEquivalence_rowLabels :
    IsWeakEquivalence (objectLabel (rowLabels (τ := τ) hA m)) := by
  have : IsIso (vertexLegAt A m (op ⦋0⦌) (op (zeroIndex (n + 1)))) :=
    isIso_vertexMaps_app_app_zero ((splitFirst (n + 1)).obj (A.obj m)) _
  exact ((@isWeakEquivalence_of_isIso _ _ _ (isIso_readingProj_zero (τ := τ) hA m)).comp
    (isWeakEquivalence_hoPullback_snd_of_isIso (vertexLegAt A m (op ⦋0⦌) (op (zeroIndex (n + 1))))
      _)).comp (@isWeakEquivalence_of_isIso _ _ _ (isIso_vertexPower_π_zero (Q.obj m)))

/-- The element of a simplex of the row. -/
abbrev rowElement {a d : ℕ} (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements :=
  ⟨((m, op ⦋a⦌), op ⦋d⦌), z.1⟩

/-- The identity of a value acts as the identity on 1-cells. -/
theorem cellsMap_id : cellsMap 1 (A.map (𝟙 m)) = 𝟙 ((A.obj m).cells 1) :=
  (congrArg (cellsMap 1) (A.map_id m)).trans rfl

/-- The operator moving the simplices of a row. -/
abbrev rowMove {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌) :
    (((m, op ⦋a⦌), op ⦋d⦌) : (SegalGamma × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ) ⟶
      ((m, op ⦋a'⦌), op ⦋d'⦌) :=
  Prod.mkHom (Prod.mkHom (𝟙 m) θ.op) κ.op

/-- A moved simplex. -/
abbrev movedSimplex {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) : ((readingRow (τ := τ) hA m) _⦋a'⦌) _⦋d'⦌ :=
  ⟨(simplices (rowObjects (repointed A (pointingTarget τ)))).map (rowMove m θ κ) z.1,
    moveMark (readingMarks hA) (rowMove m θ κ) rfl z.2⟩

/-- The element of a moved simplex. -/
abbrev movedElement {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements :=
  rowElement hA m (movedSimplex hA m θ κ z)

/-- The map of elements along an operator of the row. -/
abbrev movingHom {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    rowElement hA m z ⟶ movedElement hA m θ κ z :=
  CategoryOfElements.homMk _ _ (rowMove m θ κ) rfl

/-- The families of a moved simplex are images. -/
theorem isImage_movingHom {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    (readFamily (elementMap (rowElement hA m z))).IsImage
      (readFamily (elementMap (movedElement hA m θ κ z))) (𝟙 ((A.obj m).cells 1))
      (SSet.stdSimplex.map κ) θ := by
  have key : ∀ ψ : (A.obj m).cells 1 ⟶ (A.obj m).cells 1, ψ = 𝟙 _ →
      (readFamily (elementMap (rowElement hA m z))).IsImage
        (readFamily (elementMap (movedElement hA m θ κ z))) ψ (SSet.stdSimplex.map κ) θ →
      (readFamily (elementMap (rowElement hA m z))).IsImage
        (readFamily (elementMap (movedElement hA m θ κ z))) (𝟙 _) (SSet.stdSimplex.map κ) θ := by
    rintro _ rfl h
    exact h
  exact key _ (cellsMap_id m) ((readingFamilies hA).map (movingHom hA m θ κ z)).isImage

/-- The markings of a moved simplex are the moved markings. -/
theorem mapMarking_movingHom {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌)
    (h : (readFamily (elementMap (rowElement hA m z))).IsImage
      (readFamily (elementMap (movedElement hA m θ κ z))) (𝟙 ((A.obj m).cells 1))
      (SSet.stdSimplex.map κ) θ) :
    FFT.PointedChain.Hom.mapMarking (FFT.FamilyObj.toChain.map
      (X := FFT.familyObj (cellsRow hA m) (cellsColumn hA m)
        (readFamily (elementMap (rowElement hA m z))))
      (Y := FFT.familyObj (cellsRow hA m) (cellsColumn hA m)
        (readFamily (elementMap (movedElement hA m θ κ z))))
      ⟨𝟙 _, SSet.stdSimplex.map κ, θ, h⟩) z.2 =
    (readingMarks hA).map (movingHom hA m θ κ z) z.2 := by
  have e₁ : (readingFamilies hA).map (movingHom hA m θ κ z) = ⟨𝟙 _, SSet.stdSimplex.map κ, θ, h⟩ :=
    FFT.FamilyObj.Hom.ext (cellsMap_id m) rfl rfl
  show _ = FFT.PointedChain.Hom.mapMarking
    (FFT.FamilyObj.toChain.map ((readingFamilies hA).map (movingHom hA m θ κ z))) z.2
  rw [e₁]
  rfl

/-- The family of a simplex of a row. -/
abbrev rowFamily {a d : ℕ} (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    FFT.SimplexFamily ((A.obj m).cells 1) (baseVertex A e m) Δ[d] a :=
  readFamily (elementMap (rowElement hA m z))

/-- The families of a row go to the families of its images. -/
theorem isImage_rowFamily {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    (rowFamily hA m z).IsImage
      (rowFamily hA m (((readingRow hA m).map θ.op).app _ (((readingRow hA m) _⦋a⦌).map κ.op z)))
      (𝟙 ((A.obj m).cells 1)) (SSet.stdSimplex.map κ) θ :=
  markRow_moved_rec (readingMarks (τ := τ) hA) m
    (motive := fun y => (rowFamily hA m z).IsImage (rowFamily hA m y) (𝟙 ((A.obj m).cells 1))
      (SSet.stdSimplex.map κ) θ)
    (isImage_movingHom hA m θ κ z)

/-- The marking of a simplex of a row, as a marking of its family. -/
abbrev rowMarking {a d : ℕ} (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    (FFT.FamilyObj.toChainObj
      (FFT.familyObj (cellsRow hA m) (cellsColumn hA m) (rowFamily hA m z))).data.Marking :=
  z.2

/-- The markings of a row go to the markings of its images. -/
theorem mapMarking_rowMarking {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    FFT.PointedChain.Hom.mapMarking (FFT.FamilyObj.toChain.map
        (X := FFT.familyObj (cellsRow hA m) (cellsColumn hA m) (rowFamily hA m z))
        (Y := FFT.familyObj (cellsRow hA m) (cellsColumn hA m) (rowFamily hA m
          (((readingRow hA m).map θ.op).app _ (((readingRow hA m) _⦋a⦌).map κ.op z))))
        ⟨𝟙 _, SSet.stdSimplex.map κ, θ, isImage_rowFamily hA m θ κ z⟩) (rowMarking hA m z) =
      rowMarking hA m (((readingRow hA m).map θ.op).app _
        (((readingRow hA m) _⦋a⦌).map κ.op z)) :=
  markRow_moved_rec (readingMarks (τ := τ) hA) m
    (motive := fun y => ∀ h : (rowFamily hA m z).IsImage (rowFamily hA m y)
        (𝟙 ((A.obj m).cells 1)) (SSet.stdSimplex.map κ) θ,
      FFT.PointedChain.Hom.mapMarking (FFT.FamilyObj.toChain.map
        (X := FFT.familyObj (cellsRow hA m) (cellsColumn hA m) (rowFamily hA m z))
        (Y := FFT.familyObj (cellsRow hA m) (cellsColumn hA m) (rowFamily hA m y))
        ⟨𝟙 _, SSet.stdSimplex.map κ, θ, h⟩) (rowMarking hA m z) = rowMarking hA m y)
    (mapMarking_movingHom hA m θ κ z) _

/-- **The marked families of the simplices of a row of markings.** -/
def readingFamiliesRow : MarkedFamilies (cellsRow hA m) (cellsColumn hA m) (baseVertex A e m)
    (readingRow (τ := τ) hA m) where
  family z := rowFamily hA m z
  isImage := isImage_rowFamily hA m
  marking z := rowMarking hA m z
  marking_map := mapMarking_rowMarking hA m

/-- The new object at a vertex of a simplex is its label. -/
theorem readPoint_rowElement {a d : ℕ} (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌)
    (v : Fin (a + 1)) :
    readPoint (elementMap (rowElement hA m z)) v = SSet.yonedaEquiv.symm
      (((rowLabels hA m).app (op ⦋a⦌)).app (op ⦋d⦌) z v) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine congrArg ((hoPullback.snd _ _ ≫ vertexPower.π (op ⦋a⦌) (Q.obj m) v).app (op ⦋d⦌)) ?_
  exact (SSet.yonedaEquiv_comp _ _).trans
    (congrArg (((rowComparison τ).app (m, op ⦋a⦌)).app (op ⦋d⦌)) (Equiv.apply_symm_apply _ z.1))

/-- The fixed row. -/
abbrev fixedRow : SimplicialObject SSet.{u} :=
  fixedRows (rowLabels (τ := τ) hA m)

/-- The marked families of the fixed row. -/
def fixedFamilies : MarkedFamilies (cellsRow hA m) (cellsColumn hA m) (baseVertex A e m)
    (fixedRow (τ := τ) hA m) :=
  (readingFamiliesRow hA m).comap (fixedι (rowLabels hA m))

/-- The new objects of the fixed row are constant. -/
theorem readPoint_fixed {a : ℕ} (w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋1⦌) (v : Fin (a + 1)) :
    ∃ q : (Δ[0] : SSet.{u}) ⟶ Q.obj m,
      readPoint (elementMap (rowElement hA m (((fixedι (rowLabels hA m)).app _).app _ w))) v =
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ q := by
  have h := congrArg (fun φ => φ.app (op ⦋1⦌))
    (isPullback_fixedRows (rowLabels (τ := τ) hA m) (op ⦋a⦌)).w
  have h' := congrFun (ConcreteCategory.congr_hom h w) v
  refine ⟨SSet.yonedaEquiv.symm (show (Q.obj m) _⦋0⦌ from
    ((fixedLabels (rowLabels (τ := τ) hA m)).app (op ⦋a⦌)).app (op ⦋1⦌) w v), ?_⟩
  rw [readPoint_rowElement]
  refine (congrArg SSet.yonedaEquiv.symm h').trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_naturality_left _ _).symm
  refine congrArg SSet.yonedaEquiv.symm ?_
  show (Q.obj m).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ = _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from
    SimplexCategory.isTerminalZero.hom_ext _ _]
  rfl

/-- Maps out of the interval through the point are constant. -/
theorem σ_δ_σ_comp {T : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ T) :
    SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ g =
      SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ SSet.stdSimplex.map (SimplexCategory.δ 1) ≫
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ g := by
  rw [← Category.assoc (SSet.stdSimplex.map (SimplexCategory.δ 1))]
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
    (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) (𝟙 _), Category.id_comp]

/-- A family with a constant new object has constant edge and start there. -/
theorem edge_start_of_readPoint {a : SimplexCategoryᵒᵖ}
    {b : (Δ[1] : SSet.{u}) ⟶ (pointedRow τ).obj (m, a)} {v : Fin (a.unop.len + 1)}
    {q : (Δ[0] : SSet.{u}) ⟶ Q.obj m}
    (hq : readPoint b v = SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ q) :
    (readFamily b).edge v =
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
          SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ (readFamily b).edge v ∧
      (readFamily b).start v =
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
          SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ (readFamily b).start v := by
  constructor
  · show pointEdgeMap (τ := τ) (readPoint b v) = _ ≫ _ ≫ pointEdgeMap (τ := τ) (readPoint b v)
    rw [hq]
    simp only [pointEdgeMap, Category.assoc]
    exact σ_δ_σ_comp _
  · show pointStartMap (τ := τ) (readPoint b v) = _ ≫ _ ≫ pointStartMap (τ := τ) (readPoint b v)
    rw [hq]
    simp only [pointStartMap, Category.assoc]
    exact σ_δ_σ_comp _

/-- The family of a simplex of the fixed row. -/
theorem fixedFamilies_family {a d : ℕ} (w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌) :
    (fixedFamilies hA m).family w = readFamily
      (elementMap (rowElement hA m (((fixedι (rowLabels hA m)).app _).app _ w))) :=
  rfl

/-- **The edges out of the base are constant.** -/
theorem isConstant_fixedFamilies : (fixedFamilies (τ := τ) hA m).IsConstant := by
  intro a w v
  obtain ⟨q, hq⟩ := readPoint_fixed hA m w v
  rw [fixedFamilies_family]
  exact edge_start_of_readPoint m hq

/-- **The functor of the fixed row on edges.** -/
def fixedEdgeFunctor : FFT.EdgeFunctor (fixedRow (τ := τ) hA m)
    (FFT.PointedObj (FFT.baseObj (cellsRow hA m) (cellsColumn hA m) (baseVertex A e m) 0)) :=
  MarkedFamilies.edgeFunctor (isConstant_fixedFamilies hA m)

end BraidedDualizability.FramedPart

end

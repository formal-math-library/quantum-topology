/-
Validity of the pointed morphisms read from the marked part over `RigidBrTens`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReadingValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkValue
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedIsos
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFaces
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedLabels
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RowPointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartLines
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartObjectDuals
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedSegal
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.CompositePointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Conservative

/-!
# Valid pointed morphisms

Valid pointings between points compose and contain the invertible ones, so isomorphic arrows of
pointed objects at points have both valid pointings or neither. So a 1-cell of the marked space is
valid exactly when the morphism read from it has a valid pointing.

* `BraidedDualizability.RigidField.isValidHom_iff_of_iso`: the invariance.
* `BraidedDualizability.RigidField.readsValid_markedSpace`: an edge of the marked space is valid
  exactly when the pointing read from it is valid.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section


universe v u w w' u'

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FFT FFT.PointedObj

section Pasting

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} (hC : Closed P C₀ R) {x y : B}
  {q t : labelObj P C₀ (vectObj P C₀) ⟶ x} {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {g : x ⟶ y}
  {ρ : r ⟶ q ≫ g} {π : q ⟶ t}

include hC in
/-- Composites of valid pointings are valid after an invertible 2-morphism. -/
theorem isValid_comp_comp_iso (hρ : IsValid P C₀ R ρ) (hπ : IsValid P C₀ R π)
    {t'' : labelObj P C₀ (vectObj P C₀) ⟶ y} (a : t ≫ g ≅ t'') :
    IsValid P C₀ R (ρ ≫ π ▷ g ≫ a.hom) := by
  simpa using (hC.isValid_comp hρ hπ).comp_iso a

end Pasting

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k}
  {W : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
  {C₀ : Comparison P.complete (MarkedBicat h)}
  {X Y X' Y' Z : PointedObj (labelObj P C₀ (vectObj P C₀))}

/-- The validity of the pointing of a morphism of pointed objects. -/
def IsValidHom (φ : X ⟶ Y) : Prop :=
  ∃ (m : MarkedArr h X.obj Y.obj) (π : FFT.Pointing X.point Y.point m), homMk m π = φ ∧
    IsValid P C₀ R (q := Y.point) (t := compArr X.point m) π

/-- A morphism has a valid pointing exactly when any of its pointings is valid. -/
theorem isValidHom_homMk_iff {m : MarkedArr h X.obj Y.obj}
    {π : FFT.Pointing X.point Y.point m} :
    IsValidHom (R := R) (homMk m π) ↔ IsValid P C₀ R (q := Y.point) (t := compArr X.point m) π := by
  refine ⟨fun ⟨m', π', e, hv⟩ => ?_, fun hv => ⟨m, π, rfl, hv⟩⟩
  obtain ⟨θ, rfl⟩ := homMk_eq_homMk_iff.1 e
  have : IsIso (horCell (𝟙 X.point.point) θ.hom) := FFT.isIso_horCell _ _
  exact @IsValid.comp_iso k _ A P (MarkedBicat h) _ C₀ R Y.obj Y.point (compArr X.point m')
    (compArr X.point m) π' hv (isoOfCell (asIso (horCell (𝟙 X.point.point) θ.hom)))

variable (hC : Closed P C₀ R)
include hC

/-- Composites of validly pointed morphisms are validly pointed. -/
theorem IsValidHom.comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : IsValidHom (R := R) φ)
    (hψ : IsValidHom (R := R) ψ) : IsValidHom (R := R) (φ ≫ ψ) := by
  obtain ⟨f, π, rfl, hπ⟩ := hφ
  obtain ⟨g, ρ, rfl, hρ⟩ := hψ
  rw [homMk_comp, isValidHom_homMk_iff]
  exact @isValid_comp_comp_iso k _ A P (MarkedBicat h) _ C₀ R hC Y.obj Z.obj Y.point
    (compArr X.point f) Z.point g ρ π hρ hπ (compArr X.point (compArr f g))
    (isoOfCell (CobordismLow.DimensionTwo.DualPart.assocIso X.point f g))

/-- Invertible morphisms out of points are validly pointed. -/
theorem IsValidHom.of_isIso (φ : X ⟶ Y) [IsIso φ] (hY : IsPoint P C₀ R Y.point) :
    IsValidHom (R := R) φ := by
  obtain ⟨f, π, rfl, hi⟩ := HasIsoPointing.of_isIso φ
  exact ⟨f, π, rfl, @IsPoint.isValid_of_isIso k _ A P _ _ C₀ R _ _ _ hY hC.point π
    (isoOfCell (asIso π)).isIso_hom⟩

/-- **Isomorphic arrows between points are both validly pointed or neither.** -/
theorem isValidHom_iff_of_iso {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (i : Arrow.mk φ ≅ Arrow.mk ψ)
    (hX : IsPoint P C₀ R X.point) (hY : IsPoint P C₀ R Y.point)
    (hX' : IsPoint P C₀ R X'.point) (hY' : IsPoint P C₀ R Y'.point) :
    IsValidHom (R := R) φ ↔ IsValidHom (R := R) ψ := by
  have key : ∀ {a b a' b' : PointedObj (labelObj P C₀ (vectObj P C₀))} {α : a ⟶ b} {β : a' ⟶ b'}
      (j : Arrow.mk α ≅ Arrow.mk β), IsPoint P C₀ R a.point → IsPoint P C₀ R b'.point →
      IsValidHom (R := R) α → IsValidHom (R := R) β := fun {a b a' b' α β} j ha hb' hα => by
    have e : β = j.inv.left ≫ α ≫ j.hom.right := by
      rw [show α ≫ j.hom.right = j.hom.left ≫ β from (Arrow.w j.hom).symm, ← Category.assoc]
      exact ((congrArg (fun t => CommaMorphism.left t ≫ β) j.inv_hom_id).trans
        (Category.id_comp β)).symm
    rw [e]
    exact (IsValidHom.of_isIso hC _ ha).comp hC (hα.comp hC (IsValidHom.of_isIso hC _ hb'))
  exact ⟨key i hX hY', key i.symm hX' hY⟩

end BraidedDualizability.RigidField

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a : MarkedBicat h}

/-- The values of a marking do not change along the identity to another base. -/
theorem ChainData.Marking.valueArrow_transport {N : ℕ} {P : ChainData h N} (M : P.Marking)
    {b : MarkedBicat h} (hb : (markMapId h).obj P.base = b) (ha : (markMapId h).obj b = a)
    (hc : (markMapId h).obj P.base = a) {i j : Fin (N + 1)} (hij : i ≤ j) :
    (mapPointed (markMapId h) ha).mapArrow.obj (M.valueArrow (markMapId h) hb hij) =
      M.valueArrow (markMapId h) hc hij := by
  obtain rfl : b = a := ha
  exact congrArg (fun T : PointedObj b ⥤ PointedObj b => T.mapArrow.obj _) (mapPointed_id rfl)

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

/-- The class of an edge over another name of a simplicial space. -/
theorem π₀_mk_cast_edge {X Y : SimplicialObject SSet.{u}} (h : X = Y) {hX : IsSegalSpace X}
    {hY : IsSegalSpace Y} {b b' : HoPoint hX} {c c' : HoPoint hY} (φ : b ⟶ b') (ψ : c ⟶ c')
    (hb : HEq b c) (hb' : HEq b' c') (hφ : HEq φ ψ) (w : (X _⦋1⦌) _⦋0⦌)
    (hw : SSet.π₀.mk w = (HoPoint.arrow φ).edgeClass) :
    SSet.π₀.mk (cast (congrArg (fun Z : SimplicialObject SSet.{u} => (Z _⦋1⦌) _⦋0⦌) h) w) =
      (HoPoint.arrow ψ).edgeClass := by
  subst h
  cases hb
  cases hb'
  cases hφ
  exact hw

/-- A lifted start lies in the component of the end of the path. -/
theorem π₀_mk_liftStart {T Z M : SSet.{u}} {π : M ⟶ Z} (hπ : IsCovering π)
    {P : T ⟶ pathSpace Z} {g : T ⟶ M} (h : P ≫ pathSpace.ev Z 1 = g ≫ π) (x : T _⦋0⦌) :
    SSet.π₀.mk (liftStart hπ h x) = SSet.π₀.mk (g.app (op ⦋0⦌) x) :=
  SSet.π₀.sound
    { edge := (exists_lifted_path hπ h x).choose
      src_eq := rfl
      tgt_eq := (exists_lifted_path hπ h x).choose_spec.1.2 }

section Marks

variable {n : ℕ} {J : Type w} [Category.{w'} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B} {j : J}

/-- The row of markings of a point is the marked simplex at the vertex of its index. -/
theorem markRowApp_eq_markedVertexMap (a : ℕ) :
    markRowApp B p j (op ⦋a⦌) =
      markedVertexMap (p := p) j ((sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋a⦌) (0 : Fin 1) :=
  congrArg (· ≫ vertexPower.π (op ⦋0⦌) (M.obj (j, op ⦋a⦌)) (0 : Fin 1))
    ((markedPartMarks_app_app p j ((sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋a⦌)).trans
      (repointedMarks_app_app (rows B) p _ _))

/-- The marked simplex at a vertex of a relabelled index. -/
theorem markedVertexMap_eqToHom {K K' : Fin (n + 2) → SimplexCategory} (h : K' = K)
    (w : (((markedPart B p).obj j).obj (op K)) _⦋0⦌) (v : Fin ((K 1).len + 1))
    (v' : Fin ((K' 1).len + 1)) (hv : (v' : ℕ) = (v : ℕ)) :
    (markedVertexMap (p := p) j K' v').app (op ⦋0⦌)
        ((((markedPart B p).obj j).map (eqToHom h).op).app (op ⦋0⦌) w) =
      (M.map (Prod.mkHom (𝟙 j) (eqToHom (congrFun h 0)).op)).app (op ⦋0⦌)
        ((markedVertexMap (p := p) j K v).app (op ⦋0⦌) w) := by
  subst h
  obtain rfl : v' = v := Fin.ext hv
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, eqToHom_refl, op_id,
    show Prod.mkHom (𝟙 j) (𝟙 (op (K' 0))) = 𝟙 (j, op (K' 0)) from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-- The 1-cell of an edge of the first direction. -/
abbrev edgeCell {C : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    (h : cellIndex n ⦋1⦌ ⦋0⦌ = (sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋1⦌)
    (w : (((C.obj j).slice 0 (zeroIndex (n + 2))) _⦋1⦌) _⦋0⦌) :
    ((C.obj j).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌ :=
  ((C.obj j).map (eqToHom h).op).app (op ⦋0⦌) w

/-- The marking of the face of an edge of the first direction. -/
abbrev edgeMark (hp : ∀ x, IsCovering (p.app x))
    (h : cellIndex n ⦋1⦌ ⦋0⦌ = (sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋1⦌)
    (w : ((((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))) _⦋1⦌) _⦋0⦌) :
    ((markRow M j) _⦋1⦌) _⦋0⦌ :=
  cellMark (K := cellIndex n ⦋1⦌ ⦋0⦌) hp (edgeCell h w) (0 : Fin 1)

/-- **The marking of the face of a line edge, as a 1-cell, is in the component of its row.** -/
theorem π₀_mk_cellMark_relabel (hp : ∀ x, IsCovering (p.app x))
    (h : cellIndex n ⦋1⦌ ⦋0⦌ = (sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋1⦌)
    (w : ((((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))) _⦋1⦌) _⦋0⦌) :
    SSet.π₀.mk (edgeMark hp h w) =
      SSet.π₀.mk ((markRowApp B p j (op ⦋1⦌)).app (op ⦋0⦌) w) := by
  refine (π₀_mk_liftStart _ _ _).trans (congrArg SSet.π₀.mk ?_)
  rw [markRowApp_eq_markedVertexMap]
  refine (markedVertexMap_eqToHom h w (0 : Fin 1) (0 : Fin 1) rfl).trans ?_
  have e : M.map (Prod.mkHom (𝟙 j) (eqToHom (congrFun h 0)).op) = 𝟙 _ :=
    (congrArg M.map (show Prod.mkHom (𝟙 j) (eqToHom (congrFun h 0)).op = 𝟙 (j, op ⦋1⦌) from
      rfl)).trans (M.map_id _)
  exact congrArg (fun t : M.obj (j, op ⦋1⦌) ⟶ M.obj (j, op ⦋1⦌) => t.app (op ⦋0⦌)
    ((markedVertexMap (p := p) j ((sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋1⦌) (0 : Fin 1)).app
      (op ⦋0⦌) w)) e

/-- The row of the class of an edge is that of the marking of its face. -/
theorem edgeClass_map_markRowMap (hp : ∀ x, IsCovering (p.app x))
    (h : cellIndex n ⦋1⦌ ⦋0⦌ = (sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋1⦌)
    {hC : IsSegalSpace (((markedPart B p).obj j).slice 0 (zeroIndex (n + 2)))}
    {hM : IsSegalSpace (markRow M j)} {b b' : HoPoint hC} (φ : b ⟶ b')
    (w : ((((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))) _⦋1⦌) _⦋0⦌)
    (hw : SSet.π₀.mk w = (HoPoint.arrow φ).edgeClass) :
    (HoPoint.arrow ((HoPoint.map (hZ' := hM) (markRowMap B p j)).map φ)).edgeClass =
      SSet.π₀.mk (edgeMark hp h w) :=
  (FFT.edgeClass_arrow_map _ φ).trans ((congrArg (SSet.mapπ₀ _) hw.symm).trans
    ((SSet.mapπ₀_mk _ w).trans (π₀_mk_cellMark_relabel hp h w).symm))

end Marks

section Edge

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {hA : ∀ m, IsNUpleSegal (A.obj m)}
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x)) {m : SegalGamma}
  (h : cellIndex n ⦋1⦌ ⦋0⦌ = (sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋1⦌)
  (w : ((((markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA))).obj m).slice 0 (zeroIndex (n + 2))) _⦋1⦌) _⦋0⦌)

/-- The cell of the marking of the face of an edge is the cell under it. -/
theorem rowCell_edgeMark
    (w₁ : (((markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))).obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌) :
    rowCell (cellMark (K := cellIndex n ⦋1⦌ ⦋0⦌) hp w₁ (0 : Fin 1)).1 =
      (((markedPartι (repointed A (pointingTarget τ))
        (markingsProj (readingMarks (τ := τ) hA))).app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app
          (op ⦋0⦌) w₁ := by
  refine (rowCell_cellMark hp w₁ (0 : Fin 1)).trans ?_
  have e : cellIndexMap n (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) =
      𝟙 (cellIndex n ⦋1⦌ ⦋0⦌) := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id _ _
  rw [restrictPoint, e, op_id, CategoryTheory.Functor.map_id]
  rfl

variable [SSet.KanComplex (Q.obj m)]
  {hC : IsSegalSpace (((markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA))).obj m).slice 0 (zeroIndex (n + 2)))}

/-- The row of the class of an edge is that of the marking of its face. -/
theorem edgeClass_map_rowFunctor {b b' : HoPoint hC} (φ : b ⟶ b')
    (hw : SSet.π₀.mk w = (HoPoint.arrow φ).edgeClass) :
    (HoPoint.arrow ((rowFunctor hA m hC).map φ)).edgeClass =
      SSet.π₀.mk (edgeMark hp h w) := by
  have key := edgeClass_map_markRowMap (B := repointed A (pointingTarget τ))
    (p := markingsProj (readingMarks (τ := τ) hA)) (hM := isSegalSpace_readingRow hA m hC) hp h φ
    w
  with_reducible exact key hw

/-- **A morphism is read as the value of the marking of the cell of an edge in its class**, a
marked vertex with the objects and the pin of that cell. -/
theorem exists_markedVertex_edge {b b' : HoPoint hC} (φ : b ⟶ b')
    (hw : SSet.π₀.mk w = (HoPoint.arrow φ).edgeClass) (T : Q ⟶ A ⋙ objectSpace (n + 1))
    (hT : T = pointingTarget τ)
    (ι : markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA)) ⟶ repointed A T)
    (hι : HEq ι (markedPartι (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (w₁ : (((markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))).obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    (hw₁ : w₁ = edgeCell h w)
    (z : (((repointed A T).obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    (hz : z = ((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) w₁) :
    ∃ (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋1⦌), op ⦋0⦌))
      (u : (readingMarks hA).obj (vertexElement x)),
      (∀ i, repointedObject (rowCell x) i = repointedObject z i) ∧
        repointedPin (rowCell x) = repointedPin z ∧
        markArrow (x := ((m, op (cellIndex n ⦋1⦌ ⦋0⦌ 0)), op ⦋0⦌)) hA
            (cellMark hp w₁ (0 : Fin 1)) FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _) =
          HoPoint.arrow ((valueMarking x hA u).pointing 0 1 (Fin.zero_le _)) ∧
        Nonempty (Arrow.mk ((markedReading hA m hC).map φ) ≅
          valueArrowAt x u (Fin.zero_le (1 : Fin 2))) := by
  subst hT
  obtain rfl := eq_of_heq hι
  subst hz hw₁
  let s := edgeMark hp h w
  exact ⟨s.1, s.2, fun i => congrArg (fun t => repointedObject t i) (rowCell_edgeMark hp _),
    congrArg repointedPin (rowCell_edgeMark hp _),
    markArrow_eq_valueMarking hA s FFT.pointVertexZero 0 1 _,
    nonempty_iso_markedReading φ s (edgeClass_map_rowFunctor hp h w φ hw)⟩

/-- A morphism is read as the value of the marking of the cell of an edge in its class, over any
names of the marked part. -/
theorem exists_markedVertex_edge_named {b b' : HoPoint hC} (φ : b ⟶ b')
    (hw : SSet.π₀.mk w = (HoPoint.arrow φ).edgeClass) (T : Q ⟶ A ⋙ objectSpace (n + 1))
    (hT : T = pointingTarget τ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    (hN : C = markedPart (repointed A (pointingTarget τ)) (markingsProj (readingMarks (τ := τ) hA)))
    (ι : C ⟶ repointed A T)
    (hι : HEq ι (markedPartι (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (w₀ : (((C.obj m).slice 0 (zeroIndex (n + 2))) _⦋1⦌) _⦋0⦌) (hw₀ : HEq w₀ w)
    (z : (((repointed A T).obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    (hz : z = ((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌)
      (edgeCell (C := C) (j := m) h w₀)) :
    ∃ (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋1⦌), op ⦋0⦌))
      (u : (readingMarks hA).obj (vertexElement x)),
      (∀ i, repointedObject (rowCell x) i = repointedObject z i) ∧
        repointedPin (rowCell x) = repointedPin z ∧
        faceArrow hA hp hN (K := cellIndex n ⦋1⦌ ⦋0⦌)
            (edgeCell (C := C) (j := m) h w₀) (0 : Fin 1) (0 : Fin 2) 1
            (Fin.zero_le _) =
          HoPoint.arrow ((valueMarking x hA u).pointing 0 1 (Fin.zero_le _)) ∧
        Nonempty (Arrow.mk ((markedReading hA m hC).map φ) ≅
          valueArrowAt x u (Fin.zero_le (1 : Fin 2))) := by
  subst hT hN
  have h₁ := exists_markedVertex_edge hp h w φ hw _ rfl ι hι
  with_reducible
    have hw₀' := eq_of_heq hw₀
  subst hz
  with_reducible
    have h₂ := h₁ (edgeCell h w₀) (congrArg (fun t => edgeCell h t) hw₀') _ rfl
  unfold faceArrow
  with_reducible exact h₂

end Edge

section EdgeFour

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {hA : ∀ m, IsNUpleSegal (A.obj m)}
  {m : SegalGamma} [SSet.KanComplex (Q.obj m)]
  {hC : IsSegalSpace (markedLine (n := 2) (τ := τ) hA m)}

/-- The 1-cell of an edge of the first direction of a 4-fold space. -/
abbrev edgeCellFour {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
    (h : cellIndex 2 ⦋1⦌ ⦋0⦌ = (sliceFunctor (0 : Fin 4) (zeroIndex 4)).obj ⦋1⦌)
    (w : ((FramedPointing.line C m) _⦋1⦌) _⦋0⦌) :
    ((C.obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌ :=
  edgeCell (n := 2) (C := C) (j := m) h w

/-- A morphism read as the value of a marking, over any names of the marked part of a 4-fold
space. -/
theorem exists_markedVertex_edgeFour
    (hp : ∀ x, IsCovering ((markingsProj (readingMarks (n := 2) (τ := τ) hA)).app x))
    (h : cellIndex 2 ⦋1⦌ ⦋0⦌ = (sliceFunctor (0 : Fin 4) (zeroIndex 4)).obj ⦋1⦌)
    (w : ((markedLine (n := 2) (τ := τ) hA m) _⦋1⦌) _⦋0⦌) {b b' : HoPoint hC} (φ : b ⟶ b')
    (hw : SSet.π₀.mk w = (HoPoint.arrow φ).edgeClass) (T : Q ⟶ A ⋙ objectSpace (2 + 1))
    (hT : T = pointingTarget τ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
    (hN : C = markedPart (n := 2) (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA)))
    (ι : C ⟶ repointed A T)
    (hι : HEq ι (markedPartι (n := 2) (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (w₀ : ((FramedPointing.line C m) _⦋1⦌) _⦋0⦌) (hw₀ : HEq w₀ w)
    (z : (((repointed A T).obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    (hz : z = ((ι.app m).app (op (cellIndex 2 ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌)
      (edgeCellFour (C := C) h w₀)) :
    ∃ (x : (simplices (rowObjects (n := 2) (repointed A (pointingTarget τ)))).obj
        ((m, op ⦋1⦌), op ⦋0⦌)) (u : (readingMarks hA).obj (vertexElement x)),
      (∀ i, repointedObject (rowCell x) i = repointedObject z i) ∧
        repointedPin (rowCell x) = repointedPin z ∧
        faceArrowFour hA hp hN (K := cellIndex 2 ⦋1⦌ ⦋0⦌)
            (edgeCellFour (C := C) h w₀) (0 : Fin 1) (0 : Fin 2) 1
            (Fin.zero_le _) =
          HoPoint.arrow ((valueMarking x hA u).pointing 0 1 (Fin.zero_le _)) ∧
        Nonempty (Arrow.mk ((markedReading hA m hC).map φ) ≅
          valueArrowAt x u (Fin.zero_le (1 : Fin 2))) :=
  have h₀ : markedLine (n := 2) (τ := τ) hA m =
      ((markedPart (repointed A (pointingTarget τ))
        (markingsProj (readingMarks (n := 2) (τ := τ) hA))).obj m).slice 0 (zeroIndex (2 + 2)) :=
    rfl
  exists_markedVertex_edge_named (n := 2) hp h
    (cast (congrArg (fun X : SimplicialObject SSet.{u} => (X _⦋1⦌) _⦋0⦌) h₀) w) φ
    (π₀_mk_cast_edge h₀ φ φ HEq.rfl HEq.rfl HEq.rfl w hw) T hT hN ι hι w₀
    (hw₀.trans (cast_heq _ w).symm) z hz

end EdgeFour

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart FFT.PointedObj

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}

variable [SSet.KanComplex ((pointSpace P hP R).obj (1 : ℕ))]
  {hC : IsSegalSpace (markedLine (τ := pointSpaceι P hP R) (fun m => (hA.1 m).1) (1 : ℕ))}

/-- The reading of the marked space at `⟨1⟩` in pointed objects out of the vector spaces. -/
abbrev lineReading : HoPoint hC ⥤ FFT.PointedObj
    (labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete))) :=
  markedReading (fun m => (hA.1 m).1) (1 : ℕ) hC ⋙
    FFT.mapPointed (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ)))
      (partBase_eq (hP := hP) hA)

omit [SSet.KanComplex ((pointSpace P hP R).obj (1 : ℕ))] in
/-- A pointed object whose point is the edge of a point is a point. -/
theorem isPoint_of_edge
    {X : FFT.PointedObj
      (labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)))}
    (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)
    (h : X.point.edge = pointEdge (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q)) :
    IsPoint P (markedComparison P.complete) R X.point := by
  obtain rfl : X = ⟨_, unitArr P hP (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q)⟩ :=
    FFT.PointedObj.eq_of_edge h
  exact isPoint_markPoint q

/-- The objects read are points. -/
theorem isPoint_lineReading_obj (b : HoPoint hC) :
    IsPoint P (markedComparison P.complete) R
      ((lineReading (hP := hP) (R := R) (hA := hA) (hC := hC)).obj b).point :=
  isPoint_of_edge (markedLabel b) ((FFT.edge_obj_mapPointed_id
    (partBase_eq (hP := hP) hA)
      ((markedReading (fun m => (hA.1 m).1) (1 : ℕ) hC).obj b)).trans
        (point_obj_markedReading b))

/-- Membership of the 1-cell of an edge, read at the index of cells. -/
theorem lineArrow_mem_iff_arrCells {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
    (h : cellIndex 2 ⦋1⦌ ⦋0⦌ = (sliceFunctor (0 : Fin 4) (zeroIndex 4)).obj ⦋1⦌)
    (w : ((FramedPointing.line C ((1 : ℕ) : SegalGamma)) _⦋1⦌) _⦋0⦌) :
    lineArrow w ∈ V ↔ edgeCellFour (C := C) h w ∈ arrCells V :=
  Iff.rfl

/-- **The marked space is read in valid pointings exactly along valid 1-cells.** -/
theorem readsValid_markedSpace (hR : Closed P (markedComparison P.complete) R) :
    ReadsValid P hP R hA := by
  unfold ReadsValid spaceReading
  intro b b' φ w hw m π he
  let hA' : ∀ m, IsNUpleSegal (A.obj m) := fun m => (hA.1 m).1
  let hp := isCovering_pointedMarks P hP R hA
  have h₀ : FramedPointing.line (markedSpace P hP R hA) (1 : ℕ) =
      markedLine (τ := pointSpaceι P hP R) hA' (1 : ℕ) :=
    congrArg (fun C => FramedPointing.line C (1 : ℕ)) (rfl : markedSpace P hP R hA =
      markedPart (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
        (markingsProj (readingMarks hA')))
  let w' : ((markedLine (τ := pointSpaceι P hP R) hA' (1 : ℕ)) _⦋1⦌) _⦋0⦌ :=
    cast (congrArg (fun X : SimplicialObject SSet.{u + 1} => (X _⦋1⦌) _⦋0⦌) h₀) w
  let c : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌ :=
    edgeCellFour (C := markedSpace P hP R hA) arrShape_eq_slice w
  let z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌ :=
    (((markedSpaceι P hP R hA).app (1 : ℕ)).app (op (cellIndex 2 ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) c
  have hf' := exists_markedVertex_edgeFour (τ := pointSpaceι P hP R) (hA := hA') hp
    arrShape_eq_slice w' φ (π₀_mk_cast_edge h₀ φ φ HEq.rfl HEq.rfl HEq.rfl w hw)
    (pointSpaceTarget P hP R) rfl
    (C := markedSpace P hP R hA) rfl
    (markedSpaceι P hP R hA) HEq.rfl w (cast_heq _ w).symm z rfl
  refine hf'.elim fun x hx₀ => hx₀.elim fun u hx => ?_
  refine (lineArrow_mem_iff_arrCells (C := markedSpace P hP R hA) arrShape_eq_slice w).trans ?_
  have hmem := mem_validMarked_iff_of_eq (w := c) (z := z) rfl
    (show markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) c (0 : Fin 1) (0 : Fin 2) 1
        (Fin.zero_le _) = HoPoint.arrow ((valueMarking x hA' u).pointing 0 1 (Fin.zero_le _)) by
      exact (markClassAt_eq_faceArrowFour c 0 0 1 _).trans hx.2.2.1)
  let X : Fin 2 → FFT.PointedObj
      (labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete))) :=
    fun v => ⟨vertexEnd P hP R z v, unitArr P hP (vertexPointAt P hP R z v)⟩
  have hpoint : ∀ v, IsPoint P (markedComparison P.complete) R (X v).point := fun v =>
    isPoint_of_edge (repointedObject z v) rfl
  have hX : ∀ v : Fin 2, (valueSimplex x hA').point v = (X v).point.edge := fun v =>
    (valueSimplex_point x hA' v).trans (congrArg (fun t => pointEdge
      (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) t)) (hx.1 v))
  have hf : ∀ f : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1, f.edge = repointedPin z →
      ((valueSimplex x hA').chain.arr 0 1 (Fin.zero_le _)).edge = f.edge := fun f hf =>
    (CobordismLow.DimensionTwo.DualPart.edgeOf_self _).trans ((valueSimplex_simplex x hA').trans
      (hx.2.1.trans hf.symm))
  have hv : ∀ (f : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1)
      (ρ : unitArr P hP (vertexPointAt P hP R z 1) ⟶ unitArr P hP (vertexPointAt P hP R z 0) ≫ f),
      f.edge = repointedPin z →
      HoPoint.arrow ρ = HoPoint.arrow ((valueMarking x hA' u).pointing 0 1 (Fin.zero_le _)) →
        (IsValid P (markedComparison P.complete) R ρ ↔ IsValid P (markedComparison P.complete) R
          (q := ((lineReading (hP := hP) (R := R) (hA := hA)
            (hC := isSegalSpace_markedLine hA _)).obj b').point)
          (t := compArr ((lineReading (hP := hP) (R := R) (hA := hA)
            (hC := isSegalSpace_markedLine hA _)).obj b).point m)
          π) := by
    intro f ρ hfe hρ
    have e : (FFT.mapPointed (FFT.markMapId (cellsMarked hA' (1 : ℕ)))
        (partBase_eq (hP := hP) hA)).mapArrow.obj
          (valueArrowAt x u (Fin.zero_le (1 : Fin 2))) =
        Arrow.mk (homMk (P := X 0) (Q := X 1) f ρ) :=
      (FFT.ChainData.Marking.valueArrow_transport (valueMarking x hA' u) _ _
        ((congrArg MarkedBicat.mk (valueSimplex_base x hA')).trans
          (partBase_eq (hP := hP) hA)) _).trans
        (FFT.ChainData.Marking.valueArrow_markMapId (valueMarking x hA' u) _ _ (hX 0) (hX 1)
          (hf f hfe) hρ.symm)
    let j : Arrow.mk (homMk m π) ≅ Arrow.mk (homMk (P := X 0) (Q := X 1) f ρ) :=
      eqToIso (congrArg Arrow.mk he.symm) ≪≫
        (FFT.mapPointed _ _).mapArrow.mapIso (Classical.choice hx.2.2.2) ≪≫ eqToIso e
    exact ((isValidHom_homMk_iff (X := X 0) (Y := X 1)).symm.trans
      (isValidHom_iff_of_iso hR j (isPoint_lineReading_obj (hA := hA) b)
        (isPoint_lineReading_obj (hA := hA) b')
        (hpoint 0) (hpoint 1)).symm).trans isValidHom_homMk_iff
  refine hmem.trans ⟨?_, ?_⟩
  · rintro ⟨f, ρ, hfe, hρ, h⟩
    exact (hv f ρ hfe hρ).1 h
  · intro h
    let f : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1 :=
      { edge := repointedPin z
        start_eq := (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) (repointedPin z) 0).trans
          (marksOf_repointedPin z 0)
        end_eq := (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) (repointedPin z) 0).trans
          (marksOf_repointedPin z 1) }
    obtain ⟨ρ, hρ, -⟩ := FFT.existsUnique_pointing_arrow (p' := (X 0).point) (q' := (X 1).point)
      (f' := f) (hX 0) (hX 1) (hf f rfl) ((valueMarking x hA' u).pointing 0 1 (Fin.zero_le _))
    exact ⟨f, ρ, rfl, hρ, (hv f ρ rfl hρ).2 h⟩

end BraidedDualizability.RigidField

end

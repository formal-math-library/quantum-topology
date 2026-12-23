/-
The classes of the markings of simplices of a change of objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerEval
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingMarks

/-!
# The classes of markings

A marking of a chain of a family of pointed simplices gives a pointing between any two vertices,
in cells parametrised by the family. Evaluated at a vertex of the parameter it is a pointing in
the space itself, natural in the family. So a marked simplex of a change of objects along the
targets has pointings of 1-cells at the vertices of its parameter.

## Main definitions and results

* `BraidedDualizability.FFT.FamilyObj.evalMap`, `arrow_mapPointing_evalMap`: naturality.
* `BraidedDualizability.FramedPart.markPointing`, `markArrow`: the pointing and its arrow.
* `BraidedDualizability.FramedPart.markArrow_map`: naturality.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- The arrow of an image of a pointing only depends on the marking. -/
theorem arrow_mapPointing_transportMarking {W' : SimplicialObject (SimplicialObject SSet.{u})}
    {S' : Type u} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} {n : ℕ}
    {C C' : ChainData h' n} (e : C = C') (G : MarkMap h' h) (y : C.Marking) (i j : Fin (n + 1))
    (hij : i ≤ j) :
    HoPoint.arrow (mapPointing G ((PointedChain.transportMarking e y).pointing i j hij)) =
      HoPoint.arrow (mapPointing G (y.pointing i j hij)) := by
  subst e
  rfl

/-- The arrow of an image of a pointing of a moved marking is that of the image under the
composite. -/
theorem arrow_mapPointing_mapMarking {P Q : PointedChain.{u}} (f : P ⟶ Q)
    (G : MarkMap Q.isMarked h) (m : P.data.Marking) (i j : Fin (Q.length + 1)) (hij : i ≤ j) :
    HoPoint.arrow (mapPointing G ((PointedChain.marking.map f m).pointing i j hij)) =
      HoPoint.arrow (mapPointing (markMapComp f.map G)
        (m.pointing (f.index i) (f.index j) (f.index.monotone hij))) :=
  (arrow_mapPointing_transportMarking f.image_eq G (m.image f.map f.index) i j hij).trans
    (congrArg HoPoint.arrow (mapPointing_markMapComp f.map G _).symm)

/-- The arrow of an image of a pointing of a moved marking, when the composite with the map of
chains factors. -/
theorem arrow_mapPointing_mapMarking_of_eq {P Q : PointedChain.{u}}
    {W' : SimplicialObject (SimplicialObject SSet.{u})} {S' : Type u}
    {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} (f : P ⟶ Q) (G : MarkMap Q.isMarked h)
    (G₁ : MarkMap P.isMarked h') (G₂ : MarkMap h' h) (hG : markMapComp f.map G = markMapComp G₁ G₂)
    (θ : Fin (Q.length + 1) →o Fin (P.length + 1)) (hθ : f.index = θ)
    (m : P.data.Marking) (i j : Fin (Q.length + 1)) (hij : i ≤ j) :
    HoPoint.arrow (mapPointing G ((PointedChain.marking.map f m).pointing i j hij)) =
      HoPoint.arrow (mapPointing G₂ (mapPointing G₁
        (m.pointing (θ i) (θ j) (θ.monotone hij)))) := by
  subst hθ
  refine (arrow_mapPointing_mapMarking f G m i j hij).trans ?_
  rw [hG]
  exact congrArg HoPoint.arrow (mapPointing_markMapComp G₁ G₂ _)

/-- The arrow of an image of a pointing under a map equal to the identity is its arrow. -/
theorem arrow_mapPointing_of_eq_id {a b c : MarkedBicat h} {p : MarkedArr h a b}
    {q : MarkedArr h a c} {f : MarkedArr h b c} {G : MarkMap h h} (hG : G = markMapId h)
    (π : Pointing p q f) : HoPoint.arrow (mapPointing G π) = HoPoint.arrow π := by
  subst hG
  exact congrArg HoPoint.arrow (mapPointing_markMapId π)

namespace FamilyObj

variable {P R : FamilyObj.{u}} (hr : ∀ a, IsSegalSpace (P.space.obj a))
  (hc : ∀ b, IsSegalSpace (P.space ⋙ (evaluation _ _).obj b))
  (hr' : ∀ a, IsSegalSpace (R.space.obj a))
  (hc' : ∀ b, IsSegalSpace (R.space ⋙ (evaluation _ _).obj b))

/-- The evaluation of the chain of a family at a vertex of the parameter. -/
def evalMap (v : P.param _⦋0⦌) : MarkMap (toChainObj P).isMarked (isMarked_pinned hr hc) :=
  pinnedMarkMap (powerEval P.space v) P.row P.column hr hc

/-- **Evaluated pointings are natural in the family.** -/
theorem arrow_mapPointing_evalMap (f : P ⟶ R) (v : R.param _⦋0⦌)
    (m : (toChainObj P).data.Marking) (i j : Fin (R.length + 1)) (hij : i ≤ j) :
    HoPoint.arrow (mapPointing (evalMap hr' hc' v)
        ((PointedChain.marking.map (toChain.map f) m).pointing i j hij)) =
      HoPoint.arrow (mapPointing (pinnedMarkMap f.space hr hc hr' hc')
        (mapPointing (evalMap hr hc (f.param.app (op ⦋0⦌) v))
          (m.pointing (f.index.toOrderHom i) (f.index.toOrderHom j)
            (f.index.toOrderHom.monotone hij)))) := by
  have key : markMapComp (toChain.map f).map (evalMap hr' hc' v) =
      markMapComp (evalMap hr hc (f.param.app (op ⦋0⦌) v))
        (pinnedMarkMap f.space hr hc hr' hc') := by
    refine markMap_ext ?_ (funext fun c => ?_)
    · exact (Bridge.pinnedMap_comp _ _).trans ((congrArg pinnedMap
        (spaceMap_comp_powerEval _ _ v)).trans (Bridge.pinnedMap_comp _ _).symm)
    · change mapPoint (SimplexFamily.spaceMap f.space f.param ≫ powerEval R.space v) c =
        mapPoint (powerEval P.space (f.param.app (op ⦋0⦌) v) ≫ f.space) c
      rw [spaceMap_comp_powerEval]
  exact arrow_mapPointing_mapMarking_of_eq (toChain.map f) (evalMap hr' hc' v)
    (evalMap hr hc (f.param.app (op ⦋0⦌) v)) (pinnedMarkMap f.space hr hc hr' hc') key
    f.index.toOrderHom rfl m i j hij

end FamilyObj

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  {x y : (SegalGamma × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ}

include hA in
theorem cellsRows (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (((A.obj m).cells 1).obj a) :=
  (hA m).isSegalSpace_cells_row (by omega) a

include hA in
theorem cellsColumns (m : SegalGamma) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((A.obj m).cells 1 ⋙ (evaluation _ _).obj b) :=
  (hA m).isSegalSpace_cells_column one_pos (by omega) b

/-- The images of 1-cells along a map of Segal's category. -/
abbrev cellsImage {m m' : SegalGamma} (f : m ⟶ m') :=
  pinnedMarkMap (cellsMap 1 (A.map f)) (cellsRows hA m) (cellsColumns hA m) (cellsRows hA m')
    (cellsColumns hA m')

/-- The chain of a simplex of a change of objects. -/
abbrev markChain (x : (SegalGamma × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ)
    (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj x) : FFT.PointedChain.{u} :=
  FFT.FamilyObj.toChain.obj ((readingFamilies hA).obj ⟨x, z⟩)

/-- The pointing between two vertices of a marked simplex, at a vertex of the parameter. -/
def markPointing (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj x)
    (u : (markChain hA x z).data.Marking)
    (v : (SSet.stdSimplex.obj x.2.unop : SSet.{u}) _⦋0⦌) (i j : Fin (x.1.2.unop.len + 1))
    (hij : i ≤ j) :=
  FFT.mapPointing (FFT.FamilyObj.evalMap (P := (readingFamilies hA).obj ⟨x, z⟩)
    (cellsRows hA x.1.1) (cellsColumns hA x.1.1) v) (u.pointing i j hij)

/-- Its arrow. -/
def markArrow : (markedSimplices (readingMarks (τ := τ) hA)).obj x →
    (SSet.stdSimplex.obj x.2.unop : SSet.{u}) _⦋0⦌ → ∀ i j : Fin (x.1.2.unop.len + 1),
      i ≤ j → HoArrow ((pinned ((A.obj x.1.1).cells 1)) _⦋1⦌) :=
  fun s v i j hij => Sigma.casesOn s fun z u => HoPoint.arrow (markPointing hA z u v i j hij)

/-- A marking moved along a map is moved along a map of simplices. -/
theorem exists_map_eq_moveMark {J : Type*} [Category J] {Z : J ⥤ SSet.{u}}
    (F : (simplices Z).Elements ⥤ Type u) {x y : J × SimplexCategoryᵒᵖ} (φ : x ⟶ y)
    {z : (simplices Z).obj x} {z' : (simplices Z).obj y} (h : (simplices Z).map φ z = z') :
    ∃ ψ : @Quiver.Hom (simplices Z).Elements _ ⟨x, z⟩ ⟨y, z'⟩,
      ψ.val = φ ∧ ∀ u, moveMark F φ h u = F.map ψ u :=
  ⟨CategoryOfElements.homMk ⟨x, z⟩ ⟨y, z'⟩ φ h, rfl, fun _ => rfl⟩

/-- **The pointings of marked simplices are natural.** -/
theorem markArrow_map (φ : x ⟶ y)
    (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj x)
    (u : Marks _ (readingMarks (τ := τ) hA) x z)
    (v : (SSet.stdSimplex.obj y.2.unop : SSet.{u}) _⦋0⦌) (i j : Fin (y.1.2.unop.len + 1))
    (hij : i ≤ j) :
    markArrow hA ((markedSimplices (readingMarks (τ := τ) hA)).map φ ⟨z, u⟩) v i j hij =
      HoPoint.arrow (FFT.mapPointing (cellsImage hA φ.1.1) (markPointing hA z u
        ((SSet.stdSimplex.map φ.2.unop).app (op ⦋0⦌) v) (φ.1.2.unop.toOrderHom i)
        (φ.1.2.unop.toOrderHom j) (φ.1.2.unop.toOrderHom.monotone hij))) := by
  obtain ⟨z', hz⟩ : ∃ z', (simplices (rowObjects (repointed A (pointingTarget τ)))).map φ z = z' :=
    ⟨_, rfl⟩
  have h1 : (markedSimplices (readingMarks (τ := τ) hA)).map φ ⟨z, u⟩ =
      ⟨z', moveMark (readingMarks (τ := τ) hA) φ hz u⟩ := by
    subst hz
    rfl
  rw [h1]
  obtain ⟨ψ, rfl, hψ⟩ := exists_map_eq_moveMark (readingMarks (τ := τ) hA) φ hz
  rw [hψ u]
  exact FFT.FamilyObj.arrow_mapPointing_evalMap (cellsRows hA x.1.1) (cellsColumns hA x.1.1)
    (cellsRows hA y.1.1) (cellsColumns hA y.1.1) ((readingFamilies hA).map ψ) v u i j hij

end BraidedDualizability.FramedPart

end

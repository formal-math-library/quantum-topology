/-
The reading of the fixed rows is faithful.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FamilyFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReadingFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RowPaths

/-!
# Edges of the fixed rows with equal values are joined

When the rows of the 1-cells are complete, two edges of the fixed row of markings with the same
new objects and the same morphism of pointed objects are the ends of a path of the fixed row: the
marked path of their families is a simplex with constant new objects.

## Main results

* `BraidedDualizability.FramedPart.exists_readingRow_path`, `exists_fixedRow_simplex`
* `BraidedDualizability.FramedPart.mk_eq_of_arrow_pointEdgeFunctor_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace Limits
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT.MarkedFamilies

/-- The evaluated functor of pulled back families at an edge is the evaluated marking. -/
theorem arrow_postcomp_eval_comap {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {hY : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {e : levelPoint Y 0} {W Z : SimplicialObject SSet.{u}} (M : MarkedFamilies hY hc e Z)
    (φ : W ⟶ Z) (hM : (M.comap φ).IsConstant) (w : (W _⦋1⦌) _⦋0⦌) :
    ((edgeFunctor hM).postcomp (mapPointed (evalMarkMap hY hc pointVertexZero)
        evalMarkMap_obj_baseObj)).arrow (SSet.π₀.mk w) =
      (M.marking ((φ.app _).app _ w)).valueArrow (evalMarkMap hY hc pointVertexZero)
        evalMarkMap_obj_baseObj (Fin.zero_le (1 : Fin 2)) :=
  rfl

end BraidedDualizability.FFT.MarkedFamilies

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {hA : ∀ m, IsNUpleSegal (A.obj m)}
  {m : SegalGamma}

/-- The marking of an edge of the row, evaluated at the point. -/
abbrev edgeValue (z : ((readingRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌) :
    Arrow (FFT.PointedObj (cellsBase (e := e) hA m)) :=
  ((readingFamiliesRow hA m).marking z).valueArrow
    (FFT.evalMarkMap (cellsRow hA m) (cellsColumn hA m) FFT.pointVertexZero)
    FFT.evalMarkMap_obj_baseObj (Fin.zero_le (1 : Fin 2))

/-- **Marked edges with the same new objects and value are the ends of a path with constant new
objects.** -/
theorem exists_readingRow_path
    (hcomp : ∀ b, IsCompleteSegalSpace (((A.obj m).cells 1).obj b))
    (z₀ z₁ : ((readingRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌)
    (hp : ∀ v, readPoint (elementMap (rowElement hA m z₀)) v =
      readPoint (elementMap (rowElement hA m z₁)) v)
    (he : edgeValue z₀ = edgeValue z₁) :
    ∃ z : ((readingRow (τ := τ) hA m) _⦋1⦌) _⦋0 + 1⦌,
      ((readingRow hA m) _⦋1⦌).δ 1 z = z₀ ∧ ((readingRow hA m) _⦋1⦌).δ 0 z = z₁ ∧
        ∀ v, readPoint (elementMap (rowElement hA m z)) v =
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
            readPoint (elementMap (rowElement hA m z₀)) v := by
  obtain ⟨B, hB, h₀, h₁, y, hy₀, hy₁⟩ := FFT.exists_markedPath_of_valueArrow_eq hcomp
    (A₀ := (readingFamiliesRow hA m).family z₀) (A₁ := (readingFamiliesRow hA m).family z₁)
    (fun v => congrArg (pointEdgeMap (τ := τ)) (hp v))
    (fun v => congrArg (pointStartMap (τ := τ)) (hp v)) _ _ he
  obtain ⟨b, rfl, hb⟩ := exists_readFamily_eq (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)))
    (elementMap (rowElement hA m z₀)) B hB
  obtain ⟨z, hz, hzy⟩ := exists_readingRow_of_family hA m b y
  subst hz
  obtain rfl := eq_of_heq hzy
  have face : ∀ (t : Fin 2) (z' : ((readingRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌),
      (∀ v, readPoint (elementMap (rowElement hA m z₀)) v =
        readPoint (elementMap (rowElement hA m z')) v) →
      ∀ h : ((readingFamiliesRow hA m).family z).IsImage ((readingFamiliesRow hA m).family z')
        (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.δ t)) (𝟙 _),
      FFT.PointedChain.Hom.mapMarking (FFT.FamilyObj.toChain.map
        (X := FFT.familyObj (cellsRow hA m) (cellsColumn hA m) ((readingFamiliesRow hA m).family z))
        (Y := FFT.familyObj (cellsRow hA m) (cellsColumn hA m)
          ((readingFamiliesRow hA m).family z'))
        ⟨𝟙 _, SSet.stdSimplex.map (SimplexCategory.δ t), 𝟙 _, h⟩)
          ((readingFamiliesRow hA m).marking z) = (readingFamiliesRow hA m).marking z' →
      ((readingRow hA m) _⦋1⦌).δ t z = z' := by
    intro t z' hp' h hy
    refine readingRow_face_eq hA m (SimplexCategory.δ t) z z' (pointedRow_ext ?_ (fun v => ?_)
      (fun v => ?_)) h hy
    · have hs := h.simplex
      simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at hs
      exact (Category.assoc _ _ _).trans hs
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hb v)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans ((Category.id_comp _).trans ?_))
      exact hp' v
    · have hs := h.path v
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at hs
      exact (Category.assoc _ _ _).trans hs
  exact ⟨z, face 1 z₀ (fun _ => rfl) h₀ hy₀, face 0 z₁ hp h₁ hy₁, hb⟩

/-- A simplex of the row with constant new objects is one of the fixed row. -/
theorem exists_fixedRow_simplex {a d : ℕ} (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌)
    (q : Fin (a + 1) → ((Δ[0] : SSet.{u}) ⟶ Q.obj m))
    (hq : ∀ v, readPoint (elementMap (rowElement hA m z)) v =
      SSet.stdSimplex.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0) ≫ q v) :
    ∃ w : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌,
      ((fixedι (rowLabels hA m)).app (op ⦋a⦌)).app (op ⦋d⦌) w = z := by
  have sq := (isPullback_fixedRows (rowLabels (τ := τ) hA m) (op ⦋a⦌)).map
    ((evaluation _ _).obj (op ⦋d⦌))
  have hz : ∀ v, ((rowLabels hA m).app (op ⦋a⦌)).app (op ⦋d⦌) z v =
      (discreteVertexMap id).app (op ⦋d⦌)
        (show (Q.obj m) _⦋0⦌ from SSet.yonedaEquiv (q v)) := fun v => by
    refine SSet.yonedaEquiv.symm.injective (((readPoint_rowElement hA m z v).symm.trans
      (hq v)).trans ?_)
    exact (congrArg (_ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply (q v)).symm).trans
      (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0) _)
  obtain ⟨w, hw, -⟩ := Types.exists_of_isPullback sq z
    (fun v => (show (Q.obj m) _⦋0⦌ from SSet.yonedaEquiv (q v))) (funext hz)
  exact ⟨w, hw⟩

/-- The new objects of the marked simplex of a point of the fixed row. -/
theorem readPoint_fixedι_eq {a : ℕ} {w w' : ((fixedRow (τ := τ) hA m) _⦋a⦌) _⦋0⦌}
    (v : Fin (a + 1)) (h : fixedLabel w v = fixedLabel w' v) :
    readPoint (elementMap (rowElement hA m (((fixedι (rowLabels hA m)).app _).app _ w))) v =
      readPoint (elementMap (rowElement hA m (((fixedι (rowLabels hA m)).app _).app _ w'))) v :=
  SSet.yonedaEquiv.injective
    ((repointedObject_rowCell _ v).symm.trans (h.trans (repointedObject_rowCell _ v)))

/-- The morphism of pointed objects of an edge of the fixed row is the evaluated marking. -/
theorem arrow_pointEdgeFunctor_eq_edgeValue (w : ((fixedRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌) :
    (pointEdgeFunctor hA m).arrow (SSet.π₀.mk w) =
      edgeValue (((fixedι (rowLabels hA m)).app _).app _ w) :=
  FFT.MarkedFamilies.arrow_postcomp_eval_comap (readingFamiliesRow hA m)
    (fixedι (rowLabels hA m)) (isConstant_fixedFamilies hA m) w

/-- **Edges of the fixed row with the same new objects and the same morphism of pointed objects
are in one component.** -/
theorem mk_eq_of_arrow_pointEdgeFunctor_eq
    (hcomp : ∀ b, IsCompleteSegalSpace (((A.obj m).cells 1).obj b))
    {w w' : ((fixedRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌} (hl : ∀ v, fixedLabel w v = fixedLabel w' v)
    (he : (pointEdgeFunctor hA m).arrow (SSet.π₀.mk w) =
      (pointEdgeFunctor hA m).arrow (SSet.π₀.mk w')) :
    SSet.π₀.mk w = SSet.π₀.mk w' := by
  obtain ⟨z, hz₀, hz₁, hz⟩ := exists_readingRow_path hcomp _ _
    (fun v => readPoint_fixedι_eq (a := 1) v (hl v))
    ((arrow_pointEdgeFunctor_eq_edgeValue w).symm.trans
      (he.trans (arrow_pointEdgeFunctor_eq_edgeValue w')))
  obtain ⟨W, hW⟩ := exists_fixedRow_simplex (a := 1) (d := 0 + 1) z
    (fun v => readPoint
      (elementMap (rowElement hA m (((fixedι (rowLabels hA m)).app _).app _ w))) v)
    (fun v => (hz v).trans (congrArg (fun t => SSet.stdSimplex.map t ≫ _)
      (SimplexCategory.isTerminalZero.hom_ext _ _)))
  have face : ∀ t : Fin 2, ((fixedι (rowLabels hA m)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (((fixedRow (τ := τ) hA m) _⦋1⦌).δ t W) = ((readingRow hA m) _⦋1⦌).δ t z := fun t => by
    refine (NatTrans.naturality_apply ((fixedι (rowLabels hA m)).app (op ⦋1⦌))
      (SimplexCategory.δ t).op W).trans ?_
    rw [hW]
    rfl
  exact SSet.π₀.sound (SSet.Edge.mk W
    (app_fixedι_injective (d := rowLabels hA m) _ ((face 1).trans hz₀))
    (app_fixedι_injective (d := rowLabels hA m) _ ((face 0).trans hz₁)))

end BraidedDualizability.FramedPart

end

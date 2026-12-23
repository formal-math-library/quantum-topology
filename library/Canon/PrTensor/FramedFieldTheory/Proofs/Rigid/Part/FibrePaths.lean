/-
Pointings of marked 1-cells along paths of points over pins.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathPointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReadingFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreWitness

/-!
# Pointings along paths in the marked homotopy fibre product

Along a path of points over the pins the marked rows at the two ends are the ends of a marked
edge over the cells of the pins, whose new objects, the labels, are constant. So the pointing of
the second end is that of the first moved along the 2-morphism of the path.

## Main results

* `BraidedDualizability.FramedPart.pointing_eq_of_labelledPath`: for a path of labelled pins.
* `BraidedDualizability.RigidField.pointing_eq_of_path_fibre`: for a path of points over the pins.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismProgram.Noncompact

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma}

/-- Simplices of a row from the face at the one vertex are those of the cells. -/
theorem rowCells_symm_markFace {a : ℕ}
    (T : (Δ[1] : SSet.{u}) ⟶
      ((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋a⦌ ⦋0⦌)))
    (z : ((rowObjects (repointed A (pointingTarget τ))).obj (m, op ⦋a⦌)) _⦋1⦌)
    (hz : z = SSet.yonedaEquiv (T ≫ ((repointed A (pointingTarget τ)).obj m).map
      (markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1)).op)) :
    rowCells (SSet.yonedaEquiv.symm z) = T := by
  subst hz
  have e : rowIndexHom n ⦋a⦌ ≫ markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1) = 𝟙 _ :=
    (rowIndexHom_comp_markFace a 0 (0 : Fin 1)).trans ((congrArg (cellIndexMap n (𝟙 ⦋a⦌))
      (SimplexCategory.const_eq_id)).trans ((cellIndexFunctor 1 (n + 2)).map_id (⦋a⦌, ⦋0⦌)))
  refine (congrArg (· ≫ _) (Equiv.symm_apply_apply _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (T ≫ ·) ((((repointed A (pointingTarget τ)).obj m).map_comp _ _).symm.trans
    ((congrArg ((repointed A (pointingTarget τ)).obj m).map ((op_comp).symm.trans
      (congrArg Quiver.Hom.op e))).trans ?_))).trans (Category.comp_id T)
  exact ((repointed A (pointingTarget τ)).obj m).map_id _

variable (hA : ∀ m, IsNUpleSegal (A.obj m))

/-- The ends of a marked edge are its faces. -/
theorem markedEdgeEnd_eq_δ
    (r : ((markings (readingMarks (τ := τ) hA)).obj (m, op ⦋1⦌)) _⦋1⦌) (i : Fin 2) :
    markedEdgeEnd hA r i = ((markings (readingMarks (τ := τ) hA)).obj (m, op ⦋1⦌)).δ (1 - i) r :=
  congrArg (fun η : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
      (markedSimplices (readingMarks (τ := τ) hA)).map (Prod.mkHom (𝟙 (m, op ⦋1⦌)) η.op) r)
    ((by decide : ∀ i : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ i = SimplexCategory.δ (1 - i)) i)

/-- The cells of a marked edge over a face. -/
theorem rowCells_markedEdge (T : (Δ[1] : SSet.{u}) ⟶
      ((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌)))
    (r : ((markings (readingMarks (τ := τ) hA)).obj (m, op ⦋1⦌)) _⦋1⦌)
    (hr : ((markingsProj (readingMarks (τ := τ) hA)).app (m, op ⦋1⦌)).app (op ⦋1⦌) r =
      (((repointed A (pointingTarget τ)).obj m).map
          (markFace (cellIndex n ⦋1⦌ ⦋0⦌) (0 : Fin 1)).op).app (op ⦋1⦌) (SSet.yonedaEquiv T)) :
    rowCells (SSet.yonedaEquiv.symm r.1) = T :=
  rowCells_symm_markFace T r.1 (hr.trans (SSet.yonedaEquiv_comp T _).symm)

variable {o : (Q.obj m) _⦋0⦌ → levelPoint ((A.obj m).cells 1) 0}
  (θ : labelledPins o ⟶ ((repointed A (pointingTarget τ)).obj m).cells 1)

/-- **Along a path of labelled pins the pointing at the end is the pointing at the start moved
along the cell of the path.** -/
theorem pointing_eq_of_labelledPath (ho : o = objectMark (pointingTarget τ) m)
    (hι : (θ.app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        ((repointedι A (pointingTarget τ)).app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌)) =
      ((labelsToMarks o).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        ((pinnedι ((A.obj m).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌))
    (hpins : ∀ v, (θ.app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        repointedPinsMap (n := n) (a := 1) (b := 0) (g := pointingTarget τ) v =
      ((labelsToMarks o).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        pinsApp (op ⦋1⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ v))
    (hobjs : ∀ v, (θ.app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        repointedObjectMap (n := n) (a := 1) (b := 0) (g := pointingTarget τ) v =
      ((labelsLeg o).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        vertexPower.π (op ⦋1⦌) (discrete.obj ((Q.obj m) _⦋0⦌)) v ≫ discreteVertexMap id)
    (Ψ : (Δ[1] : SSet.{u}) ⟶ ((labelledPins o) _⦋1⦌) _⦋0⦌)
    (s : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋1⦌), op ⦋1⦌))
    (hs : rowCells (SSet.yonedaEquiv.symm s.1) = Ψ ≫ (θ.app (op ⦋1⦌)).app (op ⦋0⦌))
    {b X Y : MarkedBicat (cellsMarked hA m)} {p₀ : b ⟶ X} {p₁ : b ⟶ Y} {f₀ f₁ : X ⟶ Y}
    (hp₀ : p₀.edge = pointEdge ((τ.app m).app (op ⦋0⦌)
      (labelsOf (Ψ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) 0)))
    (hp₁ : p₁.edge = pointEdge ((τ.app m).app (op ⦋0⦌)
      (labelsOf (Ψ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) 1)))
    (φ : f₀ ⟶ f₁)
    (hφ : HoPoint.arrow φ =
      (pathArrow (Ψ ≫ ((labelsToMarks o).app (op ⦋1⦌)).app (op ⦋0⦌))).map (constMap _))
    (ψ₀ : p₁ ⟶ p₀ ≫ f₀) (ψ₁ : p₁ ⟶ p₀ ≫ f₁)
    (hψ₀ : HoPoint.arrow ψ₀ = HoPoint.arrow ((valueMarking (markedEdgeEnd hA s 0).1 hA
      (markedEdgeEnd hA s 0).2).pointing 0 1 (Fin.zero_le _)))
    (hψ₁ : HoPoint.arrow ψ₁ = HoPoint.arrow ((valueMarking (markedEdgeEnd hA s 1).1 hA
      (markedEdgeEnd hA s 1).2).pointing 0 1 (Fin.zero_le _))) :
    ψ₁ = ψ₀ ≫ Bicategory.whiskerLeft p₀ φ := by
  let y := Ψ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine pointing_eq_of_markedEdge hA s (fun v => labelsOf y v) ?_
    (Ψ ≫ ((labelsToMarks o).app (op ⦋1⦌)).app (op ⦋0⦌)) ?_ ?_ ?_ hp₀ hp₁ φ hφ ψ₀ ψ₁ hψ₀ hψ₁
  · intro v
    rw [hs]
    refine (Category.assoc _ _ _).trans ((congrArg (Ψ ≫ ·) (hobjs v)).trans ?_)
    refine Eq.trans (b := (Ψ ≫ ((labelsLeg o).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
      vertexPower.π (op ⦋1⦌) (discrete.obj ((Q.obj m) _⦋0⦌)) v) ≫ discreteVertexMap id) ?_ ?_
    · simp only [Category.assoc]
    refine (congrArg (· ≫ discreteVertexMap id) (FFT.interval_discrete_eq_const _)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
    exact discreteVertexMap_app_zero id _
  · rw [hs]
    exact (Category.assoc _ _ _).trans
      ((congrArg (Ψ ≫ ·) hι).symm.trans (Category.assoc _ _ _).symm)
  · intro v
    refine Eq.trans ?_ (congrFun ho _)
    exact congrFun (congrArg (fun t => t.app (op ⦋0⦌) y) (hoPullback.map_snd _ _ _
      (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌))
        (by simp : vertexLeg ((A.obj m).cells 1) ≫ 𝟙 _ = 𝟙 _ ≫ vertexLeg _))
      (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (Category.comp_id (labelLeg o))))) v
  · intro v
    rw [hs]
    exact (Category.assoc _ _ _).trans ((congrArg (Ψ ≫ ·) (hpins v)).symm.trans
      (Category.assoc _ _ _).symm)

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)
  (θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1)

/-- **Along a path of points over the pins the marked rows are the ends of a marked edge over the
cells of the pins.** -/
theorem exists_markedEdge_fibreRow
    (R' : (Δ[1] : SSet.{u + 1}) ⟶ ((pinFibre hA θ) _⦋1⦌) _⦋0⦌)
    {w : Fin 2 → levelPoint (pinFibre hA θ) 1}
    (hw : ∀ i, intervalVertex i ≫ R' = SSet.const (w i)) :
    ∃ r : (markedSimplices (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)).obj
        ((((1 : ℕ) : SegalGamma), op ⦋1⦌), op ⦋1⦌),
      rowCells (SSet.yonedaEquiv.symm r.1) =
          (R' ≫ ((pinFibrePin hA θ).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
            (θ.app (op ⦋1⦌)).app (op ⦋0⦌) ∧
        ∀ i, markedEdgeEnd (fun m => (hA.1 m).1) r i = fibreRow hA θ 1 (w i) := by
  obtain ⟨r, hr, hri⟩ := exists_edge_fibreRow hA θ (SSet.yonedaEquiv R')
  refine ⟨r, rowCells_markedEdge _ _ r (hr.trans (congrArg _ ?_)), fun i => ?_⟩
  · exact ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg _ (SSet.yonedaEquiv_comp R' _))).symm
  refine ((markedEdgeEnd_eq_δ _ r i).trans (hri (1 - i))).trans (congrArg (fibreRow hA θ 1) ?_)
  refine (SSet.δ_naturality_apply R' (1 - i) _).symm.trans ((congrArg (R'.app (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl) :
      _ = SSet.stdSimplex.obj₀Equiv.symm i)).trans ?_)
  exact (congrArg SSet.yonedaEquiv (hw i)).trans (SSet.yonedaEquiv_const _)

/-- **Along a path of points over the pins the pointing at the end is the pointing at the start
moved along the 2-morphism of the path.** -/
theorem pointing_eq_of_path_fibre
    (H : IsWitnessMarking hA (pinFibreMark hA θ) (fibrePinned hA θ) (fibreRow hA θ))
    (hι : (θ.app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        ((repointedι (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).app (1 : ℕ)).app
          (op (cellIndex 2 ⦋1⦌ ⦋0⦌)) =
      ((labelsToMarks (endMark P hP R)).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        ((pinnedι ((A.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌))
    (hpins : ∀ v, (θ.app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        repointedPinsMap (n := 2) (a := 1) (b := 0) (g := pointingTarget (pointSpaceι P hP R)) v =
      ((labelsToMarks (endMark P hP R)).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        pinsApp (op ⦋1⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ v))
    (hobjs : ∀ v, (θ.app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        repointedObjectMap (n := 2) (a := 1) (b := 0)
          (g := pointingTarget (pointSpaceι P hP R)) v =
      ((labelsLeg (endMark P hP R)).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        vertexPower.π (op ⦋1⦌) (discrete.obj (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)) v ≫
          discreteVertexMap id)
    {hW : IsMarked (pinFibreMark hA θ)} {a b : MarkedBicat hW} (f₀ f₁ : a ⟶ b) (φ : f₀ ⟶ f₁)
    (R' : (Δ[1] : SSet.{u + 1}) ⟶ ((pinFibre hA θ) _⦋1⦌) _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ R' = SSet.const f₀.edge)
    (h₁ : intervalVertex 1 ≫ R' = SSet.const f₁.edge)
    (hφ : HoPoint.arrow φ = (pathArrow R').map (constMap ((pinFibre hA θ) _⦋1⦌))) :
    H.pointing (hΦ := markOf_fibrePinned hA θ) f₁ =
      H.pointing (hΦ := markOf_fibrePinned hA θ) f₀ ≫ Bicategory.whiskerLeft (markPoint a.mark)
        ((witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map₂ φ) := by
  obtain ⟨r, hr, hri⟩ := exists_markedEdge_fibreRow hA θ R' (w := ![f₀.edge, f₁.edge])
    (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  have hy : R'.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = f₀.edge :=
    (congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)
  have hlabel : ∀ v, labelsOf ((R' ≫ ((pinFibrePin hA θ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0)) v = markAt (pinFibreMark hA θ) f₀.edge v := fun v =>
    (congrArg (fun w => labelsOf (mapPoint (pinFibrePin hA θ) w) v) hy).trans
      (markAt_pinFibre hA θ f₀.edge v).symm
  have hend : ∀ (i : Fin 2) (f : a ⟶ b), fibreRow hA θ 1 f.edge =
      markedEdgeEnd (fun m => (hA.1 m).1) r i →
      HoPoint.arrow (H.pointing (hΦ := markOf_fibrePinned hA θ) f) =
        HoPoint.arrow ((valueMarking (markedEdgeEnd (fun m => (hA.1 m).1) r i).1
          (fun m => (hA.1 m).1) (markedEdgeEnd (fun m => (hA.1 m).1) r i).2).pointing 0 1
            (Fin.zero_le _)) := fun i f h =>
    (H.arrow_pointing f).trans (congrArg (fun t : markedRow P hP R hA 1 => HoPoint.arrow
      ((valueMarking t.1 (fun m => (hA.1 m).1) t.2).pointing 0 1 (Fin.zero_le _))) h)
  refine pointing_eq_of_labelledPath (fun m => (hA.1 m).1) θ
    (funext fun q => (objectMark_pointingTarget q).symm) hι hpins hobjs _ r hr
    (p₀ := markPoint a.mark) (p₁ := markPoint b.mark) ?_ ?_ _ ?_ _ _ (hend 0 f₀ (hri 0).symm)
    (hend 1 f₁ (hri 1).symm)
  · rw [hlabel 0, (markAt_self f₀).1]
  · rw [hlabel 1, (markAt_self f₀).2]
  · change HoPoint.arrow ((witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).cell φ) = _
    refine (IsPinned.arrow_mapCell _ _ _ _).trans ?_
    rw [hφ, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
    rfl

end BraidedDualizability.RigidField

end

/-
Marked points over fibre products with given pointings.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkPoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkValue
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFaces
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RowPointings

/-!
# Points of fibre products with given pointings

A pointing of the pinned edge between the new objects of a cell of a change of objects is that
of a marked cell lying exactly over it. A point over the cells and a marked cell exactly over its
image form, with a constant path, a point of the fibre product with the markings of the marked
cell.

## Main results

* `BraidedDualizability.FramedPart.exists_fibrePoint_eq`: points with constant paths.
* `BraidedDualizability.FramedPart.fibreVertexMark_of_degenerate`: their markings.
* `BraidedDualizability.FramedPart.exists_fibreVertexMark_eq`: the point of a marked cell.
* `BraidedDualizability.FramedPart.exists_cellMark_arrow_eq`: the marked cell of a pointing.
-/

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

section Fibre

variable {E Y Z : SimplicialObject (SimplicialObject SSet.{u})} {θ : E ⟶ Z} {φ : Y ⟶ Z}

/-- Two points with equal images give a point with the constant path between them. -/
theorem exists_fibrePoint_eq {a : ℕ} (e : levelPoint E a) (d : levelPoint Y a)
    (h : mapPoint θ e = mapPoint φ d) :
    ∃ w : levelPoint (hoPullbackRows θ φ) a,
      mapPoint (hoPullbackRows.fst θ φ) w = e ∧ mapPoint (hoPullbackRows.snd θ φ) w = d ∧
        pathEdge (f := (θ.app (op ⦋a⦌)).app (op ⦋0⦌)) (g := (φ.app (op ⦋a⦌)).app (op ⦋0⦌)) w =
          ((Z _⦋a⦌) _⦋0⦌).σ 0 (mapPoint θ e) := by
  let f := (θ.app (op ⦋a⦌)).app (op ⦋0⦌)
  let g := (φ.app (op ⦋a⦌)).app (op ⦋0⦌)
  have hh : (SSet.const e : Δ[0] ⟶ _) ≫ f = SSet.const d ≫ g :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const h).trans (SSet.const_comp _ _).symm)
  refine ⟨SSet.yonedaEquiv (hoPullback.lift hh), ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst hh)).trans (SSet.yonedaEquiv_const e))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_snd hh)).trans (SSet.yonedaEquiv_const d))
  · let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
    have hk : SSet.yonedaEquiv (hoPullback.lift hh) =
        (hoPullback.lift hh).app (op ⦋0⦌) pt :=
      (congrArg SSet.yonedaEquiv (Category.id_comp (hoPullback.lift hh))).symm.trans
        (SSet.yonedaEquiv_comp _ _)
    refine (congrArg (fun w => pathEdge (f := f) (g := g) w) hk).trans ?_
    rw [pathEdge, ← SSet.σ_naturality_apply, prismSimplex_map, hoPullback.lift_path,
      ← Category.assoc, prismSimplex_comp_const, SSet.const_comp]
    exact (SSet.σ_naturality_apply (SSet.const (f.app (op ⦋0⦌) e)) 0 pt).trans
      (congrArg _ (const_app_vertex _ pt))

end Fibre

variable {n : ℕ} {J : Type w} [Category.{v} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}
  (hp : ∀ x, IsCovering (p.app x)) {j : J}
  {E : SimplicialObject (SimplicialObject SSet.{u})} {θ : E ⟶ (B.obj j).cells 1} {a b : ℕ}

/-- Along a degenerate path the markings are those of the marked point. -/
theorem fibreVertexMark_of_degenerate
    (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) (v : Fin (b + 1))
    (hw : fibreEdge w = ((B.obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))).σ 0
      ((((markedPartι B p).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) (fibrePart w))) :
    fibreVertexMark hp w v = cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp (fibrePart w) v := by
  let K := cellIndex n ⦋a⦌ ⦋b⦌
  have eγ : ((B.obj j).map (markFace K v).op).app (op ⦋1⦌) (fibreEdge w) =
      ((rowObjects B).obj (j, op ⦋a⦌)).σ 0
        ((p.app (j, op ⦋a⦌)).app (op ⦋0⦌) (cellMark (K := K) hp (fibrePart w) v)) :=
    ((congrArg (((B.obj j).map (markFace K v).op).app (op ⦋1⦌)) hw).trans
      (SSet.σ_naturality_apply ((B.obj j).map (markFace K v).op) 0 _)).trans
        (congrArg (((rowObjects B).obj (j, op ⦋a⦌)).σ 0)
          (app_cellMark (K := K) hp (fibrePart w) v).symm)
  refine (pathStart_congr (hp (j, op ⦋a⦌)) _ eγ rfl ?_).trans
    ((pathStart_eq (hp (j, op ⦋a⦌)) _
      (s := (M.obj (j, op ⦋a⦌)).σ 0 (cellMark (K := K) hp (fibrePart w) v))
      (SSet.σ_naturality_apply (p.app (j, op ⦋a⦌)) 0 _) (SSet.δ_comp_σ_self_apply 0 _)).trans
        (SSet.δ_comp_σ_succ_apply 0 _))
  exact (SSet.δ_comp_σ_self_apply 0 _).symm

/-- A marked point exactly over the image of a point gives a point of the fibre product over it
with the markings of the marked point. -/
theorem exists_fibreVertexMark_eq (y : levelPoint E a)
    (c : (((markedPart B p).obj j).obj (op (cellIndex n ⦋a⦌ ⦋0⦌))) _⦋0⦌)
    (hc : (((markedPartι B p).app j).app (op (cellIndex n ⦋a⦌ ⦋0⦌))).app (op ⦋0⦌) c =
      mapPoint θ y) :
    ∃ w : levelPoint (markedFibre θ p) a,
      mapPoint (hoPullbackRows.fst θ (Bridge.cellsMap 1 ((markedPartι B p).app j))) w = y ∧
      fibrePart w = c ∧
      fibreVertexMark hp w (0 : Fin 1) = cellMark (K := cellIndex n ⦋a⦌ ⦋0⦌) hp c (0 : Fin 1) := by
  let ψ := Bridge.cellsMap 1 ((markedPartι B p).app j)
  have hψ : mapPoint ψ c = mapPoint θ y := hc
  obtain ⟨w, hw₁, hw₂, hw⟩ := exists_fibrePoint_eq (θ := θ) (φ := ψ) y c hψ.symm
  have hpart : fibrePart w = c := hw₂
  refine ⟨w, hw₁, hpart, (fibreVertexMark_of_degenerate hp _ _ ?_).trans
    (congrArg (fun c => cellMark (K := cellIndex n ⦋a⦌ ⦋0⦌) hp c (0 : Fin 1)) hpart)⟩
  exact hw.trans (congrArg _ (hψ.symm.trans (congrArg (mapPoint ψ) hpart).symm))

section Value

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma}

/-- At level `(a, 0)` the cell of the face at the one vertex is the cell. -/
theorem rowCell_markFace {a : ℕ}
    (z : (((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋a⦌ ⦋0⦌))) _⦋0⦌) :
    rowCell ((((repointed A (pointingTarget τ)).obj m).map
      (markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1)).op).app (op ⦋0⦌) z) = z := by
  have e : rowIndexHom n ⦋a⦌ ≫ markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1) = 𝟙 _ :=
    (rowIndexHom_comp_markFace a 0 (0 : Fin 1)).trans ((congrArg (cellIndexMap n (𝟙 ⦋a⦌))
      (SimplexCategory.const_eq_id)).trans ((cellIndexFunctor 1 (n + 2)).map_id (⦋a⦌, ⦋0⦌)))
  refine (restrict_face ((repointed A (pointingTarget τ)).obj m) _ _ _ e (𝟙 _) z).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

variable (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
  {b X Y : MarkedBicat (cellsMarked hA m)} {p₀ : b ⟶ X} {p₁ : b ⟶ Y} {f : X ⟶ Y}

/-- **A pointing of a cell is that of a marked point exactly over it.** -/
theorem exists_cellMark_arrow_eq
    (z : (((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    (hp₀ : p₀.edge = pointEdge ((τ.app m).app (op ⦋0⦌) (repointedObject z 0)))
    (hp₁ : p₁.edge = pointEdge ((τ.app m).app (op ⦋0⦌) (repointedObject z 1)))
    (hf : f.edge = repointedPin z) (π : p₁ ⟶ p₀ ≫ f) :
    ∃ c, (((markedPartι (repointed A (pointingTarget τ))
        (markingsProj (readingMarks (τ := τ) hA))).app m).app
          (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) c = z ∧
      HoPoint.arrow π = markArrow (x := ((m, op ⦋1⦌), op ⦋0⦌)) hA
        (cellMark (K := cellIndex n ⦋1⦌ ⦋0⦌) hp c (0 : Fin 1)) FFT.pointVertexZero (0 : Fin 2) 1
          (Fin.zero_le _) := by
  let B := repointed A (pointingTarget τ)
  let x : (simplices (rowObjects B)).obj ((m, op ⦋1⦌), op ⦋0⦌) :=
    ((B.obj m).map (markFace (cellIndex n ⦋1⦌ ⦋0⦌) (0 : Fin 1)).op).app (op ⦋0⦌) z
  have hx : rowCell x = z := rowCell_markFace z
  obtain ⟨u, hu, -⟩ := existsUnique_valueMarking_pointing x hA (p₀ := p₀) (p₁ := p₁) (f := f)
    (by rw [hx]; exact hp₀) (by rw [hx]; exact hp₁) (by rw [hx]; exact hf) π
  let s : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋1⦌), op ⦋0⦌) := ⟨x, u⟩
  obtain ⟨c, hc, hcs⟩ := exists_cellMark_eq (a := 1) hp z s rfl
  refine ⟨c, hc, hu.trans ((markArrow_eq_valueMarking hA s FFT.pointVertexZero
    (0 : Fin 2) 1 (Fin.zero_le _)).symm.trans (congrArg
      (fun t : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋1⦌), op ⦋0⦌) =>
        markArrow hA t FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _)) hcs).symm)⟩

end Value

end BraidedDualizability.FramedPart

end

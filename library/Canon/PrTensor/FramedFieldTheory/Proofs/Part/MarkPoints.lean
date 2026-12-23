/-
Marked points with a given marking.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellMarks

/-!
# Marked points with given markings

At an index with one vertex in the second direction the face of a point determines it, and every
marking of the face is the marking of a point of the marked part lying exactly over the point:
the one with this marking and a constant path.

## Main results

* `BraidedDualizability.FramedPart.map_markFace_injective`: the face determines the point.
* `BraidedDualizability.FramedPart.exists_cellMark_eq`: the marked point with a given marking.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace BraidedDualizability.FramedPart

/-- Constant paths take one value on the prism. -/
theorem prismSimplex_comp_const {T Z : SSet.{u}} (h : T ⟶ Z) {d : ℕ} (a : ⦋d⦌ ⟶ ⦋1⦌)
    (x : T _⦋d⦌) : prismSimplex (h ≫ pathSpace.const Z) a x = h.app (op ⦋d⦌) x := by
  rw [prismSimplex, MonoidalClosed.uncurry_natural_left, pathSpace.const,
    MonoidalClosed.uncurry_curry, whiskerLeft_snd, lift_snd_assoc, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- A point with constant path to the image of its end lifts to that end. -/
theorem liftStart_eq_of_const {T Z M : SSet.{u}} {π : M ⟶ Z} (hπ : IsCovering π)
    {P : T ⟶ pathSpace Z} {g : T ⟶ M} (h : P ≫ pathSpace.ev Z 1 = g ≫ π) (w : M ⟶ T)
    (hP : w ≫ P = π ≫ pathSpace.const Z) (hg : w ≫ g = 𝟙 M) (y : M _⦋0⦌) :
    liftStart hπ h (w.app (op ⦋0⦌) y) = y := by
  refine (liftStart_eq hπ h (s := M.σ 0 y) ?_ ?_).trans (SSet.δ_comp_σ_succ_apply 0 y)
  · rw [← SSet.σ_naturality_apply w 0 y, prismSimplex_map, hP, prismSimplex_comp_const]
  · rw [← NatTrans.comp_app_apply, hg]
    exact SSet.δ_comp_σ_self_apply 0 y

variable {n : ℕ} {J : Type w} [Category.{v} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}
  (hp : ∀ x, IsCovering (p.app x)) {j : J} {a : ℕ}

/-- At an index with one vertex in the second direction the face determines the point. -/
theorem map_markFace_injective : Function.Injective
    (((B.obj j).map (markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1)).op).app (op ⦋0⦌)) := by
  let K := cellIndex n ⦋a⦌ ⦋0⦌
  let s : K ⟶ (consFunctor (n + 1)).obj (K 0, (consFunctor n).obj (⦋0⦌, zeroIndex n)) :=
    relabelFirst (n + 1) K ≫ (consFunctor (n + 1)).map (Prod.mkHom (𝟙 (K 0))
      (relabelFirst n (fun l => K l.succ) ≫
        (consFunctor n).map (Prod.mkHom (𝟙 ⦋0⦌) (toZero fun l : Fin n => K l.succ.succ))))
  have hs : (B.obj j).map (markFace K (0 : Fin 1)).op ≫ (B.obj j).map s.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, show s ≫ markFace K (0 : Fin 1) = 𝟙 K from
      funext fun i => Fin.cases rfl (fun i => Fin.cases
        (SimplexCategory.isTerminalZero.hom_ext _ _)
        (fun _ => SimplexCategory.isTerminalZero.hom_ext _ _) i) i,
      op_id, CategoryTheory.Functor.map_id]
  exact Function.LeftInverse.injective (g := ((B.obj j).map s.op).app (op ⦋0⦌))
    fun z => congrArg (fun t => t.app (op ⦋0⦌) z) hs

variable (B p j a) in
/-- Every marking is the marking of a point with constant path, in families. -/
theorem exists_markPointsMap :
    ∃ w : M.obj (j, op ⦋a⦌) ⟶ ((markedPart B p).obj j).obj (op (cellIndex n ⦋a⦌ ⦋0⦌)),
      w ≫ markPathMap (p := p) j (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1) =
          p.app (j, op ⦋a⦌) ≫ pathSpace.const ((rowObjects B).obj (j, op ⦋a⦌)) ∧
        w ≫ markedVertexMap (p := p) j (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1) = 𝟙 _ := by
  let K := cellIndex n ⦋a⦌ ⦋0⦌
  let R := (rows B).obj (j, op ⦋a⦌)
  let k : (Fin n → SimplexCategory)ᵒᵖ := op fun l : Fin n => K l.succ.succ
  let t : (consFunctor n).obj (⦋0⦌, k.unop) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    (consFunctor n).map (Prod.mkHom (𝟙 ⦋0⦌) (toZero k.unop))
  let r := (((splitFirst n).obj R).obj (op ⦋0⦌)).map (zeroVertex k.unop).op
  let F := vertexLegAt (rows B) (j, op ⦋a⦌) (op ⦋0⦌) k
  let G := (vertexPower.obj (op ⦋0⦌)).map (markAt (rows B) p (j, op ⦋a⦌) k)
  let a' := p.app (j, op ⦋a⦌) ≫ R.map t.op
  have hv : ∀ v : Fin 1, R.map t.op ≫ F ≫ vertexPower.π (op ⦋0⦌) _ v =
      (((splitFirst n).obj R).obj (op ⦋0⦌)).map (toZero k.unop).op := fun v => by
    show R.map t.op ≫ ((((splitFirst n).obj R).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app k) = R.map t.op
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ v = 𝟙 _ from Subsingleton.elim _ _]
    simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact Category.comp_id _
  have e : a' ≫ F = vertexPower.lift (op ⦋0⦌) (fun _ => 𝟙 (M.obj (j, op ⦋a⦌))) ≫ G := by
    refine vertexPower.hom_ext fun v => ?_
    refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (p.app (j, op ⦋a⦌) ≫ ·) (hv v)))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (vertexPower.map_π _ _)).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (vertexPower.lift_π _ _))).symm
    exact (Category.id_comp _).symm
  let g' := vertexPower.π (op ⦋0⦌) _ (0 : Fin 1) ≫ r
  refine ⟨hoPullback.lift e, ?_, ?_⟩
  · show hoPullback.lift e ≫ hoPullback.path F G ≫ (ihom Δ[1]).map g' = _
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hoPullback.lift_path e))).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (a' ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (F ≫ ·) (pathSpace.const_map g')).trans (Category.assoc _ _ _).symm)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ pathSpace.const _) ?_
    refine ((Category.assoc _ _ _).trans
      (congrArg (p.app (j, op ⦋a⦌) ≫ ·) ?_)).trans (Category.comp_id _)
    refine (congrArg (R.map t.op ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) (hv (0 : Fin 1))).trans ?_)
    refine ((((splitFirst n).obj R).obj (op ⦋0⦌)).map_comp _ _).symm.trans
      (Eq.trans (congrArg _ ?_) (CategoryTheory.Functor.map_id _ _))
    exact Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  · show hoPullback.lift e ≫ hoPullback.snd F G ≫
      vertexPower.π (op ⦋0⦌) (M.obj (j, op ⦋a⦌)) (0 : Fin 1) = 𝟙 _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ vertexPower.π (op ⦋0⦌)
      (M.obj (j, op ⦋a⦌)) (0 : Fin 1)) (hoPullback.lift_snd e)).trans (vertexPower.lift_π _ _))

/-- **A marking of the face of a point is that of a marked point over it.** -/
theorem exists_cellMark_eq (z : ((B.obj j).obj (op (cellIndex n ⦋a⦌ ⦋0⦌))) _⦋0⦌)
    (y : (M.obj (j, op ⦋a⦌)) _⦋0⦌)
    (hy : (p.app (j, op ⦋a⦌)).app (op ⦋0⦌) y =
      ((B.obj j).map (markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1)).op).app (op ⦋0⦌) z) :
    ∃ c : (((markedPart B p).obj j).obj (op (cellIndex n ⦋a⦌ ⦋0⦌))) _⦋0⦌,
      (((markedPartι B p).app j).app (op (cellIndex n ⦋a⦌ ⦋0⦌))).app (op ⦋0⦌) c = z ∧
      cellMark (K := cellIndex n ⦋a⦌ ⦋0⦌) hp c (0 : Fin 1) = y := by
  obtain ⟨w, hP, hg⟩ := exists_markPointsMap B p j a
  have hc : cellMark (K := cellIndex n ⦋a⦌ ⦋0⦌) hp (w.app (op ⦋0⦌) y) (0 : Fin 1) = y :=
    liftStart_eq_of_const (hp (j, op ⦋a⦌))
      (markPathMap_one (p := p) j (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1)) w hP hg y
  refine ⟨w.app (op ⦋0⦌) y, map_markFace_injective ?_, hc⟩
  exact ((app_cellMark (K := cellIndex n ⦋a⦌ ⦋0⦌) hp (w.app (op ⦋0⦌) y) (0 : Fin 1)).symm.trans
    (congrArg ((p.app (j, op ⦋a⦌)).app (op ⦋0⦌)) hc)).trans hy

end BraidedDualizability.FramedPart

end

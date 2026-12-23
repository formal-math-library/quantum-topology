/-
Edges of the point fibre and of a change of objects as pinned cells of paths.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathPins
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedReading

/-!
# Edges as pinned cells of paths

An edge of the point fibre is a pinned edge of the space of paths, from the constant path at the
unit, and an edge of a change of objects at a cell index is a pinned cell there, with the paths of
the images of the new objects as marks. Their two ends are the pinned cells of the ends.

## Main definitions and results

* `BraidedDualizability.FramedPart.pointPathPin`, `imageAt_pointPathPin`.
* `BraidedDualizability.FramedPart.repointedPathPin`, `imageAt_repointedPathPin`.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ}

/-- A point of a level with first index `0` is its own vertex. -/
theorem vertexLeg_π_zero (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (b : SimplexCategoryᵒᵖ) :
    ((vertexLeg Y).app (op ⦋0⦌)).app b ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1) = 𝟙 _ := by
  refine (vertexPower.lift_π _ _).trans ?_
  show (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = 𝟙 _
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The path of a constant pin is constant. -/
theorem const_pinPoint_pinsApp {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (x : levelPoint Y 0) :
    (SSet.const (pinPoint x) : Δ[0] ⟶ _) ≫ pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌) (0 : Fin 1)) =
        SSet.const x ≫ pathSpace.const _ := by
  refine (congrArg (· ≫ _) (const_pinPoint x)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (hoPullback.lift_path (w := const_comp_vertexLeg x))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (SSet.const x ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathSpace.const_map _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pathSpace.const _) (vertexLeg_π_zero Y _)).trans (Category.id_comp _))

section PointFibre

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {m : SegalGamma} (σ : Δ[1] ⟶ (pointFibre A e).obj m)

/-- The marks along a path of points: the unit and the targets. -/
abbrev pointPathMarks : Fin 2 → (Δ[1] ⟶ (((A.obj m).cells 1) _⦋0⦌) _⦋0⦌) :=
  ![SSet.const (baseVertex A e m), σ ≫ (pointTarget A e).app m]

/-- The pins along a path of points. -/
abbrev pointPathPins : Fin 2 → (Δ[1] ⟶ pathSpace ((((A.obj m).cells 1) _⦋0⦌) _⦋0⦌)) :=
  ![σ ≫ hoPullback.path ((endMap A 1).app m) ((baseMap A e).app m),
    σ ≫ (pointTarget A e).app m ≫ pathSpace.const _]

theorem vertexApp_eq_endMap : ∀ v : Fin 2,
    vertexApp ((A.obj m).cells 1) (op ⦋1⦌) (op ⦋0⦌) v = (endMap A (1 - v)).app m := fun v =>
  congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (((A.obj m).cells 1).map θ.op).app (op ⦋0⦌))
    ((by decide : ∀ v : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ v = SimplexCategory.δ (1 - v)) v)

/-- The constant pins at the targets. -/
theorem pointPathPins_one_ev (t : Fin 2) :
    pointPathPins σ 1 ≫ pathSpace.ev _ t = σ ≫ (pointTarget A e).app m :=
  (Category.assoc _ _ _).trans (congrArg (σ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg ((pointTarget A e).app m ≫ ·) (pathSpace.const_ev _ t)).trans (Category.comp_id _))))

/-- An edge of the point fibre as a pinned edge of paths. -/
def pointPathPin : levelPoint (pinned (FFT.powerSpace Δ[1] ((A.obj m).cells 1))) 1 :=
  pathPin (σ ≫ hoPullback.fst ((endMap A 1).app m) ((baseMap A e).app m)) (pointPathMarks σ)
    (pointPathPins σ)
    (Fin.forall_fin_two.2 ⟨(Category.assoc _ _ _).trans
        ((congrArg (fun t => σ ≫ hoPullback.fst _ _ ≫ t) (vertexApp_eq_endMap 0)).trans
          ((congrArg (σ ≫ ·) (hoPullback.condition₀ _ _)).trans (Category.assoc _ _ _).symm)),
      (Category.assoc _ _ _).trans
        ((congrArg (fun t => σ ≫ hoPullback.fst _ _ ≫ t) (vertexApp_eq_endMap 1)).trans
          (pointPathPins_one_ev σ 0).symm)⟩)
    (Fin.forall_fin_two.2 ⟨(congrArg (_ ≫ ·) markDegeneracy_zero).trans
        ((Category.comp_id _).trans (((congrArg (σ ≫ ·)
          (SSet.comp_const (hoPullback.snd _ _) (baseVertex A e m))).trans
            (SSet.comp_const _ _)).symm.trans
          ((congrArg (σ ≫ ·) (hoPullback.condition₁ _ _)).trans (Category.assoc _ _ _).symm))),
      (congrArg (_ ≫ ·) markDegeneracy_zero).trans
        ((Category.comp_id _).trans (pointPathPins_one_ev σ 1).symm)⟩)

/-- **The ends of an edge of the point fibre are the pinned edges of its ends.** -/
theorem imageAt_pointPathPin (i : Fin 2) :
    imageAt (pinnedMap (pathsEv ((A.obj m).cells 1) i)) (pointPathPin σ) =
      pointEdge (SSet.yonedaEquiv (intervalVertex i ≫ σ)) := by
  let z := SSet.yonedaEquiv (intervalVertex i ≫ σ)
  have hz : (SSet.const z : Δ[0] ⟶ (pointFibre A e).obj m) = intervalVertex i ≫ σ :=
    (eq_const_yonedaEquiv _).symm
  have hv := fun v : Fin 2 => levelMap_ends (pointEdge z)
  refine imageAt_pathPin _ _ _ _ _ i ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [SSet.const_comp]
    refine (congrArg SSet.const (mapPoint_pinnedι_pointEdge z)).trans
      ((SSet.const_comp _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) hz).trans (Category.assoc _ _ _)
  · rw [← vertexApp_marksApp, ← Category.assoc, SSet.const_comp]
    refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _) ((hv 0).1.trans
      (startOf_pointEdge z))).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
    exact (markOf_startPin z).trans ((congrArg SSet.yonedaEquiv
      (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _)).symm
  · rw [← vertexApp_marksApp, ← Category.assoc, SSet.const_comp]
    refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _) ((hv 1).2.trans
      (endOf_pointEdge z))).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
    refine (markOf_pinPoint _).trans (Eq.symm ?_)
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _)
  · rw [← vertexApp_pinsApp, ← Category.assoc, SSet.const_comp]
    refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _) ((hv 0).1.trans
      (startOf_pointEdge z))).trans ?_
    refine (congrArg (· ≫ _) ((SSet.const_comp z _).symm.trans (congrArg (· ≫ _) hz))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg ((intervalVertex i ≫ σ) ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_path _ _ _ rfl
      (const_comp_vertexLeg (baseVertex A e m)))).trans ?_)
    refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((ihom Δ[1]).map_comp _ _).symm).trans ?_)
    exact (congrArg (fun t => hoPullback.path ((endMap A 1).app m) ((baseMap A e).app m) ≫
      (ihom Δ[1]).map t) (vertexLeg_π_zero _ _)).trans
        ((congrArg (_ ≫ ·) ((ihom Δ[1]).map_id _)).trans (Category.comp_id _))
  · rw [← vertexApp_pinsApp, ← Category.assoc, SSet.const_comp]
    refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _) ((hv 1).2.trans
      (endOf_pointEdge z))).trans ((const_pinPoint_pinsApp _).trans ?_)
    refine (congrArg (· ≫ pathSpace.const _) ((SSet.const_comp z _).symm.trans
      (congrArg (· ≫ _) hz))).trans ?_
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end PointFibre

section Repointed

variable {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace (n + 1)} {j : J} {a b : ℕ}
  (s : Δ[1] ⟶ ((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌)))

/-- The new object at a vertex along an edge. -/
abbrev repointedObjectMap (v : Fin (a + 1)) :
    ((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌)) ⟶ Q.obj j :=
  hoPullback.snd
    (vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
    ((vertexPower.obj (op ⦋a⦌)).map
      (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))) ≫
    vertexPower.π (op ⦋a⦌) (Q.obj j) v

/-- The mark of a new object, as a map. -/
abbrev objectMarkMap (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J) :
    Q.obj j ⟶ (((A.obj j).cells 1) _⦋0⦌) _⦋0⦌ :=
  g.app j ≫ (A.obj j).map (simplexIndexIso n ⦋0⦌).hom.op

/-- The pins at a vertex, as a map. -/
abbrev repointedPinsMap (v : Fin (a + 1)) :
    ((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌)) ⟶
      pathSpace ((((A.obj j).cells 1) _⦋0⦌) _⦋b⦌) :=
  hoPullback.path
    (vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
    ((vertexPower.obj (op ⦋a⦌)).map
      (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))) ≫
    (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v ≫ zeroRowMap j ⦋a⦌ ⦋b⦌)

/-- The vertices of the cells are the starts of the pins. -/
theorem repointedPinsMap_ev_zero (v : Fin (a + 1)) :
    ((repointedι A g).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌)) ≫
      vertexApp ((A.obj j).cells 1) (op ⦋a⦌) (op ⦋b⦌) v =
      repointedPinsMap (g := g) v ≫ pathSpace.ev _ 0 := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (hoPullback.path _ _ ≫ ·) (pathSpace.map_ev _ _).symm)
  refine Eq.trans ?_ (hoPullback.condition₀_assoc _ _ _)
  refine (congrArg (· ≫ _) (repointedι_app_app A g j _)).trans
    ((Category.assoc _ _ _).trans (congrArg (hoPullback.fst _ _ ≫ ·) ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ zeroRowMap j ⦋a⦌ ⦋b⦌) (vertexPower.lift_π _ _).symm)
  refine ((A.obj j).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj j).map_comp _ _))
  exact congrArg (fun t => (A.obj j).map (Quiver.Hom.op t))
    (zeroRowHom_comp_vertex ⦋a⦌ ⦋b⦌ v).symm

/-- The degenerate marks are the ends of the pins. -/
theorem repointedPinsMap_ev_one (v : Fin (a + 1)) :
    (repointedObjectMap (g := g) v ≫ objectMarkMap g j) ≫ markDegeneracy ((A.obj j).cells 1) b =
      repointedPinsMap (g := g) v ≫ pathSpace.ev _ 1 := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (hoPullback.path _ _ ≫ ·) (pathSpace.map_ev _ _).symm)
  refine Eq.trans ?_ (hoPullback.condition₁_assoc _ _ _)
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (hoPullback.snd _ _ ≫ ·) ?_))
  refine Eq.trans ?_ ((congrArg (· ≫ zeroRowMap j ⦋a⦌ ⦋b⦌)
    (vertexPower.map_π _ _).symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (vertexPower.π (op ⦋a⦌) (Q.obj j) v ≫ ·) ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (g.app j ≫ ·) ?_
  refine ((A.obj j).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj j).map_comp _ _))
  refine congrArg (fun t => (A.obj j).map (Quiver.Hom.op t)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _

/-- An edge of a change of objects as a pinned cell of paths. -/
def repointedPathPin :
    ((pinned (FFT.powerSpace Δ[1] ((A.obj j).cells 1)) _⦋a⦌) _⦋b⦌) _⦋0⦌ :=
  pathPin (s ≫ ((repointedι A g).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌)))
    (fun v => s ≫ repointedObjectMap v ≫ objectMarkMap g j) (fun v => s ≫ repointedPinsMap v)
    (fun v => (Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) (repointedPinsMap_ev_zero v)).trans (Category.assoc _ _ _).symm))
    (fun v => (Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) (repointedPinsMap_ev_one v)).trans (Category.assoc _ _ _).symm))

/-- The mark of a vertex of the pinned cell of a change of objects. -/
theorem const_repointedPin_marks
    (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    (SSet.const (repointedPin z) : Δ[0] ⟶ _) ≫ marksApp (op ⦋a⦌) (op ⦋b⦌) ≫
        vertexPower.π (op ⦋a⦌) _ v =
      (SSet.const (X := Δ[0]) (objectMark g j (repointedObject z v)) :
        Δ[0] ⟶ (discreteSpace (levelPoint ((A.obj j).cells 1) 0)).obj (op ⦋b⦌)) :=
  (congrArg (· ≫ _) (eq_const_yonedaEquiv _).symm).trans
    ((hoPullback.mk_snd_assoc _ _ _ _ _ _).trans (vertexPower.lift_π _ _))

/-- The pins of the pinned cell of a change of objects. -/
theorem const_repointedPin_pins
    (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    (SSet.const (repointedPin z) : Δ[0] ⟶ _) ≫ pinsApp (op ⦋a⦌) (op ⦋b⦌) ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) =
      (SSet.const z : Δ[0] ⟶ ((repointed A g).obj j).obj _) ≫ repointedPinsMap v := by
  refine (congrArg (· ≫ _) (eq_const_yonedaEquiv _).symm).trans
    ((hoPullback.mk_path_assoc _ _ _ _ _ _).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg
    ((SSet.const z : Δ[0] ⟶ ((repointed A g).obj j).obj _) ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (hoPullback.path _ _ ≫ ·) ?_)
  exact ((ihom Δ[1]).map_comp _ _).symm.trans
    (congrArg (ihom Δ[1]).map (vertexPower.map_π _ _))

/-- The cell of the pinned cell of a change of objects. -/
theorem const_repointedPin_cell
    (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    (SSet.const (repointedPin z) : Δ[0] ⟶ _) ≫
        ((pinnedι ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌) =
      (SSet.const z : Δ[0] ⟶ ((repointed A g).obj j).obj _) ≫
        ((repointedι A g).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌)) := by
  refine (congrArg (· ≫ _) (eq_const_yonedaEquiv _).symm).trans
    ((hoPullback.mk_fst _ _ _ _ _).trans ?_)
  exact (SSet.const_comp z _).symm

/-- The mark of a vertex is the image under the composite. -/
theorem objectMark_repointedObject
    (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    objectMark g j (repointedObject z v) =
      (repointedObjectMap v ≫ objectMarkMap g j).app (op ⦋0⦌) z :=
  rfl

/-- **The ends of an edge of a change of objects are the pinned cells of its ends.** -/
theorem imageAt_repointedPathPin (i : Fin 2) :
    imageAt (pinnedMap (pathsEv ((A.obj j).cells 1) i)) (repointedPathPin s) =
      repointedPin (SSet.yonedaEquiv (intervalVertex i ≫ s)) := by
  have hz : (SSet.const (SSet.yonedaEquiv (intervalVertex i ≫ s)) :
      Δ[0] ⟶ ((repointed A g).obj j).obj _) = intervalVertex i ≫ s :=
    (eq_const_yonedaEquiv _).symm
  refine imageAt_pathPin _ _ _ _ _ i
    ((const_repointedPin_cell _).trans ((congrArg (· ≫ _) hz).trans (Category.assoc _ _ _)))
    (fun v => (const_repointedPin_marks _ v).trans (congrArg SSet.const ?_))
    (fun v => (const_repointedPin_pins _ v).trans
      ((congrArg (· ≫ _) hz).trans (Category.assoc _ _ _)))
  exact (objectMark_repointedObject _ v).trans ((SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (Category.assoc (intervalVertex i) s
      (repointedObjectMap v ≫ objectMarkMap g j))))

end Repointed

end BraidedDualizability.FramedPart

end

import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Assembly.Proofs.Induction
import Canon.TangleGeneral.Labels.Proofs.LabelTheories.Opens
import Canon.TangleGeneral.Targets.Proofs.Truncation
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandProduct
import Canon.TangleGeneral.Values.Proofs.Hemispheres.ProductPoint

/-!
# Theories on products, read one dimension down

Pointed theories on tangles with labels over a space, with planes included in one dimension more,
restrict along products with the interval of the framed point to pointed theories on the tangles
with the labels below, in the truncation of the target.  This is natural in the pieces of the space.
It is a weak equivalence on contractible pieces when evaluation at the origin is one in both
dimensions, and so, by descent, on the whole space.

## Main definitions

* `TangleGeneral.Values.productPlane`, `productPaths`: planes and their paths, included.
* `TangleGeneral.Values.productPiece`: the product over a piece.
* `TangleGeneral.Values.productReading`: the restriction of theories.

## Main results

* `TangleGeneral.Values.productReading_evPiece`: it keeps the values at labelled points.
* `TangleGeneral.Values.isWeakEquivalence_productReading_top`: the whole space.
-/

open CategoryTheory Simplicial Opposite TopologicalSpace HigherCat HigherBord HigherTangle
open TangleGeneral.Slices TangleGeneral.Labels TangleGeneral.Local

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

variable {e n : ℕ} {X : Type} [TopologicalSpace X]
  (π : C(X, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))))

/-- The planes of the labels, included in one dimension more. -/
abbrev productPlane :
    C(X, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + (n + 1))))) :=
  (includePlane (inclTime 0 (e + n))).comp π

/-- Paths of planes, included. -/
def productPaths : C(PathSpace π, PathSpace (productPlane π)) where
  toFun z :=
    ⟨(z.1.1, (includePlane (inclTime 0 (e + n))).comp z.1.2), congrArg (includePlane _) z.2⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((ContinuousMap.continuous_postcomp _).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- Products with the labels included. -/
abbrev productPathsMap : forgetTime e n ⋙ Labelled (pathStart π) ⟶
    Labelled (pathStart (productPlane π)) :=
  productLabelled (productPaths π) fun _ => rfl

/-- **Products over a piece of the space.** -/
def productPiece (U : Opens X) :
    forgetTime e n ⋙ (openSub π U).toDiagram ⟶ (openSub (productPlane π) U).toDiagram :=
  Sub.lift (Functor.whiskerLeft (forgetTime e n) (openSub π U).ι ≫ productPathsMap π) _
    fun {_ _} σ _ => σ.2 _

/-- Over a piece products of empty tangles are empty. -/
theorem emptyIn_productPiece (U : Opens X) :
    Functor.whiskerLeft (forgetTime e n) (emptyIn π U) ≫ productPiece π U =
      timeIntervals e n ≫ emptyIn (productPlane π) U :=
  (cancel_mono (openSub (productPlane π) U).ι).1
    (emptyLabelled_productLabelled (productPaths π) fun _ => rfl)

/-- Products are natural in the piece. -/
theorem homOfLE_productPiece {U V : Opens X} (h : U ≤ V) :
    extendHom (Sub.homOfLE (openSub_mono π h)) ≫ productPiece π V =
      productPiece π U ≫ Sub.homOfLE (openSub_mono (productPlane π) h) :=
  (cancel_mono (openSub (productPlane π) V).ι).1 rfl

variable (C : NUpleSimplicialSpace.{0} (e + n + 1)) (x : C.Obj)

/-- **Theories on products, read one dimension down.** -/
def productReading : labelTheories (productPlane π) C x ⟶
    labelTheories π ((NUpleSimplicialSpace.truncation (e + n) 1).obj C) (truncationBase C x) where
  app U := pointedMapSpace.map (timeIntervals e n) (productPiece π U.unop)
      (emptyIn_productPiece π U.unop) C x ≫ pointedTranspose C (emptyIn π U.unop) x
  naturality U V h := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pointedTranspose_map (C := C) (emptyIn π U.unop)
      (i := emptyIn π V.unop) (𝟙 _) (Sub.homOfLE (openSub_mono π (leOfHom h.unop)))
      ((emptyIn_homOfLE π (leOfHom h.unop)).trans (Category.id_comp _).symm) x))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ pointedTranspose C (emptyIn π V.unop) x) ?_
    refine (pointedMapSpace.map_comp (𝟙 (IntN (e + (n + 1))))
      (Sub.homOfLE (openSub_mono (productPlane π) (leOfHom h.unop)))
      ((emptyIn_homOfLE (productPlane π) (leOfHom h.unop)).trans (Category.id_comp _).symm)
      (timeIntervals e n) (productPiece π V.unop) (emptyIn_productPiece π V.unop) C x).trans
        (Eq.trans ?_ (pointedMapSpace.map_comp ..).symm)
    exact pointedMapSpace_map_congr C x rfl (homOfLE_productPiece π (leOfHom h.unop)).symm

/-- **The reading keeps the values at labelled points.** -/
theorem productReading_evPiece (U : Opens X) (z : PathSpace π)
    (hz : pathStart π z = basePoint 0 e n) (hU : z.1.1 ∈ U) :
    (productReading π C x).app (op U) ≫ evPiece π _ (truncationBase C x) U z hz hU =
      evPiece (productPlane π) C x U (productPaths π z)
          (movedLabel_eq_basePoint (a := pathStart π) (a' := pathStart (productPlane π))
            (productPaths π) (fun _ => rfl) hz) hU ≫
        kEndTruncation C (Nat.le_add_right e n) x := by
  have hp : extendHom (pieceDesc π U z hz hU) ≫ productPiece π U =
      (cellForget (Nat.le_add_right e n)).hom ≫ pieceDesc (productPlane π) U (productPaths π z)
        (movedLabel_eq_basePoint (a := pathStart π) (a' := pathStart (productPlane π))
          (productPaths π) (fun _ => rfl) hz) hU :=
    (cancel_mono (openSub (productPlane π) U).ι).1
      (extendHom_labelledPointMap_productLabelled (productPaths π) (fun _ => rfl) hz)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (pointedTranspose_map (C := C) (emptyIn π U) (i := representableBoundaryι (cellIndex (e + n) e))
      (representableBoundaryι (cellIndex (e + n) e) ≫
        representable.desc (Tang.pointIntervals e n)) (pieceDesc π U z hz hU)
      ((cancel_mono (openSub π U).ι).1 (cellBoundary_labelledPointMap z hz)) x).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ pointedTranspose C (representableBoundaryι (cellIndex (e + n) e)) x) ?_
  refine (pointedMapSpace.map_comp ..).trans (Eq.trans ?_ (pointedMapSpace.map_comp ..).symm)
  exact pointedMapSpace_map_congr C x extendHom_pointIntervals_timeIntervals hp

variable {C}

/-- Without labels all tangles are empty. -/
theorem isIso_emptyIn_bot : IsIso (emptyIn π ⊥) :=
  Sub.isIso_lift (emptyLabelled (pathStart π)) (openSub π ⊥) (fun _ q => q.2.elim)
    (fun {d l} _ _ h => congrArg (fun σ : LabelledSimplex (pathStart π)
      (fun i => (d.unop i).len) l.unop.len => σ.I) h)
    fun {d l} σ hσ => ⟨(σ : LabelledSimplex (pathStart π) (fun i => (d.unop i).len) l.unop.len).I,
      (LabelledSimplex.eq_empty _ (Set.eq_empty_of_forall_notMem fun y hy =>
        hσ ⟨(euclid 0 (e + n) (y.1, y.2.1), y.2.2), euclid_mem_fibre hy⟩)).symm⟩

/-- **Without labels the reading is a weak equivalence.** -/
theorem isWeakEquivalence_productReading_bot (hC : ∀ d, SSet.KanComplex (C.obj d)) :
    IsWeakEquivalence ((productReading π C x).app (op ⊥)) := by
  have hP : ∀ K, IsWeakEquivalence ((productPiece π ⊥).app K) := fun K => by
    have := isIso_emptyIn_bot π
    have := isIso_emptyIn_bot (productPlane π)
    refine IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_of_isIso ((Functor.whiskerLeft (forgetTime e n) (emptyIn π ⊥)).app K)) ?_
    rw [← NatTrans.comp_app, emptyIn_productPiece, NatTrans.comp_app]
    exact (isWeakEquivalence_timeIntervals K).comp (isWeakEquivalence_of_isIso _)
  exact IsWeakEquivalence.comp (isWeakEquivalence_pointedMap _ _ _ hC
    (Bridge.isWeakEquivalence_precomp isWeakEquivalence_timeIntervals hC)
    (Bridge.isWeakEquivalence_precomp hP hC) x) (isWeakEquivalence_pointedTranspose _ hC x)

variable (hC : IsTangleTarget e C) (hsmall : EvOriginEquivalence e n)
  (hbig : EvOriginEquivalence e (n + 1))

include hC hsmall hbig in
/-- **On a contractible piece the reading is a weak equivalence.** -/
theorem isWeakEquivalence_productReading_of_contractible (U : Opens X) [ContractibleSpace U]
    (z : PathSpace π) (hz : pathStart π z = basePoint 0 e n) (hU : z.1.1 ∈ U) :
    IsWeakEquivalence ((productReading π C x).app (op U)) := by
  have hT := IsTangleTarget.truncation (k := e) (m := e + n) hC
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_evPiece_of_contractible π
    (truncationBase C x) (fun d => hT.kanComplex d.unop) (hsmall _ hT _) U z hz hU) ?_
  rw [productReading_evPiece]
  exact (isWeakEquivalence_evPiece_of_contractible (productPlane π) x
    (fun d => hC.kanComplex d.unop) (hbig C hC x) U _ _ hU).comp
      (isWeakEquivalence_kEndTruncation _ (fun d => hC.kanComplex d.unop) x)

include hC hsmall hbig in
/-- **On a space with a cover by contractible pieces the reading is a weak equivalence.** -/
theorem isWeakEquivalence_productReading_top [LindelofSpace X] {ι : Type*} [Nonempty ι]
    (W : ι → Opens X) (hcover : ∀ p, ∃ i, p ∈ W i) (hinter : ∀ i j, ∃ k, W i ⊓ W j = W k)
    (hW : ∀ i, W i = ⊥ ∨ (ContractibleSpace (W i) ∧
      ∃ z : PathSpace π, pathStart π z = basePoint 0 e n ∧ z.1.1 ∈ W i)) :
    IsWeakEquivalence ((productReading π C x).app (op ⊤)) := by
  have hT := IsTangleTarget.truncation (k := e) (m := e + n) hC
  refine isWeakEquivalence_app_top_of_cover _
    (isExcisive_labelTheories_opens (productPlane π) (fun d => hC.kanComplex d.unop)
      hC.isNFoldSegal.1 x)
    (isExcisive_labelTheories_opens π (fun d => hT.kanComplex d.unop) hT.isNFoldSegal.1
      (truncationBase C x))
    hcover hinter fun i => ?_
  rcases hW i with h | ⟨_, z, hz, hU⟩
  · rw [h]
    exact isWeakEquivalence_productReading_bot π x fun d => hC.kanComplex d.unop
  · exact isWeakEquivalence_productReading_of_contractible π x hC hsmall hbig (W i) z hz hU

end TangleGeneral.Values

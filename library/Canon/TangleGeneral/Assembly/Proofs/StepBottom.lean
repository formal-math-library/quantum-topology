import Canon.TangleGeneral.Assembly.Proofs.RegularOrigin
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.MarkedSlices
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Models.Forget
import Canon.TangleGeneral.Higher.Proofs.Models.Regular

/-!
# Theories on the bottom of the filtration over an object

The bottom of the filtration is the marked tangles over those without critical points of the
last time, and marks form a contractible space.  So giving every point a constant mark changes no
theories constant at an object on the empty tangles, and these are theories on sliced tangles in
the truncation, compatibly with their values at the framed point.

## Main definitions

* `TangleGeneral.Higher.regularToBottom v`: the tangles without critical points with a mark `v`.
* `TangleGeneral.Higher.bottomLabelled`: theories on the bottom as theories on labelled tangles.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_bottomLabelled`
* `TangleGeneral.Higher.bottomLabelled_toCell`: they keep the value at the framed point.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap ofTang toTang)
open TangleGeneral.Slices (labelPlane regularSub containsBase_regularSub)
open TangleGeneral.DimensionOne (constFibre constFibreMap)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Higher

/-- The inner products form a contractible space. -/
instance contractibleSpace_innerProduct (m : ℕ) : ContractibleSpace (InnerProduct m) :=
  Convex.contractibleSpace (s := Set.ofPred fun G : Matrix (Fin m) (Fin m) ℝ ↦ G.PosDef)
    (fun G hG H hH a b ha hb hab ↦ by
      obtain rfl | ha := ha.eq_or_lt
      · simpa [show b = 1 by linarith] using hH
      · exact (hG.smul ha).add_posSemidef (hH.posSemidef.smul hb))
    ⟨1, Matrix.PosDef.one⟩

/-- Forgetting values in a contractible space over a subdiagram of the framed tangles is a weak
equivalence on each level. -/
theorem isWeakEquivalence_forgetMarksOn {k m : ℕ} {V : Type} [TopologicalSpace V]
    [ContractibleSpace V] (T : Sub (Tang 0 k m))
    {f : (Sub.preimage (forgetMarks k m V) T).toDiagram ⟶ T.toDiagram}
    (hf : f ≫ T.ι = (Sub.preimage (forgetMarks k m V) T).ι ≫ forgetMarks k m V)
    (K : (Fin (k + m) → SimplexCategory)ᵒᵖ) : HigherCat.IsWeakEquivalence (f.app K) := by
  let S := Sub.preimage (toTang 0 k m) T
  let j : S.toDiagram ⟶ T.toDiagram := Sub.lift (S.ι ≫ toTang 0 k m) _ fun z ↦ z.2
  let j' : T.toDiagram ⟶ S.toDiagram :=
    Sub.lift (T.ι ≫ ofTang 0 k m) S fun z ↦ by
      show T.Mem (((T.ι ≫ ofTang 0 k m ≫ toTang 0 k m).app _).app _ z)
      rw [show ofTang 0 k m ≫ toTang 0 k m = 𝟙 _ from (Labels.tangIso 0 k m).inv_hom_id]
      exact z.2
  have hj : j ≫ T.ι = S.ι ≫ toTang 0 k m := rfl
  have hj' : j' ≫ S.ι = T.ι ≫ ofTang 0 k m := rfl
  have : IsIso j := ⟨j', (cancel_mono S.ι).1 (by
      rw [Category.assoc, hj', ← Category.assoc, hj, Category.assoc,
        show toTang 0 k m ≫ ofTang 0 k m = 𝟙 _ from (Labels.tangIso 0 k m).hom_inv_id,
        Category.comp_id, Category.id_comp]),
    (cancel_mono T.ι).1 (by
      rw [Category.assoc, hj, ← Category.assoc, hj', Category.assoc,
        show ofTang 0 k m ≫ toTang 0 k m = 𝟙 _ from (Labels.tangIso 0 k m).inv_hom_id,
        Category.comp_id, Category.id_comp])⟩
  have he : f = forgetValueOn S ≫ j := (cancel_mono T.ι).1 (hf.trans rfl)
  rw [he, NatTrans.comp_app]
  exact (isWeakEquivalence_forgetValueOn S K).comp (HigherCat.isWeakEquivalence_of_isIso _)

variable {k n : ℕ} (v : Mark k n)

/-- The tangles without critical points, with one mark at every point. -/
def regularToBottom : (regularSub 0 k n).toDiagram ⟶ (markedPart k n 0).toDiagram :=
  Sub.lift ((regularSub 0 k n).ι ≫ constMark k (n + 1) v) (markedPart k n 0) fun z ↦ by
    rw [markedPart, markedSub_filtrationCondition_zero_baseMap]
    show (regularSub 0 k n).Mem
      ((((regularSub 0 k n).ι ≫ constMark k (n + 1) v ≫ forgetMarks k (n + 1) (Mark k n)).app
        _).app _ z)
    rw [constMark_forgetMarks]
    exact z.2

/-- It is the constant mark. -/
theorem regularToBottom_ι :
    regularToBottom v ≫ (markedPart k n 0).ι = (regularSub 0 k n).ι ≫ constMark k (n + 1) v :=
  rfl

/-- Forgetting the mark gives the tangle back. -/
theorem regularToBottom_forget :
    regularToBottom v ≫ (markedPart k n 0).ι ≫ forgetMarks k (n + 1) (Mark k n) =
      (regularSub 0 k n).ι := by
  rw [← Category.assoc, regularToBottom_ι, Category.assoc, constMark_forgetMarks,
    Category.comp_id]

/-- **A constant mark** is levelwise a weak equivalence onto the bottom. -/
theorem isWeakEquivalence_regularToBottom_app
    (K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((regularToBottom v).app K) := by
  let back : (markedPart k n 0).toDiagram ⟶ (regularSub 0 k n).toDiagram :=
    Sub.lift ((markedPart k n 0).ι ≫ forgetMarks k (n + 1) (Mark k n)) _ fun z ↦ by
      show (Sub.preimage (forgetMarks k (n + 1) (Mark k n)) (regularSub 0 k n)).Mem z.1
      rw [← markedSub_filtrationCondition_zero_baseMap]
      exact z.2
  have h : ∀ P : Sub (markedTangles (baseMap 0 k (n + 1)) (Mark k n)),
      P = Sub.preimage (forgetMarks k (n + 1) (Mark k n)) (regularSub 0 k n) →
      ∀ f : P.toDiagram ⟶ (regularSub 0 k n).toDiagram,
        f ≫ (regularSub 0 k n).ι = P.ι ≫ forgetMarks k (n + 1) (Mark k n) →
          HigherCat.IsWeakEquivalence (f.app K) := by
    rintro P rfl f hf
    exact isWeakEquivalence_forgetMarksOn (regularSub 0 k n) hf K
  refine (h _ markedSub_filtrationCondition_zero_baseMap back (Sub.lift_ι _ _ _)).of_comp_right ?_
  rw [← NatTrans.comp_app, show regularToBottom v ≫ back = 𝟙 _ from
    (cancel_mono (regularSub 0 k n).ι).1 (by
      rw [Category.assoc, Sub.lift_ι, Category.id_comp, regularToBottom_forget]),
    NatTrans.id_app]
  exact HigherCat.isWeakEquivalence_id _

/-- The empty tangles of the attached point are those without critical points with the mark. -/
theorem lift_regularToBottom :
    (containsBase_regularSub (r := 0) (e := k) (n := n)).lift ≫ regularToBottom v =
      pushout.inl _ _ ≫ regularAttachedPoint k n v := by
  rw [← cancel_mono (markedPart k n 0).ι, regularAttachedPoint, pushout.inl_desc, Category.assoc,
    regularToBottom_ι]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Sub.lift_ι _ _ _))

/-- The framed point of the attached point is that without critical points with the mark. -/
theorem pointDesc_regularToBottom :
    Pointed.pointDesc (Slices.isRegular_point (r := 0) (e := k) (n := n)) ≫ regularToBottom v =
      pushout.inr _ _ ≫ regularAttachedPoint k n v := by
  rw [← cancel_mono (markedPart k n 0).ι, regularAttachedPoint, pushout.inr_desc, Category.assoc,
    regularToBottom_ι, ← Category.assoc, Pointed.pointDesc_ι]
  rfl

/-- The empty tangles of the attached point include into the bottom. -/
theorem mono_inl_regularAttachedPoint :
    Mono (pushout.inl _ _ ≫ regularAttachedPoint k n v) := by
  have hι : Mono ((containsBase_regularSub (r := 0) (e := k) (n := n)).lift ≫
      (regularSub 0 k n).ι) := by
    rw [Sub.lift_ι]
    infer_instance
  have := mono_of_mono (containsBase_regularSub (r := 0) (e := k) (n := n)).lift
    (regularSub 0 k n).ι
  have := mono_of_mono_fac (regularToBottom_forget v)
  rw [← lift_regularToBottom]
  infer_instance

variable (C : Local.Diagram (k + n + 1)) (x : NUpleSimplicialSpace.Obj C)

/-- **Theories on the bottom over an object** as theories on labelled tangles in the
truncation. -/
def bottomLabelled :
    constFibre (C := C) (pushout.inl _ _ ≫ regularAttachedPoint k n v) x ⟶
      Descent.theories (truncatedBase C x) (labelPlane 0 k n) :=
  constFibreMap (g := pushout.inl _ _ ≫ regularAttachedPoint k n v)
      (g' := (containsBase_regularSub (r := 0) (e := k) (n := n)).lift)
      (𝟙 _) (regularToBottom v)
      (by rw [Category.id_comp]; exact lift_regularToBottom v) x ≫
    regularLabelled 0 C x

/-- It is a weak equivalence. -/
theorem isWeakEquivalence_bottomLabelled (hS : IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (bottomLabelled v C x) := by
  have := mono_inl_regularAttachedPoint v
  have : Mono (containsBase_regularSub (r := 0) (e := k) (n := n)).lift :=
    mono_of_mono_fac (lift_regularToBottom v)
  exact (DimensionOne.isWeakEquivalence_constFibreMap hS hK _
    (isWeakEquivalence_regularToBottom_app v) x).comp
      (isWeakEquivalence_regularLabelled 0 C x hK)

/-- **The value at the framed point** of a theory on the bottom. -/
theorem bottomLabelled_toCell :
    bottomLabelled v C x ≫ regularToPoint C x ≫ regularToCell C x =
      constFibreMap (g := pushout.inl _ _ ≫ regularAttachedPoint k n v)
        (g' := representableBoundaryι (cellIndex (k + n + 1) k))
        (representableBoundaryι (cellIndex (k + (n + 1)) k) ≫
          representable.desc (Tang.pointIntervals k (n + 1)))
        (pushout.inr _ _ ≫ regularAttachedPoint k n v)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pushout.condition.symm).trans
          (Category.assoc _ _ _))) x := by
  rw [bottomLabelled, Category.assoc, regularLabelled_toCell]
  refine (cancel_mono (DimensionOne.constFibreι _ x)).1 ?_
  rw [Category.assoc, DimensionOne.constFibreMap_ι, DimensionOne.constFibreMap_ι_assoc,
    DimensionOne.constFibreMap_ι, ← Canon.mapSpace.precomp_comp, pointDesc_regularToBottom]

end TangleGeneral.Higher

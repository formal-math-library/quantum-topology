import Canon.TangleGeneral.Slices.Proofs.RegularTheories
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandProduct

/-!
# Empty tangles and labelled points under products

Products with the interval of the framed point take empty labelled tangles to empty ones, and the
point with a label over the base plane to the point with the moved label.

## Main results

* `TangleGeneral.Values.emptyLabelled_productLabelled`: empty tangles.
* `TangleGeneral.Values.extendHom_labelledPointMap_productLabelled`: labelled points.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Slices TangleGeneral.Labels

noncomputable section

namespace TangleGeneral.Values

variable {r e n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1)))))}
  (f : C(P, P')) (hf : ∀ z, a' (f z) = includePlane (inclTime r (e + n)) (a z))

/-- Products of empty tangles are empty. -/
theorem emptyLabelled_productLabelled :
    Functor.whiskerLeft (forgetTime e n) (emptyLabelled a) ≫ productLabelled f hf =
      timeIntervals e n ≫ emptyLabelled a' := by
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun I => ?_))
  exact LabelledSimplex.eq_empty (productLabelledSimplex f hf
    (K := fun i => (K.unop i).len)
    (LabelledSimplex.empty a (k := fun i => (K.unop i.castSucc).len) I) (pointTime _ _))
    (Set.eq_empty_of_forall_notMem fun x hx => hx.1.elim)

include hf in
/-- A label over the base plane moves to one over the base plane. -/
theorem movedLabel_eq_basePoint {p : P} (hp : a p = basePoint r e n) :
    a' (f p) = basePoint r e (n + 1) :=
  (hf p).trans ((congrArg _ hp).trans includePlane_basePoint)

/-- Products of points are points. -/
theorem timeProduct_point {K : Fin (e + n + 1) → ℕ} (hK : K (Fin.last (e + n)) = 0) (l : ℕ) :
    timeProduct (TangSimplex.point r e n (fun i => K i.castSucc) l).toPBordSimplex (pointTime _ l) =
      (TangSimplex.point r e (n + 1) K l).toPBordSimplex :=
  congrArg TangSimplex.toPBordSimplex (suspLabelledSimplex_point
    (a := ContinuousMap.const PUnit.{1} (basePoint r e n))
    (ContinuousMap.const (PUnit.{1} × unitInterval) (basePoint r e (n + 1)))
    (fun _ => includePlane_basePoint.symm) (fun _ => Submodule.range_starProjection _) hK
    (LabelledSimplex.point (ContinuousMap.const PUnit.{1} (basePoint r e n)) PUnit.unit rfl
      (fun i => K i.castSucc) l) rfl fun _ _ => rfl)

/-- **Products of labelled points are the points with the moved labels.** -/
theorem productLabelledSimplex_point {p : P} (hp : a p = basePoint r e n)
    {K : Fin (e + n + 1) → ℕ} (hK : K (Fin.last (e + n)) = 0) (l : ℕ) :
    productLabelledSimplex f hf (LabelledSimplex.point a p hp (fun i => K i.castSucc) l)
        (pointTime _ l) =
      LabelledSimplex.point a' (f p) (movedLabel_eq_basePoint f hf hp) K l :=
  LabelledSimplex.ext_label (timeProduct_point hK l) fun _ _ _ => rfl

/-- **Products take the point with a label to the point with the moved label.** -/
theorem extendHom_labelledPointMap_productLabelled {p : P} (hp : a p = basePoint r e n) :
    extendHom (labelledPointMap a p hp) ≫ productLabelled f hf =
      (cellForget (Nat.le_add_right e n)).hom ≫
        labelledPointMap a' (f p) (movedLabel_eq_basePoint f hf hp) := by
  rw [← cancel_epi (cellForget.{0} (Nat.le_add_right e n)).inv, Iso.inv_hom_id_assoc]
  refine representable_hom_ext (a := cellIndex (e + n + 1) e) ?_
  refine Eq.trans (congrArg
    (((productLabelled f hf).app (op (cellIndex (e + n + 1) e))).app (op ⦋0⦌))
    (desc_app_id (X := Labelled a) (a := cellIndex (e + n) e) (labelledPoint a p hp))) ?_
  exact (productLabelledSimplex_point f hf hp
    (K := fun i => (cellIndex (e + n + 1) e i).len) (by simp [cellIndex]) 0).trans
    (desc_app_id (X := Labelled a') (a := cellIndex (e + (n + 1)) e)
      (labelledPoint a' (f p) (movedLabel_eq_basePoint f hf hp))).symm

end TangleGeneral.Values

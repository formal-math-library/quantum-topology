import Canon.Lemmas.Bordism.Higher.FramedIntervalProduct
import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Pointed.Proofs.Restriction
import Canon.TangleGeneral.Slices.Proofs.ToRegular

/-!
# The empty tangles under products with the interval of the framed point

Products of empty labelled tangles with the interval of the framed point are the empty tangles on
the families of intervals with that interval added.

## Main definitions

* `TangleGeneral.Slices.timeIntervals e n`: intervals with the interval of the framed point.

## Main results

* `TangleGeneral.Slices.containsBase_regularSub`: empty tangles have no critical point.
* `TangleGeneral.Slices.emptyLabelled_toRegular`: products of empty tangles are empty.
* `TangleGeneral.Slices.isWeakEquivalence_timeIntervals`: a levelwise weak equivalence.
-/

open CategoryTheory Opposite HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l : ℕ}

/-- Adding intervals in a new direction commutes with pulling back. -/
theorem snocFamily_spatial {d m : ℕ} {K : Fin (d + 1) → ℕ}
    (I : ∀ i : Fin d, IntSimplex (K i.castSucc) l) (J : IntSimplex (K (Fin.last d)) l)
    (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i => (IntSimplex.snocFamily I J i).spatial f) =
      IntSimplex.snocFamily (fun i => (I i).spatial f) (J.spatial f) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

variable (e n) in
/-- Families of intervals with the interval of the framed point in the new direction. -/
def timeIntervals : forgetTime e n ⋙ IntN (e + n) ⟶ IntN (e + (n + 1)) where
  app K :=
    { app := fun L => TypeCat.ofHom fun I =>
        IntSimplex.snocFamily (d := e + n) (K := fun i => (K.unop i).len) I (pointTime _ _)
      naturality := fun L L' f => by
        refine ConcreteCategory.hom_ext _ _ fun I => ?_
        exact (snocFamily_spatial (K := fun i : Fin (e + n + 1) => (K.unop i).len) I
          (pointTime _ _) f.unop.toOrderHom).symm }
  naturality K K' g := by
    ext L I : 4
    exact (IntSimplex.snocFamily_reindex (K := fun i : Fin (e + n + 1) => (K.unop i).len)
      (K' := fun i => (K'.unop i).len) (-3) (-1) (by norm_num)
      (fun i => (g.unop i).toOrderHom) I).symm

/-- Adding the interval of the framed point is a levelwise weak equivalence. -/
theorem isWeakEquivalence_timeIntervals (K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((timeIntervals e n).app K) := by
  refine (IntN.isWeakEquivalence_toUnit _ K).of_comp_right ?_
  exact (CartesianMonoidalCategory.toUnit_unique
    ((timeIntervals e n).app K ≫ CartesianMonoidalCategory.toUnit _)
    (CartesianMonoidalCategory.toUnit _)).symm ▸ IntN.isWeakEquivalence_toUnit (e + n) _

/-- Empty tangles have no critical point of the last time. -/
theorem containsBase_regularSub :
    Pointed.ContainsBase (regularSub r e n) (Tang.empty r e (n + 1)) :=
  ⟨fun _ _ h => h.elim⟩

/-- Products of empty tangles are empty. -/
theorem emptyLabelled_toRegular :
    Functor.whiskerLeft (forgetTime e n) (Labels.emptyLabelled (labelPlane r e n)) ≫
        toRegular r e n =
      timeIntervals e n ≫ (containsBase_regularSub (r := r)).lift := by
  refine (cancel_mono (regularSub r e n).ι).1 ?_
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun I => ?_))
  refine (TangSimplex.eq_empty_of_M_eq_empty
    (suspLabelledSimplex (a := labelPlane r e n)
      (labelPath (inclTime r (e + n)) (basePoint r e (n + 1))) labelPath_start labelPath_end
      (K := fun i => (K.unop i).len)
      (Labels.LabelledSimplex.empty (labelPlane r e n) (k := fun i => (K.unop i.castSucc).len) I)
      (pointTime _ _)) ?_).trans rfl
  exact Set.eq_empty_of_forall_notMem fun x hx => hx.1.elim

end TangleGeneral.Slices

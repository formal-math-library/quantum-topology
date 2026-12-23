import Canon.TangleGeneral.Assembly.Proofs.Targets
import Canon.TangleGeneral.Pointed.Proofs.Origin
import Canon.TangleGeneral.Slices.Proofs.RegularBase
import Canon.TangleGeneral.Targets.Proofs.EndTruncation

/-!
# The framed point without critical points of the last time

The framed point has no critical point of the last time.  Products with the interval of the framed
point carry the point with the constant label to it, and the intervals of the point to those of
the framed point.

## Main results

* `TangleGeneral.Slices.isRegular_point`: the framed point is regular.
* `TangleGeneral.Slices.extendHom_labelledPointMap_toRegular`: it is the product of the point
  with the constant label.
* `TangleGeneral.Slices.extendHom_pointIntervals_timeIntervals`: the same for intervals.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {r e n : ℕ}

/-- The framed point has no critical point of the last time. -/
theorem isRegular_point :
    (regularSub r e n).Mem (Tang.point r e (n + 1)) := by
  have h := toRegular_pointLabelled (r := r) (e := e) (n := n)
    (op (cellIndex (e + n + 1) e)) (by simp [cellIndex]) (op ⦋0⦌)
  have hm := (((toRegular r e n).app (op (cellIndex (e + n + 1) e))).app (op ⦋0⦌)
    (pointLabelled (a := labelPlane r e n) (pointLabel r e n) rfl _ 0)).2
  exact Eq.mp (congrArg (fun x ↦ (regularSub r e n).Mem x) h) hm

/-- The map out of a representable that classifies a point takes this value at the identity. -/
theorem desc_app_id {N : ℕ} {a : Fin N → SimplexCategory} {X : NUpleSimplicialSpace.{0} N}
    (c : (X.obj (op a)) _⦋0⦌) :
    ((representable.desc c).app (op a)).app (op ⦋0⦌) (ULift.up (𝟙 a) : ULift.{0} (a ⟶ a)) =
      c := by
  change (X.obj (op a)).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((X.map (𝟙 a).op).app (op ⦋0⦌) c) = c
  rw [SimplexCategory.isTerminalZero.hom_ext ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) (𝟙 _)]
  simp

/-- A map out of a representable is determined by its value at the identity. -/
theorem representable_hom_ext {N : ℕ} {a : Fin N → SimplexCategory}
    {X : NUpleSimplicialSpace.{0} N} {φ ψ : representable.{0} a ⟶ X}
    (h : (φ.app (op a)).app (op ⦋0⦌) (ULift.up (𝟙 a) : ULift.{0} (a ⟶ a)) =
      (ψ.app (op a)).app (op ⦋0⦌) (ULift.up (𝟙 a) : ULift.{0} (a ⟶ a))) : φ = ψ := by
  refine NUpleDiscrete.hom_ext fun m f => ?_
  let f' : ULift.{0} (m.unop ⟶ a) := f
  have e : ∀ χ : representable.{0} a ⟶ X, (χ.app m).app (op ⦋0⦌) f =
      (X.map f'.down.op).app (op ⦋0⦌)
        ((χ.app (op a)).app (op ⦋0⦌) (ULift.up (𝟙 a) : ULift.{0} (a ⟶ a))) := fun χ =>
    (congrArg ((χ.app m).app (op ⦋0⦌)) (show f' = ULift.up (f'.down ≫ 𝟙 a) by simp)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (χ.naturality f'.down.op) (op ⦋0⦌))
        (ULift.up (𝟙 a) : ULift.{0} (a ⟶ a)))
  exact (e φ).trans ((congrArg _ h).trans (e ψ).symm)

variable {k : ℕ}

/-- Restriction along squares with equal sides is equal. -/
theorem pointedMapSpace_map_congr {N : ℕ} (D : NUpleSimplicialSpace.{0} N) (y : D.Obj)
    {A₀ A B₀ B : NUpleSimplicialSpace.{0} N} {j : A₀ ⟶ A} {i : B₀ ⟶ B} {f₀ g₀ : B₀ ⟶ A₀}
    {f g : B ⟶ A} (h₀ : f₀ = g₀) (h : f = g) {w : i ≫ f = f₀ ≫ j} {w' : i ≫ g = g₀ ≫ j} :
    pointedMapSpace.map f₀ f w D y = pointedMapSpace.map g₀ g w' D y := by
  subst h₀ h
  rfl

/-- The point with the constant label goes to the framed point. -/
theorem extendHom_labelledPointMap_toRegular :
    extendHom (Labels.labelledPointMap (labelPlane 0 k n) (pointLabel 0 k n) rfl) ≫
        toRegular 0 k n =
      (cellForget (Nat.le_add_right k n)).hom ≫
        Pointed.pointDesc (S := regularSub 0 k n) (n := n + 1)
          (isRegular_point (r := 0) (e := k) (n := n)) := by
  rw [← cancel_epi (cellForget.{0} (Nat.le_add_right k n)).inv, Iso.inv_hom_id_assoc]
  refine representable_hom_ext (a := cellIndex (k + n + 1) k) (Subtype.ext ?_)
  refine Eq.trans (congrArg Subtype.val (congrArg
    (((toRegular 0 k n).app (op (cellIndex (k + n + 1) k))).app (op ⦋0⦌)) ?_))
    ((toRegular_pointLabelled (r := 0) (e := k) (n := n)
    (op (cellIndex (k + n + 1) k)) (by simp [cellIndex]) (op ⦋0⦌)).trans
      (congrArg Subtype.val (desc_app_id (X := (regularSub 0 k n).toDiagram)
        (a := cellIndex (k + n + 1) k) ⟨Tang.point 0 k (n + 1), isRegular_point⟩)).symm)
  exact desc_app_id (X := Labels.Labelled (labelPlane 0 k n)) (a := cellIndex (k + n) k)
    (Labels.labelledPoint (labelPlane 0 k n) (pointLabel 0 k n) rfl)

/-- The boundary of the cell goes to the intervals of the framed point. -/
theorem extendHom_pointIntervals_timeIntervals :
    extendHom (representableBoundaryι (cellIndex (k + n) k) ≫
        representable.desc (Tang.pointIntervals k n)) ≫ timeIntervals k n =
      (boundaryForget (Nat.le_add_right k n)).hom ≫
        representableBoundaryι (cellIndex (k + n + 1) k) ≫
          representable.desc (Tang.pointIntervals k (n + 1)) := by
  have h : extendHom (representable.desc (Tang.pointIntervals k n)) ≫ timeIntervals k n =
      (cellForget (Nat.le_add_right k n)).hom ≫
        representable.desc (Tang.pointIntervals k (n + 1)) := by
    rw [← cancel_epi (cellForget.{0} (Nat.le_add_right k n)).inv, Iso.inv_hom_id_assoc]
    refine representable_hom_ext (a := cellIndex (k + n + 1) k) ?_
    refine Eq.trans (congrArg (((timeIntervals k n).app (op (cellIndex (k + n + 1) k))).app
      (op ⦋0⦌)) (desc_app_id (X := IntN (k + n)) (a := cellIndex (k + n) k)
        (Tang.pointIntervals k n))) ?_
    refine Eq.trans (funext fun i => ?_) (desc_app_id (X := IntN (k + (n + 1)))
      (a := cellIndex (k + (n + 1)) k) (Tang.pointIntervals k (n + 1))).symm
    refine Fin.lastCases (n := k + n) ?_ (fun i => ?_) i
    · refine Eq.trans (IntSimplex.snocFamily_last
        (K := fun i : Fin (k + n + 1) => (cellIndex (k + n + 1) k i).len) _ _) ?_
      have hz : ∀ (m : ℕ), m = 0 → pointTime m 0 = standardIntervals m 0 := by
        rintro _ rfl
        exact (standardIntervals_zero_eq 0).symm
      exact hz _ (by simp [cellIndex])
    · exact IntSimplex.snocFamily_castSucc
        (K := fun i : Fin (k + n + 1) => (cellIndex (k + n + 1) k i).len) _ _ i
  rw [← reassoc_of% (cellForget_comm (Nat.le_add_right k n)), ← h]
  rfl

end TangleGeneral.Slices

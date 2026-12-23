import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# Sliced tangles as tangles without critical points

The product of a sliced tangle with the interval of the framed point, framed by the paths of its
labels, has no critical point of the last time.  This gives the map from sliced tangles to the
tangles without critical points; it takes the point with the label of constant path to the framed
point.

## Main definitions

* `TangleGeneral.Slices.toRegular r e n`: the map.
* `TangleGeneral.Slices.pointLabelled`: the framed point with one label over the base plane.

## Main results

* `TangleGeneral.Slices.toRegular_pointLabelled`: it goes to the framed point.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l : ℕ}

/-- The path of a label starts at its plane, included with vanishing last time. -/
theorem labelPath_start (z : SlicedLabel r e n) :
    labelPath (inclTime r (e + n)) (basePoint r e (n + 1)) (z, 0) =
      includePlane (inclTime r (e + n)) (labelPlane r e n z) :=
  z.2.1

/-- The path of a label ends at the base plane. -/
theorem labelPath_end (z : SlicedLabel r e n) :
    (labelPath (inclTime r (e + n)) (basePoint r e (n + 1)) (z, 1)).toSubmodule =
      basePlane r e (n + 1) :=
  (congrArg RealGrassmannian.toSubmodule z.2.2).trans (Submodule.range_starProjection _)

/-- The product of a sliced tangle has no critical point of the last time. -/
theorem isRegular_suspLabelledSimplex {K : Fin (e + (n + 1)) → ℕ}
    (σ : Labels.LabelledSimplex (labelPlane r e n) (fun i => K i.castSucc) l)
    (J : IntSimplex (K (Fin.last (e + n))) l) :
    IsRegular (suspLabelledSimplex (labelPath (inclTime r (e + n)) (basePoint r e (n + 1)))
      labelPath_start labelPath_end σ J).toPBordSimplex :=
  fun _ hx => isSubmersiveOnAt_suspLabelledSimplex _ _ _ σ J hx

variable (r e n) in
/-- **Sliced tangles as tangles without critical points of the last time.** -/
def toRegular :
    forgetTime e n ⋙ Labels.Labelled (labelPlane r e n) ⟶ (regularSub r e n).toDiagram :=
  Local.Sub.lift
    (suspLabelled (labelPath (inclTime r (e + n)) (basePoint r e (n + 1))) labelPath_start
      labelPath_end)
    _ fun {d l'} σ _ hx =>
      isSubmersiveOnAt_timeSet_last (K := fun i => (d.unop i).len)
        (σ : Labels.LabelledSimplex (labelPlane r e n)
          (fun i => (d.unop i.castSucc).len) l'.unop.len).toPBordSimplex (pointTime _ _) hx

/-- The framed point with one label over the base plane at all of its points. -/
def pointLabelled {P : Type} [TopologicalSpace P]
    {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (z : P) (hz : a z = basePoint r e n) (k : Fin (e + n) → ℕ) (l : ℕ) :
    Labels.LabelledSimplex a k l where
  toPBordSimplex := (TangSimplex.point r e n k l).toPBordSimplex
  isSubmanifold s := ((TangSimplex.point r e n k l).framing s).isSubmanifold
  label := ContinuousMap.const _ z
  toSubmodule_label q := (congrArg RealGrassmannian.toSubmodule hz).trans
    (((TangSimplex.point r e n k l).framing q.1.2).map_zero ⟨q.1.1, q.2⟩)

/-- **The point with the label of constant path goes to the framed point**, at every index that
is zero in the last direction. -/
theorem toRegular_pointLabelled (K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ)
    (hK : (K.unop (Fin.last (e + n))).len = 0) (L : SimplexCategoryᵒᵖ) :
    (((toRegular r e n).app K).app L
        (pointLabelled (a := labelPlane r e n) (pointLabel r e n) rfl _ L.unop.len)).1 =
      TangSimplex.point r e (n + 1) _ L.unop.len :=
  suspLabelledSimplex_point (r := r) (e := e) (n := n) _ labelPath_start labelPath_end
    (K := fun i => (K.unop i).len) hK
    (pointLabelled (a := labelPlane r e n) (pointLabel r e n) rfl
      (fun i => (K.unop i.castSucc).len) L.unop.len)
    rfl fun _ _ => rfl

end TangleGeneral.Slices

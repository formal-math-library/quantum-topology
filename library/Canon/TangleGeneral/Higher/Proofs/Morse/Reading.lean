import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred
import Canon.TangleGeneral.Higher.Proofs.Slots.Reading

/-!
# The labels at marked points

The label of a marked tangle at a marked point on it, its path of planes to the base with the
mark, is continuous in the point and the parameter and does not change under pullbacks and
selections of intervals: it is a value at the marked points.

## Main definitions

* `TangleGeneral.Higher.pointLabelValue`: the label at marked points on the members.
* `TangleGeneral.Higher.PointMarking.PointValue.map`: the images of values.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- Values at marked points followed by a continuous map. -/
def PointMarking.PointValue.map {N : ℕ} {F : Local.Diagram N} {M : PointMarking F} {R R' : Type}
    [TopologicalSpace R] [TopologicalSpace R'] (v : M.PointValue R) (f : C(R, R')) :
    M.PointValue R' where
  value z := f.comp (v.value z)
  value_map g z y s h := congrArg f (v.value_map g z y s h)
  value_app := fun {_ _} g {_} z y s h ↦ congrArg f (v.value_app g z y s h)

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]

/-- **The label at marked points on the members.** -/
def pointLabelValue {π : C(X, Plane k (n + 1))} {M : PointMarking (markedTangles π V)}
    (hM : ∀ {K L} (z : ((markedTangles π V).obj K).obj L) y s, M.IsPoint z y s →
      ((0 : Fin 0 → ℝ), y, s) ∈ (LabelledSimplex.toPBordSimplex
        (z : LabelledSimplex _ _ _)).M) : M.PointValue (PathSpace (markProj π V)) where
  value {K L} z :=
    let σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len)
      L.unop.len := z
    σ.label.comp
      ⟨fun p ↦ ⟨(euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), p.1.1), p.1.2),
          euclid_mem_fibre (hM z _ _ p.2)⟩,
        ((((euclid 0 (k + (n + 1))).continuous.comp
          (continuous_const.prodMk (continuous_fst.comp continuous_subtype_val))).prodMk
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  value_map _ _ _ _ _ := rfl
  value_app := fun {_ _} _ {_} _ _ _ _ ↦ rfl

end TangleGeneral.Higher

end

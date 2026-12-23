import Canon.TangleGeneral.Slices.Proofs.Suspension
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Equator
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Glue
import Canon.TangleGeneral.Values.Proofs.Hemispheres.PoleFraming

/-!
# The band as the product of the equator with a time

A labelled tangle times the interval of the framed point is a tangle labelled by any labels lying
over the included planes.  For the labels of a sphere moved to the equator of the sphere of one
dimension more, with the paths included, this is a map into the tangles labelled in the band.

## Main definitions

* `TangleGeneral.Values.productLabelled`: the product, on labelled tangles.
* `TangleGeneral.Values.equatorPathLabel`: the labels of a sphere moved to the equator.
* `TangleGeneral.Values.bandProduct`: products with the equator's labels, in the band.

## Main results

* `TangleGeneral.Values.equatorPathLabel_mem_bandLabels`: they lie in the band.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Slices TangleGeneral.Labels

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

section Product

variable {r e n l : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1)))))}
  (f : C(P, P')) (hf : ∀ z, a' (f z) = includePlane (inclTime r (e + n)) (a z))

/-- **The product of a labelled simplex with intervals in a new last time**, with moved labels. -/
def productLabelledSimplex {K : Fin (e + n + 1) → ℕ}
    (σ : LabelledSimplex a (fun i => K i.castSucc) l) (J : IntSimplex (K (Fin.last (e + n))) l) :
    LabelledSimplex a' K l where
  toPBordSimplex := timeProduct σ.toPBordSimplex J
  isSubmanifold s v hv :=
    (exists_isLocalEquation_timeProduct σ J s v hv).imp fun _ hF => isLocalEquationAt_self_iff.2 hF
  label := f.comp (σ.label.comp (dropPoint σ J))
  toSubmodule_label q :=
    (congrArg RealGrassmannian.toSubmodule (hf _)).trans
      ((orthogonal_tangentSpace_timeProduct σ J q _).trans
        (StableFraming.gaussPlane_self _ _).symm)

/-- Products commute with selecting intervals. -/
theorem productLabelledSimplex_reindex {K K' : Fin (e + n + 1) → ℕ}
    (σ : LabelledSimplex a (fun i => K i.castSucc) l) (J : IntSimplex (K (Fin.last (e + n))) l)
    (g : ∀ i : Fin (e + n + 1), Fin (K' i + 1) →o Fin (K i + 1)) :
    LabelledSimplex.reindex (e := e) (n := n + 1) g (productLabelledSimplex f hf σ J) =
      productLabelledSimplex f hf (σ.reindex fun i => g i.castSucc)
        (J.reindex (g (Fin.last (e + n)))) :=
  LabelledSimplex.ext_label (timeProduct_reindex σ.toPBordSimplex J g) fun _ _ _ => rfl

/-- Products commute with maps of parameters. -/
theorem productLabelledSimplex_spatial {K : Fin (e + n + 1) → ℕ} {j : ℕ}
    (σ : LabelledSimplex a (fun i => K i.castSucc) l) (J : IntSimplex (K (Fin.last (e + n))) l)
    (g : Fin (j + 1) → Fin (l + 1)) :
    LabelledSimplex.spatial (e := e) (n := n + 1) g (productLabelledSimplex f hf σ J) =
      productLabelledSimplex f hf (σ.spatial g) (J.spatial g) :=
  LabelledSimplex.ext_label (timeProduct_spatial σ.toPBordSimplex J g) fun _ _ _ => rfl

/-- **Products of labelled tangles with the interval of the framed point**, with moved labels. -/
def productLabelled : forgetTime e n ⋙ Labelled a ⟶ Labelled a' where
  app K :=
    { app := fun L => TypeCat.ofHom fun σ =>
        productLabelledSimplex (K := fun i => (K.unop i).len) f hf σ (pointTime _ _)
      naturality := fun L L' g => by
        ext σ : 3
        exact (productLabelledSimplex_spatial (r := r) (e := e) (n := n) f hf _ (pointTime _ _)
          g.unop.toOrderHom).symm }
  naturality K K' g := by
    ext L σ : 4
    exact (productLabelledSimplex_reindex (r := r) (e := e) (n := n) f hf _ (pointTime _ _)
      fun i => (g.unop i).toOrderHom).symm

end Product

variable (c m : ℕ)

/-- **The labels of a sphere moved to the equator** of the sphere of one dimension more. -/
def equatorPathLabel : C(PathSpace (spherePlane c m), PathSpace (spherePlane c (m + 1))) where
  toFun z := ⟨(equatorPoint m z.1.1, (includePlane (inclTime 0 ((c + 1) + m))).comp z.1.2),
    (congrArg (includePlane _) z.2).trans (spherePlane_equatorPoint c m z.1.1).symm⟩
  continuous_toFun := (((equatorPoint m).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      ((ContinuousMap.continuous_postcomp _).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- They lie over the included planes. -/
theorem pathStart_equatorPathLabel (z : PathSpace (spherePlane c m)) :
    pathStart (spherePlane c (m + 1)) (equatorPathLabel c m z) =
      includePlane (inclTime 0 ((c + 1) + m)) (pathStart (spherePlane c m) z) :=
  rfl

/-- **The equator lies in the band.** -/
theorem equatorPathLabel_mem_bandLabels (z : PathSpace (spherePlane c m)) :
    equatorPathLabel c m z ∈ bandLabels c (m + 1) := by
  constructor <;> intro h <;>
  · have h₁ := congrArg (fun w => w (Fin.last (m + 1))) (h : _ = _)
    simp [equatorPathLabel, equatorPoint, equatorVector_last, southPole, northPole] at h₁

/-- Products with the labels moved to the equator, among the tangles labelled by the larger
sphere. -/
def equatorProduct : forgetTime (c + 1) m ⋙ Labelled (pathStart (spherePlane c m)) ⟶
    Labelled (pathStart (spherePlane c (m + 1))) :=
  productLabelled (equatorPathLabel c m) (pathStart_equatorPathLabel c m)

/-- **Products with the interval land in the band.** -/
def bandProduct : forgetTime (c + 1) m ⋙ Labelled (pathStart (spherePlane c m)) ⟶
    (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).toDiagram :=
  Local.Sub.lift (equatorProduct c m) _ fun _ _ => equatorPathLabel_mem_bandLabels c m _

end TangleGeneral.Values

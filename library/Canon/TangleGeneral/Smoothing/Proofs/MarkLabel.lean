import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Labels.Proofs.Framed
import Canon.TangleGeneral.Smoothing.Proofs.GoodPoint

/-!
# Marks as labels

A mark of a framed curve is a label in the covectors over the base plane, so the marked curves are
the tangles with such labels, and the condition of a subdiagram of marked curves reads on the
first component of the labels.

## Main definitions

* `TangleGeneral.Generation.markPlane k`: the covectors over the base plane.
* `TangleGeneral.Generation.markedIso k`: marked curves as labelled tangles.

## Main results

* `TangleGeneral.Generation.markAt_eq_label`: the mark is the covector of the label.
* `TangleGeneral.Generation.hasPoints_framedPoint_iff`.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart pathMap baseMap points PathSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

variable (k) in
/-- The covectors of the box coordinates, each over the base plane, as values of marked members. -/
abbrev markPlane :
    C(PUnit × (Fin (k + 1) → ℝ),
      RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))) :=
  (baseMap 0 k 1).comp ContinuousMap.fst

/-- The labels of a marked curve: the mark with the path of the framing. -/
def MarkedSimplex.toLabelled (σ : MarkedSimplex kk l) :
    LabelledSimplex (r := 0) (e := k) (n := 1) (pathStart (markPlane k)) kk l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold s := (σ.framing s).isSubmanifold
  label :=
    { toFun := fun q ↦ ⟨((PUnit.unit, σ.mark q),
        ((Labels.ofTangSimplex σ.toTangSimplex).label q).1.2),
        ((Labels.ofTangSimplex σ.toTangSimplex).label q).2⟩
      continuous_toFun := ((continuous_const.prodMk σ.mark.continuous).prodMk (continuous_snd.comp
        (continuous_subtype_val.comp
          (Labels.ofTangSimplex σ.toTangSimplex).label.continuous))).subtype_mk _ }
  toSubmodule_label q := (Labels.ofTangSimplex σ.toTangSimplex).toSubmodule_label q

/-- The marked curve of a tangle labelled by covectors over the base plane. -/
def MarkedSimplex.ofLabelled
    (ρ : LabelledSimplex (r := 0) (e := k) (n := 1) (pathStart (markPlane k)) kk l) :
    MarkedSimplex kk l where
  toTangSimplex := Labels.toTangSimplex (e := k) (n := 1)
    (LabelledSimplex.move
      ((pathMap (π := markPlane k) (π' := baseMap 0 k 1) ContinuousMap.fst fun _ ↦ rfl).comp
        ContinuousMap.snd) (fun _ _ ↦ rfl) (ContinuousMap.const _ 0) ρ)
  mark := ⟨fun q ↦ (ρ.label q).1.1.2,
    continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp ρ.label.continuous))⟩

variable (k) in
/-- Marked curves as tangles with labels. -/
def markedIso : Marked k ≅ Labelled (r := 0) (e := k) (n := 1) (pathStart (markPlane k)) where
  hom :=
    { app := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom MarkedSimplex.toLabelled
          naturality := fun L L' φ ↦ by
            ext σ : 3
            exact LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl }
      naturality := fun K K' g ↦ by
        ext L σ : 4
        exact LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom MarkedSimplex.ofLabelled
          naturality := fun L L' φ ↦ by
            ext ρ : 3
            exact MarkedSimplex.ext_mark (TangSimplex.ext_framing rfl fun _ _ _ _ _ ↦ rfl)
              fun _ _ _ ↦ rfl }
      naturality := fun K K' g ↦ by
        ext L ρ : 4
        exact MarkedSimplex.ext_mark (TangSimplex.ext_framing rfl fun _ _ _ _ _ ↦ rfl)
          fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext K L σ
    exact MarkedSimplex.ext_mark (TangSimplex.ext_framing rfl fun _ _ _ _ _ ↦ rfl)
      fun _ _ _ ↦ rfl
  inv_hom_id := by
    ext K L ρ
    exact LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl

/-- The mark at a point is the covector of its label. -/
theorem markAt_eq_label (σ : MarkedSimplex kk l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M) :
    σ.markAt hx =
      (σ.toLabelled.label
        ⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩).1.1.2 :=
  rfl

/-- A marked curve lies in the framed curves exactly when the member has framed height, for the
covector of the label, at each of its points. -/
theorem hasPoints_framedPoint_iff (σ : MarkedSimplex kk l) :
    σ.HasPoints framedPoint ↔ ∀ x, ∀ hx : x ∈ σ.M,
      IsFramedAt {y | ((x.1, y, x.2.2) : Total 0 (k + 1) l) ∈ σ.M} x.2.1
        (σ.toLabelled.label
          ⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩).1.1.2 :=
  forall₂_congr fun _ hx ↦
    (isFramedAt_iff_framedPoint σ.toPBordSimplex hx (σ.markAt hx)).symm

end TangleGeneral.Generation

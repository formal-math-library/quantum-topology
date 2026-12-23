import Canon.TangleGeneral.Generation.Proofs.Arc.Stages
import Canon.TangleGeneral.Higher.Proofs.Birth.Chain
import Canon.TangleGeneral.Higher.Proofs.Models

/-!
# Changing the values of marked tangles alone

A continuous map of the values at each parameter changes the marks of a family of tangles and
nothing else: the members, their boxes and their turns stay.  It commutes with maps of vertices,
and where it fixes the values it fixes the tangles.

## Main definitions

* `TangleGeneral.Higher.changeValues f σ`: the tangles with changed values.
* `TangleGeneral.Higher.SimplexData.self X`: a simplex as its own data.

## Main results

* `TangleGeneral.Higher.label_simplexMembers_changeValues`: the labels of the members.
* `TangleGeneral.Higher.changeValues_of_fixed`: where the values stay the tangles stay.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart points)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}

/-- **The tangles with their values changed** by a map at each parameter. -/
def changeValues (f : C(ExtSimplex l × V, V))
    (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l) :
    LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold := σ.isSubmanifold
  label :=
    { toFun := fun q ↦ changeValue (fun v ↦ f (q.1.2, v)) (σ.label q)
      continuous_toFun := by
        have hz : Continuous fun q : points σ.M ↦ (σ.label q).1 :=
          continuous_subtype_val.comp σ.label.continuous
        exact ((hz.fst.fst.prodMk (f.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).prodMk hz.fst.snd))).prodMk
            hz.snd).subtype_mk _ }
  toSubmodule_label q := σ.toSubmodule_label q

/-- The change commutes with maps of vertices. -/
theorem changeValues_spatial (f : C(ExtSimplex l × V, V)) (φ : Fin (m + 1) → Fin (l + 1))
    (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (g : C(ExtSimplex m × V, V)) (h : ∀ s v, g (s, v) = f (ExtSimplex.map φ s, v)) :
    changeValues g (σ.spatial φ) = (changeValues f σ).spatial φ :=
  LabelledSimplex.ext_label rfl fun q _ _ ↦ by
    show changeValue (fun v ↦ g (q.2, v)) _ = changeValue (fun v ↦ f (ExtSimplex.map φ q.2, v)) _
    simp only [h]
    rfl

/-- Where the values stay the tangles stay. -/
theorem changeValues_of_fixed {f : C(ExtSimplex l × V, V)} (h : ∀ s v, f (s, v) = v)
    (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l) :
    changeValues f σ = σ :=
  LabelledSimplex.ext_label rfl fun _ _ _ ↦ Subtype.ext (Prod.ext (Prod.ext rfl (h _ _)) rfl)

/-- Their labels have the changed values. -/
theorem label_simplexMembers_changeValues (f : C(ExtSimplex l × V, V))
    (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (s : ExtSimplex l) (e : Canon.Bordism.Ambient (k + n)) :
    (simplexMembers (changeValues f σ) s).label e =
      ((simplexMembers σ s).label e).map (changeValue fun v ↦ f (s, v)) := by
  by_cases he : e ∈ (simplexMembers σ s).base.union
  · rw [label_simplexMembers_of_mem σ he, label_simplexMembers_of_mem (changeValues f σ) he]
    rfl
  · rw [label_simplexMembers_of_notMem σ he, label_simplexMembers_of_notMem (changeValues f σ) he]
    rfl

/-- A simplex as its own data. -/
def SimplexData.self (Y : SSet.{0}) : SimplexData.{0} Y where
  Data L := Y.obj L
  toSimplex z := z
  exists_eq z := ⟨z, rfl⟩
  comap f z := Y.map f z
  toSimplex_comap _ _ := rfl

end TangleGeneral.Higher

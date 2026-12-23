import Canon.TangleGeneral.Higher.Proofs.Charts.Basic
import Canon.TangleGeneral.Higher.Proofs.Slots.CentredStep
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# The horizontal points of labelled tangles as marked points

In labelled tangles of dimension `n + 1` in `k + (n + 1)` coordinates the points at which the
tangent space is horizontal for the last coordinate lie in the box between the intervals of every
direction, pull back along maps of simplices, and are kept by selected intervals exactly in their
box.  So they are marked points for the calculus of slots, with any labels.

## Main definitions and results

* `TangleGeneral.Higher.horizontalMarking a`: the marking.
* `TangleGeneral.Higher.mem_unmarked_horizontalMarking_iff`: its unmarked families.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Labels (Labelled LabelledSimplex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {L : Type} [TopologicalSpace L]

/-- **The horizontal points of labelled tangles**, as marked points in the intervals. -/
def horizontalMarking (a : C(L, RealGrassmannian (0 + k)
    (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))) :
    PointMarking (Labelled (r := 0) (e := k) (n := n + 1) a) where
  intervals {_ _} z := LabelledSimplex.toPBordSimplex z |>.I
  IsPoint {_ _} z y s := ((0 : Fin 0 → ℝ), y, s) ∈ (LabelledSimplex.toPBordSimplex z).M ∧
    ∀ v ∈ verticalSpace (LabelledSimplex.toPBordSimplex z).M ((0 : Fin 0 → ℝ), y, s),
      v.2 (Fin.last (k + n)) = 0
  mem_box {_ _ z _ _} h := (LabelledSimplex.toPBordSimplex z).subset_box _ h.1
  isBetween {_ _ z _ _} h i j :=
    not_mem_interval_of_horizontal (LabelledSimplex.toPBordSimplex z) h.1 (Fin.le_last i) h.2 j
  intervals_map _ _ := rfl
  isPoint_map {_ _ _} f z y s := by
    refine and_congr_right fun (hy : Total.map f.unop.toOrderHom ((0 : Fin 0 → ℝ), y, s) ∈
      (LabelledSimplex.toPBordSimplex z).M) ↦ ?_
    exact iff_of_eq (congrArg
      (fun V : Submodule ℝ ((Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)) ↦
        ∀ v ∈ V, v.2 (Fin.last (k + n)) = 0)
      ((LabelledSimplex.toPBordSimplex z).verticalSpace_spatial f.unop.toOrderHom
        ((0 : Fin 0 → ℝ), y, s) hy))
  intervals_app _ _ _ := rfl
  isPoint_app {_ _} g {_} z y s := by
    let I := fun i ↦ ((LabelledSimplex.toPBordSimplex z).I i).reindex (g.unop i).toOrderHom
    have key : ∀ (h : (((0 : Fin 0 → ℝ), y, s) : Total 0 (k + (n + 1)) _).2 ∈ boxFamily I),
        ((∀ v ∈ verticalSpace ((LabelledSimplex.toPBordSimplex z).M ∩ Prod.snd ⁻¹' boxFamily I)
          ((0 : Fin 0 → ℝ), y, s), v.2 (Fin.last (k + n)) = 0) ↔
        ∀ v ∈ verticalSpace (LabelledSimplex.toPBordSimplex z).M ((0 : Fin 0 → ℝ), y, s),
          v.2 (Fin.last (k + n)) = 0) := fun h ↦ by
      rw [verticalSpace_inter_box _ I h]
    exact ⟨fun ⟨⟨hM, hb⟩, hh⟩ ↦ ⟨hb, hM, (key hb).1 hh⟩,
      fun ⟨hb, hM, hh⟩ ↦ ⟨⟨hM, hb⟩, (key hb).2 hh⟩⟩

/-- The unmarked families are those without horizontal points. -/
theorem mem_unmarked_horizontalMarking_iff {a : C(L, RealGrassmannian (0 + k)
    (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((Labelled (r := 0) (e := k) (n := n + 1) a).obj K).obj l) :
    (horizontalMarking a).unmarked.Mem z ↔
      ∀ x ∈ (LabelledSimplex.toPBordSimplex z).M,
        ¬ ∀ v ∈ verticalSpace (LabelledSimplex.toPBordSimplex z).M x,
          v.2 (Fin.last (k + n)) = 0 := by
  refine ⟨fun h x hx hh ↦ ?_, fun h y s hp ↦ h _ hp.1 hp.2⟩
  obtain ⟨x₀, y, s⟩ := x
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  exact h y s ⟨hx, hh⟩

end TangleGeneral.Higher

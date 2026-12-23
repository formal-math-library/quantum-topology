/-
The places of the four pieces of the picture of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfPicture
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Pieces

/-!
# The places of the pieces

The points of a drawing whose ends lie on a row, with tracks above it, are in the open cube or on
the axes of the tracks, and those of a column are in the column.

## Main results

* `BordismPresentation.ModularFunctor.mem_column_of_mem_figurePoints`.
* `BordismPresentation.ModularFunctor.mem_trackPlaces_bottom`, `flipHeight_mem_trackPlaces`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set
open DGGPR.Spanning (columnFigure column columnSlab_subset_column)
open CGP.UnitBall (flipHeight flipHeight_mem_openCube)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C]

theorem figurePoints_sup (F F' : Figure C) :
    figurePoints (F ⊔ F') = figurePoints F ∪ figurePoints F' := by
  show Prod.fst '' (F.1 ∪ F'.1) ∪ (⋃ w ∈ F.2 ∪ F'.2, range w.1) = _
  rw [image_union, biUnion_union, union_union_union_comm]
  rfl

theorem mem_figurePoints_tracks {A B : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ figurePoints ((A ∪ B, ∅) : Figure C)) :
    p ∈ figurePoints ((A, ∅) : Figure C) ∨ p ∈ figurePoints ((B, ∅) : Figure C) := by
  rwa [← mem_union, ← figurePoints_sup,
    show ((A, ∅) : Figure C) ⊔ (B, ∅) = (A ∪ B, ∅) from Prod.ext rfl (union_empty _)]

theorem exists_of_mem_trackFigure (k : Fin 3) {I : Set ℝ} {V : C} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ figurePoints ((trackFigure k I V, ∅) : Figure C)) :
    ∃ t ∈ I, trackPlace k (0, t) = p := by
  rcases hp with ⟨_, ⟨t, ht, c, -, d, -, e, rfl⟩, rfl⟩ | hp
  · exact ⟨t, ht, trackPlace_zero k t⟩
  · simp at hp

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a column are in the column. -/
theorem mem_column_of_mem_figurePoints {X Y : FreeMonoidalCategory (C × Bool)}
    (E : RibbonDiagramB C X Y) {p : ℝ × ℝ × ℝ} (hp : p ∈ figurePoints (columnFigure E)) :
    p ∈ column := by
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · exact columnSlab_subset_column hz.2
  · obtain ⟨w, hw, s, rfl⟩ := mem_iUnion₂.1 hp
    obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
    have hm := D.range_subset_openCube_of_mem_figure (hD ▸ hw : w ∈ D.figure.2) ⟨s, rfl⟩
    exact ⟨⟨Ioo_subset_Icc_self hm.1.1, Ioo_subset_Icc_self hm.1.2⟩,
      by linarith [hm.2.1], by linarith [hm.2.2]⟩

/-- The points of a drawing on a row are in the open cube or on the axes at the face. -/
theorem mem_openCube_or_of_mem_figurePoints (top : Bool) {A B : Boundary C} (D : Diagram A B)
    {l : Fin 3 → C}
    (hpts : (if top then B else A).pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hother : (if top then A else B).pts = ∅) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ figurePoints D.figure) :
    p ∈ openCube ∨ ∃ k : Fin 3, trackPlace k (0, level top) = p := by
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · by_cases hc : z.1 ∈ openCube
    · exact Or.inl hc
    · have hm : z ∈ {z ∈ D.figure.1 | z.1 ∉ openCube} := ⟨hz, hc⟩
      rw [figure_fst_notMem_openCube top D hpts hother] at hm
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      obtain ⟨t, rfl, e⟩ := exists_of_mem_trackFigure k (I := {level top}) (V := l k)
        (p := z.1) (Or.inl ⟨z, hk, rfl⟩)
      exact Or.inr ⟨k, e⟩
  · obtain ⟨w, hw, hp'⟩ := mem_iUnion₂.1 hp
    exact Or.inl (D.range_subset_openCube_of_mem_figure hw hp')

variable {B : Boundary C} {l : Fin 3 → C} {V X X' : C} {I : Set ℝ} {p : ℝ × ℝ × ℝ}

/-- The points of a drawing below three tracks. -/
theorem mem_trackPlaces_bottom (D : Diagram (Boundary.empty : Boundary C) B)
    (hpts : B.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hI : I ⊆ Ioc 1 2)
    (hp : p ∈ figurePoints (D.figure ⊔ ((trackFigure 0 I V ∪ trackFigure 1 (Ioc 1 (5 / 4)) X ∪
      trackFigure 2 (Ioc 1 (5 / 4)) X', ∅) : Figure C))) :
    p ∈ trackPlaces ∨ (2 : ℝ) ∈ I ∧ p = trackPlace 0 (0, 2) := by
  rw [figurePoints_sup] at hp
  rcases hp with hp | hp
  · rcases mem_openCube_or_of_mem_figurePoints true D hpts rfl hp with h | ⟨k, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨k, level true, ⟨by simp [level], by simp [level]⟩, rfl⟩)
  have hIoc : Ioc (1 : ℝ) (5 / 4) ⊆ Ioo 0 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases mem_figurePoints_tracks hp with hp | hp
  · rcases mem_figurePoints_tracks hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_trackFigure (0 : Fin 3) hp
      rcases (hI ht).2.eq_or_lt with rfl | h2
      · exact Or.inr ⟨ht, rfl⟩
      · exact Or.inl (Or.inr ⟨0, t, ⟨by linarith [(hI ht).1], h2⟩, rfl⟩)
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_trackFigure (1 : Fin 3) hp
      exact Or.inl (Or.inr ⟨1, t, hIoc ht, rfl⟩)
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_trackFigure (2 : Fin 3) hp
    exact Or.inl (Or.inr ⟨2, t, hIoc ht, rfl⟩)

/-- The points of a drawing above three tracks, read upside down. -/
theorem flipHeight_mem_trackPlaces (D : Diagram B (Boundary.empty : Boundary C))
    (hpts : B.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hp : p ∈ figurePoints (D.figure ⊔ ((trackFigure 0 (Ioo (-1) 0) V ∪
      trackFigure 1 (Ico (-(1 / 4)) 0) X ∪ trackFigure 2 (Ico (-(1 / 4)) 0) X', ∅) : Figure C))) :
    flipHeight p ∈ trackPlaces := by
  have key : ∀ (k : Fin 3) (t : ℝ), t ∈ Ioo (-1 : ℝ) 1 →
      flipHeight (trackPlace k (0, t)) ∈ trackPlaces := fun k t ht =>
    Or.inr ⟨k, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  rw [figurePoints_sup] at hp
  rcases hp with hp | hp
  · rcases mem_openCube_or_of_mem_figurePoints false D hpts rfl hp with h | ⟨k, rfl⟩
    · exact Or.inl (flipHeight_mem_openCube h)
    · exact key k _ (by norm_num [level])
  have hIco : Ico (-(1 / 4) : ℝ) 0 ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases mem_figurePoints_tracks hp with hp | hp
  · rcases mem_figurePoints_tracks hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_trackFigure (0 : Fin 3) hp
      exact key 0 t (Ioo_subset_Ioo le_rfl zero_le_one ht)
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_trackFigure (1 : Fin 3) hp
      exact key 1 t (hIco ht)
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_trackFigure (2 : Fin 3) hp
    exact key 2 t (hIco ht)

end BordismPresentation.ModularFunctor

end

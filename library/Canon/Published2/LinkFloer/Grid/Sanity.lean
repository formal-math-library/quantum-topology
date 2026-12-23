/-
Tests for the Heegaard diagram of a grid diagram.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusKnotDiagram
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.Links2.LinkFloer.TorusComponents
import Canon.Published2.LinkFloer.Grid

/-!
# Tests for the link diagram of a grid diagram

* A white and a black dot lie in the same annulus between horizontal circles when they share a row
  of the grid, and in the same annulus between vertical circles when they share a column.
* The components of the link of the Heegaard diagram are those of the link that the grid diagram
  draws.
* If a grid diagram presents a knot, its Heegaard diagram is one of this knot with the opposite
  orientation. The diagram of the transposed grid diagram is one of the knot itself.
* Examples: a grid diagram of grid number two gives a diagram of the unknot, and one of grid number
  four gives a diagram of a link with two components.
-/

namespace Published2.LinkFloer.GridSanity

open HeegaardFloer ToroidalGrid TorusArcs Set
open scoped Manifold

variable {n : ℕ} [NeZero n] (G : Grid.Diagram n)

/-- The point `z j` lies in the component of the point `w i` in the torus without the circles `α`
exactly when the `X` of column `j` and the `O` of column `i` share a row. -/
theorem mem_lower_iff (i j : Fin n) :
    (gridDiagram G).z j ∈ connectedComponentIn (⋃ l, range ((gridDiagram G).lower l))ᶜ
      ((gridDiagram G).w i) ↔ G.O i = G.X j :=
  mem_component_horizontal_iff (middle_mem_arc (G.O i)) (middle_mem_arc (G.X j))

/-- The point `z j` lies in the component of the point `w i` in the torus without the circles `β`
exactly when the two decorations share a column. -/
theorem mem_upper_iff (i j : Fin n) :
    (gridDiagram G).z j ∈ connectedComponentIn (⋃ l, range ((gridDiagram G).upper l))ᶜ
      ((gridDiagram G).w i) ↔ i = j :=
  mem_component_vertical_iff (middle_mem_arc i) (middle_mem_arc j)

/-- The components of the link of the Heegaard diagram are those of the link that the grid diagram
draws: there is a bijection which takes the components of `w i` and of `z i` to the component of the
decorations in column `i`. -/
theorem exists_component_equiv : ∃ e : (gridDiagram G).Component ≃ G.Component,
    ∀ i : Fin n, e ((gridDiagram G).componentOfW i) = G.comp i ∧
      e ((gridDiagram G).componentOfZ i) = G.comp i := by
  have hj : ∀ i j : Fin n, (gridDiagram G).IsJoined i j ↔ G.next i = j ∨ i = j := fun i j => by
    refine (or_congr (mem_lower_iff G i j) (mem_upper_iff G i j)).trans (or_congr_left ?_)
    rw [Grid.Diagram.next, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  let f : (gridDiagram G).Component → G.Component :=
    Quot.lift (Sum.elim G.comp G.comp) (by
      rintro _ _ ⟨i, j, rfl, rfl, h⟩
      rcases (hj i j).1 h with rfl | rfl
      · exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid G.next) ⟨1, by simp⟩
      · rfl)
  have hz : ∀ i : Fin n, (gridDiagram G).componentOfW i = (gridDiagram G).componentOfZ i :=
    fun i => Quot.sound ⟨i, i, rfl, rfl, (hj i i).2 (Or.inr rfl)⟩
  have hn : ∀ i : Fin n,
      (gridDiagram G).componentOfW i = (gridDiagram G).componentOfW (G.next i) := fun i =>
    (Quot.sound ⟨i, G.next i, rfl, rfl, (hj i _).2 (Or.inl rfl)⟩ :
      (gridDiagram G).componentOfW i = (gridDiagram G).componentOfZ (G.next i)).trans (hz _).symm
  have hp : ∀ (k : ℕ) (i : Fin n),
      (gridDiagram G).componentOfW i = (gridDiagram G).componentOfW ((G.next ^ k) i) := by
    intro k
    induction k with
    | zero => exact fun i => rfl
    | succ k ih => exact fun i => by rw [pow_succ, Equiv.Perm.mul_apply, ← ih, ← hn]
  have hw : ∀ i j : Fin n, G.comp i = G.comp j →
      (gridDiagram G).componentOfW i = (gridDiagram G).componentOfW j := fun i j h => by
    obtain ⟨k, -, -, rfl⟩ :=
      (Quotient.exact (s := Equiv.Perm.SameCycle.setoid G.next) h).exists_pow_eq
    exact hp k i
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun i => ⟨rfl, rfl⟩⟩
  · rintro ⟨i | i⟩ ⟨j | j⟩ h
    · exact hw i j h
    · exact (hw i j h).trans (hz j)
    · exact (hz i).symm.trans (hw i j h)
    · exact (hz i).symm.trans ((hw i j h).trans (hz j))
  · rintro ⟨i⟩
    exact ⟨(gridDiagram G).componentOfW i, rfl⟩

/-- The Heegaard diagram of the transpose of a grid diagram of a knot is a diagram of the knot. -/
theorem isKnotDiagramOf_transpose
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : G.Presents K) :
    (gridDiagram G.transpose).IsKnotDiagramOf (Manifold.sphereOrientation 3)
      (gridDiagram G.transpose).z K := by
  have key : ∀ {D D' : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface}
      {z' : Fin D'.k → D'.Surface}, D = D' → HEq z z' →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K := by
    rintro D _ z _ rfl ⟨⟩ h
    exact h
  exact key (D := FloerAnalysis.Grid.torusDiagram G.transpose (NeZero.ne n)) rfl
    (heq_of_eq (a := fun i => FloerAnalysis.Grid.squareCentre n i (G.transpose.X i)) rfl)
    (FloerAnalysis.Grid.isKnotDiagramOf_torusDiagram (NeZero.ne n) hK)

/-- The Heegaard diagram of a grid diagram of a knot is a diagram of the knot with the opposite
orientation. -/
theorem isKnotDiagramOf_reverse
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : G.Presents K) :
    (gridDiagram G).IsKnotDiagramOf (Manifold.sphereOrientation 3) (gridDiagram G).z K.reverse :=
  isKnotDiagramOf_transpose G.transpose (GridConcordance.presents_transpose hK)

/-- Example. Every grid diagram of grid number two gives a diagram of the unknot: its link has one
component. -/
theorem card_component_two (G : Grid.Diagram 2) : Nat.card (gridDiagram G).Component = 1 := by
  obtain ⟨e, -⟩ := exists_component_equiv G
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact (by decide : ∀ G : Grid.Diagram 2, Fintype.card G.Component = 1) G

/-- Example. A grid diagram of grid number four whose link has two components. -/
theorem card_component_four : Nat.card (gridDiagram
    (⟨1, Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩ : Grid.Diagram 4)).Component = 2 := by
  obtain ⟨e, -⟩ := exists_component_equiv
    (⟨1, Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩ : Grid.Diagram 4)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

end Published2.LinkFloer.GridSanity

import Canon.Topology.ThreeManifold.HomologySphere.BottomTangleSurgery

open Set

noncomputable section

namespace BottomTangleSurgerySanity

/-- The elementary tangle drawn for each piece has the piece's numbers of ends: `∩` (a local
maximum, two bottom ends) is drawn as the cap `max`, `∪` as the cup `min`; a reading that swaps
them fails.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §2.7, p. 19.
Catalogue: qt-con-link-in-r3-pasted-from-a-diagram-of-fundamental-tangles. -/
theorem toGenerator_ends {m : ℕ} (t : DiagramPiece m) :
    (DiagramPiece.toGenerator t).bottom = t.arity.2 ∧
      (DiagramPiece.toGenerator t).top = t.arity.1 := by
  rcases t with t | b
  · cases t <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A ramp starts at `x = a` on its base height and ends at `x = b` a third higher.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §2.7, p. 19.
Catalogue: qt-con-link-in-r3-pasted-from-a-diagram-of-fundamental-tangles. -/
theorem rampPoint_ends (a b z₀ : ℝ) :
    DiagramPiece.rampPoint a b z₀ 0 = (a, 0, z₀) ∧
      DiagramPiece.rampPoint a b z₀ 1 = (b, 0, z₀ + 1 / 3) := by
  refine ⟨?_, ?_⟩
  · simp only [DiagramPiece.rampPoint,
      Real.smoothTransition.zero_of_nonpos (show 2 * (0 : ℝ) - 1 / 2 ≤ 0 by norm_num)]
    simp
  · simp only [DiagramPiece.rampPoint,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 / 2 by norm_num)]
    simp

/-- Two ramps of one sub-layer whose ends are in the same order never meet: at every parameter
the first lies strictly left of the second (so the pasted strands are disjoint there).
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §2.7, p. 19.
Catalogue: qt-con-link-in-r3-pasted-from-a-diagram-of-fundamental-tangles. -/
theorem rampPoint_lt {a a' b b' : ℝ} (ha : a < a') (hb : b < b') (z₀ s : ℝ) :
    (DiagramPiece.rampPoint a b z₀ s).1 < (DiagramPiece.rampPoint a' b' z₀ s).1 := by
  simp only [DiagramPiece.rampPoint]
  have h0 := Real.smoothTransition.nonneg (2 * s - 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * s - 1 / 2)
  rcases lt_or_eq_of_le h1 with h | h
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 ha), mul_nonneg h0 (sub_pos.2 hb).le]
  · rw [h]; linarith

/-- In the row `∩ |` based at height `0` the vertical line runs from the bottom end `2` (right
of the two ends of the cap), at `x = 5/2`, to the top end `0`, at `x = 1/2`: the row's top and
bottom ends are counted separately.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §2.7, p. 19.
Catalogue: qt-con-link-in-r3-pasted-from-a-diagram-of-fundamental-tangles. -/
theorem rowModel_capVertical :
    ((5 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈
        DiagramPiece.rowModel (m := 0) [.inl .localMax, .inl .vertical] 0 ∧
      ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∈
        DiagramPiece.rowModel (m := 0) [.inl .localMax, .inl .vertical] 0 := by
  constructor
  · simp only [DiagramPiece.rowModel, mem_iUnion, mem_union]
    refine ⟨1, by simp, Or.inl (Or.inl ⟨0, by decide, 0, ⟨le_rfl, by norm_num⟩, ?_⟩)⟩
    simp [DiagramPiece.rampPoint, DiagramPiece.toGenerator, DiagramPiece.arity,
      FundamentalTangle.arity, TangleGenerator.width, TangleGenerator.bottom, TangleGenerator.top,
      Real.smoothTransition.zero_of_nonpos (show (-2⁻¹ : ℝ) ≤ 0 by norm_num)]
    norm_num
  · simp only [DiagramPiece.rowModel, mem_iUnion, mem_union]
    refine ⟨1, by simp, Or.inr ⟨0, by decide, 1, ⟨by norm_num, le_rfl⟩, ?_⟩⟩
    simp [DiagramPiece.rampPoint, DiagramPiece.toGenerator, DiagramPiece.arity,
      FundamentalTangle.arity, TangleGenerator.width, TangleGenerator.bottom, TangleGenerator.top,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 2⁻¹ by norm_num)]
    norm_num

/-- The bottom tangle diagram with no component and no row.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §2.6, p. 18.
Catalogue: qt-con-integral-homology-sphere-from-a-bottom-tangle-with-sign-data. -/
def emptyDiagram : BottomTangleDiagram 0 where
  rows := []
  widths := by decide
  ends := fun i => i.elim0
  covers := by simp

/-- The framed link with no component.
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with
simple Lie algebras, §2.12.2, p. 24.
Catalogue: qt-con-integral-homology-sphere-from-a-bottom-tangle-with-sign-data. -/
def emptyLink : FramedLink (ℝ × ℝ × ℝ) where
  ι := Fin 0
  toFun i := i.elim0
  injective p := p.1.elim0

end BottomTangleSurgerySanity

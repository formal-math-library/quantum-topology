/-
Tests of `Published3.ramifiedBingTorus`: the solid tori are embedded and pairwise disjoint, together
they form a ramified Bing double of the whole solid torus, a single copy gives the plain Bing
double, and the two ellipses start where they should.
-/
import Canon.Published3.DiscEmbedding.BingPattern
import Canon.TopologicalFour.Skyscraper.BingWhitehead.Sanity

namespace Published3.BingPatternSanity

open TopologicalFour TopologicalFour.BingWhiteheadTest Set Metric Topology

/-- Every component is an embedded solid torus in the inside of the big one. -/
theorem isEmbedding_ramifiedBingTorus {n : ℕ} (i : Fin n) (b : Fin 2) :
    IsEmbedding (ramifiedBingTorus n i b) ∧ ∀ q, ‖((ramifiedBingTorus n i b q).2 : ℂ)‖ < 1 := by
  refine ⟨((parallelCopy n i).continuous.isClosedEmbedding
    (parallelCopy_pieces i (q := (1, centre)) (by simp [centre])).2.1).isEmbedding.comp
      (isEmbedding_bingTube b), fun q => (parallelCopy_pieces i ((tubes_interior q).1 b)).1⟩

/-- The components are pairwise disjoint. -/
theorem disjoint_ramifiedBingTorus {n : ℕ} {i j : Fin n} {b c : Fin 2} (h : (i, b) ≠ (j, c)) :
    Disjoint (range (ramifiedBingTorus n i b)) (range (ramifiedBingTorus n j c)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨q', h'⟩
  obtain rfl := (parallelCopy_pieces i ((tubes_interior q).1 b)).2.2 j _ ((tubes_interior q').1 c)
    h'.symm
  have hq := (parallelCopy_pieces i ((tubes_interior q).1 b)).2.1 h'
  have hbc : b ≠ c := fun e => h (by rw [e])
  have hd : Disjoint (range (bingTube b)) (range (bingTube c)) := by
    fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hbc | exact disjoint_bingTube | exact disjoint_bingTube.symm
  exact disjoint_left.1 hd ⟨q, rfl⟩ ⟨q', hq⟩

/-- Together the components are a ramified Bing double of the solid torus. -/
theorem isBingDouble_iUnion {n : ℕ} (hn : 0 < n) :
    IsBingDouble univ (⋃ i, ⋃ b, range (ramifiedBingTorus n i b)) :=
  ⟨n, id, hn, IsEmbedding.id, range_id, (image_id _).symm⟩

/-- A single copy gives the plain Bing double. -/
theorem ramifiedBingTorus_one (i : Fin 1) (b : Fin 2) : ramifiedBingTorus 1 i b = bingTube b := by
  rw [ramifiedBingTorus, parallelCopy_one, ContinuousMap.id_comp]

/-- Value.  The first ellipse in the first of two copies has an end on the core of that copy. -/
theorem ramifiedBingTorus_two (w : closedBall (0 : ℂ) 1) (hw : (w : ℂ) = 0) :
    ((ramifiedBingTorus 2 0 0 (1, w)).2 : ℂ) = -1 / 2 := by
  simp [ramifiedBingTorus, parallelCopy, (bingTube_apply (1, w)).1.2, tubeOffset, hw]
  norm_num

end Published3.BingPatternSanity

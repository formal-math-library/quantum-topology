/-
Tests for the triangulation of a cusp.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.Lemmas.ThreeDIndex.Examples

/-!
# Tests for the triangulation of a cusp

The triangles at a cusp of an oriented ideal triangulation are glued to the cusp torus, which is a
torus when the cusp has Euler characteristic zero.  The cusp of the figure-eight knot has eight
triangles and twelve edges; a spherical cusp of the oriented double has two triangles and three
edges.
-/

namespace Published2.CuspTriangulationSanity

open Function SpineCalculus TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- Property. The triangles at a cusp are glued to the cusp torus. -/
theorem nonempty_homeomorph_cuspTorus (T : GluedTetrahedra M) (hT : T.IsOrientedIdeal)
    (h : T.Cusp) : Nonempty (Surface.ClosedRealization (cuspTriangulation T h) ≃ₜ T.cuspTorus h) :=
  Peripheral.nonempty_closedRealization_homeomorph hT h

/-- Property. The triangles at a cusp of Euler characteristic zero are glued to a torus. -/
theorem nonempty_homeomorph_torus (T : GluedTetrahedra M) (hT : T.IsTorusCusped) (h : T.Cusp) :
    Nonempty (Surface.ClosedRealization (cuspTriangulation T h) ≃ₜ Circle × Circle) :=
  CuspPattern.nonempty_homeomorph_torus hT h

theorem ncard_range (T : GluedTetrahedra M) (h : T.Cusp) :
    2 * (Set.range (uncurry (cuspTriangulation T h))).ncard =
      3 * Nat.card {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h} := by
  rw [(Set.range_eq_univ.2 fun e => ?_ : Set.range (uncurry (cuspTriangulation T h)) = _),
    Set.ncard_univ]
  · exact CuspPattern.two_mul_card_edge
  · obtain ⟨q, k, hqk⟩ := CuspPattern.exists_side_eq_edge e
    exact ⟨(q, k), hqk⟩

/-- Property. Every edge consists of two sides. -/
theorem exists_glued (T : GluedTetrahedra M) (h : T.Cusp) (p) :
    ∃ q ≠ p, ∀ r, uncurry (cuspTriangulation T h) r = uncurry (cuspTriangulation T h) p ↔
      r = p ∨ r = q := by
  obtain ⟨q, hq, hne⟩ := CuspPattern.exists_glued p
  refine ⟨q, hne, fun r => ?_⟩
  rw [eq_comm]
  refine (CuspPattern.cuspTriangulation_eq_iff (p := p) (p' := r)).trans (or_congr eq_comm ?_)
  rw [← hq, CuspPattern.sideName_injective.eq_iff]

/-- Example. The cusp of the figure-eight knot has eight triangles and twelve edges. -/
theorem card_figureEight (h : IdealExamples.figureEight.Cusp) :
    Nat.card {x : Bool × Fin 4 // IdealExamples.figureEight.cuspAt x.1 x.2 = h} = 8 ∧
      (Set.range (uncurry (cuspTriangulation IdealExamples.figureEight h))).ncard = 12 := by
  have h1 : Nat.card {x : Bool × Fin 4 // IdealExamples.figureEight.cuspAt x.1 x.2 = h} = 8 := by
    have h2 (x : Bool × Fin 4) : IdealExamples.figureEight.cuspAt x.1 x.2 = h :=
      IndexExamples.figureEightCuspEquiv.injective (Subsingleton.elim _ _)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h2), Nat.card_prod]
    simp
  have h2 := (ncard_range IdealExamples.figureEight h).trans (congrArg (3 * ·) h1)
  exact ⟨h1, by omega⟩

/-- Example. At the cusp of the figure-eight knot the triangle at the vertex `0` of the first
tetrahedron has two sides in common with the triangle at the vertex `2` of the second one, and one
side with the triangle at its vertex `1`. -/
theorem glued_figureEight (h : IdealExamples.figureEight.Cusp) (x y z) (hx : x.1 = (false, 0))
    (hy : y.1 = (true, 1)) (hz : z.1 = (true, 2)) :
    cuspTriangulation IdealExamples.figureEight h x 0 = cuspTriangulation _ h z 0 ∧
      cuspTriangulation IdealExamples.figureEight h x 1 = cuspTriangulation _ h y 0 ∧
      cuspTriangulation IdealExamples.figureEight h x 2 = cuspTriangulation _ h z 2 := by
  obtain ⟨_, hx'⟩ := x
  obtain ⟨_, hy'⟩ := y
  obtain ⟨_, hz'⟩ := z
  subst hx hy hz
  exact ⟨Quot.sound ⟨3, rfl, rfl, rfl⟩, Quot.sound ⟨1, rfl, rfl, rfl⟩, Quot.sound ⟨2, rfl, rfl, rfl⟩⟩

/-- Example. The oriented double of a tetrahedron has spherical cusps, each with two triangles and
three edges. -/
theorem card_orientedDouble (h : IndexExamples.orientedDouble.Cusp) :
    Nat.card {x : Bool × Fin 4 // IndexExamples.orientedDouble.cuspAt x.1 x.2 = h} = 2 ∧
      (Set.range (uncurry (cuspTriangulation IndexExamples.orientedDouble h))).ncard = 3 := by
  have h1 : Nat.card {x : Bool × Fin 4 // IndexExamples.orientedDouble.cuspAt x.1 x.2 = h} = 2 := by
    obtain ⟨a, rfl⟩ := IndexExamples.doubleCuspEquiv.symm.surjective h
    have h2 (x : Bool × Fin 4) : IndexExamples.orientedDouble.cuspAt x.1 x.2 =
        IndexExamples.doubleCuspEquiv.symm a ↔ IndexExamples.doubleCusp x = a :=
      Equiv.eq_symm_apply _
    rw [Nat.card_congr (Equiv.subtypeEquivRight h2), Nat.card_eq_fintype_card]
    clear h2
    revert a
    decide
  have h2 := (ncard_range IndexExamples.orientedDouble h).trans (congrArg (3 * ·) h1)
  exact ⟨h1, by omega⟩

end Published2.CuspTriangulationSanity

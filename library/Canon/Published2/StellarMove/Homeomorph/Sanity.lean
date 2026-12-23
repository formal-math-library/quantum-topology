import Canon.Lemmas.Links2.StellarMove.Homeomorph
import Canon.Published2.SimplicialComplex.Generated
import Canon.Published2.StellarMove.Homeomorph

/-!
# Tests for the homeomorphism of a stellar subdivision
-/

namespace Published2.StellarHomeomorphTests

open Convexity SimplicialComplex SimplicialRealization StellarMove

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {s : Finset V} {a : V}
  {h : SimplicialRealization (K.stellarSubdivisionB s a) ≃ₜ SimplicialRealization K}

/-- **There is exactly one such homeomorphism** for a simplex `s` of the complex and a new
vertex. -/
theorem existsUnique_isCanonicalHomeomorph (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    ∃! h : SimplicialRealization (K.stellarSubdivisionB s a) ≃ₜ SimplicialRealization K,
      IsCanonicalHomeomorph h := by
  obtain ⟨h, hh⟩ := exists_homeomorph_sharedWeight hs ha
  refine ⟨h, hh, fun h' hh' => Homeomorph.ext fun y => ?_⟩
  exact Subtype.ext (StdSimplex.ext (Finsupp.ext fun v => (hh' y v).trans (hh y v).symm))

/-- An edge subdivided at a new vertex is homeomorphic to the edge. -/
theorem exists_isCanonicalHomeomorph_edge :
    ∃ h : SimplicialRealization
        ((generatedBy {({0, 1} : Finset (Fin 3))}).stellarSubdivisionB {0, 1} 2) ≃ₜ
        SimplicialRealization (generatedBy {({0, 1} : Finset (Fin 3))}),
      IsCanonicalHomeomorph h := by
  refine exists_homeomorph_sharedWeight ⟨by simp, _, rfl, subset_rfl⟩ ?_
  rintro ⟨-, t, rfl, ht⟩
  simp at ht

/-- The new vertex goes to the barycentre of the subdivided simplex. -/
theorem weights_vertexPoint_new (hh : IsCanonicalHomeomorph h) (ha : a ∉ s)
    (ha' : {a} ∈ (K.stellarSubdivisionB s a).faces) (v : V) :
    (h (vertexPoint a ha')).1.weights v = if v ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  have hw : (vertexPoint a ha').1.weights = Finsupp.single a 1 := rfl
  rw [hh, hw, Finsupp.single_eq_same, one_div]
  by_cases hv : v = a
  · simp [hv, ha]
  · simp [hv]

/-- The old vertices keep their places. -/
theorem homeomorph_vertexPoint_old (hh : IsCanonicalHomeomorph h) {v : V} (hv : v ≠ a)
    (hv' : {v} ∈ (K.stellarSubdivisionB s a).faces) (hvK : {v} ∈ K.faces) :
    h (vertexPoint v hv') = vertexPoint v hvK := by
  refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun w => ?_))
  have hw : (vertexPoint v hv').1.weights = Finsupp.single v 1 := rfl
  have hw' : (vertexPoint v hvK).1.weights = Finsupp.single v 1 := rfl
  rw [hh, hw, hw', Finsupp.single_eq_of_ne hv.symm]
  by_cases hwa : w = a
  · simp [hwa, hv]
  · simp [hwa]

/-- **The homeomorphism is linear on the simplices**: it respects the points that divide a segment
in a given ratio. -/
theorem homeomorph_convexCombPair (hh : IsCanonicalHomeomorph h) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hrt : r + t = 1) {x y z : SimplicialRealization (K.stellarSubdivisionB s a)}
    (hz : z.1 = convexCombPair r t hr ht hrt x.1 y.1) :
    (h z).1 = convexCombPair r t hr ht hrt (h x).1 (h y).1 := by
  refine StdSimplex.ext (Finsupp.ext fun v => ?_)
  rw [StdSimplex.weights_convexCombPair, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    hh, hh, hh, hz, StdSimplex.weights_convexCombPair]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

end Published2.StellarHomeomorphTests

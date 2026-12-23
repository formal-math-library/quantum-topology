/-
Tests for the gradings of Lee homology.
-/
import Canon.Khovanov.Rasmussen.Sanity
import Canon.Published2.LeeHomology.Gradings

/-!
# Tests for the gradings of Lee homology

* The numbers `s_min` and `s_max` are the infimum and the supremum of the gradings, and for a knot
  the gradings are these two numbers.
* The gradings of the unknot are `-1` and `1`, those of the right-handed trefoil `1` and `3`, and
  those of the unlink with two components `-2`, `0` and `2`.
-/

namespace Published2.LeeGradingsSanity

open Diagram FilteredComplex KhovanovB LeeHomology LinkPoly.HomflyExample

/-- The number `s_min` is the infimum of the gradings. -/
theorem sMin_eq_sInf (D : PD) (o : D.Orientation) : sMin D o = sInf (gradings D o) :=
  rfl

/-- The number `s_max` is the supremum of the gradings. -/
theorem sMax_eq_sSup (D : PD) (o : D.Orientation) : sMax D o = sSup (gradings D o) :=
  rfl

/-- The gradings of the unknot. -/
theorem gradings_unknot : gradings (loops 1) (loopsO 1) = {-1, 1} :=
  RasmussenSanity.gradings_unknot

/-- The gradings of the right-handed trefoil. -/
theorem gradings_trefoil : gradings trefoilRight trefoilRightO = {1, 3} :=
  RasmussenSanity.gradings_trefoilRight

/-- The gradings of the unlink with two components. -/
theorem gradings_unlink : gradings (loops 2) (loopsO 2) = {-2, 0, 2} :=
  RasmussenSanity.gradings_unlink

/-- A knot has the two gradings `s_min` and `s_max`. -/
theorem gradings_knot {D : PD} (o : D.Orientation) (h : D.numComponentsB = 1) :
    gradings D o = {sMin D o, sMax D o} := by
  obtain ⟨⟨x, y, hli, hx, hy⟩, h2, -⟩ := rasmussen_of_isPlanar o D.isPlanar h
  have h3 := hli.span_eq_top_of_card_eq_finrank
    (by rw [finrank_leeHomology_of_numComponents_eq_one D.isPlanar h, Fintype.card_fin])
  refine gradings_eq_pair (RasmussenSanity.leeFiltration_antitone D o) (fun z => ?_) hx hy
    (by omega)
  have h4 : z ∈ Submodule.span ℚ (Set.range ![x, y]) := h3 ▸ trivial
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at h4
  obtain ⟨a, b, hab⟩ := h4
  exact ⟨a, b, hab.symm⟩

end Published2.LeeGradingsSanity

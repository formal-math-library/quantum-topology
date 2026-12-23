import Canon.Manifold3.FiniteType.Sanity
import Canon.Manifold3.TrivalentGraphLink.Sanity
import Canon.Published3.Manifold3.TrivalentGraphBrackets

/-!
# Tests of the values of trivalent graphs

Every embedded trivalent graph has a value, in the degree given by its number of edges. The value of
the empty graph is the class of the 3-sphere and not zero; the theta graph has a value of degree
three.
-/

namespace Published3.TrivalentGraphBracketsSanity

open scoped Manifold
open Manifold3 FiniteTypeSanity

variable {G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
  {marked : Fin G.numEdges → Bool} {m : ℕ}

/-- The value of an embedded graph is the class of the alternating sum of its link. -/
theorem exists_of_isTrivalentGraphLink
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    (h : G.IsTrivalentGraphLink ends marked T) :
    ∃ x : asFiltration ℚ m, IsLinkBracket ℚ (M := FiniteTypeSanity.sphere) T x.1 ∧
      IsTrivalentGraphBracket G ends marked (m := m) (Submodule.Quotient.mk x) :=
  let ⟨x, hx⟩ := h.exists_isLinkBracket ℚ
  ⟨⟨x, h.mem_asFiltration hx⟩, hx, L, T, ⟨x, h.mem_asFiltration hx⟩, h, hx, rfl⟩

/-- The theta graph, with two vertices and three edges, has a value in degree `3`. -/
theorem exists_theta : ∃ y, IsTrivalentGraphBracket Clasper.sphereTheta Clasper.thetaEnds
    (fun _ => false) (m := 3) y :=
  let ⟨_, hT⟩ := Clasper.TrivalentGraphLinkSanity.exists_isTrivalentGraphLink_theta.2
  let ⟨_, _, hx⟩ := exists_of_isTrivalentGraphLink hT
  ⟨_, hx⟩

/-- The degree of the value is the number of edges, and `3 / 2` times the number of vertices. -/
theorem counts {y : OhtsukiGradedPiece m} (h : IsTrivalentGraphBracket G ends marked y) :
    m = G.numEdges ∧ 2 * m = 3 * G.numNodes :=
  let ⟨_, _, _, hT, _⟩ := h
  Clasper.TrivalentGraphLinkSanity.counts hT

/-- The 3-sphere, as an element of the filtration in degree `0`. -/
noncomputable def sphereElement : asFiltration ℚ 0 :=
  ⟨Finsupp.single (HomologySphereClass.mk FiniteTypeSanity.sphere
    FiniteTypeSanity.isIntegralHomologySphere_sphere) 1, by
      obtain ⟨ends, h⟩ := Clasper.TrivalentGraphLinkSanity.isTrivalentGraphLink_empty
      exact h.mem_asFiltration ((isLinkBracket_zero_iff ℚ
        FiniteTypeSanity.isIntegralHomologySphere_sphere _ _).2 rfl)⟩

/-- The value of the empty graph is the class of the 3-sphere. -/
theorem empty_iff : ∃ ends, ∀ y,
    IsTrivalentGraphBracket (Clasper.GraphClasper.empty _ _) ends (fun e => e.elim0) (m := 0) y ↔
      y = Submodule.Quotient.mk sphereElement := by
  obtain ⟨ends, h⟩ := Clasper.TrivalentGraphLinkSanity.isTrivalentGraphLink_empty
  refine ⟨ends, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨L, T, x, -, hx, rfl⟩
    exact congrArg _ (Subtype.ext ((isLinkBracket_zero_iff ℚ
      FiniteTypeSanity.isIntegralHomologySphere_sphere T x.1).1 hx))
  · rintro rfl
    exact ⟨_, _, sphereElement, h, (isLinkBracket_zero_iff ℚ
      FiniteTypeSanity.isIntegralHomologySphere_sphere _ _).2 rfl, rfl⟩

/-- No graph has the value zero in degree `0`. -/
theorem not_zero : ¬ IsTrivalentGraphBracket G ends marked (m := 0) 0 := by
  rintro ⟨L, T, x, -, hx, h⟩
  have h1 := (isLinkBracket_zero_iff ℚ FiniteTypeSanity.isIntegralHomologySphere_sphere T x.1).1 hx
  have h2 : x.1 ∈ asFiltration ℚ 1 :=
    (Submodule.Quotient.mk_eq_zero ((asFiltration ℚ 1).submoduleOf (asFiltration ℚ 0))).1 h
  exact (single_notMem_filtrations ℚ one_pos _).1 (h1 ▸ h2)

end Published3.TrivalentGraphBracketsSanity

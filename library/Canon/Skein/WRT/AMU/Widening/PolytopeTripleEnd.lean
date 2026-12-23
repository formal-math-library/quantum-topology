import Canon.Skein.WRT.AMU

namespace AdmissiblePolytopeWidening

/-- At one vertex meeting one edge at all three slots, `P` is the segment `0 ≤ τ ≤ 2/3`: the
triangle inequality `τ ≤ 2τ` holds for every `τ ≥ 0`, the sum inequality reads `3τ ≤ 2`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem mem_admissibleColoringPolytope_tripleEnd_iff (τ : Unit → ℝ) :
    τ ∈ admissibleColoringPolytope (fun (_ : Unit) (_ : Fin 3) => ()) ↔
      0 ≤ τ () ∧ 3 * τ () ≤ 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h1 ()).1, ?_⟩
    have := (h2 ()).2
    linarith
  · rintro ⟨h0, h3⟩
    refine ⟨fun _ => ⟨h0, by linarith⟩, fun _ => ⟨fun _ => by linarith, by linarith⟩⟩

/-- The constant colouring `1/2` lies in `P`, and the constant `1` lies in `Λ`, for one vertex
meeting one edge at all three slots.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem tripleEnd_mem :
    (fun _ => (1 / 2 : ℝ)) ∈ admissibleColoringPolytope (fun (_ : Unit) (_ : Fin 3) => ()) ∧
      (fun _ => (1 : ℤ)) ∈ admissibleParityLattice (fun (_ : Unit) (_ : Fin 3) => ()) := by
  refine ⟨(mem_admissibleColoringPolytope_tripleEnd_iff _).2 ⟨by norm_num, by norm_num⟩,
    fun _ => ⟨1, by norm_num⟩⟩

/-- The source's standing assumption fails here: in a graph every edge has exactly two ends
among the vertex slots; the one edge meets the one vertex at three slots.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem tripleEnd_not_two_ends :
    ¬∀ e : Unit, (Finset.univ.filter fun q : Unit × Fin 3 =>
      (fun (_ : Unit) (_ : Fin 3) => ()) q.1 q.2 = e).card = 2 := by
  decide

/-- The printed case: the theta graph, two vertices `0, 1` each meeting the edges `0, 1, 2`, has
exactly two ends on every edge.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem theta_two_ends :
    ∀ e : Fin 3, (Finset.univ.filter fun q : Fin 2 × Fin 3 =>
      (fun (_ : Fin 2) (i : Fin 3) => i) q.1 q.2 = e).card = 2 := by
  decide

end AdmissiblePolytopeWidening

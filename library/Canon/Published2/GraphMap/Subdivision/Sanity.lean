import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.Graph.Subdivision
import Canon.Published2.GraphMap.Subdivision

/-!
# Tests for the subdivision along a map of graphs

For the map `a ↦ b a b⁻¹ a`, `b ↦ a` of the rose with two petals the petal `a` is cut at three
points.  The map itself is got back: it cuts the edges into strands and then takes each strand to
the edge over which it lies.
-/

namespace Published2.GraphMap.SubdivisionSanity

/-- Value. The first strand of `a` ends where the second one starts, and this is also the start of
the last strand of `a⁻¹`. -/
theorem target_exampleMap :
    exampleMap.subdivision.target ⟨(false, true), 0, by decide⟩ =
        exampleMap.subdivision.source ⟨(false, true), 1, by decide⟩ ∧
      exampleMap.subdivision.source ⟨(false, true), 1, by decide⟩ =
        exampleMap.subdivision.source ⟨(false, false), 3, by decide⟩ := by
  refine ⟨(source_subdivision_of_pos _ _ Nat.one_pos).symm, ?_⟩
  exact (source_subdivision_eq_iff _ _ _).2 (.inr ⟨Nat.one_pos, .inr ⟨rfl, rfl⟩⟩)

/-- Value. The reverse of the first strand of `a` is the last strand of `a⁻¹`. -/
theorem reverse_exampleMap :
    exampleMap.subdivision.reverse ⟨(false, true), 0, by decide⟩ =
      ⟨(false, false), 3, by decide⟩ := rfl

/-- Non-example. The second and the third strand of `a` do not start at one point, and neither
starts at the vertex of the rose. -/
theorem source_exampleMap_ne :
    exampleMap.subdivision.source ⟨(false, true), 1, by decide⟩ ≠
        exampleMap.subdivision.source ⟨(false, true), 2, by decide⟩ ∧
      ∀ v, exampleMap.subdivision.source ⟨(false, true), 1, by decide⟩ ≠ .inl v := by
  refine ⟨fun h => ?_, fun v h => ?_⟩
  · rcases (source_subdivision_eq_iff _ _ _).1 h with h | ⟨-, h | ⟨h, -⟩⟩
    · exact absurd h.1 (by decide)
    · exact absurd (congrArg Strand.index h) (by decide)
    · exact absurd h (by decide)
  · rw [source_subdivision_of_pos _ _ Nat.one_pos] at h
    cases h

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ)

/-- Property. Two strands start at one vertex exactly if they are the first strands of edges that
start at one vertex of `Γ`, or start at one cut of an edge. -/
theorem source_eq_iff (s t : f.Strand) :
    f.subdivision.source s = f.subdivision.source t ↔
      s.index = 0 ∧ t.index = 0 ∧ Γ.source s.edge = Γ.source t.edge ∨
      0 < s.index ∧ (t = s ∨
        t.edge = Γ.reverse s.edge ∧ t.index = (f.onEdge s.edge).length - s.index) :=
  f.source_subdivision_eq_iff s t

/-- Property. There is exactly one map from the subdivided graph that agrees with `f` on the
vertices of `Γ` and takes each strand to the edge over which it lies. -/
theorem existsUnique_strandMap : ∃! g : GraphMap f.subdivision Δ,
    (∀ v, g.onVertex (.inl v) = f.onVertex v) ∧ ∀ s, g.onEdge s = [f.over s] := by
  refine ⟨f.strandMap, ⟨fun _ => rfl, fun _ => rfl⟩, fun g hg => GraphMap.ext (funext ?_)
    (funext hg.2)⟩
  rintro (v | ⟨s, hs⟩)
  · exact hg.1 v
  · have h := g.isEdgePath_onEdge s
    rw [hg.2, f.source_subdivision_of_pos s hs] at h
    exact h.1.symm

/-- Give-back. If `f` takes no edge to a vertex, it is the composite of a map that takes each edge
to a path of as many strands as `f` runs over edges, and of a map that takes strands to edges. -/
theorem exists_comp_eq (hf : ∀ e, f.onEdge e ≠ []) :
    ∃ (g : GraphMap f.subdivision Δ) (c : GraphMap Γ f.subdivision), g.comp c = f ∧
      (∀ s, (g.onEdge s).length = 1) ∧ ∀ e, ∀ s ∈ c.onEdge e, s.edge = e :=
  ⟨f.strandMap, f.cutMap hf, f.strandMap_comp_cutMap hf, fun _ => rfl, fun e s hs => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
    rfl⟩

end Published2.GraphMap.SubdivisionSanity

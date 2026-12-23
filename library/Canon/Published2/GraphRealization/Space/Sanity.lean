import Canon.Lemmas.Links2.Graph.Examples
import Canon.Lemmas.Links2.Graph.Realization
import Canon.Published2.GraphRealization.Space
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for the geometric realization of a graph

The graph with one edge between two vertices is realized as the interval, the graph with one loop as
the circle, and a graph without edges as a discrete space.  Vertices and interior points of edges
are not identified with one another, except for the two descriptions of a point on an edge and its
reverse.
-/

noncomputable section

namespace Published2.Graph.RealizationSanity

open Set unitInterval Realization

/-- **The segment.**  The graph with one edge between two vertices is realized as the interval. -/
theorem exists_homeomorph_segment :
    ∃ h : Realization segment ≃ₜ I, h (vertex segment false) = 0 ∧ h (vertex segment true) = 1 ∧
      ∀ t, h (edgePoint segment true t) = t := by
  let f : C(Realization segment, I) := lift (fun b => bif b then 1 else 0)
    (fun b t => bif b then t else σ t) (fun b => by cases b <;> simp [segment, LinkGraph.source])
    (fun b t => by cases b <;> simp [segment]) fun b => by
      cases b
      · exact continuous_symm
      · exact continuous_id
  refine ⟨⟨⟨f, edgePoint segment true, fun x => ?_, fun t => rfl⟩, f.continuous,
    continuous_edgePoint true⟩, rfl, rfl, fun t => rfl⟩
  rcases exists_eq x with ⟨v | v, rfl⟩ | ⟨e | e, t, rfl⟩
  · exact edgePoint_zero (Γ := segment) true
  · exact edgePoint_one (Γ := segment) true
  · exact edgePoint_reverse (Γ := segment) false t
  · rfl

/-- Test helper: every point of the loop is at one time less than `1` on it. -/
theorem exists_edgePoint_loop (x : Realization (rose Unit)) :
    ∃ t : I, (t : ℝ) < 1 ∧ edgePoint (rose Unit) ((), true) t = x := by
  have key : ∀ t, ∃ u : I, (u : ℝ) < 1 ∧
      edgePoint (rose Unit) ((), true) u = edgePoint (rose Unit) ((), true) t := fun t => by
    rcases t.2.2.lt_or_eq with h | h
    · exact ⟨t, h, rfl⟩
    · refine ⟨0, zero_lt_one, ?_⟩
      rw [show t = 1 from Subtype.ext h, edgePoint_zero, edgePoint_one]
  rcases exists_eq x with ⟨v, rfl⟩ | ⟨⟨⟨⟩, e | e⟩, t, rfl⟩
  · exact ⟨0, zero_lt_one, edgePoint_zero (Γ := rose Unit) ((), true)⟩
  · rw [← edgePoint_reverse (Γ := rose Unit) ((), false) t]
    exact key _
  · exact key t

/-- **The loop.**  The graph with one loop is realized as the circle. -/
theorem exists_homeomorph_loop : ∃ h : Realization (rose Unit) ≃ₜ AddCircle (1 : ℝ),
    ∀ t, h (edgePoint (rose Unit) ((), true) t) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
  have h01 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period 1
  let f : C(Realization (rose Unit), AddCircle (1 : ℝ)) := lift (fun _ => 0)
    (fun e t => ((bif e.2 then t else σ t : I) : ℝ)) (fun e => by
      obtain ⟨-, b⟩ := e
      cases b <;> simp [h01]) (fun e t => by
      obtain ⟨-, b⟩ := e
      cases b <;> simp [rose]) fun e => by
      obtain ⟨-, b⟩ := e
      cases b
      · exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_symm)
      · exact (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  have : CompactSpace (Realization (rose Unit)) := by
    have h : range (edgePoint (rose Unit) ((), true)) = univ := Set.eq_univ_of_forall fun x =>
      (exists_edgePoint_loop x).imp fun t h => h.2
    exact ⟨h ▸ isCompact_range (continuous_edgePoint _)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨t, ht, rfl⟩ := exists_edgePoint_loop x
      obtain ⟨u, hu, rfl⟩ := exists_edgePoint_loop y
      have h : ((t : ℝ) : AddCircle (1 : ℝ)) = ((u : ℝ) : AddCircle (1 : ℝ)) := hxy
      rw [Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨t.2.1, by simpa using ht⟩
        ⟨u.2.1, by simpa using hu⟩).1 h)]
    · intro x
      have h := (AddCircle.equivIco (1 : ℝ) 0 x).2
      exact ⟨edgePoint (rose Unit) ((), true)
          ⟨AddCircle.equivIco (1 : ℝ) 0 x, h.1, by linarith [h.2]⟩,
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply x⟩
  exact ⟨f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf), fun t => rfl⟩

/-- Without edges the realization is discrete. -/
theorem discreteTopology_of_isEmpty {V L : Type*} [IsEmpty L] (Γ : LinkGraph V L) :
    DiscreteTopology (Realization Γ) :=
  discreteTopology_iff_forall_isOpen.2 fun _ => isOpen_iff.2 fun e => isEmptyElim e

section Points

variable {V L : Type*} {Γ : LinkGraph V L} {e e' : L} {t t' : I}

/-- Different vertices are different points. -/
theorem vertex_injective : Function.Injective (vertex Γ) :=
  Realization.vertex_injective

/-- An interior point of an edge is no vertex. -/
theorem edgePoint_ne_vertex (h0 : t ≠ 0) (h1 : t ≠ 1) (v : V) : edgePoint Γ e t ≠ vertex Γ v :=
  Realization.edgePoint_ne_vertex h0 h1 v

/-- An interior point of an edge lies on no other edge than the reverse one. -/
theorem edgePoint_eq_edgePoint_iff (h0 : t ≠ 0) (h1 : t ≠ 1) :
    edgePoint Γ e t = edgePoint Γ e' t' ↔ e' = e ∧ t' = t ∨ e' = Γ.reverse e ∧ t' = σ t :=
  Realization.edgePoint_eq_edgePoint_iff h0 h1

end Points

end Published2.Graph.RealizationSanity

end

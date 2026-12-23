import Canon.Lemmas.Links2.Graph.Growth
import Canon.Lemmas.Links2.Graph.Irreducible
import Canon.Lemmas.Links2.Graph.SwapPetals
import Canon.Published2.GraphMap.Growth

/-!
# Tests for irreducible maps of graphs and their growth

On the rose with two petals `a`, `b` the map `a ↦ b a b⁻¹ a`, `b ↦ a` is irreducible and has the
growth rate `1 + √3`. The exchange of the petals is irreducible and the identity is not, and both
have the growth rate `1`. The growth rate is the infimum of the factors by which the edges are
stretched at most in some metric. -/

namespace Published2.GraphMap.GrowthSanity

variable {V L : Type*} {Γ : LinkGraph V L}

/-! ### Metrics -/

/-- A metric is a positive function on the edges. -/
theorem isMetric_iff {ℓ : L → ℝ} :
    Graph.IsMetric Γ ℓ ↔ ∃ w : Graph.Edge Γ → ℝ, (∀ b, 0 < w b) ∧ ℓ = w ∘ Graph.edge Γ :=
  Graph.isMetric_iff

/-- The metric on a segment in which it has the length one. -/
theorem isMetric_segment : Graph.IsMetric Graph.segment fun _ => (1 : ℝ) :=
  fun _ => ⟨one_pos, rfl⟩

/-- An edge has only one length. -/
theorem not_isMetric_segment :
    ¬ Graph.IsMetric Graph.segment fun b => if b = true then (1 : ℝ) else 2 := fun h => by
  simpa [Graph.segment] using (h true).2

/-! ### Irreducible maps -/

/-- A map that takes no edge to a vertex is irreducible exactly when no proper subgraph with edges
is carried into itself. -/
theorem isIrreducible_iff_forall (f : GraphMap Γ Γ) (hf : ∀ e, f.onEdge e ≠ []) :
    f.IsIrreducible ↔ ∀ A : Set L, A.Nonempty → (∀ e ∈ A, Γ.reverse e ∈ A) →
      (∀ e ∈ A, ∀ k ∈ f.onEdge e, k ∈ A) → A = Set.univ :=
  isIrreducible_iff f hf

/-- The map `a ↦ b a b⁻¹ a`, `b ↦ a` is irreducible. -/
theorem isIrreducible_exampleMap : exampleMap.IsIrreducible := by
  rw [isIrreducible_iff _ (by decide)]
  intro A ⟨e, he⟩ hrev hA
  have h1 : (true, true) ∈ A → (false, true) ∈ A := fun h => hA _ h _ (by simp [exampleMap])
  have h2 : (false, true) ∈ A := by
    rcases e with ⟨_ | _, _ | _⟩
    exacts [hrev _ he, he, h1 (hrev _ he), h1 he]
  have h3 : (true, true) ∈ A := hA _ h2 _ (by simp [exampleMap])
  refine Set.eq_univ_of_forall fun e => ?_
  rcases e with ⟨_ | _, _ | _⟩
  exacts [hrev _ h2, h2, hrev _ h3, h3]

/-- The exchange of two petals is irreducible, although no iterate takes a petal to a path over both
petals. -/
theorem isIrreducible_swapPetals : swapPetals.IsIrreducible := by
  rw [isIrreducible_iff _ (by decide)]
  intro A ⟨e, he⟩ hrev hA
  have h1 : (!e.1, e.2) ∈ A := hA _ he _ (List.mem_singleton.mpr rfl)
  have h2 : ∀ e e' : Bool × Bool,
      e' = e ∨ e' = (e.1, !e.2) ∨ e' = (!e.1, e.2) ∨ e' = (!e.1, !e.2) := by decide
  refine Set.eq_univ_of_forall fun e' => ?_
  rcases h2 e e' with rfl | rfl | rfl | rfl
  exacts [he, hrev _ he, h1, hrev _ h1]

/-- The identity of the rose with two petals is not irreducible. -/
theorem not_isIrreducible_id : ¬ (GraphMap.id (Graph.rose Bool)).IsIrreducible := by
  rw [isIrreducible_iff _ (by decide)]
  intro h
  have h1 := h {e | e.1 = true} ⟨(true, true), rfl⟩ (fun e he => he) (by simp [GraphMap.id])
  simpa using Set.eq_univ_iff_forall.mp h1 (false, true)

/-! ### The growth rate -/

variable [Fintype (Graph.Edge Γ)] [DecidableEq (Graph.Edge Γ)]

/-- The growth rate is the infimum of the factors by which the edges are stretched at most in some
metric. -/
theorem growth_eq (f : GraphMap Γ Γ) : f.growth = sInf {c | 0 ≤ c ∧
    ∃ ℓ, Graph.IsMetric Γ ℓ ∧ ∀ e, ((f.onEdge e).map ℓ).sum ≤ c * ℓ e} :=
  growth_eq_sInf f

/-- The identity of a graph with an edge has the growth rate `1`. -/
theorem growth_id [Nonempty L] : (GraphMap.id Γ).growth = 1 :=
  growth_eq_of_isMetric _ (ℓ := fun _ => 1) (fun _ => ⟨one_pos, rfl⟩) fun e => by
    simp [GraphMap.id]

/-- The identity of a segment has the growth rate `1`. -/
theorem growth_id_segment [Fintype (Graph.Edge Graph.segment)]
    [DecidableEq (Graph.Edge Graph.segment)] : (GraphMap.id Graph.segment).growth = 1 :=
  growth_id

/-- The growth rate of `a ↦ b a b⁻¹ a`, `b ↦ a` is `1 + √3`: in the metric in which `a` is `1 + √3`
times as long as `b`, every edge is stretched by this factor. -/
theorem growth_exampleMap [Fintype (Graph.Edge (Graph.rose Bool))]
    [DecidableEq (Graph.Edge (Graph.rose Bool))] : exampleMap.growth = 1 + √3 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine growth_eq_of_isMetric _ (ℓ := fun e => if e.1 = true then 1 else 1 + √3)
    (fun e => ⟨?_, rfl⟩) fun e => ?_
  · dsimp only
    split_ifs <;> positivity
  · rcases e with ⟨_ | _, _ | _⟩ <;> simp [exampleMap] <;> linarith

end Published2.GraphMap.GrowthSanity

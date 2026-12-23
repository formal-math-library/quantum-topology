import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Published3.PrincipalGraph.GraphPair

/-!
# Tests for extensions and translations of graph pairs

The main example is the Haagerup pair with its dual data. Its two graphs are the known ones, its
translation by four is the extended Haagerup pair, and it is an extension of what is left after the
removal of its last depth.
-/

namespace Published3

/-- The Haagerup pair with its dual data. -/
def haagerupPair : FiniteGraphPair where
  rows
    | true => [[[1]], [[1]], [[1]], [[1], [1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]]]
    | false => [[[1]], [[1]], [[1]], [[1], [1]], [[1, 0], [1, 0]]]
  duals
    | true => [[1], [1], [1, 2], [2, 1]]
    | false => [[1], [1], [1, 2]]

/-! ### The data of a picture -/

/-- The vertices of the two graphs, with their duals, can be prescribed. -/
theorem exists_finiteGraphPair : ∃ P : FiniteGraphPair,
    P.rows true = [[[1]], [[1]], [[1]], [[1], [1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]]] ∧
      P.duals true = [[1], [1], [1, 2], [2, 1]] :=
  ⟨haagerupPair, rfl, rfl⟩

/-- The first graph of the pair is the first graph of the Haagerup subfactor. -/
theorem haagerupPair_graph_true :
    (haagerupPair.toGraphPair.graph true).Isomorphic PointedGraph.haagerup :=
  ⟨.ofBijective (fun v => (([[0], [1], [2], [3], [4, 7], [5, 8], [6, 9]] : List (List (Fin 10))).getD
    v.1 []).getD v.2 0) (by decide), by decide, by decide⟩

/-- The second graph of the pair is the second graph of the Haagerup subfactor. -/
theorem haagerupPair_graph_false :
    (haagerupPair.toGraphPair.graph false).Isomorphic PointedGraph.haagerupDual :=
  ⟨.ofBijective (fun v => (([[0], [1], [2], [3], [4, 5], [6, 7]] : List (List (Fin 8))).getD
    v.1 []).getD v.2 0) (by decide), by decide, by decide⟩

/-- The self-dual vertices of the first graph are those of the depths `0`, `2` and `4`; so the two
vertices of depth `6` are dual to each other. -/
theorem haagerupPair_dual_true : ∀ v : haagerupPair.Vertex true,
    haagerupPair.toGraphPair.dual ⟨true, v⟩ = ⟨true, v⟩ ↔ v.1.1 = 0 ∨ v.1.1 = 2 ∨ v.1.1 = 4 := by
  decide

/-- The self-dual vertices of the second graph are those of even depth. -/
theorem haagerupPair_dual_false : ∀ v : haagerupPair.Vertex false,
    haagerupPair.toGraphPair.dual ⟨false, v⟩ = ⟨false, v⟩ ↔ Even v.1.1 := by
  decide

/-- In an odd depth the vertices of the two graphs are dual to each other in their order. -/
theorem haagerupPair_dual_odd : ∀ s, ∀ v : haagerupPair.Vertex s, ¬ Even v.1.1 →
    (haagerupPair.toGraphPair.dual ⟨s, v⟩).1 = !s ∧
      (haagerupPair.toGraphPair.dual ⟨s, v⟩).2.2.1 = v.2.1 := by
  decide

/-! ### Translation -/

/-- The translation of the Haagerup pair by four is the extended Haagerup pair: its first graph. -/
theorem translate_haagerup_true :
    ((haagerupPair.toGraphPair.translate 2).graph true).Isomorphic
      PointedGraph.extendedHaagerup :=
  ⟨.ofBijective (Sum.elim (fun i => Fin.castLE (by decide) i) fun v =>
    (([[4], [5], [6], [7], [8, 11], [9, 12], [10, 13]] : List (List (Fin 14))).getD
      v.1 []).getD v.2 0) (by decide), by decide, by decide⟩

/-- The translation of the Haagerup pair by four is the extended Haagerup pair: its second graph. -/
theorem translate_haagerup_false :
    ((haagerupPair.toGraphPair.translate 2).graph false).Isomorphic
      PointedGraph.extendedHaagerupDual :=
  ⟨.ofBijective (Sum.elim (fun i => Fin.castLE (by decide) i) fun v =>
    (([[4], [5], [6], [7], [8, 9], [10, 11]] : List (List (Fin 12))).getD
      v.1 []).getD v.2 0) (by decide), by decide, by decide⟩

/-- On the new paths the vertices of odd depth are dual to each other and those of even depth are
self-dual. -/
theorem translate_dual_inl : ∀ s, ∀ i : Fin 4,
    (haagerupPair.toGraphPair.translate 2).dual ⟨s, .inl i⟩ = ⟨s, .inl i⟩ ↔ Even i.1 := by
  decide

/-! ### Extensions -/

/-- The Haagerup pair without the vertices of depth six. -/
def truncatedPair : FiniteGraphPair where
  rows
    | true => [[[1]], [[1]], [[1]], [[1], [1]], [[1, 0], [0, 1]]]
    | false => [[[1]], [[1]], [[1]], [[1], [1]], [[1, 0], [1, 0]]]
  duals _ := [[1], [1], [1, 2]]

/-- The truncated pair with only one of the two vertices of depth five of each graph. -/
def halfPair : FiniteGraphPair where
  rows _ := [[[1]], [[1]], [[1]], [[1], [1]], [[1, 0]]]
  duals _ := [[1], [1], [1, 2]]

/-- The graphs of the Haagerup pair, with self-dual vertices of depth six. -/
def selfDualPair : FiniteGraphPair where
  rows := haagerupPair.rows
  duals
    | true => [[1], [1], [1, 2], [1, 2]]
    | false => [[1], [1], [1, 2]]

/-- The vertices of the truncated pair among those of the Haagerup pair. -/
def truncatedMap (s : Bool) (v : truncatedPair.Vertex s) : haagerupPair.Vertex s :=
  ⟨v.1.castLE (by revert s; decide), v.2.castLE (by revert s; decide)⟩

/-- The Haagerup pair is an extension of the truncated pair. -/
theorem isExtension_haagerup :
    truncatedPair.toGraphPair.IsExtension haagerupPair.toGraphPair :=
  ⟨5, truncatedMap, fun s => ⟨by revert s; decide, Set.ext (by revert s; decide)⟩,
    by decide, by decide, by decide⟩

/-- Some but not all vertices of the last depth do not give a truncation. -/
theorem not_isExtension_half :
    ¬ halfPair.toGraphPair.IsExtension haagerupPair.toGraphPair := by
  rintro ⟨k, f, hf, hd, -, -⟩
  have h5 : (5 : ℕ) ≤ k := by
    have h1 : f true ⟨5, ⟨0, by decide⟩⟩ ∈ Set.range (f true) := ⟨_, rfl⟩
    rw [(hf true).2] at h1
    exact (hd true ⟨5, ⟨0, by decide⟩⟩).symm.le.trans h1
  have key : ∀ i : Fin 2, ∃ v : halfPair.Vertex true, f true v = ⟨5, i⟩ := fun i => by
    have : (⟨5, i⟩ : haagerupPair.Vertex true) ∈ Set.range (f true) := by
      rw [(hf true).2]
      exact h5
    exact this
  obtain ⟨v, hv⟩ := key 0
  obtain ⟨w, hw⟩ := key 1
  have hv5 : v.1.1 = 5 := (hd true v).symm.trans (congrArg (fun u => u.1.1) hv)
  have hw5 : w.1.1 = 5 := (hd true w).symm.trans (congrArg (fun u => u.1.1) hw)
  have huniq : ∀ v w : halfPair.Vertex true, v.1.1 = 5 → w.1.1 = 5 → v = w := by decide
  have := hv.symm.trans ((congrArg (f true) (huniq v w hv5 hw5)).trans hw)
  revert this
  decide

/-- The dual data have to agree. -/
theorem not_isExtension_selfDual :
    ¬ selfDualPair.toGraphPair.IsExtension haagerupPair.toGraphPair := by
  rintro ⟨k, f, -, hd, -, hf⟩
  have h := hf ⟨true, 6, ⟨0, by decide⟩⟩
  have h1 : selfDualPair.toGraphPair.dual ⟨true, 6, ⟨0, by decide⟩⟩ =
      ⟨true, 6, ⟨0, by decide⟩⟩ := by
    decide
  rw [h1] at h
  have h2 := (haagerupPair_dual_true (f true ⟨6, ⟨0, by decide⟩⟩)).mp h
  have h3 : (f true ⟨6, ⟨0, by decide⟩⟩).1.1 = 6 := hd true ⟨6, ⟨0, by decide⟩⟩
  rw [h3] at h2
  revert h2
  decide

/-- A translation of an extension is an extension of the translation. -/
theorem GraphPair.IsExtension.translate {V : Bool → Type*} {W : Bool → Type*} {Γ : GraphPair V}
    {Γ' : GraphPair W} (h : Γ.IsExtension Γ') (t : ℕ) :
    (Γ.translate t).IsExtension (Γ'.translate t) := by
  obtain ⟨k, f, hf, hd, ha, hu⟩ := h
  refine ⟨2 * t + k, fun s => Sum.map id (f s), fun s => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Function.injective_id.sumMap (hf s).1
  · ext w
    rcases w with i | w
    · exact iff_of_true ⟨.inl i, rfl⟩ (i.2.le.trans (Nat.le_add_right _ _))
    · have h1 : w ∈ Set.range (f s) ↔ Γ'.depth s w ≤ k := by rw [(hf s).2]; rfl
      refine Iff.trans ?_ (h1.trans (Nat.add_le_add_iff_left (n := 2 * t)).symm)
      constructor
      · rintro ⟨i | v, hv⟩
        · exact absurd hv (by simp)
        · exact ⟨v, Sum.inr_injective hv⟩
      · rintro ⟨v, rfl⟩
        exact ⟨.inr v, rfl⟩
  · rintro s (i | v)
    · rfl
    · exact congrArg (2 * t + ·) (hd s v)
  · rintro s (i | v) (j | w)
    · rfl
    · exact congrArg (fun n => if i.1 + 1 = 2 * t ∧ n = 0 then 1 else 0) (hd s w)
    · exact congrArg (fun n => if j.1 + 1 = 2 * t ∧ n = 0 then 1 else 0) (hd s v)
    · exact ha s v w
  · rintro ⟨s, i | v⟩
    · rfl
    · exact congrArg (fun x : Σ s, W s => (⟨x.1, .inr x.2⟩ : Σ s, Fin (2 * t) ⊕ W s)) (hu ⟨s, v⟩)

/-- All translations of the Haagerup pair belong to the weed of the truncated pair. -/
theorem isTranslatedExtension_haagerup (t : ℕ) :
    truncatedPair.toGraphPair.IsTranslatedExtension (haagerupPair.toGraphPair.translate t) :=
  ⟨t, isExtension_haagerup.translate t⟩

/-- A translation cannot be undone. -/
theorem not_isTranslatedExtension :
    ¬ (haagerupPair.toGraphPair.translate 1).IsTranslatedExtension haagerupPair.toGraphPair := by
  rintro ⟨t, k, f, -, hd, -, -⟩
  have h1 : (f true (.inr (.inr ⟨6, ⟨0, by decide⟩⟩))).1.1 = 2 * t + (2 * 1 + 6) :=
    hd true (.inr (.inr ⟨6, ⟨0, by decide⟩⟩))
  have h2 : ∀ v : haagerupPair.Vertex true, v.1.1 ≤ 6 := by decide
  have := h2 (f true (.inr (.inr ⟨6, ⟨0, by decide⟩⟩)))
  omega

end Published3

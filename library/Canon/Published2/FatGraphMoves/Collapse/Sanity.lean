import Canon.Lemmas.Links2.FatGraphMoves.BoundaryWalk
import Canon.Lemmas.Links2.FatGraphMoves.Contract
import Canon.Lemmas.Links2.FatGraphMoves.ForestUnique
import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Lemmas.Links2.GraphHomology.Examples
import Canon.Published2.FatGraphMoves.Collapse

/-!
# Tests of collapses of fat graphs
-/

namespace Published2.FatGraphMoves.CollapseSanity

open Graph GraphHomology

variable {V L W K : Type*}

/-- The identity contracts the empty forest. -/
theorem isForestCollapse_id (Γ : FatGraph V L) :
    IsForestCollapse (GraphMap.id Γ.toLinkGraph : GraphMap Γ.toLinkGraph Γ.toLinkGraph) ∅ := by
  refine ⟨⟨fun _ h => h.elim, fun x p _ _ h => List.eq_nil_iff_forall_not_mem.2 h,
    fun x => by simp⟩,
    fun i => by simp [GraphMap.id], fun k => ⟨(k, 0), rfl, ?_⟩,
    fun w => ⟨fun _ i => by simp [GraphMap.id], fun _ => ⟨w, rfl⟩⟩, ?_, fun i n => ?_⟩
  · rintro ⟨i, n⟩ h
    cases n with
    | zero => exact Prod.ext (Option.some_inj.1 h) rfl
    | succ n => simp [GraphMap.id] at h
  · rintro x _ rfl
    exact ⟨[], rfl, by simp⟩
  · rw [GraphMap.mapPath_id]
    induction n generalizing i with
    | zero => exact .nil
    | succ n ih =>
      cases n with
      | zero => exact .singleton i
      | succ n => exact .cons_cons rfl (ih _)

/-- On the torus, one of three edges between two vertices can be contracted. -/
theorem isEdgeCollapse_thetaCollapse :
    IsEdgeCollapse (Γ := torusTheta) (Δ := torusLoops) thetaCollapse 2 := by
  refine ⟨⟨isContractible_edge (by decide), ?_, ?_, by decide, ?_, ?_⟩, by decide⟩
  · exact (by decide : ∀ i, thetaCollapse.onEdge i = [] ↔ i = 2 ∨ i = 5)
  · intro k
    refine ⟨(![0, 1, 3, 4] k, 0), by fin_cases k <;> rfl, ?_⟩
    rintro ⟨i, n⟩ h
    cases n with
    | zero =>
      exact Prod.ext ((by decide : ∀ (k : Fin 4) (i : Fin 6),
        (thetaCollapse.onEdge i)[0]? = some k →
        i = ![0, 1, 3, 4] k) k i h) rfl
    | succ n => fin_cases i <;> simp [thetaCollapse] at h
  · intro x y _
    fin_cases x <;> fin_cases y
    exacts [⟨[], rfl, by simp⟩, ⟨[5], ⟨rfl, rfl⟩, by simp; rfl⟩, ⟨[2], ⟨rfl, rfl⟩, by simp⟩,
      ⟨[], rfl, by simp⟩]
  · exact isChain_flatMap_iterate ![0, 1, 2, 2, 3, 0] (by decide)

/-- The edges `1` and `2` of a triangle on the sphere, a tree that contains all vertices, can be
contracted at once. -/
theorem isForestCollapse_triangleCollapse :
    IsForestCollapse (Γ := sphereTriangle) (Δ := sphereLoop) triangleCollapse {1, 2, 4, 5} := by
  have hS (i : Fin 6) : i ∈ ({1, 2, 4, 5} : Set (Fin 6)) ↔ i ≠ 0 ∧ i ≠ 3 := by
    revert i; decide
  refine ⟨⟨?_, fun x p hp hr h => ?_, by simp⟩, ?_, fun k => ?_, by decide, fun x y _ => ?_, ?_⟩
  · intro i; rw [hS, hS]; revert i; decide
  · simp only [hS] at h
    obtain _ | ⟨i, _ | ⟨j, _ | ⟨k, p⟩⟩⟩ := p
    · rfl
    · exact absurd (hp.1.trans hp.2.symm)
        ((by decide : ∀ i, sphereTriangle.source i ≠ sphereTriangle.target i) i)
    · exact absurd ((by decide : ∀ i j, i ≠ 0 ∧ i ≠ 3 → j ≠ 0 ∧ j ≠ 3 →
        sphereTriangle.source j = sphereTriangle.target i →
        sphereTriangle.source i = sphereTriangle.target j → j = sphereTriangle.reverse i) i j
        (h i (by simp)) (h j (by simp)) hp.2.1 (hp.1.trans hp.2.2.symm))
        (List.isChain_cons_cons.1 hr).1
    · exact absurd ((by decide : ∀ i j k, i ≠ 0 ∧ i ≠ 3 → j ≠ 0 ∧ j ≠ 3 → k ≠ 0 ∧ k ≠ 3 →
        j ≠ sphereTriangle.reverse i → sphereTriangle.source j = sphereTriangle.target i →
        sphereTriangle.source k = sphereTriangle.target j → k = sphereTriangle.reverse j) i j k
        (h i (by simp)) (h j (by simp)) (h k (by simp)) (List.isChain_cons_cons.1 hr).1
        hp.2.1 hp.2.2.1) (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hr).2).1
  · intro i; rw [hS]; revert i; decide
  · refine ⟨(bif k then 0 else 3, 0), by cases k <;> rfl, ?_⟩
    rintro ⟨i, n⟩ h
    cases n with
    | zero =>
      exact Prod.ext ((by decide : ∀ (k : Bool) (i : Fin 6),
        (triangleCollapse.onEdge i)[0]? = some k → i = bif k then 0 else 3) k i h) rfl
    | succ n => fin_cases i <;> simp [triangleCollapse] at h
  · refine ⟨![![[], [5, 4], [5]], ![[1, 2], [], [1]], ![[2], [4], []]] x y, ?_, ?_⟩
    · fin_cases x <;> fin_cases y <;> repeat' constructor
    · simp only [hS]; revert x y; decide
  · exact isChain_flatMap_iterate ![true, true, true, false, false, false] (by decide)

/-- The two loops on the torus do not collapse to the same loops on the sphere, where the links
follow each other in another order. -/
theorem not_isForestCollapse_sphereLoops : ¬ IsForestCollapse (Γ := torusLoops) (Δ := sphereLoops)
    (GraphMap.id torusLoops.toLinkGraph) ∅ := fun h =>
  absurd (h.2.2.2.2.2 0 2) (by decide)

/-- When a loop is subdivided, a vertex apart from it does not go to the new vertex of the loop. -/
theorem not_isForestCollapse_loopAndPointMap :
    ¬ IsForestCollapse (Γ := sphereLoopAndPoint) (Δ := sphereCircle) loopAndPointMap ∅ := fun h =>
  absurd h.2.2.2.1 (by decide)

/-- A loop can be subdivided, and then no edge is contracted. -/
theorem isForestCollapse_loopSubdivision :
    IsForestCollapse (Γ := sphereLoop) (Δ := sphereCircle) loopSubdivision ∅ := by
  refine ⟨(isForestCollapse_id sphereLoop).1, ?_, ?_, by decide, fun _ _ _ => ⟨[], rfl, by simp⟩,
    ?_⟩
  · exact fun b => by cases b <;> simp [loopSubdivision]
  · intro k
    refine ⟨(![true, true, false, false] k, ![0, 1, 1, 0] k), by fin_cases k <;> rfl, ?_⟩
    rintro ⟨b, n⟩ h
    match n with
    | 0 => cases b <;> fin_cases k <;> simp_all [loopSubdivision]
    | 1 => cases b <;> fin_cases k <;> simp_all [loopSubdivision]
    | n + 2 => cases b <;> simp [loopSubdivision] at h
  · exact isChain_flatMap_iterate (fun b => bif b then 0 else 3) (by decide)

open Classical in
/-- Every edge `e` between different vertices can be contracted, and
`Published2.FatGraphMove.contract` is the fat graph that results. -/
theorem isEdgeCollapse_contract (Γ : FatGraph V L) (e : L) (he : Γ.source e ≠ Γ.target e) :
    IsEdgeCollapse (Δ := FatGraphMove.contract Γ e he) (contractMap Γ e he) e := by
  have h1 : ∀ i, i = e ∨ i = Γ.reverse e → (contractMap Γ e he).onEdge i = [] :=
    fun i h => dif_pos h
  have h2 : ∀ i (h : ¬ (i = e ∨ i = Γ.reverse e)), (contractMap Γ e he).onEdge i = [⟨i, h⟩] :=
    fun i h => dif_neg h
  refine ⟨⟨isContractible_edge he, fun i => ⟨fun h => ?_, h1 i⟩, fun k => ⟨(k.1, 0), ?_, ?_⟩,
    fun w => ⟨fun _ i h => ?_, fun _ => ⟨w.1, Subtype.ext (if_neg w.2)⟩⟩, fun x y h => ?_,
    isChain_mapPath_contractMap⟩, fun i => ?_⟩
  · by_contra h3
    rw [h2 i h3] at h
    simp at h
  · exact congrArg (·[0]?) (h2 k.1 k.2)
  · rintro ⟨i, n⟩ h
    by_cases h3 : i = e ∨ i = Γ.reverse e
    · rw [h1 i h3] at h
      simp at h
    · rw [h2 i h3] at h
      cases n with
      | zero => exact Prod.ext (congrArg Subtype.val (Option.some_inj.1 h)) rfl
      | succ n => simp at h
  · by_cases h3 : i = e ∨ i = Γ.reverse e
    · simp [h1 i h3] at h
    · simp [h2 i h3] at h
  · have h3 : (if x = Γ.source e then Γ.target e else x) =
        if y = Γ.source e then Γ.target e else y :=
      congrArg Subtype.val h
    split_ifs at h3 with hx hy hy
    · exact ⟨[], hx.trans hy.symm, by simp⟩
    · exact ⟨[e], ⟨hx.symm, h3⟩, by simp⟩
    · exact ⟨[Γ.reverse e], ⟨(congrArg Γ.target (Γ.reverse_reverse e)).trans h3.symm, hy.symm⟩,
        by simp⟩
    · exact ⟨[], h3, by simp⟩
  · by_cases h3 : i = e ∨ i = Γ.reverse e
    · simp [h1 i h3]
    · simp [h2 i h3]

/-- The contraction of the source, in which no other edge is subdivided: the forest determines the fat
graph that results. Between two such fat graphs there is exactly one isomorphism that respects the two
maps. -/
theorem existsUnique_iso_of_length_le_one {W' K' : Type*} {Γ : FatGraph V L} {Δ : FatGraph W K}
    {Δ' : FatGraph W' K'} {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph}
    {f' : GraphMap Γ.toLinkGraph Δ'.toLinkGraph} {S : Set L} (h : IsForestCollapse f S)
    (h' : IsForestCollapse f' S) (hl : ∀ i, (f.onEdge i).length ≤ 1)
    (hl' : ∀ i, (f'.onEdge i).length ≤ 1) :
    ∃! φ : FatGraph.Iso Δ Δ', (∀ x, φ.onVertex (f.onVertex x) = f'.onVertex x) ∧
      ∀ i, (f.onEdge i).map φ.onEdge = f'.onEdge i :=
  h.existsUnique_iso h' hl hl'

/-- In the contraction of a forest without subdivisions the trees of the forest become the vertices and
the other links stay: two vertices have the same image exactly when a tree of the forest contains both,
every vertex is an image, and every link is the path of exactly one link. -/
theorem onVertex_eq_iff_of_forest {Γ : FatGraph V L} {Δ : FatGraph W K}
    {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph} {S : Set L} (h : IsForestCollapse f S)
    (hl : ∀ i, (f.onEdge i).length ≤ 1) :
    (∀ x y, f.onVertex x = f.onVertex y ↔ y ∈ component Γ.toLinkGraph S x) ∧
      Function.Surjective f.onVertex ∧ ∀ k, ∃! i, f.onEdge i = [k] :=
  ⟨fun _ _ => h.onVertex_eq_iff, h.surjective_onVertex hl, h.existsUnique_onEdge_eq hl⟩

/-- Only an edge between different vertices can be contracted. -/
theorem source_ne_target {Γ : FatGraph V L} {Δ : FatGraph W K}
    {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph} {i : L} (h : IsEdgeCollapse f i) :
    Γ.source i ≠ Γ.target i := fun h1 => by
  have := h.1.1.eq_nil _ [i] ⟨rfl, h1.symm⟩ (.singleton i) (by simp)
  simp at this

/-- Contracting one edge identifies its ends and no other vertices. -/
theorem onVertex_eq_iff {Γ : FatGraph V L} {Δ : FatGraph W K}
    {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph} {i : L} (h : IsEdgeCollapse f i) (x y : V) :
    f.onVertex x = f.onVertex y ↔
      x = y ∨ (x = Γ.source i ∨ x = Γ.target i) ∧ (y = Γ.source i ∨ y = Γ.target i) := by
  have h1 : f.onVertex (Γ.source i) = f.onVertex (Γ.target i) := by
    have := f.isEdgePath_onEdge i
    rwa [(h.1.2.1 i).2 (.inl rfl)] at this
  refine ⟨fun hxy => ?_, ?_⟩
  · obtain ⟨p, hp, hS⟩ := h.1.2.2.2.2.1 x y hxy
    clear hxy
    induction p generalizing x with
    | nil => exact .inl hp
    | cons e p ih =>
      have h2 := ih _ hp.2 fun e he => hS e (.tail _ he)
      have h3 := hp.1
      have h4 : Γ.source (Γ.reverse i) = Γ.target i := congrArg Γ.target (Γ.reverse_reverse i)
      have h5 : Γ.target (Γ.reverse i) = Γ.source i := rfl
      obtain rfl | he : e = i ∨ e = Γ.reverse i := hS e (.head _)
      · exact .inr ⟨.inl h3.symm, h2.elim (fun h => .inr h.symm) And.right⟩
      · rw [he] at h2 h3
        exact .inr ⟨.inr (h3.symm.trans h4), h2.elim (fun h => .inl (h.symm.trans h5)) And.right⟩
  · rintro (rfl | ⟨rfl | rfl, rfl | rfl⟩)
    exacts [rfl, rfl, h1, h1.symm, rfl]

/-- When one edge is contracted, each link of the new graph is the path of exactly one link. -/
theorem existsUnique_onEdge {Γ : FatGraph V L} {Δ : FatGraph W K}
    {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph} {i : L} (h : IsEdgeCollapse f i) (k : K) :
    ∃! j, f.onEdge j = [k] := by
  obtain ⟨⟨j, n⟩, h1, h2⟩ := h.1.2.2.1 k
  refine ⟨j, ?_, fun j' hj' => congrArg Prod.fst (h2 (j', 0) (by simp [hj']))⟩
  have h3 := h.2 j
  match hj : f.onEdge j, n with
  | [], n => simp [hj] at h1
  | [k'], 0 => simpa [hj] using h1
  | [k'], n + 1 => simp [hj] at h1
  | k' :: k'' :: p, n => simp [hj] at h3

/-- When one edge is contracted, every vertex of the new graph comes from a vertex. -/
theorem surjective_onVertex {Γ : FatGraph V L} {Δ : FatGraph W K}
    {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph} {i : L} (h : IsEdgeCollapse f i) :
    Function.Surjective f.onVertex := fun w => (h.1.2.2.2.1 w).2 fun j => by
  rw [List.eq_nil_of_length_eq_zero (List.length_dropLast.trans (Nat.sub_eq_zero_of_le (h.2 j)))]
  exact List.not_mem_nil

/-- When one edge is contracted, the graph has two links fewer. -/
theorem card_links {Γ : FatGraph V L} {Δ : FatGraph W K}
    {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph} {i : L} (h : IsEdgeCollapse f i) :
    Nat.card K + 2 = Nat.card L := by
  have := Γ.finite_links
  choose g hg hg' using existsUnique_onEdge h
  have h1 : Function.Injective g := fun k k' hk => by
    simpa using (hg k).symm.trans ((congrArg f.onEdge hk).trans (hg k'))
  have h2 : Set.range g = {i, Γ.reverse i}ᶜ := by
    ext j
    rw [Set.mem_compl_iff, ← h.1.2.1 j]
    refine ⟨?_, fun hj => ?_⟩
    · rintro ⟨k, rfl⟩
      simp [hg]
    · obtain ⟨k, hk⟩ := List.length_eq_one_iff.1 ((h.2 j).antisymm (List.length_pos_iff.2 hj))
      exact ⟨k, (hg' k j hk).symm⟩
  rw [← Nat.card_range_of_injective h1, h2, Nat.card_coe_set_eq,
    ← Set.ncard_pair (Γ.reverse_ne i).symm, add_comm, Set.ncard_add_ncard_compl]

end Published2.FatGraphMoves.CollapseSanity

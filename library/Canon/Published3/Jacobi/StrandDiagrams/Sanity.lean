import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Published2.LinkConfiguration.Chord
import Canon.Published3.Jacobi.StrandDiagrams
import Mathlib.Data.List.NodupEquivFin

/-!
# Tests of the Jacobi diagrams on strands

* Every Jacobi diagram on strands without small loops is one of these diagrams, up to isomorphism.
* A chord, a vertex joined to three strands and a double edge are connected; two chords are not.
  Only the double edge is not simple.
* There is no diagram with a small loop, and a connected diagram without trivalent vertices is a
  chord.
* A diagram with one trivalent vertex is simple.
-/

namespace Published3.StrandDiagrams.Sanity

open Jacobi

/-- A graph in which every vertex and every leg is joined to one leg is connected. -/
theorem connected_of_linked {V L : Type} {G : Jacobi.Diagram V L} (l : L)
    (h : ∀ a, G.Linked a (Sum.inr l)) : G.Connected :=
  ⟨⟨Sum.inr l⟩, fun a b => (h a).trans (h b).symm⟩

/-- The graph with one edge, between two legs. -/
def chordGraph : Jacobi.Diagram (Fin 0) (Fin 2) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
  pair_pair := by decide
  pair_ne := by decide

theorem connected_chordGraph : chordGraph.Connected :=
  connected_of_linked 0 <| by
    rintro (v | l)
    · exact v.elim0
    · fin_cases l
      · exact Relation.ReflTransGen.refl
      · exact chordGraph.linked_pair (Sum.inr 1)

theorem isLoopFree_chordGraph : chordGraph.IsLoopFree := by
  unfold Jacobi.Diagram.IsLoopFree
  decide

/-- A chord between the strands `a` and `b`, or on one strand. -/
def chord {n : ℕ} (a b : Fin n) (h : a ≤ b) : StrandJacobiDiagram n where
  numVertices := 0
  numLegs := 2
  graph := chordGraph
  strand := ![a, b]
  monotone_strand := by
    intro l m hlm
    fin_cases l <;> fin_cases m <;> simp_all
  linked_leg v := v.elim0
  isLoopFree := isLoopFree_chordGraph

theorem isConnected_chord {n : ℕ} (a b : Fin n) (h : a ≤ b) : (chord a b h).IsConnected :=
  connected_chordGraph

theorem isSimple_chord {n : ℕ} (a b : Fin n) (h : a ≤ b) : (chord a b h).IsSimple :=
  show ∀ x y, Diagram.vertexOf x = Diagram.vertexOf y →
      Diagram.vertexOf (chordGraph.pair x) = Diagram.vertexOf (chordGraph.pair y) → x = y by
    decide

/-- The chord between two strands, as a diagram on the strands. -/
theorem iso_toTangleDiagram_chord {n : ℕ} (a b : Fin n) (h : a < b) (κ : Fin n → SiteKind) :
    TangleDiagram.Iso κ (chord a b h.le).toTangleDiagram
      (Published2.LinkConfiguration.chord a b) := by
  refine TangleDiagram.Iso.of_pair (D := (chord a b h.le).toTangleDiagram)
    (E := Published2.LinkConfiguration.chord a b)
    (Equiv.equivOfIsEmpty (Fin 0) Empty) (Equiv.refl (Fin 2)) ?_ ?_
  · rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · rfl
  · intro s
    refine SiteKind.SameLegs.of_eq _ ?_
    change (if s = a then ([0] : List (Fin 2)) else []) ++ (if s = b then [1] else []) =
      ((List.finRange 2).filter fun l => (![a, b] : Fin 2 → Fin n) l = s).map (Equiv.refl _)
    have hab := h.ne
    by_cases ha : s = a
    · subst ha
      simp [List.finRange_succ, hab, hab.symm]
    · by_cases hb : s = b
      · subst hb
        simp [List.finRange_succ, hab, hab.symm]
      · simp [List.finRange_succ, ha, hb, eq_comm]

/-- The two legs of a diagram lie on two given strands, in this order, exactly when the first strand
does not come after the second one. -/
theorem exists_strand_iff (a b : Fin 2) :
    (∃ (P : StrandJacobiDiagram 2) (h : P.numLegs = 2),
      P.strand (Fin.cast h.symm 0) = a ∧ P.strand (Fin.cast h.symm 1) = b) ↔ a ≤ b := by
  constructor
  · rintro ⟨P, h, rfl, rfl⟩
    exact P.monotone_strand (by simp [Fin.le_def])
  · intro h
    exact ⟨chord a b h, rfl, rfl, rfl⟩

/-- The graph with one trivalent vertex and three legs. -/
def tripodGraph : Jacobi.Diagram (Fin 1) (Fin 3) where
  pair := (Equiv.sumCongr (Equiv.uniqueProd (Fin 3) (Fin 1)) (Equiv.refl _)).trans
    ((Equiv.sumComm _ _).trans
      (Equiv.sumCongr (Equiv.uniqueProd (Fin 3) (Fin 1)).symm (Equiv.refl _)))
  pair_pair := by decide
  pair_ne := by decide

/-- A vertex joined to three strands. -/
def tripod : StrandJacobiDiagram 3 where
  numVertices := 1
  numLegs := 3
  graph := tripodGraph
  strand := id
  monotone_strand := monotone_id
  linked_leg v := ⟨0, (tripodGraph.linked_pair (Sum.inl (v, 0)))⟩
  isLoopFree := by
    unfold Jacobi.Diagram.IsLoopFree
    decide

theorem isConnected_tripod : tripod.IsConnected :=
  connected_of_linked (G := tripodGraph) 0 <| by
    have h : ∀ l : Fin 3, tripodGraph.Linked (Sum.inr l) (Sum.inl 0) := fun l =>
      tripodGraph.linked_pair (Sum.inr l)
    rintro (v | l)
    · rw [Subsingleton.elim v 0]
      exact (h 0).symm
    · exact (h l).trans (h 0).symm

/-- A leg has one half-edge. -/
theorem eq_inr_of_vertexOf {V L : Type} {x : HalfEdge V L} {l : L}
    (h : Diagram.vertexOf x = Sum.inr l) : x = Sum.inr l := by
  obtain ⟨v, i⟩ | m := x
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg Sum.inr (Sum.inr_injective h)

/-- A diagram with one trivalent vertex has no double edge. -/
theorem isSimple_of_numVertices_eq_one {n : ℕ} (P : StrandJacobiDiagram n)
    (h : P.numVertices = 1) : P.IsSimple := by
  obtain ⟨_, _, G, _, _, _, hG⟩ := P
  obtain rfl := h
  change ∀ x y, Diagram.vertexOf x = Diagram.vertexOf y →
    Diagram.vertexOf (G.pair x) = Diagram.vertexOf (G.pair y) → x = y
  intro x y hxy hp
  rcases hx : Diagram.vertexOf x with v | l
  · rcases hq : Diagram.vertexOf (G.pair x) with w | l
    · exact absurd (hq.trans ((congrArg Sum.inl (Subsingleton.elim w v)).trans hx.symm)) (hG x)
    · exact G.pair.injective
        ((eq_inr_of_vertexOf hq).trans (eq_inr_of_vertexOf (hp.symm.trans hq)).symm)
  · exact (eq_inr_of_vertexOf hx).trans (eq_inr_of_vertexOf (hxy.symm.trans hx)).symm

/-- The partner of a half-edge in the graph with two vertices, joined by two edges, and a leg at
each of them. -/
def bubblePair : HalfEdge (Fin 2) (Fin 2) → HalfEdge (Fin 2) (Fin 2)
  | Sum.inl (v, 0) => Sum.inr v
  | Sum.inl (v, i) => Sum.inl (v.rev, i)
  | Sum.inr l => Sum.inl (l, 0)

/-- The graph with two vertices, joined by two edges, and a leg at each of them. -/
def bubbleGraph : Jacobi.Diagram (Fin 2) (Fin 2) where
  pair := Function.Involutive.toPerm bubblePair (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

/-- Two vertices joined by two edges, with both legs on the only strand. -/
def bubble : StrandJacobiDiagram 1 where
  numVertices := 2
  numLegs := 2
  graph := bubbleGraph
  strand := 0
  monotone_strand := monotone_const
  linked_leg v := ⟨v, bubbleGraph.linked_pair (Sum.inl (v, 0))⟩
  isLoopFree := by
    unfold Jacobi.Diagram.IsLoopFree
    decide

theorem isConnected_bubble : bubble.IsConnected :=
  connected_of_linked (G := bubbleGraph) 0 <| by
    have h₀ : bubbleGraph.Linked (Sum.inl 0) (Sum.inr 0) := bubbleGraph.linked_pair (Sum.inl (0, 0))
    have h₁ : bubbleGraph.Linked (Sum.inl 1) (Sum.inl 0) := bubbleGraph.linked_pair (Sum.inl (1, 1))
    have h₂ : bubbleGraph.Linked (Sum.inr 1) (Sum.inl 1) := bubbleGraph.linked_pair (Sum.inr 1)
    rintro (v | l)
    · fin_cases v
      · exact h₀
      · exact h₁.trans h₀
    · fin_cases l
      · exact Relation.ReflTransGen.refl
      · exact h₂.trans (h₁.trans h₀)

/-- The two edges between the vertices are a double edge. -/
theorem not_isSimple_bubble : ¬bubble.IsSimple :=
  show ¬∀ x y, Diagram.vertexOf x = Diagram.vertexOf y →
      Diagram.vertexOf (bubbleGraph.pair x) = Diagram.vertexOf (bubbleGraph.pair y) → x = y by
    decide

/-- On the strand the first leg lies below the second one. -/
theorem legs_toTangleDiagram_bubble :
    (bubble.toTangleDiagram.legs 0).map (fun l : Fin 2 => (l : ℕ)) = [0, 1] := by
  decide

/-- There is no diagram with one trivalent vertex and one leg: it would have a small loop. -/
theorem numLegs_ne_one {n : ℕ} (P : StrandJacobiDiagram n) (h : P.numVertices = 1) :
    P.numLegs ≠ 1 := by
  obtain ⟨_, _, G, _, _, _, hG⟩ := P
  rintro rfl
  obtain rfl := h
  have key : ∀ i, G.pair (Sum.inl (0, i)) = Sum.inr 0 := by
    intro i
    have h := hG (Sum.inl (0, i))
    rcases e : G.pair (Sum.inl (0, i)) with ⟨v, j⟩ | l
    · rw [e, Subsingleton.elim v 0] at h
      exact absurd rfl h
    · rw [Subsingleton.elim l 0]
  have h := G.pair.injective ((key 0).trans (key 1).symm)
  exact absurd h (by decide)

/-- A connected diagram without trivalent vertices is one chord. -/
theorem numLegs_eq_two {n : ℕ} (P : StrandJacobiDiagram n) (hP : P.IsConnected)
    (h : P.numVertices = 0) : P.numLegs = 2 := by
  obtain ⟨_, k, G, _, _, _, _⟩ := P
  obtain rfl := h
  have hG : G.Connected := hP
  have hk : 0 < k := by
    obtain ⟨v | l⟩ := hG.1
    · exact v.elim0
    · exact l.pos
  change k = 2
  obtain ⟨m, hm⟩ : ∃ m : Fin k, G.pair (Sum.inr ⟨0, hk⟩) = Sum.inr m := by
    rcases e : G.pair (Sum.inr ⟨0, hk⟩) with ⟨v, j⟩ | l
    · exact v.elim0
    · exact ⟨l, rfl⟩
  have hm' : G.pair (Sum.inr m) = Sum.inr ⟨0, hk⟩ := by rw [← hm, G.pair_pair]
  have hne : m ≠ ⟨0, hk⟩ := by
    rintro rfl
    exact G.pair_ne _ hm
  have key : ∀ a, G.Linked (Sum.inr ⟨0, hk⟩) a → a = Sum.inr ⟨0, hk⟩ ∨ a = Sum.inr m := by
    intro a ha
    induction ha with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨x, hx, rfl⟩ := hbc
      rcases x with ⟨v, _⟩ | l
      · exact v.elim0
      · rcases ih with rfl | rfl
        · obtain rfl := Sum.inr_injective hx
          rw [hm]
          exact Or.inr rfl
        · obtain rfl := Sum.inr_injective hx
          rw [hm']
          exact Or.inl rfl
  have huniv : (Finset.univ : Finset (Fin k)) = {⟨0, hk⟩, m} := by
    ext l
    simpa using key (Sum.inr l) (hG.2 _ _)
  have h := congrArg Finset.card huniv
  rwa [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne.symm] at h

/-- Two chords side by side on one strand. -/
def twoChords : StrandJacobiDiagram 1 where
  numVertices := 0
  numLegs := 4
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1 * Equiv.swap 2 3)
      pair_pair := by decide
      pair_ne := by decide }
  strand := 0
  monotone_strand := monotone_const
  linked_leg v := v.elim0
  isLoopFree := by
    unfold Jacobi.Diagram.IsLoopFree
    decide

/-- Two chords are not connected, although their ends lie on one strand. -/
theorem not_isConnected_twoChords : ¬twoChords.IsConnected := fun h =>
  absurd (numLegs_eq_two twoChords h rfl) (by decide)

/-- The legs of a diagram on `n` strands, strand by strand. -/
def legList {n : ℕ} (D : TangleDiagram (Fin n)) : List D.L :=
  ((List.finRange n).map D.legs).flatten

theorem nodup_legList {n : ℕ} (D : TangleDiagram (Fin n)) : (legList D).Nodup := by
  refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_map.2
    ((List.nodup_finRange n).imp fun h => D.legs_disjoint _ _ h)⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
  exact D.legs_nodup s

theorem mem_legList {n : ℕ} (D : TangleDiagram (Fin n)) (l : D.L) : l ∈ legList D :=
  List.mem_flatten.2 ⟨_, List.mem_map_of_mem (List.mem_finRange _), D.mem_legs_site l⟩

theorem pairwise_legList {n : ℕ} (D : TangleDiagram (Fin n)) :
    (legList D).Pairwise fun a b => D.site a ≤ D.site b := by
  refine List.pairwise_flatten.2 ⟨fun l hl => ?_, List.pairwise_map.2
    ((List.pairwise_lt_finRange n).imp fun h a ha b hb => ?_)⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
    exact List.pairwise_of_forall_mem_list fun a ha b hb =>
      ((D.site_eq_of_mem ha).trans (D.site_eq_of_mem hb).symm).le
  · rw [D.site_eq_of_mem ha, D.site_eq_of_mem hb]
    exact h.le

theorem filter_legList {n : ℕ} (D : TangleDiagram (Fin n)) (s : Fin n) :
    (legList D).filter (fun l => D.site l = s) = D.legs s := by
  have h (t : Fin n) :
      (D.legs t).filter (fun l => D.site l = s) = if t = s then D.legs t else [] := by
    split_ifs with h
    · exact List.filter_eq_self.2 fun l hl => by simpa using (D.site_eq_of_mem hl).trans h
    · exact List.filter_eq_nil_iff.2 fun l hl => by simpa [D.site_eq_of_mem hl] using h
  obtain ⟨a, b, hab⟩ := List.append_of_mem (List.mem_finRange s)
  have hn := hab ▸ List.nodup_finRange n
  have ha : ∀ t ∈ a, t ≠ s := by
    rintro t ht rfl
    exact List.disjoint_of_nodup_append hn ht List.mem_cons_self
  have hb : ∀ t ∈ b, t ≠ s := by
    rintro t ht rfl
    exact (List.nodup_cons.1 hn.of_append_right).1 ht
  rw [legList, List.filter_flatten, List.map_map, hab, List.map_append, List.map_cons,
    List.flatten_append, List.flatten_cons]
  simp only [Function.comp_def, h]
  rw [List.flatten_eq_nil_iff.2, List.flatten_eq_nil_iff.2]
  · simp
  · simpa using fun t ht h => absurd h (hb t ht)
  · simpa using fun t ht h => absurd h (ha t ht)

/-- **Every Jacobi diagram on `n` strands** without small loops is one of these diagrams, up to
isomorphism. -/
theorem exists_iso_toTangleDiagram {n : ℕ} (κ : Fin n → SiteKind) (D : TangleDiagram (Fin n))
    (hD : D.graph.IsLoopFree) :
    ∃ P : StrandJacobiDiagram n, TangleDiagram.Iso κ D P.toTangleDiagram := by
  let e : Fin (legList D).length ≃ D.L :=
    (nodup_legList D).getEquivOfForallMemList _ (mem_legList D)
  let f : D.V ≃ Fin (Fintype.card D.V) := Fintype.equivFin D.V
  have he : (List.finRange _).map e = legList D := List.map_getElem_finRange _
  refine ⟨⟨_, _, D.graph.map (TangleDiagram.halfEdgeEquiv f e.symm), D.site ∘ e, fun i j hij => ?_,
    (Diagram.forall_exists_linked_map_iff _ f e.symm).2 D.linked_leg, fun x => ?_⟩, f, e.symm, rfl,
    fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  · obtain rfl | h := hij.eq_or_lt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 (pairwise_legList D) i j i.2 j.2 h
  · obtain ⟨x, rfl⟩ := (TangleDiagram.halfEdgeEquiv f e.symm).surjective x
    rw [Diagram.map_pair_apply, Diagram.vertexOf_sumCongr, Diagram.vertexOf_sumCongr]
    exact (Sum.map_injective.2 ⟨f.injective, e.symm.injective⟩).ne (hD x)
  · have h := filter_legList D s
    have h' : ((D.legs s).map e.symm).map e = D.legs s := by simp
    rw [← he, List.filter_map] at h
    exact List.map_injective_iff.2 e.injective (h.trans h'.symm)

end Published3.StrandDiagrams.Sanity

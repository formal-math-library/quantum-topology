/-
Tests for the edge paths of a simplicial complex.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Iso
import Canon.Lemmas.Links2.SimplicialPath.Presentation
import Canon.Lemmas.Links3.SimplicialComplex.EdgePathGroup
import Canon.Published2.EdgePathGroupoid.Sanity
import Canon.Published2.SimplicialPath

/-!
# Tests for the edge paths of a simplicial complex

* The two-skeleton of a simplex is simply connected; the boundary of a triangle has the circle as
  its two-skeleton.
* Elementary moves keep the ends of a list of vertices and shorten it by one.  In a filled triangle
  they lead from the path round it to a single vertex; without the triangle the path is stuck.
* The elementary moves generate the homotopy of edge paths in the two-skeleton.
* The relators present the edge-path group of every connected complex.  For the boundary of a
  triangle the group is infinite cyclic.
-/

namespace Published2.SimplicialPathSanity

open SimplicialPath SimpleGraph SimpleGraph.WalkHomotopySanity Surface Surface.TwoComplexSanity
  Relation

variable {V : Type*} {K : AbstractSimplicialComplex V} {T : SimpleGraph V} {u v w : V}

/-! ### The two-skeleton -/

/-- Example. The two-skeleton of a simplex is simply connected. -/
theorem isSimplyConnectedWith_top [Nonempty V] :
    (twoSkeleton (⊤ : AbstractSimplicialComplex V)).IsSimplyConnectedWith
      (twoSkeleton (⊤ : AbstractSimplicialComplex V)).cells := by
  classical
  let φ : (⊤ : SimpleGraph V) ≃g (twoSkeleton (⊤ : AbstractSimplicialComplex V)).toSimpleGraph :=
    { Equiv.refl V with
      map_rel_iff' := fun {a b} =>
        ⟨fun h => h.1, fun h => ⟨h, {a, b}, ⟨a, by simp⟩, by simp, by simp⟩⟩ }
  refine (WalkHomotopySanity.isSimplyConnectedWith_simplex V).of_iso φ fun a c hc => ?_
  refine mem_cells_iff.2 ⟨(Walk.length_map _ _).trans hc, (c.map φ.toHom).support.toFinset,
    ⟨_, List.mem_toFinset.2 (Walk.start_mem_support _)⟩, fun x hx => List.mem_toFinset.2 hx⟩

/-- Three vertices that do not span a triangle bound no two-cell. -/
theorem cells_eq_empty {K : AbstractSimplicialComplex (Fin 3)} (h : {0, 1, 2} ∉ K) (u : Fin 3) :
    (twoSkeleton K).cells u = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun c hc => h ?_
  obtain ⟨h3, s, hs, hmem⟩ := mem_cells_iff.1 hc
  have key : ∀ a b d x : Fin 3, a ≠ b → b ≠ d → d ≠ a → x = a ∨ x = b ∨ x = d := by decide
  cases c with
  | nil => simp at h3
  | @cons _ b _ h1 c =>
  cases c with
  | nil => simp at h3
  | @cons _ d _ h2 c =>
  cases c with
  | nil => simp at h3
  | @cons _ e _ h4 c =>
  cases c with
  | cons _ _ => simp at h3
  | nil =>
  convert hs
  refine (Finset.eq_univ_iff_forall.2 fun x => ?_).symm
  obtain rfl | rfl | rfl := key u b d x h1.1 h2.1 h4.1
  exacts [hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)]

/-- The boundary of a triangle. -/
def hollow : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ {0, 1, 2}}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht => ⟨ht, fun h => hs.2 <| by
    subst h
    exact (Finset.univ_subset_iff.1 hts)⟩⟩
  singleton_mem v := ⟨⟨v, by simp⟩, by revert v; decide⟩

/-- Example. The two-skeleton of the boundary of a triangle is the circle. -/
theorem twoSkeleton_hollow : twoSkeleton hollow = circle := by
  have key : ∀ L : TwoComplex (Fin 3), L.toSimpleGraph = ⊤ → (∀ u, L.cells u = ∅) → L = circle := by
    rintro ⟨G, F⟩ h h'
    obtain rfl : G = ⊤ := h
    obtain rfl : F = fun _ => ∅ := funext h'
    rfl
  refine key _ ?_ (cells_eq_empty fun h => h.2 rfl)
  ext a b
  refine ⟨fun h => h.1, fun h => ⟨h, {a, b}, ⟨⟨a, by simp⟩, ?_⟩, by simp, by simp⟩⟩
  revert a b
  decide

/-! ### Elementary moves -/

/-- An elementary move takes one vertex out of the list. -/
theorem length_eq {p q : List V} (h : ElementaryMove K p q) : q.length + 1 = p.length := by
  cases h <;> simp +arith

/-- An elementary move keeps both ends. -/
theorem head_last_eq {p q : List V} (h : ElementaryMove K p q) :
    q.head? = p.head? ∧ q.getLast? = p.getLast? := by
  cases h with
  | repetition l r v =>
    exact ⟨by cases l <;> simp, by simp [List.getLast?_append, List.getLast?_cons_cons]⟩
  | triangle l r _ _ _ _ =>
    exact ⟨by cases l <;> simp, by simp [List.getLast?_append, List.getLast?_cons_cons]⟩

/-- Example. In a filled triangle the path round it contracts to a vertex in three moves. -/
theorem contract_top :
    ElementaryMove (⊤ : AbstractSimplicialComplex (Fin 3)) [0, 1, 2, 0] [0, 2, 0] ∧
    ElementaryMove (⊤ : AbstractSimplicialComplex (Fin 3)) [0, 2, 0] [0, 0] ∧
    ElementaryMove (⊤ : AbstractSimplicialComplex (Fin 3)) [0, 0] [0] :=
  have hs : ({0, 1, 2} : Finset (Fin 3)) ∈ (⊤ : AbstractSimplicialComplex (Fin 3)) := ⟨0, by decide⟩
  ⟨.triangle [] [0] hs (by decide) (by decide) (by decide),
    .triangle [] [] hs (by decide) (by decide) (by decide), .repetition [] [] 0⟩

/-- Non-example. Without the triangle its middle vertex cannot be deleted. -/
theorem not_elementaryMove {K : AbstractSimplicialComplex (Fin 3)} (h : {0, 1, 2} ∉ K) :
    ¬ ElementaryMove K [0, 1, 2] [0, 2] := by
  intro h'
  generalize hp : ([0, 1, 2] : List (Fin 3)) = p at h'
  generalize ([0, 2] : List (Fin 3)) = q at h'
  cases h' with
  | repetition l r v =>
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at hp
      omega
    · simp at hp
      omega
    · have := congrArg List.length hp
      simp at this
      omega
  | @triangle l r s hs a b c ha hb hc =>
    rcases l with _ | ⟨x, l⟩
    · simp only [List.nil_append, List.cons.injEq] at hp
      obtain ⟨rfl, rfl, rfl, -⟩ := hp
      refine h ((K.isRelLowerSet_faces hs).2 ?_ ⟨0, by decide⟩)
      simp [Finset.insert_subset_iff, ha, hb, hc]
    · have := congrArg List.length hp
      simp at this
      omega

/-- The elementary moves generate homotopy: two edge paths with the same ends are homotopic in the
two-skeleton exactly when moves and inverse moves join their lists of vertices. -/
theorem eqvGen_support_iff_walkHomotopic {p q : (twoSkeleton K).Walk u v} :
    EqvGen (ElementaryMove K) p.support q.support ↔ WalkHomotopic (twoSkeleton K).cells p q :=
  eqvGen_support_iff

/-! ### The presentation -/

/-- Non-example. In a complex without edges an oriented edge runs from a vertex to itself. -/
theorem source_eq_target
    (e : OrientedEdge (⊥ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex) :
    e.source = e.target := by
  obtain ⟨v, w, _, ⟨x, rfl⟩, hv, hw⟩ := e
  exact (Finset.mem_singleton.1 hv).trans (Finset.mem_singleton.1 hw).symm

/-- The relators for a maximal tree present the edge-path group of a connected complex. -/
theorem nonempty_mulEquiv (hT : T ≤ (twoSkeleton K).toSimpleGraph) (hT' : T.IsTree) (v : V) :
    Nonempty (PresentedGroup (relators K.toPreAbstractSimplicialComplex T) ≃*
      EdgePathGroup (twoSkeleton K) v) :=
  ⟨presentation hT hT' v⟩

/-- Example. The presented group of an edge, which is its own maximal tree, is trivial. -/
theorem subsingleton_edge :
    Subsingleton (PresentedGroup (relators (⊤ : PreAbstractSimplicialComplex (Fin 2)) ⊤)) := by
  have h : MonoidHom.id (PresentedGroup (relators (⊤ : PreAbstractSimplicialComplex (Fin 2)) ⊤)) =
      1 := PresentedGroup.ext fun ⟨u, v, huv⟩ => by
    by_cases h : u = v
    · subst h
      exact of_self huv
    · exact of_tree _ h
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

/-- Example. The presented group of the boundary of a triangle, for the tree of two of its edges, is
infinite cyclic. -/
theorem exists_mulEquiv_int_triangle {V : Type} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hK : K.faces = {s | s.Nonempty ∧ s ⊂ {a, b, c}}) :
    ∃ φ : PresentedGroup (relators K (starGraph a)) ≃* Multiplicative ℤ,
      ∀ h, φ (.of ⟨b, c, h⟩) = Multiplicative.ofAdd 1 :=
  (Published3.SimplicialComplex.exists_mulEquiv_int hab hac hbc hK).imp fun _ hφ _ => by
    rw [Published3.SimplicialComplex.of_eq_edgeValue, hφ]

end Published2.SimplicialPathSanity

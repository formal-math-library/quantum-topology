/-
Tests for slides of graphs.
-/
import Canon.Published2.FatGraphMove
import Canon.Published2.GraphMap.Slide

/-!
# Tests for slides

Any edges that end at the start of an edge path slide along it.  The slide of a fat graph is a slide
of its graph.  The equivalences to and from the new graph undo each other up to backtracking: an
edge and its image have the same product of link variables.  The exchange of the petals of a rose is
computed after a slide.
-/

namespace Published2.GraphSlideTests

open Graph GraphSlide

variable {V L : Type*} {Γ Δ : LinkGraph V L} {S : Set L} {x y : V} {α : List L}

/-- Edges that end at the start of an edge path and are not in it can slide along it. -/
theorem exists_isSlide (hS : ∀ e ∈ S, Γ.target e = x) (hα : IsEdgePath Γ x α y)
    (h : ∀ e ∈ α, e ∉ S ∧ Γ.reverse e ∉ S) : ∃ Δ, IsSlide Γ Δ S x α y := by
  classical
  exact ⟨{ Γ with target := fun e => if e ∈ S then y else Γ.target e }, fun _ => rfl, hS,
    fun e he => if_pos he, fun e he => if_neg he, hα, h⟩

open Classical in
/-- A slide of a fat graph along an edge is a slide of its graph. -/
theorem isSlide_fatGraph (Γ : FatGraph V L) (a b : L) (hab : Γ.target a = Γ.target b)
    (h : Γ.next b ∉ Γ.next.arc a b) (h' : Γ.reverse (Γ.next b) ∉ Γ.next.arc a b) :
    IsSlide Γ.toLinkGraph (FatGraphMove.slide Γ a b hab h h').toLinkGraph (Γ.next.arc a b)
      (Γ.target b) [Γ.reverse (Γ.next b)] (Γ.source (Γ.next b)) := by
  have := Γ.finite_links
  refine ⟨fun _ => rfl, fun e he => ?_, fun e he => if_pos he, fun e he => if_neg he, ?_, ?_⟩
  · exact (Γ.target_eq_of_sameCycle
      (Equiv.Perm.sameCycle_of_mem_arc _ (Γ.sameCycle _ _ hab) he)).symm
  · exact ⟨(source_reverse _ _).trans (Γ.target_next b), rfl⟩
  · intro e he
    rw [List.mem_singleton.1 he, Γ.reverse_reverse]
    exact ⟨h', h⟩

/-- The two equivalences undo each other: an edge is sent to a path with the same product of link
variables. -/
theorem prod_mapPath_equivalence (h : IsSlide Γ Δ S x α y) {G : Type*} [Group G] {U : L → G}
    (hU : Γ.IsGraphConnection U) (e : L) :
    ((h.symm.equivalence.mapPath (h.equivalence.onEdge e)).map U).prod = U e := by
  classical
  have hinv : ∀ p : List L, ((inverse Γ p).map U).prod = ((p.map U).prod)⁻¹ := fun p => by
    induction p with
    | nil => simp [inverse]
    | cons e p ih => simp [inverse_cons, ih, eq_inv_of_mul_eq_one_right (hU e).1]
  have hr : inverse Δ = inverse Γ := funext fun p => by
    rw [inverse, inverse, funext h.reverse_eq]
  have hid : ∀ p : List L, (∀ e ∈ p, e ∉ S ∧ Γ.reverse e ∉ S) →
      h.symm.equivalence.mapPath p = p := fun p hp => by
    induction p with
    | nil => rfl
    | cons e p ih =>
      have he := hp e List.mem_cons_self
      rw [GraphMap.mapPath_cons, ih fun e he => hp e (List.mem_cons_of_mem _ he)]
      simp [IsSlide.equivalence, h.reverse_eq, he.1, he.2]
  have hα := hid α h.notMem
  have hα' := hid (inverse Γ α) fun e he => by
    have := h.symm.notMem e he
    rwa [h.reverse_eq] at this
  have h1 : h.equivalence.onEdge e = (if Γ.reverse e ∈ S then α else []) ++ e ::
      if e ∈ S then inverse Γ α else [] := rfl
  have h2 : h.symm.equivalence.onEdge e = (if Γ.reverse e ∈ S then inverse Γ α else []) ++ e ::
      if e ∈ S then α else [] := by
    simp only [IsSlide.equivalence, h.reverse_eq, hr, inverse_inverse]
  rw [h1, GraphMap.mapPath_append, GraphMap.mapPath_cons, h2]
  split_ifs <;> simp [hα, hα', hinv, GraphMap.mapPath_nil]

/-- A slide does not change what a map does to the vertices. -/
theorem onVertex_conjugate (h : IsSlide Γ Δ S x α y) (f : GraphMap Γ Γ) :
    (h.conjugate f).onVertex = f.onVertex := rfl

/-- The rose with two petals: the oriented edges `(p, true)` and `(p, false)` run round the petal
`p` in both directions. -/
def rose : LinkGraph Unit (Bool × Bool) where
  reverse e := (e.1, !e.2)
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()

/-- In the rose the end of one petal slides along the other one. -/
theorem isSlide_rose : IsSlide rose rose {(true, true)} () [(false, true)] () :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, by simp [rose]⟩

/-- The exchange of the petals of the rose. -/
def exchange : GraphMap rose rose where
  onVertex v := v
  onEdge e := [(!e.1, e.2)]
  isEdgePath_onEdge _ := ⟨rfl, rfl⟩
  onEdge_reverse _ := rfl

/-- The exchange of the petals `a` and `b` after the slide of `a` along `b`: the petal `a` is sent
to `b a b⁻¹` and `b` to `a b⁻¹`. -/
theorem conjugate_exchange :
    (isSlide_rose.conjugate exchange).onEdge (true, true) =
        [(false, true), (true, true), (false, false)] ∧
      (isSlide_rose.conjugate exchange).onEdge (false, true) = [(true, true), (false, false)] := by
  simp [IsSlide.conjugate, IsSlide.equivalence, GraphMap.comp, GraphMap.mapPath, exchange, rose,
    inverse]

end Published2.GraphSlideTests

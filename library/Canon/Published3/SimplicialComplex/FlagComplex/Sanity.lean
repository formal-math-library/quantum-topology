import Canon.Lemmas.Links3.SimplicialComplex.OneSkeleton
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.Published2.OrderComplex
import Canon.Published3.SimplicialComplex.FlagComplex
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Tests for the flag complex of a graph

The flag complex is the largest simplicial complex with the graph as one-skeleton. A complete graph
gives a full simplex, a square has no triangles, and the boundary of a triangle is no flag complex.
The order complex of a partially ordered set is a flag complex, and so are the line, for the Cayley
graph of the integers, and the complexes of pairwise compatible arcs on a surface.
-/

namespace Published3.SimplicialComplex.FlagComplexSanity

open Published2.OrderComplex (orderComplex)

variable {V : Type*}

/-- The one-skeleton of the flag complex is the graph. -/
theorem oneSkeleton_flagComplex (Γ : SimpleGraph V) :
    ∃ e : oneSkeleton (flagComplex Γ).toPreAbstractSimplicialComplex ≃g Γ, ∀ v, e v = v := by
  classical
  refine ⟨⟨Equiv.subtypeUnivEquiv (flagComplex Γ).singleton_mem, fun {v w} => ?_⟩, fun _ => rfl⟩
  refine ⟨fun h => ⟨fun e => h.ne (congrArg Subtype.val e), {v.1, w.1}, ⟨?_, ?_⟩, ?_, ?_⟩,
    fun ⟨hne, s, hs, hv, hw⟩ => hs.2 hv hw (Subtype.coe_ne_coe.2 hne)⟩
  · exact Finset.insert_nonempty _ _
  · rw [Finset.coe_pair]
    exact SimpleGraph.isClique_pair.2 fun _ => h
  · simp
  · simp

/-- It is the largest complex whose edges are edges of the graph. -/
theorem le_flagComplex_iff (Γ : SimpleGraph V) (K : PreAbstractSimplicialComplex V) :
    K ≤ (flagComplex Γ).toPreAbstractSimplicialComplex ↔
      ∀ v w, (oneSkeleton K).Adj v w → Γ.Adj v w :=
  ⟨fun h _ _ ⟨hne, _, hs, hv, hw⟩ => (h hs).2 hv hw (Subtype.coe_ne_coe.2 hne),
  fun h s hs => ⟨(K.isRelLowerSet_faces hs).1, fun v hv w hw hne =>
    h ⟨v, mem_vertices hs hv⟩ ⟨w, mem_vertices hs hw⟩
      ⟨fun e => hne (congrArg Subtype.val e), s, hs, hv, hw⟩⟩⟩

/-- Two different vertices span a simplex when they are adjacent. -/
theorem pair_mem_iff (Γ : SimpleGraph (Fin 3)) (v w : Fin 3) :
    {v, w} ∈ (flagComplex Γ).faces ↔ v = w ∨ Γ.Adj v w := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hne => h.2 (by simp) (by simp) hne, fun h => ?_⟩
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  simpa [SimpleGraph.isClique_pair, ← or_iff_not_imp_left] using h

/-- The flag complex of the complete graph with three vertices is a triangle with its interior. -/
theorem univ_mem_flagComplex_top : (Finset.univ : Finset (Fin 3)) ∈ (flagComplex ⊤).faces :=
  ⟨Finset.univ_nonempty, fun _ _ _ _ h => h⟩

/-- The flag complex of a complete graph is the full simplex. -/
theorem flagComplex_top : flagComplex (⊤ : SimpleGraph V) = ⊤ :=
  AbstractSimplicialComplex.ext (Set.ext fun _ => and_iff_left fun _ _ _ _ h => h)

/-- Three vertices in a row on a square do not span a simplex, although two of the three pairs are
edges. -/
theorem mem_flagComplex_square : {0, 1} ∈ flagComplex (SimpleGraph.cycleGraph 4) ∧
    {1, 2} ∈ flagComplex (SimpleGraph.cycleGraph 4) ∧
    {0, 1, 2} ∉ flagComplex (SimpleGraph.cycleGraph 4) := by
  have h (v w : Fin 4) (hvw : (SimpleGraph.cycleGraph 4).Adj v w) :
      {v, w} ∈ flagComplex (SimpleGraph.cycleGraph 4) :=
    ⟨Finset.insert_nonempty _ _, by simpa [SimpleGraph.isClique_pair] using fun _ => hvw⟩
  refine ⟨h 0 1 (by decide), h 1 2 (by decide), fun h => ?_⟩
  have h1 : (SimpleGraph.cycleGraph 4).Adj 0 2 := h.2 (by simp) (by simp) (by decide)
  revert h1
  decide

/-- The flag complex of a graph without edges consists of its vertices. -/
theorem flagComplex_bot (s : Finset V) : s ∈ (flagComplex ⊥).faces ↔ ∃ v, s = {v} := by
  refine ⟨fun ⟨⟨v, hv⟩, h⟩ => ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩⟩, ?_⟩
  · by_contra hne
    exact h hw hv hne
  · rintro ⟨v, rfl⟩
    exact (flagComplex ⊥).singleton_mem v

/-- The boundary of a triangle is not the flag complex of a graph. -/
theorem ne_boundary_triangle (Γ : SimpleGraph (Fin 3)) :
    (flagComplex Γ).faces ≠ {s | s.Nonempty ∧ s ≠ Finset.univ} := by
  intro h
  have hadj (i j : Fin 3) (hij : i ≠ j) : Γ.Adj i j := by
    have h2 : ({i, j} : Finset (Fin 3)) ∈ (flagComplex Γ).faces := by
      rw [h]
      exact ⟨Finset.insert_nonempty _ _, by revert i j; decide⟩
    exact h2.2 (by simp) (by simp) hij
  have h3 : (Finset.univ : Finset (Fin 3)) ∈ (flagComplex Γ).faces :=
    ⟨Finset.univ_nonempty, fun i _ j _ hij => hadj i j hij⟩
  rw [h] at h3
  exact h3.2 rfl

/-- The order complex of a partially ordered set is the flag complex of the graph of its comparable
pairs. -/
theorem orderComplex_eq_flagComplex (P : Type*) [PartialOrder P] :
    orderComplex P = flagComplex (SimpleGraph.fromRel fun x y : P => x ≤ y) := by
  refine AbstractSimplicialComplex.ext (Set.ext fun s => and_congr_right fun _ => ?_)
  refine forall₄_congr fun x _ y _ => ?_
  exact ⟨fun h hne => ⟨hne, h hne⟩, fun h hne => (h hne).2⟩

/-- For the graph of a symmetric relation this is the complex of the relation that defines the
complexes of arcs on a surface. -/
theorem flagComplex_eq_cliqueFaces (r : V → V → Prop) [hr : Std.Symm r] :
    flagComplex (SimpleGraph.fromRel r) = MarkedSurface.cliqueFaces r := by
  refine AbstractSimplicialComplex.ext (Set.ext fun s => and_congr_right fun _ => ?_)
  refine forall₄_congr fun a _ b _ => forall_congr' fun hab => ?_
  rw [SimpleGraph.fromRel_adj, and_iff_right hab]
  exact or_iff_left_of_imp fun h => hr.symm _ _ h

/-- For a set `I` of elements of a group with `1 ∈ I`, for instance the simple elements of a Garside
group, a simplex of the flag complex of the Cayley graph is a set of elements of the group any two
of which differ by a member of `I`, on one side or the other. -/
theorem mem_flagComplex_mulCayley_iff {G : Type*} [Group G] {I : Set G} (h1 : 1 ∈ I)
    (s : Finset G) : s ∈ (flagComplex (SimpleGraph.mulCayley I)).faces ↔
      s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a⁻¹ * b ∈ I ∨ b⁻¹ * a ∈ I := by
  refine and_congr_right fun _ => forall₄_congr fun a _ b _ => ?_
  have key : (∃ g ∈ I, a * g = b ∨ a = b * g) ↔ a⁻¹ * b ∈ I ∨ b⁻¹ * a ∈ I := by
    constructor
    · rintro ⟨g, hg, rfl | rfl⟩ <;> simp [hg]
    · rintro (h | h)
      exacts [⟨_, h, .inl (by simp)⟩, ⟨_, h, .inr (by simp)⟩]
  rw [SimpleGraph.mulCayley_adj', key]
  by_cases hab : a = b
  · simp [hab, h1]
  · simp [hab]

/-- The flag complex of the Cayley graph of the integers for the generator `1` is the line: its
simplices are the integers and the pairs of neighbours. -/
theorem mem_flagComplex_int_iff (s : Finset ℤ) :
    s ∈ (flagComplex (SimpleGraph.addCayley {(1 : ℤ)})).faces ↔
      ∃ n, s = {n} ∨ s = {n, n + 1} := by
  have hadj (m n : ℤ) : (SimpleGraph.addCayley {(1 : ℤ)}).Adj m n ↔ m + 1 = n ∨ m = n + 1 := by
    rw [SimpleGraph.addCayley_adj']
    simp only [Set.mem_singleton_iff, exists_eq_left]
    omega
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨s.min' hne, ?_⟩
    have hmin (x : ℤ) (hx : x ∈ s) : x = s.min' hne ∨ x = s.min' hne + 1 := by
      by_cases hxm : x = s.min' hne
      · exact .inl hxm
      · have h1 := (hadj _ _).1 (h (s.min'_mem hne) hx (Ne.symm hxm))
        have h2 := s.min'_le x hx
        omega
    by_cases h1 : s.min' hne + 1 ∈ s
    · refine .inr (Finset.ext fun x => ?_)
      rw [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hmin x, ?_⟩
      rintro (hx | hx) <;> rw [hx]
      exacts [s.min'_mem hne, h1]
    · refine .inl (Finset.eq_singleton_iff_unique_mem.2 ⟨s.min'_mem hne, fun x hx => ?_⟩)
      exact (hmin x hx).resolve_right fun h => h1 (h ▸ hx)
  · rintro ⟨n, rfl | rfl⟩
    · exact (flagComplex _).singleton_mem n
    · refine ⟨Finset.insert_nonempty _ _, ?_⟩
      simp [hadj]

end Published3.SimplicialComplex.FlagComplexSanity

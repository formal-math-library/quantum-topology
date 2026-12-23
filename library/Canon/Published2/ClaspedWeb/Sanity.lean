import Canon.Published2.ClaspedWeb
import Canon.Skein.TQFT.ColouringBasisVector.ClaspedUniqueness

/-!
# Tests for the basis webs of clasped web spaces

Examples: a web of `B(2, 3, 4, 5)`, the case drawn in the source; two nested arcs form the only web
of `B(2, 2)`.
Non-example: two neighbouring arcs are not in `B(2, 2)`.
Properties: the webs of `B(n₁, …, n_k)` span the clasped web space; clasps of one point each forbid
nothing; a single clasp with points leaves no web; three clasps of sizes `a`, `b`, `c` have exactly
one web, the trivalent vertex, when the sum is even and none is greater than the sum of the others,
and no web otherwise.
-/

namespace Published2.ClaspedWebSanity

open ClaspedWeb Spider

/-- The web on clasps of sizes `2`, `3`, `4`, `5` in which each clasp is joined to the next ones. -/
private def web : CrossinglessMatching 14 :=
  ⟨![13, 2, 1, 12, 5, 4, 11, 10, 9, 8, 7, 6, 3, 0], by intro i; fin_cases i <;> rfl, by decide,
    by decide⟩

/-- Two neighbouring arcs. -/
private def neighbours : CrossinglessMatching 4 :=
  ⟨![1, 0, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- A web of `B(2, 3, 4, 5)`. -/
theorem web_mem : web ∈ basisWebs [2, 3, 4, 5] := by
  change CrossinglessMatching.IsClasped [2, 3, 4, 5] web
  unfold CrossinglessMatching.IsClasped CrossinglessMatching.SameClasp
  decide

/-- Two nested arcs between two clasps of two points have no U-turn. -/
theorem rainbow_mem : CrossinglessMatching.rainbow 2 ∈ basisWebs [2, 2] := by
  change CrossinglessMatching.IsClasped [2, 2] (CrossinglessMatching.rainbow 2)
  unfold CrossinglessMatching.IsClasped CrossinglessMatching.SameClasp
  decide

/-- Two neighbouring arcs are U-turns of two clasps of two points. -/
theorem neighbours_notMem : neighbours ∉ basisWebs [2, 2] := by
  change ¬ CrossinglessMatching.IsClasped [2, 2] neighbours
  unfold CrossinglessMatching.IsClasped CrossinglessMatching.SameClasp
  decide

/-- The basis webs span the clasped web space. -/
theorem supported_basisWebs (R : Type*) [CommRing R] (ns : List ℕ) :
    Submodule.span R ((fun w => Finsupp.single w (1 : R)) '' basisWebs ns) =
      CrossinglessMatching.claspedWebSpace R ns :=
  (Finsupp.supported_eq_span_single R _).symm

/-- A single clasp with points leaves no web. -/
theorem basisWebs_singleton {n : ℕ} (hn : 0 < n) : basisWebs [n] = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
  exact hw ⟨0, by simpa using hn⟩ ⟨0, by simp, by simp, by simp, by simp [hn], by simp⟩

/-- Clasps of one point each forbid nothing. -/
theorem basisWebs_ones : basisWebs [1, 1, 1, 1] = Set.univ := by
  have key : ∀ i j : Fin 4, CrossinglessMatching.SameClasp [1, 1, 1, 1] i j → i = j := by
    unfold CrossinglessMatching.SameClasp
    decide
  exact Set.eq_univ_of_forall fun w i h => w.ne_self i (key _ _ h).symm

/-- Three clasps have a web, the strands of a trivalent vertex, exactly when their sizes satisfy the
triangle inequalities and have an even sum. -/
theorem basisWebs_three_nonempty (a b c : ℕ) :
    (basisWebs [a, b, c]).Nonempty ↔ c ≤ a + b ∧ b ≤ a + c ∧ a ≤ b + c ∧ Even (a + b + c) :=
  CrossinglessMatching.exists_isClasped_iff a b c

/-- Three clasps have at most one web. -/
theorem basisWebs_three_subsingleton (a b c : ℕ) : (basisWebs [a, b, c]).Subsingleton := by
  intro v hv w hw
  obtain ⟨hc, hb, ha, he⟩ := (CrossinglessMatching.exists_isClasped_iff a b c).1 ⟨v, hv⟩
  rw [CrossinglessMatching.eq_vertexMatching_of_isClasped hc hb ha he v hv,
    CrossinglessMatching.eq_vertexMatching_of_isClasped hc hb ha he w hw]

end Published2.ClaspedWebSanity

/-
Tests for pentagon moves.
-/
import Canon.Published3.PointConfiguration.ConvexPolygon.Sanity
import Canon.Published3.PointConfiguration.Flip.Sanity
import Canon.Published3.PointConfiguration.PentagonMove

/-!
# Tests for `Published3.PointConfiguration.IsPentagonMove`
-/

namespace Published3.PointConfiguration.PentagonMoveSanity

open FlipSanity

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E}

/-- Every side of the pentagon is a side of exactly one triangle of the triangulation at a given
corner. -/
theorem existsUnique_triangle {v : Fin 5 → J} (hv : Function.Injective v) (i j : Fin 5) :
    ∃! σ, σ ∈ pentagonFan v i ∧ {v j, v (j + 1)} ⊆ σ := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by simp⟩
  have hd : ∀ i k l : Fin 5, i + k = i + l ↔ k = l := by decide
  have h0 : ∀ i k : Fin 5, (i + k = i ↔ k = 0) ∧ (i = i + k ↔ k = 0) := by decide
  simp only [pentagonFan, Set.mem_insert_iff, Set.mem_singleton_iff, Set.insert_subset_iff,
    Set.singleton_subset_iff, add_assoc]
  fin_cases k
  on_goal 1 => refine ⟨_, ⟨.inl rfl, by simp⟩, ?_⟩
  on_goal 2 => refine ⟨_, ⟨.inl rfl, by simp⟩, ?_⟩
  on_goal 3 => refine ⟨_, ⟨.inr (.inl rfl), by simp⟩, ?_⟩
  on_goal 4 => refine ⟨_, ⟨.inr (.inr rfl), by simp⟩, ?_⟩
  on_goal 5 => refine ⟨_, ⟨.inr (.inr rfl), by simp⟩, ?_⟩
  all_goals
    rintro σ ⟨rfl | rfl | rfl, h⟩
    all_goals
      first
      | rfl
      | simp [hv.eq_iff, hd, h0] at h

/-- A circuit of some of the points is a circuit of all. -/
theorem isCircuit_image {ι : Type*} {v : ι → J} (hv : Function.Injective v) {P N : Set ι}
    (h : IsCircuit (p ∘ v) P N) : IsCircuit p (v '' P) (v '' N) := by
  refine ⟨(Set.disjoint_image_iff hv).2 h.disjoint, ?_, ?_⟩
  · rw [← Set.image_comp, ← Set.image_comp]
    exact h.nonempty_inter
  · rw [← Set.image_union]
    rintro _ ⟨x, hx, rfl⟩
    rw [← Set.image_singleton, ← Set.image_sdiff hv]
    exact (affineIndependent_equiv (Equiv.Set.image v _ hv)).1 (h.affineIndependent x hx)

/-- **The flip of a diagonal**: the quadrilateral `a b c d` has the crossing diagonals `a c` and
`b d`, each of which divides it into two triangles, and the other triangles `S` stay. -/
theorem isTwoTwoFlip_quadrilateral {a b c d : J} (hc : IsCircuit p {b, d} {a, c})
    (hn : [a, b, c, d].Nodup) {S : Set (Set J)}
    (hS : ∀ σ ∈ S, ¬{a, b, c} ⊆ σ ∧ ¬{a, c, d} ⊆ σ ∧ ¬{a, b, d} ⊆ σ ∧ ¬{b, c, d} ⊆ σ) :
    IsTwoTwoFlip p (S ∪ {{a, b, c}, {a, c, d}}) (S ∪ {{a, b, d}, {b, c, d}}) ∧
      IsTwoTwoFlip p (S ∪ {{a, b, d}, {b, c, d}}) (S ∪ {{a, b, c}, {a, c, d}}) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
  have e₁ : ({b, d} ∪ {a, c} : Set J) \ {b} = {a, c, d} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro h <;> aesop
  have e₂ : ({b, d} ∪ {a, c} : Set J) \ {d} = {a, b, c} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro h <;> aesop
  have e₃ : ({b, d} ∪ {a, c} : Set J) \ {a} = {b, c, d} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro h <;> aesop
  have e₄ : ({b, d} ∪ {a, c} : Set J) \ {c} = {a, b, d} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro h <;> aesop
  have h₁ : {σ | ∃ x ∈ ({b, d} : Set J), ∃ τ ∈ ({∅} : Set (Set J)),
      σ = ({b, d} ∪ {a, c}) \ {x} ∪ τ} ∪ S = S ∪ {{a, b, c}, {a, c, d}} := by
    ext σ
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      exists_eq_or_imp, exists_eq_left, Set.union_empty, e₁, e₂]
    tauto
  have h₂ : {σ | ∃ x ∈ ({a, c} : Set J), ∃ τ ∈ ({∅} : Set (Set J)),
      σ = ({b, d} ∪ {a, c}) \ {x} ∪ τ} ∪ S = S ∪ {{a, b, d}, {b, c, d}} := by
    ext σ
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      exists_eq_or_imp, exists_eq_left, Set.union_empty, e₃, e₄]
    tauto
  rw [← h₁, ← h₂]
  refine ⟨⟨_, _, Set.ncard_pair hbd, Set.ncard_pair hac, isFlip_join hc (Set.singleton_nonempty _)
    (by simp) ?_⟩, ⟨_, _, Set.ncard_pair hac, Set.ncard_pair hbd, ?_⟩⟩
  · rintro σ hσ x (rfl | rfl)
    · rw [e₁]; exact (hS σ hσ).2.1
    · rw [e₂]; exact (hS σ hσ).1
  · rw [Set.union_comm {b, d} {a, c}]
    refine isFlip_join (IsCircuit.symm hc) (Set.singleton_nonempty _) (by simp) ?_
    rw [Set.union_comm {a, c} {b, d}]
    rintro σ hσ x (rfl | rfl)
    · rw [e₃]; exact (hS σ hσ).2.2.2
    · rw [e₄]; exact (hS σ hσ).2.2.1

/-- The corners of a convex polygon are different. -/
theorem injective {v : Fin 5 → J} (h : IsConvexPolygon (p ∘ v)) : Function.Injective v := by
  intro i j hij
  by_contra hne
  exact ConvexPolygonSanity.notMem_convexHull h i
    (subset_convexHull ℝ _ ⟨j, Ne.symm hne, congrArg p hij.symm⟩)

/-- The quadrilateral without the corner `i + 1` has the crossing diagonals from `i` to `i + 3` and
from `i + 2` to `i + 4`. -/
theorem isCircuit_pentagon {v : Fin 5 → J} (h : IsConvexPolygon (p ∘ v)) (i : Fin 5) :
    IsCircuit p {v (i + 2), v (i + 4)} {v i, v (i + 3)} := by
  have key : IsCircuit (p ∘ v) {i + 2, i + 4} {i, i + 3} := by
    have hc {i j k l : Fin 5} := ConvexPolygonSanity.isCircuit h (i := i) (j := j) (k := k) (l := l)
    fin_cases i
    · exact IsCircuit.symm (hc (i := 0) (j := 2) (k := 3) (l := 4) (by decide) (by decide)
        (by decide))
    · simpa [Set.pair_comm] using hc (i := 0) (j := 1) (k := 3) (l := 4) (by decide) (by decide)
        (by decide)
    · simpa [Set.pair_comm] using IsCircuit.symm (hc (i := 0) (j := 1) (k := 2) (l := 4) (by decide)
        (by decide) (by decide))
    · simpa [Set.pair_comm] using hc (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
        (by decide)
    · simpa [Set.pair_comm] using hc (i := 1) (j := 2) (k := 3) (l := 4) (by decide) (by decide)
        (by decide)
  simpa [Set.image_pair] using isCircuit_image (injective h) key

/-- The flip of a diagonal leads from the triangulation at a corner of a pentagon to those at the
two opposite corners, and back. -/
theorem isTwoTwoFlip {v : Fin 5 → J} (h : IsConvexPolygon (p ∘ v)) {X : Set (Set J)}
    (h₃ : ∀ σ ∈ X, σ.ncard = 3) {i : Fin 5} (hX : Disjoint X (pentagonFan v i))
    (hX' : Disjoint X (pentagonFan v (i + 2))) :
    IsTwoTwoFlip p (X ∪ pentagonFan v i) (X ∪ pentagonFan v (i + 2)) ∧
      IsTwoTwoFlip p (X ∪ pentagonFan v (i + 2)) (X ∪ pentagonFan v i) := by
  have hv := injective h
  have hc := isCircuit_pentagon h i
  have e : ∀ i : Fin 5, i + 2 + 1 = i + 3 ∧ i + 2 + 2 = i + 4 ∧ i + 2 + 3 = i ∧
      i + 2 + 4 = i + 1 := by
    decide
  obtain ⟨e₁, e₂, e₃, e₄⟩ := e i
  have hn : [v i, v (i + 2), v (i + 3), v (i + 4)].Nodup := by
    have : ∀ i : Fin 5, [i, i + 2, i + 3, i + 4].Nodup := by decide
    exact (this i).map hv
  have hf : pentagonFan v (i + 2) = {{v i, v (i + 1), v (i + 2)}, {v i, v (i + 2), v (i + 4)},
      {v (i + 2), v (i + 3), v (i + 4)}} := by
    have h₁ : ({v (i + 2), v (i + 4), v i} : Set J) = {v i, v (i + 2), v (i + 4)} := by
      ext; simp; tauto
    have h₂ : ({v (i + 2), v i, v (i + 1)} : Set J) = {v i, v (i + 1), v (i + 2)} := by
      ext; simp; tauto
    rw [pentagonFan, e₁, e₂, e₃, e₄, h₁, h₂]
    ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have key {j k l : Fin 5} (hj : j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ l ≠ i ∧ l ≠ i + 1 ∧ l ≠ i + 2)
      (ht : {v j, v k, v l} ∈ pentagonFan v i ∪ pentagonFan v (i + 2)) (σ : Set J)
      (hσ : σ ∈ X ∪ {{v i, v (i + 1), v (i + 2)}}) : ¬{v j, v k, v l} ⊆ σ := by
    intro hts
    rcases hσ with hσ | rfl
    · have h3 : ({v j, v k, v l} : Set J).ncard = 3 := Set.ncard_eq_three.2
        ⟨_, _, _, hv.ne hj.1, hv.ne hj.2.1, hv.ne hj.2.2.1, rfl⟩
      have : {v j, v k, v l} = σ := Set.eq_of_subset_of_ncard_le hts (by rw [h3, h₃ σ hσ])
        (Set.finite_of_ncard_ne_zero (by rw [h₃ σ hσ]; decide))
      subst this
      exact ht.elim (Set.disjoint_left.1 hX hσ) (Set.disjoint_left.1 hX' hσ)
    · have hl : v l ∈ ({v i, v (i + 1), v (i + 2)} : Set J) := hts (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hv.eq_iff] at hl
      tauto
  have hd : ∀ i : Fin 5,
      (i ≠ i + 2 ∧ i ≠ i + 3 ∧ i + 2 ≠ i + 3 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 1 ∧ i + 3 ≠ i + 2) ∧
      (i ≠ i + 3 ∧ i ≠ i + 4 ∧ i + 3 ≠ i + 4 ∧ i + 4 ≠ i ∧ i + 4 ≠ i + 1 ∧ i + 4 ≠ i + 2) ∧
      (i ≠ i + 2 ∧ i ≠ i + 4 ∧ i + 2 ≠ i + 4 ∧ i + 4 ≠ i ∧ i + 4 ≠ i + 1 ∧ i + 4 ≠ i + 2) ∧
      (i + 2 ≠ i + 3 ∧ i + 2 ≠ i + 4 ∧ i + 3 ≠ i + 4 ∧ i + 4 ≠ i ∧ i + 4 ≠ i + 1 ∧
        i + 4 ≠ i + 2) := by
    decide
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hd i
  have h₀ := isTwoTwoFlip_quadrilateral hc hn fun σ hσ =>
    ⟨key d₁ (.inl (by simp [pentagonFan])) σ hσ, key d₂ (.inl (by simp [pentagonFan])) σ hσ,
      key d₃ (.inr (by simp [hf])) σ hσ, key d₄ (.inr (by simp [hf])) σ hσ⟩
  rwa [Set.union_assoc, Set.union_assoc, Set.singleton_union, Set.singleton_union, ← hf] at h₀

/-- **A pentagon move takes sequences of flips to sequences of flips**, and conversely. -/
theorem isChain_isTwoTwoFlip_iff {s s' : List (Set (Set J))} (h : IsPentagonMove p s s')
    (h₃ : ∀ T ∈ s, ∀ σ ∈ T, σ.ncard = 3) :
    s.IsChain (IsTwoTwoFlip p) ↔ s'.IsChain (IsTwoTwoFlip p) := by
  obtain ⟨v, X, l, r, hv, hX, rfl, rfl⟩ := h
  have hX₃ : ∀ σ ∈ X, σ.ncard = 3 := fun σ hσ => h₃ (X ∪ pentagonFan v 0) (by simp) σ (.inl hσ)
  have f (i : Fin 5) := isTwoTwoFlip hv hX₃ (hX i) (hX (i + 2))
  have h₀₂ : IsTwoTwoFlip p (X ∪ pentagonFan v 0) (X ∪ pentagonFan v 2) := (f 0).1
  have h₂₄ : IsTwoTwoFlip p (X ∪ pentagonFan v 2) (X ∪ pentagonFan v 4) := (f 2).1
  have h₄₁ : IsTwoTwoFlip p (X ∪ pentagonFan v 4) (X ∪ pentagonFan v 1) := (f 4).1
  have h₀₃ : IsTwoTwoFlip p (X ∪ pentagonFan v 0) (X ∪ pentagonFan v 3) := (f 3).2
  have h₃₁ : IsTwoTwoFlip p (X ∪ pentagonFan v 3) (X ∪ pentagonFan v 1) := (f 1).2
  simp [List.isChain_append, h₀₂, h₂₄, h₄₁, h₀₃, h₃₁]

/-- The two sequences begin and end alike, and one of them makes one more flip. -/
theorem length_eq {s s' : List (Set (Set J))} (h : IsPentagonMove p s s') :
    s.length = s'.length + 1 ∧ s.head? = s'.head? ∧ s.getLast? = s'.getLast? := by
  obtain ⟨v, X, l, r, hv, hX, rfl, rfl⟩ := h
  refine ⟨by simp; omega, ?_, ?_⟩
  · cases l <;> simp
  · cases r using List.reverseRecOn <;> simp [← List.append_assoc]

/-- The reversed sequences are related by a pentagon move as well. -/
theorem reverse {s s' : List (Set (Set J))} (h : IsPentagonMove p s s') :
    IsPentagonMove p s.reverse s'.reverse := by
  obtain ⟨v, X, l, r, hv, hX, rfl, rfl⟩ := h
  have hf (i : Fin 5) : pentagonFan (fun j => v (1 - j)) i = pentagonFan v (1 - i) := by
    have e : ∀ i : Fin 5, 1 - (i + 1) = 1 - i + 4 ∧ 1 - (i + 2) = 1 - i + 3 ∧
      1 - (i + 3) = 1 - i + 2 ∧ 1 - (i + 4) = 1 - i + 1 := by decide
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e i
    simp only [pentagonFan, e₁, e₂, e₃, e₄]
    rw [Set.pair_comm (v (1 - i + 4)) (v (1 - i + 3)),
      Set.pair_comm (v (1 - i + 3)) (v (1 - i + 2)), Set.pair_comm (v (1 - i + 2)) (v (1 - i + 1))]
    ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨fun i => v (1 - i), X, r.reverse, l.reverse, ⟨?_, fun i => ?_⟩, fun i => hf i ▸ hX _,
    ?_, ?_⟩
  · rw [← hv.finrank_vectorSpan, ← (Equiv.subLeft (1 : Fin 5)).surjective.range_comp (p ∘ v)]
    rfl
  · have e : ∀ i : Fin 5, 1 - finRotate 5 i = -i ∧ 1 - i = finRotate 5 (-i) := by decide
    obtain ⟨f, h₁, h₂, h₃⟩ := hv.exists_side (-i)
    refine ⟨f, by simpa [(e i).2] using h₂, by simpa [(e i).1] using h₁, fun j hj hj' => h₃ _ ?_ ?_⟩
    · rw [← (e i).1]; exact fun h => hj' (sub_right_injective h)
    · rw [← (e i).2]; exact fun h => hj (sub_right_injective h)
  · rw [hf, hf, hf, hf]
    simp
  · rw [hf, hf, hf]
    simp

/-- **Example**: five points on a parabola are the corners of a convex pentagon, and its five
triangulations give a pentagon move. -/
theorem isPentagonMove_parabola : IsPentagonMove (fun i : Fin 5 => ((i : ℝ), (i : ℝ) ^ 2))
    [{{0, 1, 2}, {0, 2, 3}, {0, 3, 4}}, {{2, 3, 4}, {0, 2, 4}, {0, 1, 2}},
      {{0, 1, 4}, {1, 2, 4}, {2, 3, 4}}, {{1, 2, 3}, {1, 3, 4}, {0, 1, 4}}]
    [{{0, 1, 2}, {0, 2, 3}, {0, 3, 4}}, {{0, 3, 4}, {0, 1, 3}, {1, 2, 3}},
      {{1, 2, 3}, {1, 3, 4}, {0, 1, 4}}] := by
  have r (a b c : Fin 5) : ({a, b, c} : Set (Fin 5)) = {b, c, a} := by ext; simp; tauto
  refine ⟨id, ∅, [], [], ConvexPolygonSanity.isConvexPolygon_parabola (by decide), by simp, ?_, ?_⟩
  · simp only [List.nil_append, List.append_nil, Set.empty_union]
    change _ = [{{0, 1, 2}, {0, 2, 3}, {0, 3, 4}}, {{2, 3, 4}, {2, 4, 0}, {2, 0, 1}},
      {{4, 0, 1}, {4, 1, 2}, {4, 2, 3}}, {{1, 2, 3}, {1, 3, 4}, {1, 4, 0}}]
    rw [r 2 4 0, r 4 0 2, r 2 0 1, r 1 4 0, r 4 0 1, r 4 1 2, r 4 2 3]
  · simp only [List.nil_append, List.append_nil, Set.empty_union]
    change _ = [{{0, 1, 2}, {0, 2, 3}, {0, 3, 4}}, {{3, 4, 0}, {3, 0, 1}, {3, 1, 2}},
      {{1, 2, 3}, {1, 3, 4}, {1, 4, 0}}]
    rw [r 3 4 0, r 4 0 3, r 3 0 1, r 3 1 2, r 1 4 0, r 4 0 1]

/-- The pentagon has to be convex: there are no pentagon moves when all points are equal. -/
theorem not_isPentagonMove_const (x : E) (s s' : List (Set (Set J))) :
    ¬ IsPentagonMove (fun _ => x) s s' := by
  rintro ⟨v, X, l, r, hv, -⟩
  exact (ConvexPolygonSanity.notMem_convexHull hv 0) (subset_convexHull ℝ _ ⟨1, by decide, rfl⟩)

/-- The triangulation changes at each step. -/
theorem not_isPentagonMove_replicate (T : Set (Set J)) :
    ¬ IsPentagonMove p [T, T, T, T] [T, T, T] := by
  rintro ⟨v, X, l, r, hv, hX, hs, -⟩
  have hl : l = [] := by
    have := congrArg List.length hs
    simp at this
    exact List.length_eq_zero_iff.1 (by omega)
  subst hl
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
  have h : {v 0, v 2, v 3} ∈ X ∪ pentagonFan v 2 := by
    rw [← hs.2.1, hs.1]
    exact .inr (by simp [pentagonFan])
  rcases h with h | h | h | h
  · exact Set.disjoint_left.1 (hX 0) h (by simp [pentagonFan])
  · simpa [(injective hv).eq_iff] using (h ▸ by simp : v 0 ∈ ({v 2, v (2 + 1), v (2 + 2)} : Set J))
  · simpa [(injective hv).eq_iff] using (h ▸ by simp : v 3 ∈ ({v 2, v (2 + 2), v (2 + 3)} : Set J))
  · simpa [(injective hv).eq_iff] using (h ▸ by simp : v 3 ∈ ({v 2, v (2 + 3), v (2 + 4)} : Set J))

end Published3.PointConfiguration.PentagonMoveSanity

/-
Tests of the boundary cycle of a triangulated surface.
-/
import Canon.Published2.Pseudomanifold.BoundaryCycle
import Canon.Published2.Pseudomanifold.Boundary.Sanity
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the boundary cycle

Examples: a triangle, two triangles with a common edge, a disc of three triangles around a vertex.
No cyclic list is the boundary cycle of the surface of a tetrahedron, which is closed, nor of two
disjoint triangles, whose boundary has two components.  First properties: the vertices of the cycle
are the boundary vertices, its length is the number of boundary edges, and the cycle can be started
at another vertex and run through backwards.
-/

namespace Published2.BoundaryCycleSanity

open Published2.Pseudomanifold Published2.PseudomanifoldSanity

/-- The condition on the edges, with finite sets. -/
theorem isBoundaryCycle_iff {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) {m : ℕ}
    (c : ZMod m → V) :
    IsBoundaryCycle K c ↔ 3 ≤ m ∧ Function.Injective c ∧
      ∀ e : Finset V, e ∈ boundary K 2 ∧ e.card = 2 ↔ ∃ i, e = {c i, c (i + 1)} := by
  simp only [IsBoundaryCycle, ← Finset.coe_pair, Finset.coe_inj]

/-! ### Examples -/

/-- A cyclic list of three vertices. -/
def three {V : Type*} (u v w : V) : ZMod 3 → V := ![u, v, w]

/-- A cyclic list of four vertices. -/
def four {V : Type*} (u v w x : V) : ZMod 4 → V := ![u, v, w, x]

/-- The boundary cycle of a triangle runs through its three vertices. -/
theorem triangle (K : PreAbstractSimplicialComplex (Fin 3))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ t ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))), s ⊆ t) :
    IsBoundaryCycle K (three 0 1 2) := by
  rw [eq_spanned hK, isBoundaryCycle_iff]
  decide

/-- The list that runs twice around a triangle is not its boundary cycle. -/
theorem triangle_twice (K : PreAbstractSimplicialComplex (Fin 3)) (c : ZMod 6 → Fin 3)
    (hc : ∀ i, c (i + 3) = c i) : ¬ IsBoundaryCycle K c :=
  fun h => absurd (h.2.1 (hc 0)) (by decide)

/-- Two triangles `012` and `123` with the common edge `12`: the boundary cycle runs through
`0, 1, 3, 2` in this order, and not in the order `0, 1, 2, 3`. -/
theorem two_triangles (K : PreAbstractSimplicialComplex (Fin 4))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))), s ⊆ t) :
    IsBoundaryCycle K (four 0 1 3 2) ∧ ¬ IsBoundaryCycle K (four 0 1 2 3) := by
  rw [eq_spanned hK, isBoundaryCycle_iff, isBoundaryCycle_iff]
  decide

/-- A disc made of three triangles around the vertex `0`: the boundary cycle runs through the other
three vertices. -/
theorem disc (K : PreAbstractSimplicialComplex (Fin 4))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 3, 1}} : Finset (Finset (Fin 4))), s ⊆ t) :
    IsBoundaryCycle K (three 1 2 3) := by
  rw [eq_spanned hK, isBoundaryCycle_iff]
  decide

/-- The surface of a tetrahedron is closed and has no boundary cycle. -/
theorem sphere (K : PreAbstractSimplicialComplex (Fin 4))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))), s ⊆ t)
    {m : ℕ} (c : ZMod m → Fin 4) : ¬ IsBoundaryCycle K c := by
  intro h
  rw [isBoundaryCycle_iff] at h
  exact (PseudomanifoldSanity.sphere K hK _).1 ((h.2.2 {c 0, c (0 + 1)}).2 ⟨0, rfl⟩).1

/-- Two disjoint triangles have no boundary cycle: their boundary has two components. -/
theorem disjoint_triangles (K : PreAbstractSimplicialComplex (Fin 6))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))), s ⊆ t)
    {m : ℕ} (c : ZMod m → Fin 6) : ¬ IsBoundaryCycle K c := by
  intro h
  rw [isBoundaryCycle_iff] at h
  have hb : ∀ e : Finset (Fin 6), e ∈ boundary K 2 → e ⊆ {0, 1, 2} ∨ e ⊆ {3, 4, 5} := by
    intro e he
    obtain ⟨-, t, ht, het⟩ := (hK e).1 (boundary_le K 2 he)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl het
    · exact Or.inr het
  have h0 : ({0, 1} : Finset (Fin 6)) ∈ boundary K 2 := by
    rw [eq_spanned hK]
    refine ⟨by decide, {0, 1}, by decide, subset_rfl, by decide, {0, 1, 2}, by decide, ?_⟩
    decide
  have h3 : ({3, 4} : Finset (Fin 6)) ∈ boundary K 2 := by
    rw [eq_spanned hK]
    refine ⟨by decide, {3, 4}, by decide, subset_rfl, by decide, {3, 4, 5}, by decide, ?_⟩
    decide
  obtain ⟨i, hi⟩ := (h.2.2 _).1 ⟨h0, by decide⟩
  obtain ⟨j, hj⟩ := (h.2.2 _).1 ⟨h3, by decide⟩
  have hn : ∀ n : ℕ, c (i + n) ∈ ({0, 1, 2} : Finset (Fin 6)) := by
    intro n
    induction n with
    | zero =>
      have : c i ∈ ({0, 1} : Finset (Fin 6)) := by simp [hi]
      rw [Nat.cast_zero, add_zero]
      revert this
      generalize c i = v
      revert v
      decide
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      rcases hb _ ((h.2.2 _).2 ⟨i + n, rfl⟩).1 with hs | hs
      · exact hs (by simp)
      · exfalso
        have hv : c (i + n) ∈ ({3, 4, 5} : Finset (Fin 6)) := hs (by simp)
        revert ih hv
        generalize c (i + n) = v
        revert v
        decide
  have hm : NeZero m := ⟨by have := h.1; omega⟩
  have h1 := hn (j - i).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
  have h2 : c j ∈ ({3, 4} : Finset (Fin 6)) := by simp [hj]
  revert h1 h2
  generalize c j = v
  revert v
  decide

/-! ### Properties -/

section Properties

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {m : ℕ} {c : ZMod m → V}

/-- The cycle can be started at another vertex. -/
theorem rotate (h : IsBoundaryCycle K c) (k : ZMod m) : IsBoundaryCycle K fun i => c (i + k) := by
  refine ⟨h.1, h.2.1.comp (add_left_injective k), fun e => (h.2.2 e).trans ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i - k, ?_⟩
    change _ = ({c (i - k + k), c (i - k + 1 + k)} : Set V)
    rw [hi, add_right_comm, sub_add_cancel]
  · rintro ⟨i, hi⟩
    exact ⟨i + k, by rw [hi, add_right_comm]⟩

/-- The cycle can be run through backwards. -/
theorem reverse (h : IsBoundaryCycle K c) : IsBoundaryCycle K fun i => c (-i) := by
  refine ⟨h.1, h.2.1.comp neg_injective, fun e => (h.2.2 e).trans ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨-(i + 1), ?_⟩
    change _ = ({c (- -(i + 1)), c (-(-(i + 1) + 1))} : Set V)
    rw [hi, neg_neg, show -(-(i + 1) + 1) = i by ring, Set.pair_comm]
  · rintro ⟨i, hi⟩
    refine ⟨-(i + 1), ?_⟩
    rw [hi, show -(i + 1) + 1 = -i by ring, Set.pair_comm]

/-- The vertices of the cycle are the boundary vertices. -/
theorem mem_range_iff (h : IsBoundaryCycle K c) (v : V) :
    v ∈ Set.range c ↔ {v} ∈ boundary K 2 := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    have he := ((h.2.2 {c i, c (i + 1)}).2 ⟨i, by simp⟩).1
    exact ((boundary K 2).isRelLowerSet_faces he).2 (by simp) (Finset.singleton_nonempty _)
  · intro hv
    obtain ⟨e, he, hve, hc⟩ := exists_of_mem_boundary hv
    obtain ⟨i, hi⟩ := (h.2.2 e).1 ⟨he, hc⟩
    have h1 : v ∈ (e : Set V) := Finset.singleton_subset_iff.1 hve
    rw [hi] at h1
    rcases h1 with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, rfl⟩

/-- Consecutive pairs at different places of the cycle are different edges. -/
theorem pair_injective (h : IsBoundaryCycle K c) :
    Function.Injective fun i => ({c i, c (i + 1)} : Set V) := by
  intro i j (hij : ({c i, c (i + 1)} : Set V) = {c j, c (j + 1)})
  have h2 : (2 : ZMod m) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 m).1 (by exact_mod_cast h0)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by have := h.1; omega)
  have h1 : c i ∈ ({c j, c (j + 1)} : Set V) := hij ▸ Set.mem_insert _ _
  rcases h1 with h1 | h1
  · exact h.2.1 h1
  · have h3 : c (i + 1) ∈ ({c j, c (j + 1)} : Set V) :=
      hij ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hi := h.2.1 h1
    rcases h3 with h3 | h3
    · exact absurd (by linear_combination h.2.1 h3 - hi) h2
    · exact add_right_cancel (h.2.1 h3)

/-- The length of the cycle is the number of boundary edges. -/
theorem ncard_boundary_edges (h : IsBoundaryCycle K c) :
    {e | e ∈ boundary K 2 ∧ e.card = 2}.ncard = m := by
  classical
  have hm : NeZero m := ⟨by have := h.1; omega⟩
  have he : {e | e ∈ boundary K 2 ∧ e.card = 2} =
      Set.range fun i => ({c i, c (i + 1)} : Finset V) := by
    ext e
    rw [Set.mem_ofPred_eq, h.2.2 e]
    simp only [← Finset.coe_pair, Finset.coe_inj, Set.mem_range, eq_comm]
  rw [he, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_zmod]
  intro i j hij
  refine pair_injective h ?_
  simpa only [Finset.coe_pair] using congrArg (fun e : Finset V => (e : Set V)) hij

/-- The boundary cycle is unique: another one starts at another vertex and has the same or the
opposite direction. -/
theorem eq_rotate_or_reverse {c' : ZMod m → V} (h : IsBoundaryCycle K c)
    (h' : IsBoundaryCycle K c') :
    ∃ k, (∀ i, c' i = c (k + i)) ∨ ∀ i, c' i = c (k - i) := by
  classical
  have hm : NeZero m := ⟨by have := h.1; omega⟩
  have h2 : (2 : ZMod m) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 m).1 (by exact_mod_cast h0)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by have := h.1; omega)
  have hr : ∀ i, ∃ j, c j = c' i := fun i =>
    (mem_range_iff h _).2 ((mem_range_iff h' _).1 ⟨i, rfl⟩)
  choose σ hσ using hr
  have hinj : Function.Injective σ := fun i j hij => h'.2.1 (by rw [← hσ, ← hσ, hij])
  have hstep : ∀ i, σ (i + 1) = σ i + 1 ∨ σ (i + 1) = σ i - 1 := by
    intro i
    have he := (h'.2.2 {c' i, c' (i + 1)}).2 ⟨i, by simp⟩
    obtain ⟨j, hj⟩ := (h.2.2 _).1 he
    rw [Finset.coe_pair, ← hσ, ← hσ] at hj
    have h1 : c (σ i) ∈ ({c j, c (j + 1)} : Set V) := hj ▸ Set.mem_insert _ _
    have h3 : c (σ (i + 1)) ∈ ({c j, c (j + 1)} : Set V) :=
      hj ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hne : σ (i + 1) ≠ σ i := fun hs => by
      have h0 := hinj hs
      rw [add_eq_left] at h0
      exact h2 (by rw [← one_add_one_eq_two, h0, add_zero])
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
    · exact absurd ((h.2.1 h3).trans (h.2.1 h1).symm) hne
    · exact Or.inl (by rw [h.2.1 h3, h.2.1 h1])
    · exact Or.inr (by rw [h.2.1 h3, h.2.1 h1, add_sub_cancel_right])
    · exact absurd ((h.2.1 h3).trans (h.2.1 h1).symm) hne
  have hstay : ∀ d : ZMod m, σ 1 = σ 0 + d → (d = 1 ∨ d = -1) →
      ∀ n : ℕ, σ n = σ 0 + n * d ∧ σ (n + 1) = σ 0 + (n + 1) * d := by
    intro d hd hd1 n
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have hne : σ (n + 1 + 1) ≠ σ n := fun hs => by
        have h0 := hinj hs
        exact h2 (by linear_combination h0)
      have hs := hstep (n + 1)
      push_cast
      rcases hd1 with rfl | rfl <;> rcases hs with hs | hs
      · rw [hs, ih.2]
        ring
      · exact absurd (by rw [hs, ih.2, ih.1]; ring) hne
      · exact absurd (by rw [hs, ih.2, ih.1]; ring) hne
      · rw [hs, ih.2]
        ring
  refine ⟨σ 0, ?_⟩
  have h0 := hstep 0
  rw [zero_add] at h0
  rcases h0 with h0 | h0
  · refine Or.inl fun i => ?_
    have hi := (hstay 1 h0 (Or.inl rfl) i.val).1
    rw [ZMod.natCast_zmod_val, mul_one] at hi
    rw [← hσ, hi]
  · refine Or.inr fun i => ?_
    have hi := (hstay (-1) (by rw [h0, sub_eq_add_neg]) (Or.inr rfl) i.val).1
    rw [ZMod.natCast_zmod_val] at hi
    rw [← hσ, hi, mul_neg_one, sub_eq_add_neg]

end Properties

end Published2.BoundaryCycleSanity

/-
Tests of squares, pentagons and homotopies of paths of flips.
-/
import Canon.Combinatorics.WalkHomotopy.Sanity
import Canon.Published2.PolygonFlip.Homotopy
import Mathlib.Logic.Relation

/-!
# Tests of homotopies of flips
-/

namespace Published2.PolygonFlip.HomotopyTest

open SimpleGraph Walk

variable {n : ℕ}

/-! ### Squares -/

/-- The diagonals with the given ends. -/
def cuts (l : List (Fin (n + 3) × Fin (n + 3))) : Finset (PolygonDiagonal n) :=
  {d | d.1 ∈ l}

/-- The hexagon, cut by the three diagonals at the vertex `0`. -/
def fan : PolygonTriangulation 3 where
  diagonals := cuts [(0, 2), (0, 3), (0, 4)]
  noncrossing := by decide
  maximal := by decide

/-- The hexagon, cut by the diagonals `13`, `03` and `35`. -/
def zigzag : PolygonTriangulation 3 where
  diagonals := cuts [(1, 3), (0, 3), (3, 5)]
  noncrossing := by decide
  maximal := by decide

/-- The pentagon, cut by the two diagonals at the vertex `v`. -/
def star (v : Fin 5) : PolygonTriangulation 2 where
  diagonals := {d | d.1.1 = v ∨ d.1.2 = v}
  noncrossing := by decide +revert
  maximal := by decide +revert

/-- The flips of the outer two diagonals of the hexagon cut from `0` form a square. -/
theorem isSquare_fan : IsSquare fan (flip fan ⟨(0, 2), by decide⟩) (flip fan ⟨(0, 4), by decide⟩)
    zigzag :=
  ⟨⟨(0, 2), by decide⟩, by decide, ⟨(0, 4), by decide⟩, by decide, by decide, rfl, rfl,
    ext_diagonals (by decide)⟩

/-- Opposite corners of a square are not joined by a flip. -/
theorem not_adj_fan : ¬(flipGraph 3).Adj fan zigzag := by
  rintro ⟨d, hd, h⟩
  exact (by decide : ∀ d ∈ fan.diagonals, (flip fan d).diagonals ≠ zigzag.diagonals) d hd
    (congrArg PolygonTriangulation.diagonals h)

/-- A square can be reflected in the line through `A` and `D`. -/
theorem isSquare_swap {A B C D : PolygonTriangulation n} (h : IsSquare A B C D) :
    IsSquare A C B D := by
  obtain ⟨d, hd, e, he, ht, rfl, rfl, rfl⟩ := h
  refine ⟨e, he, d, hd, fun t h h' => ht t h ?_, rfl, rfl, flip_comm hd he ht⟩
  refine subset_trans (fun x hx => ?_) h'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

/-- The sides of a square are flips. -/
theorem isFlip_of_isSquare {A B C D : PolygonTriangulation n} (h : IsSquare A B C D) :
    IsFlip A B ∧ IsFlip B D := by
  obtain ⟨d, hd, e, he, ht, rfl, rfl, rfl⟩ := h
  refine ⟨⟨d, hd, rfl⟩, e, ?_, rfl⟩
  refine mem_flip.2 ⟨fun h => ?_, fun f hf _ => A.noncrossing e he f hf⟩
  obtain ⟨b, l, -, -, -, -, -, hb, -⟩ := exists_triangles hd
  exact ht _ hb (by simp [h, Finset.insert_subset_iff])

/-- In a pentagon there are no squares: any two diagonals of a triangulation lie in a triangle. -/
theorem not_isSquare_pentagon (B C D : PolygonTriangulation 2) : ¬IsSquare (star 0) B C D := by
  rintro ⟨d, hd, e, he, ht, -⟩
  exact (by decide : ∀ d ∈ (star 0).diagonals, ∀ e ∈ (star 0).diagonals,
    ¬∀ t ∈ triangles (star 0), ¬{d.1.1, d.1.2, e.1.1, e.1.2} ⊆ t) d hd e he ht

/-! ### Pentagons -/

/-- The five triangulations of the pentagon form a pentagon. -/
theorem isPentagon_star : IsPentagon fun i => star (2 * i) :=
  ⟨id, ∅, by decide⟩

/-- The five vertices of a pentagon are different. -/
theorem injective_of_isPentagon {P : Fin 5 → PolygonTriangulation n} {v : Fin 5 → Fin (n + 3)}
    {R : Finset (Finset (Fin (n + 3)))} (hP : ∀ i, triangles (P i) =
      R ∪ {{v (2 * i), v (2 * i + 1), v (2 * i + 2)}, {v (2 * i), v (2 * i + 2), v (2 * i + 3)},
        {v (2 * i), v (2 * i + 3), v (2 * i + 4)}}) : Function.Injective v := by
  have key (j : Fin 5) : v j ≠ v (j + 1) ∧ v j ≠ v (j + 2) := by
    have h : {v (2 * (3 * j)), v (2 * (3 * j) + 1), v (2 * (3 * j) + 2)} ∈ triangles (P (3 * j)) := by
      simp [hP]
    have h := (Finset.mem_filter.1 h).2.1
    rw [(by decide : ∀ j : Fin 5, 2 * (3 * j) = j) j] at h
    constructor
    · intro h'
      rw [h', Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at h
      exact absurd (h ▸ Finset.card_le_two) (by decide)
    · intro h'
      rw [h', Finset.insert_eq_of_mem (by simp)] at h
      exact absurd (h ▸ Finset.card_le_two) (by decide)
  intro a b h
  by_contra hab
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ a b : Fin 5, a ≠ b →
    b = a + 1 ∨ b = a + 2 ∨ a = b + 1 ∨ a = b + 2) a b hab
  exacts [(key a).1 h, (key a).2 h, (key b).1 h.symm, (key b).2 h.symm]

/-- The sides of a pentagon are flips. -/
theorem isFlip_of_isPentagon {P : Fin 5 → PolygonTriangulation n} (h : IsPentagon P) (i : Fin 5) :
    IsFlip (P i) (P (i + 1)) := by
  obtain ⟨v, R, hP⟩ := h
  have hv := injective_of_isPentagon hP
  have h₁ := hP i
  have h₂ := hP (i + 1)
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := (by decide : ∀ i : Fin 5, 2 * (i + 1) = 2 * i + 2 ∧
    2 * i + 2 + 1 = 2 * i + 3 ∧ 2 * i + 2 + 2 = 2 * i + 4 ∧ 2 * i + 2 + 3 = 2 * i ∧
    2 * i + 2 + 4 = 2 * i + 1) i
  rw [e₀, e₁, e₂, e₃, e₄] at h₂
  refine isFlip_of_sdiff_subset (t := {v (2 * i), v (2 * i + 2), v (2 * i + 3)})
    (t' := {v (2 * i), v (2 * i + 3), v (2 * i + 4)}) (fun t ht => ?_) fun h => ?_
  · rw [h₁] at ht
    rw [h₂]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      not_or] at ht ⊢
    obtain ⟨ht | rfl | ht | ht, h₃, h₄⟩ := ht
    · exact .inl ht
    · refine .inr (.inr (.inr ?_))
      rw [Finset.pair_comm (v (2 * i + 1)), Finset.insert_comm]
    · exact (h₃ ht).elim
    · exact (h₄ ht).elim
  · have k₁ : {v (2 * i), v (2 * i + 2), v (2 * i + 3)} ∈ triangles (P i) := by simp [h₁]
    have k₂ : {v (2 * i), v (2 * i + 3), v (2 * i + 4)} ∈ triangles (P i) := by simp [h₁]
    have k₃ : {v (2 * i + 2), v (2 * i + 3), v (2 * i + 4)} ∈ triangles (P i) := by simp [h, h₂]
    have := card_le_three (T := P i)
      (s := ({2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 4} : Finset (Fin 5)).image v) ?_
    · rw [Finset.card_image_of_injective _ hv, (by decide : ∀ i : Fin 5,
        ({2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 4} : Finset (Fin 5)).card = 4) i] at this
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left] at hx hy
      obtain rfl | rfl | rfl | rfl := hx <;> obtain rfl | rfl | rfl | rfl := hy <;>
        first
          | exact (hxy rfl).elim
          | (refine (Finset.mem_filter.1 k₁).2.2 _ ?_ _ ?_ hxy <;> simp; done)
          | (refine (Finset.mem_filter.1 k₂).2.2 _ ?_ _ ?_ hxy <;> simp; done)
          | (refine (Finset.mem_filter.1 k₃).2.2 _ ?_ _ ?_ hxy <;> simp)

/-! ### Moves and homotopy -/

/-- The flips from one triangulation of the pentagon to the next. -/
theorem adj_star (i : Fin 5) : (flipGraph 2).Adj (star (2 * i)) (star (2 * (i + 1))) :=
  isFlip_of_isPentagon isPentagon_star i

/-- A flip that is undone at once may be removed. -/
theorem isMove_undo : IsMove (.cons (adj_star 0) (.cons (adj_star 0).symm .nil)) .nil :=
  ⟨_, _, .nil, .cons (adj_star 0) (.cons (adj_star 0).symm .nil), .nil, .nil, rfl, rfl,
    .inl ⟨rfl, rfl⟩⟩

/-- Three flips in a pentagon may be replaced by the two flips on the other side. -/
theorem isMove_star :
    IsMove (.cons (adj_star 0) (.cons (adj_star 1) (.cons (adj_star 2) .nil)))
      (.cons (adj_star 4).symm (.cons (adj_star 3).symm .nil)) :=
  ⟨_, _, .nil, .cons (adj_star 0) (.cons (adj_star 1) (.cons (adj_star 2) .nil)),
    .cons (adj_star 4).symm (.cons (adj_star 3).symm .nil), .nil, rfl, rfl,
    .inr (.inr ⟨_, isPentagon_star, rfl⟩)⟩

/-- Homotopy of paths of flips is the equivalence relation generated by the elementary moves. -/
theorem homotopic_iff {T T' : PolygonTriangulation n} (p q : (flipGraph n).Walk T T') :
    Homotopic p q ↔ Relation.EqvGen IsMove p q := by
  constructor
  · intro h
    induction h with
    | refl p => exact .refl p
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans _ _ _ ih'
    | backtrack p h q =>
      exact .rel _ _ ⟨_, _, p, .cons h (.cons h.symm .nil), .nil, q, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    | cell p hc q =>
      exact .rel _ _ ⟨_, _, p, _, .nil, q, rfl, rfl, .inr (by rwa [reverse_nil, append_nil])⟩
  · intro h
    induction h with
    | refl p => exact .refl p
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel _ _ h =>
      obtain ⟨A, B, u, a, b, v, rfl, rfl, h⟩ := h
      refine WalkHomotopySanity.append_left u (WalkHomotopySanity.append_right ?_ v)
      obtain ⟨ha, hb⟩ | h := h
      · cases b with
        | cons h b => simp at hb
        | nil =>
          cases a with
          | nil => simp at ha
          | cons h a =>
            cases a with
            | nil => simp at ha
            | cons h' a =>
              cases a with
              | nil => exact .backtrack .nil h .nil
              | cons h a => simp at ha
      · have h₁ := WalkHomotopySanity.append_right (WalkHomotopySanity.cell_nil h) b
        have h₂ := WalkHomotopySanity.append_left (F := boundaries) a
          (WalkHomotopySanity.append_reverse_nil b.reverse)
        rw [reverse_reverse, append_nil] at h₂
        rw [← append_assoc, nil_append] at h₁
        exact h₂.symm.trans h₁

/-- Both ways around the pentagon are homotopic. -/
theorem homotopic_star :
    Homotopic (.cons (adj_star 0) (.cons (adj_star 1) (.cons (adj_star 2) .nil)))
      (.cons (adj_star 4).symm (.cons (adj_star 3).symm .nil)) :=
  (homotopic_iff _ _).2 (.rel _ _ isMove_star)

/-- An elementary move changes the number of flips by at most five. -/
theorem length_le_of_isMove {T T' : PolygonTriangulation n} {p q : (flipGraph n).Walk T T'}
    (h : IsMove p q) : p.length ≤ q.length + 5 ∧ q.length ≤ p.length + 5 := by
  obtain ⟨A, B, u, a, b, v, rfl, rfl, h⟩ := h
  simp only [length_append]
  obtain h | ⟨A, B, C, D, -, h⟩ | ⟨P, -, h⟩ := h
  · omega
  all_goals
    have := congrArg List.length h
    rw [length_support, length_append, length_reverse] at this
    simp only [List.length_cons, List.length_nil] at this
    omega

end Published2.PolygonFlip.HomotopyTest

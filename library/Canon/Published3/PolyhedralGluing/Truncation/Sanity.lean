import Canon.Lemmas.Links3.PolyhedralGluing.DiscExamples
import Canon.Published3.PolyhedralGluing.Truncation

/-!
# Tests for truncated polyhedra

* What is left of a face has twice as many sides, and is glued as before.
* A new face has as many sides as edges met at the vertex, and lies in the boundary.
* Three faces meet at every vertex of a truncated polyhedron.
* The Euler characteristic of the surfaces of the polyhedra does not change.
* The truncated tetrahedron has four hexagons, four triangles and twelve vertices.
-/

namespace Published3.TruncationSanity

open Equiv PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- What is left of a side is glued as before. -/
theorem glue_left (d : D) : G.truncate.glue (d, 0) = (G.glue d, 0) := rfl

/-- The new faces lie in the boundary. -/
theorem glue_new (d : D) : G.truncate.glue (d, 2) = (d, 2) := rfl

/-- What is left of a face with `k` sides has `2 k` sides. -/
theorem next_pow_left (d : D) (k : ℕ) :
    (G.truncate.next ^ (2 * k)) (d, 0) = ((G.next ^ k) d, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply, ih, pow_succ' G.next]; rfl

/-- A new face runs around the vertex, and has as many sides as there are edges at the vertex. -/
theorem next_pow_new (d : D) (k : ℕ) :
    ((G.truncate.next ^ k) ((G.next * G.flip)^[k] d, 2)) = (d, 2) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', Perm.mul_apply, ih]
    simp [truncate, truncateNext, G.flip_flip]

/-- Three faces meet at every vertex of a truncated polyhedron. -/
theorem trivalent (x : D × Fin 3) :
    ((G.truncate.next * G.truncate.flip) ^ 3) x = x ∧
      (G.truncate.next * G.truncate.flip) x ≠ x := by
  obtain ⟨d, i⟩ := x
  fin_cases i <;>
    simp [truncate, truncateNext, Function.Involutive.toPerm, pow_succ, G.flip_flip]

/-- The cycles of a permutation are counted by a function that names them. -/
private theorem card_cycles {α β : Type*} {f : Perm α} {g : α → β} (hg : Function.Surjective g)
    (h : ∀ a, g (f a) = g a) (h' : ∀ a b, g a = g b → f.SameCycle a b) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card β := by
  have e : Perm.SameCycle.setoid f = Setoid.ker g := by
    ext a b
    refine ⟨?_, h' a b⟩
    rintro ⟨i, rfl⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      refine ih.trans ?_
      rw [add_comm, zpow_add, Perm.mul_apply, zpow_one]
      exact (h _).symm
    | pred i ih =>
      refine ih.trans ?_
      rw [← h ((f ^ (-(i : ℤ) - 1)) a), ← Perm.mul_apply, ← zpow_one_add]
      congr 2
      simp
  rw [e]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective g hg)

/-- Every side starts at a vertex of its own. -/
theorem card_vertices :
    Nat.card (Quotient (Perm.SameCycle.setoid (G.truncate.next * G.truncate.flip))) =
      Nat.card D := by
  have h : ∀ x : D × Fin 3, (G.truncate.next * G.truncate.flip).SameCycle x
      (![x.1, G.flip (G.next.symm x.1), x.1] x.2, 0) := by
    rintro ⟨d, i⟩
    fin_cases i
    · exact .refl _ _
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  refine card_cycles (g := fun x => ![x.1, G.flip (G.next.symm x.1), x.1] x.2)
    (fun d => ⟨(d, 0), rfl⟩) ?_ fun x y e =>
      (h x).trans ((congrArg (fun d => (d, (0 : Fin 3))) e) ▸ (h y).symm)
  rintro ⟨d, i⟩
  fin_cases i <;> simp [truncate, truncateNext, Function.Involutive.toPerm, G.flip_flip]

/-- The faces are what is left of the old faces, and a new face for every vertex. -/
theorem card_faces : Nat.card (Quotient (Perm.SameCycle.setoid G.truncate.next)) =
    Nat.card (Quotient (Perm.SameCycle.setoid G.next)) +
      Nat.card (Quotient (Perm.SameCycle.setoid (G.next * G.flip))) := by
  rw [← Nat.card_sum]
  refine card_cycles (g := fun x => ![Sum.inl ⟦x.1⟧, Sum.inl ⟦x.1⟧, Sum.inr ⟦x.1⟧] x.2) ?_ ?_ ?_
  · rintro (q | q)
    · exact q.inductionOn fun d => ⟨(d, 0), rfl⟩
    · exact q.inductionOn fun d => ⟨(d, 2), rfl⟩
  · rintro ⟨d, i⟩
    fin_cases i
    · exact congrArg Sum.inl (Quotient.sound (Perm.sameCycle_apply_left.2 (.refl _ _)))
    · rfl
    · exact congrArg Sum.inr (Quotient.sound ⟨1, by simp [truncate, truncateNext, G.flip_flip]⟩)
  · have h₀ : ∀ d e, G.next.SameCycle d e → G.truncate.next.SameCycle (d, 0) (e, 0) :=
      fun d e h => by
        obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
        exact ⟨(2 * k : ℕ), next_pow_left G d k⟩
    have h₁ : ∀ d, G.truncate.next.SameCycle (d, 1) (d, 0) := fun d => ⟨1, rfl⟩
    have h₂ : ∀ d e, (G.next * G.flip).SameCycle d e → G.truncate.next.SameCycle (d, 2) (e, 2) :=
      fun d e h => by
        obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
        exact .symm ⟨(k : ℕ), by simpa [Perm.coe_pow] using next_pow_new G d k⟩
    rintro ⟨d, i⟩ ⟨e, j⟩ h
    fin_cases i <;> fin_cases j <;> simp at h <;> replace h := Quotient.exact h
    · exact h₀ _ _ h
    · exact (h₀ _ _ h).trans (h₁ e).symm
    · exact (h₁ d).trans (h₀ _ _ h)
    · exact (h₁ d).trans ((h₀ _ _ h).trans (h₁ e).symm)
    · exact h₂ _ _ h

/-- The Euler characteristic of the surfaces of the polyhedra, which have half as many edges as
sides, does not change. -/
theorem two_mul_eulerChar :
    2 * (Nat.card (Quotient (Perm.SameCycle.setoid (G.truncate.next * G.truncate.flip))) : ℤ) -
        Nat.card (D × Fin 3) + 2 * Nat.card (Quotient (Perm.SameCycle.setoid G.truncate.next)) =
      2 * (Nat.card (Quotient (Perm.SameCycle.setoid (G.next * G.flip))) : ℤ) - Nat.card D +
        2 * Nat.card (Quotient (Perm.SameCycle.setoid G.next)) := by
  rw [card_vertices, card_faces, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3),
    Fintype.card_fin]
  push_cast
  ring

/-- **Truncated tetrahedra.** If all faces are triangles and three of them meet at every vertex of a
polyhedron, then what is left of a face is a hexagon, and the new faces are triangles. -/
theorem hexagon_and_triangle (h : ∀ d, (G.next ^ 3) d = d) (h' : ∀ d, (G.next * G.flip)^[3] d = d)
    (d : D) : (G.truncate.next ^ 6) (d, 0) = (d, 0) ∧ (G.truncate.next ^ 3) (d, 2) = (d, 2) :=
  ⟨(next_pow_left G d 3).trans (by rw [h]), by simpa only [h'] using next_pow_new G d 3⟩

/-- The truncated tetrahedron has eight faces and twelve vertices. -/
theorem card_tetrahedron :
    Nat.card (Quotient (Perm.SameCycle.setoid tetrahedron.truncate.next)) = 8 ∧
      Nat.card (Quotient (Perm.SameCycle.setoid
        (tetrahedron.truncate.next * tetrahedron.truncate.flip))) = 12 := by
  let T := CombinatorialMap.tetrahedron
  have h (f : Perm (⊤ : SimpleGraph (Fin 4)).Dart) (d) : f.SameCycle (f d) d :=
    Perm.sameCycle_apply_left.2 (.refl _ _)
  have e : tetrahedron.next * tetrahedron.flip = T.rot⁻¹ := by
    ext1 d
    exact congrArg T.rot.symm (T.flip_flip d)
  have hf := card_cycles (f := tetrahedron.next) T.face_surjective
    (fun d => (T.face_eq_iff _ _).2 (h _ d)) fun d d' => (T.face_eq_iff d d').1
  have hv := card_cycles (f := T.rot⁻¹) T.vert_surjective
    (fun d => (T.vert_eq_iff _ _).2 (Perm.sameCycle_inv.1 (h _ d)))
    fun d d' hd => Perm.sameCycle_inv.2 ((T.vert_eq_iff d d').1 hd)
  rw [card_faces, card_vertices, hf, e, hv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

end Published3.TruncationSanity

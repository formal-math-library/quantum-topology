import Canon.Published.StateSum.OneFour
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the identity of the 1–4 Pachner move

* For a finite group `G` and a 3-cocycle `ω` of `G`, the weights of the fusion category of `G`-graded
  vector spaces with associator `ω` satisfy the identity up to the factor `|G|`, the dimension of the
  category (`isOneFour_cocycle`).
* For constant weights the identity is an equation between numbers, with a factor for each new edge,
  triangle and tetrahedron (`isOneFour_const_iff`); it determines the factor of the move
  (`isOneFour_two_and_not_one`).
* Labels of weight zero are exempt (`isOneFour_of_eq_zero`).  If the weights of the edges single out
  one labelling, the identity compares the weights of five tetrahedra (`isOneFour_single_iff`).
-/

namespace Published.StateSum.Sanity

universe u v w

section Cocycle

variable {R : Type u} [CommRing R] {G : Type v} [Group G]

/-- A sum over the proofs of a proposition. -/
theorem finsum_plift (p : Prop) [Decidable p] (f : PLift p → R) :
    ∑ᶠ s, f s = if h : p then f ⟨h⟩ else 0 := by
  split_ifs with h
  · have : Unique (PLift p) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact finsum_unique f
  · have : IsEmpty (PLift p) := ⟨fun x => h x.down⟩
    exact finsum_of_isEmpty f

/-- Let `G` be a finite group and `ω` a 3-cocycle of `G` with values in the units of `R`, with inverse
`ω'`.  Let a triangle `(012)` have one state if the label of `(02)` is the product of those of `(01)`
and `(12)`, and none otherwise, and let the weights of a tetrahedron be `ω` and `ω'` at the labels of
`(01)`, `(12)`, `(23)`.  These weights satisfy the identity of the 1–4 move up to the factor `|G|`. -/
theorem isOneFour_cocycle [Finite G] (ω ω' : G → G → G → R) (h : ∀ a b c, ω a b c * ω' a b c = 1)
    (hω : ∀ a b c d, ω b c d * ω a (b * c) d * ω a b c = ω (a * b) c d * ω a b (c * d)) :
    IsOneFour (S := fun a b c : G => PLift (b = c * a)) (fun _ _ _ => (1 : R))
      (fun e01 _ _ e12 _ e23 _ _ _ _ => ω e01 e12 e23)
      (fun e01 _ _ e12 _ e23 _ _ _ _ => ω' e01 e12 e23) (Nat.card G : R) := by
  classical
  rintro e02 e03 e04 e23 e24 e34 ⟨rfl⟩ ⟨h034⟩ ⟨rfl⟩ ⟨rfl⟩ - - - - - -
  have key : ∀ e01 : G, ∑ᶠ (e12 : G) (e13 : G) (e14 : G), (1 : R) * 1 * 1 * 1 *
      ∑ᶠ (s012 : PLift (e02 = e01 * e12)) (s013 : PLift (e02 * e23 = e01 * e13))
        (s014 : PLift (e02 * (e23 * e34) = e01 * e14)) (s123 : PLift (e13 = e12 * e23))
        (s124 : PLift (e14 = e12 * (e23 * e34))) (s134 : PLift (e14 = e13 * e34)),
        ω e01 e12 e23 * ω e01 e13 e34 * ω e12 e23 e34 * ω' e01 e12 (e23 * e34) =
        ω e02 e23 e34 := by
    intro e01
    simp only [finsum_plift]
    rw [finsum_eq_single _ (e01⁻¹ * e02), finsum_eq_single _ (e01⁻¹ * e02 * e23),
      finsum_eq_single _ (e01⁻¹ * e02 * e23 * e34)]
    · have h1 := hω e01 (e01⁻¹ * e02) e23 e34
      have h2 := h e01 (e01⁻¹ * e02) (e23 * e34)
      simp only [mul_assoc, mul_inv_cancel_left, mul_one, one_mul, dite_true] at h1 h2 ⊢
      linear_combination (ω' e01 (e01⁻¹ * e02) (e23 * e34)) * h1 + ω e02 e23 e34 * h2
    · intro x hx
      rw [mul_eq_zero_of_right]
      rw [dif_pos (by simp), dif_pos (by simp [mul_assoc])]
      exact dif_neg fun h => hx (by simp only [← inv_mul_eq_iff_eq_mul.2 h, mul_assoc])
    · intro x hx
      refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
      rw [mul_eq_zero_of_right]
      rw [dif_pos (by simp)]
      exact dif_neg fun h => hx (by rw [mul_assoc, inv_mul_eq_iff_eq_mul.2 h])
    · intro x hx
      refine finsum_eq_zero_of_forall_eq_zero fun y => finsum_eq_zero_of_forall_eq_zero fun z => ?_
      rw [mul_eq_zero_of_right]
      exact dif_neg fun h => hx (inv_mul_eq_iff_eq_mul.2 h).symm
  refine (finsum_congr key).trans ?_
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul]

end Cocycle

/-- Let the labels be natural numbers, every triangle have one state, and let the weight of the edge
`(ij)` be `1` for the label `10 i + j` and `0` for all others.  The identity of the 1–4 move compares
the weights of the five tetrahedra at these labels. -/
theorem isOneFour_single_iff (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (c : ℤ) :
    IsOneFour (S := fun _ _ _ : ℕ => Unit) (fun i j a => if a = 10 * (i : ℕ) + j then 1 else 0)
        (fun e01 e02 e03 e12 e13 e23 _ _ _ _ => f e01 e02 e03 e12 e13 e23)
        (fun e01 e02 e03 e12 e13 e23 _ _ _ _ => g e01 e02 e03 e12 e13 e23) c ↔
      f 1 2 3 12 13 23 * f 1 3 4 13 14 34 * f 12 13 14 23 24 34 * g 1 2 4 12 14 24 =
        c * f 2 3 4 23 24 34 := by
  have h : ∀ a b : ℕ, (if a = b then (1 : ℤ) else 0) ≠ 0 ↔ a = b := by simp
  have key : ∑ᶠ (e01 : ℕ) (e12 : ℕ) (e13 : ℕ) (e14 : ℕ),
      (if e01 = 10 * ((0 : Fin 5) : ℕ) + (1 : Fin 5) then (1 : ℤ) else 0) *
        (if e12 = 10 * ((1 : Fin 5) : ℕ) + (2 : Fin 5) then 1 else 0) *
        (if e13 = 10 * ((1 : Fin 5) : ℕ) + (3 : Fin 5) then 1 else 0) *
        (if e14 = 10 * ((1 : Fin 5) : ℕ) + (4 : Fin 5) then 1 else 0) *
        (f e01 2 3 e12 e13 23 * f e01 3 4 e13 e14 34 * f e12 e13 e14 23 24 34 *
          g e01 2 4 e12 e14 24) =
      f 1 2 3 12 13 23 * f 1 3 4 13 14 34 * f 12 13 14 23 24 34 * g 1 2 4 12 14 24 := by
    rw [finsum_eq_single _ 1, finsum_eq_single _ 12, finsum_eq_single _ 13, finsum_eq_single _ 14]
    · simp
    all_goals
      intro x hx
      simp [hx]
  unfold IsOneFour
  simp only [finsum_unique, h]
  constructor
  · intro H
    exact key.symm.trans (H 2 3 4 23 24 34 () () () () rfl rfl rfl rfl rfl rfl)
  · rintro H _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    exact key.trans H

section Counting

variable {R : Type u} [CommRing R]

/-- A finite sum of equal terms. -/
theorem finsum_const {α : Type v} [Finite α] (x : R) : ∑ᶠ _ : α, x = Nat.card α * x := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul]

/-- With `m` labels, `n` states of every triangle and weights that do not depend on them, the identity
of the 1–4 move says `m⁴ n⁶ μ₀₁ μ₁₂ μ₁₃ μ₁₄ pos³ neg = c pos`. -/
theorem isOneFour_const_iff {I : Type v} {T : Type w} [Finite I] [Finite T] [Nonempty I] [Nonempty T]
    (μ : Fin 5 → Fin 5 → R) (p n c : R) (hμ : ∀ i j, μ i j ≠ 0) :
    IsOneFour (S := fun _ _ _ : I => T) (fun i j _ => μ i j) (fun _ _ _ _ _ _ _ _ _ _ => p)
        (fun _ _ _ _ _ _ _ _ _ _ => n) c ↔
      (Nat.card I : R) ^ 4 * (Nat.card T : R) ^ 6 * (μ 0 1 * μ 1 2 * μ 1 3 * μ 1 4) * (p ^ 3 * n) =
        c * p := by
  have h : ∀ x : R, x = (Nat.card I : R) ^ 4 * (Nat.card T : R) ^ 6 *
      (μ 0 1 * μ 1 2 * μ 1 3 * μ 1 4) * (p ^ 3 * n) →
      (x = c * p ↔ (Nat.card I : R) ^ 4 * (Nat.card T : R) ^ 6 *
        (μ 0 1 * μ 1 2 * μ 1 3 * μ 1 4) * (p ^ 3 * n) = c * p) := by
    rintro x rfl
    rfl
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨s⟩ := ‹Nonempty T›
  unfold IsOneFour
  simp only [finsum_const]
  constructor
  · intro H
    exact (h _ (by ring)).1 (H i i i i i i s s s s (hμ _ _) (hμ _ _) (hμ _ _) (hμ _ _) (hμ _ _)
      (hμ _ _))
  · intro H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact (h _ (by ring)).2 H

/-- With one label, one state of every triangle and all weights `1` except that of the negatively
oriented tetrahedron, which is `2`, the factor of the 1–4 move is `2` and not `1`. -/
theorem isOneFour_two_and_not_one :
    IsOneFour (S := fun _ _ _ : Unit => Unit) (fun _ _ _ => (1 : ℤ))
        (fun _ _ _ _ _ _ _ _ _ _ => 1) (fun _ _ _ _ _ _ _ _ _ _ => 2) 2 ∧
      ¬ IsOneFour (S := fun _ _ _ : Unit => Unit) (fun _ _ _ => (1 : ℤ))
        (fun _ _ _ _ _ _ _ _ _ _ => 1) (fun _ _ _ _ _ _ _ _ _ _ => 2) 1 := by
  rw [isOneFour_const_iff _ _ _ _ fun _ _ => one_ne_zero,
    isOneFour_const_iff _ _ _ _ fun _ _ => one_ne_zero]
  simp

/-- Labels of weight zero are exempt: let the label `false` have the weight `0` and `true` the weight
`1`, and let a tetrahedron with some label `false` have the weight `2`.  The identity holds up to the
factor `1`, that of the label `true` alone. -/
theorem isOneFour_of_eq_zero :
    IsOneFour (S := fun _ _ _ : Bool => Unit) (fun _ _ a => if a then (1 : ℤ) else 0)
      (fun e01 e02 e03 e12 e13 e23 _ _ _ _ =>
        if e01 && e02 && e03 && e12 && e13 && e23 then 1 else 2)
      (fun _ _ _ _ _ _ _ _ _ _ => 1) 1 := by
  have h : ∀ a : Bool, (if a then (1 : ℤ) else 0) ≠ 0 → a = true := by simp
  intro e02 e03 e04 e23 e24 e34 _ _ _ _ h02 h03 h04 h23 h24 h34
  obtain rfl := h _ h02
  obtain rfl := h _ h03
  obtain rfl := h _ h04
  obtain rfl := h _ h23
  obtain rfl := h _ h24
  obtain rfl := h _ h34
  simp only [finsum_unique]
  rw [finsum_eq_single _ true, finsum_eq_single _ true, finsum_eq_single _ true,
    finsum_eq_single _ true]
  all_goals simp +contextual

end Counting

end Published.StateSum.Sanity

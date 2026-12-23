import Canon.Skein.BoxAverage
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# Tests for the box that averages over the ways of joining strands

A strand through a box labelled `1`, two strands that run through a box labelled `2` and
close up around an annulus, and three such strands: the box on one strand can be erased, the
box on two strands is half the two parallel loops plus half the loop that runs around twice,
and on three strands each of the six ways of joining has the weight `1 / 6`. In general the
box on no strand or on one strand can be erased, the weights add up to `1`, every diagram
that occurs is made of strands, and the numbering of the strands on a side of the box does
not matter.
-/

namespace BoxNotation.Sanity

open BoxNotation

open scoped BigOperators

variable {P : Type*} [DecidableEq P] {n : ℕ}

/-! ### Examples -/

instance decidableIsStrandDiagram {Q : Type*} [DecidableEq Q] [Fintype Q]
    (S : Multiset (Sym2 Q)) : Decidable (IsStrandDiagram S) := by
  unfold IsStrandDiagram ends
  infer_instance

instance decidableIsBoxed {Q : Type*} [DecidableEq Q] [Fintype Q] {m : ℕ}
    (S : Multiset (Sym2 Q)) (f g : Fin m ↪ Q) : Decidable (IsBoxed S f g) := by
  unfold IsBoxed
  infer_instance

/-- A strand from the point `0` to the point `3` that runs through a box labelled `1`: it
meets the first side of the box at the point `1` and leaves the second side at `2`. -/
def through : Boxed (Fin 4) 1 :=
  ⟨({s(0, 1), s(2, 3)}, ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩), by decide⟩

/-- Two strands that run through a box labelled `2` and close up around an annulus: the
strand that leaves the second side of the box at the point `2 + i` comes back to the first
side at the point `i`. -/
def band : Boxed (Fin 4) 2 :=
  ⟨({s(2, 0), s(3, 1)}, ⟨Fin.castAdd 2, Fin.castAdd_injective 2 2⟩,
    ⟨Fin.natAdd 2, Fin.natAdd_injective 2 2⟩), by decide⟩

/-- Three strands that run through a box labelled `3` and close up around an annulus. -/
def band₃ : Boxed (Fin 6) 3 :=
  ⟨({s(3, 0), s(4, 1), s(5, 2)}, ⟨Fin.castAdd 3, Fin.castAdd_injective 3 3⟩,
    ⟨Fin.natAdd 3, Fin.natAdd_injective 3 3⟩), by decide⟩

/-- The box on one strand can be erased: the strand through a box labelled `1` stands for
the strand through the points `0`, `1`, `2`, `3`. -/
theorem through_average :
    through.average = Finsupp.single {s(0, 1), s(2, 3), s(1, 2)} 1 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  rw [Boxed.average, h, Finset.sum_singleton]
  have hj : through.join 1 = {s(0, 1), s(2, 3), s(1, 2)} := by decide
  rw [hj]
  simp

/-- There is a diagram with a box on one strand: a strand from the point `0` to the point
`3` that meets the first side of the box at `1` and leaves the second side at `2`, and it
stands for the strand through the points `0`, `1`, `2`, `3`. -/
theorem exists_boxed :
    ∃ D : Boxed (Fin 4) 1, D.outside = {s(0, 1), s(2, 3)} ∧ D.first 0 = 1 ∧ D.second 0 = 2 ∧
      D.average = Finsupp.single {s(0, 1), s(2, 3), s(1, 2)} 1 :=
  ⟨through, rfl, rfl, rfl, through_average⟩

/-- The box on two strands that close up around an annulus is half the two parallel loops
plus half the loop that runs around twice: the coefficient of the two parallel loops is
`1 / 2`, and so is that of the other way of joining. -/
theorem band_average :
    band.average (band.join 1) = 1 / 2 ∧ band.average (band.join (Equiv.swap 0 1)) = 1 / 2 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : band.join 1 ≠ band.join (Equiv.swap 0 1) := by decide
  rw [Boxed.average, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  constructor
  · simp [hne, Nat.factorial]
  · simp [hne.symm, Nat.factorial]

/-- The two ways of joining the two strands of the band give different diagrams: two loops,
through the points `0`, `2` and through `1`, `3`, and one loop through `0`, `3`, `1`, `2`. -/
theorem band_join :
    band.join 1 = {s(0, 2), s(0, 2), s(1, 3), s(1, 3)} ∧
      band.join (Equiv.swap 0 1) = {s(0, 2), s(1, 3), s(0, 3), s(1, 2)} := by
  decide

/-- The box is not simply erased: the band on two strands is not the two parallel loops. -/
theorem band_average_ne : band.average ≠ Finsupp.single (band.join 1) 1 := by
  intro h
  have h1 := band_average.1
  rw [h, Finsupp.single_eq_same] at h1
  norm_num at h1

/-- On three strands each of the six ways of joining has the weight `1 / 6`. -/
theorem band₃_average (σ : Equiv.Perm (Fin 3)) : band₃.average (band₃.join σ) = 1 / 6 := by
  have hne : ∀ σ τ : Equiv.Perm (Fin 3), band₃.join τ = band₃.join σ → τ = σ := by decide
  rw [Boxed.average, Finsupp.smul_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)
    (fun τ _ hτ => if_neg fun h => hτ (hne σ τ h)), if_pos rfl]
  norm_num [Nat.factorial]

/-! ### Values in general -/

/-- The box is the average, in the sense of `Finset.expect` of Mathlib, of the diagrams with
the strands joined. -/
theorem average_eq_expect (D : Boxed P n) :
    D.average = 𝔼 σ : Equiv.Perm (Fin n), Finsupp.single (D.join σ) (1 : ℚ) := by
  rw [Boxed.average, Finset.expect_univ, Fintype.card_perm, Fintype.card_fin]
  ext d
  simp [NNRat.smul_def]

/-- A box on no strand can be erased. -/
theorem average_zero (D : Boxed P 0) : D.average = Finsupp.single D.outside 1 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by decide
  rw [Boxed.average, h, Finset.sum_singleton]
  simp [Boxed.join]

/-- A box on one strand can be erased: the strand goes straight through. -/
theorem average_one (D : Boxed P 1) :
    D.average = Finsupp.single (D.outside + {s(D.first 0, D.second 0)}) 1 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  rw [Boxed.average, h, Finset.sum_singleton]
  simp [Boxed.join]

/-- A box on two strands is half the diagram in which the strands go straight through plus
half the diagram in which they cross. -/
theorem average_two (D : Boxed P 2) :
    D.average = (1 / 2 : ℚ) •
      (Finsupp.single (D.join 1) 1 + Finsupp.single (D.join (Equiv.swap 0 1)) 1) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Boxed.average, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Nat.factorial]

/-- The box is an average, not a sum: the coefficients of the diagrams add up to `1`. -/
theorem average_weight (D : Boxed P n) :
    Finsupp.linearCombination ℚ (fun _ : Multiset (Sym2 P) => (1 : ℚ)) D.average = 1 := by
  rw [Boxed.average, map_smul, map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))

/-! ### Properties -/

/-- Erasing the box and joining the strands gives a diagram made of strands: the points
where the strands met the box now lie inside strands. -/
theorem isStrandDiagram_join (D : Boxed P n) (σ : Equiv.Perm (Fin n)) :
    IsStrandDiagram (D.join σ) := by
  refine ⟨fun s hs => ?_, fun p => ?_⟩
  · rcases Multiset.mem_add.1 hs with h | h
    · exact D.2.1.1 s h
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
      rw [Sym2.mk_isDiag_iff]
      exact D.2.2.1 i (σ i)
  · have hsplit : ends (D.join σ) p = ends D.outside p +
        (Finset.univ.filter fun i => p ∈ s(D.first i, D.second (σ i))).card := by
      unfold ends Boxed.join
      rw [Multiset.countP_add, Multiset.countP_map]
      rfl
    have hle : (Finset.univ.filter fun i => p ∈ s(D.first i, D.second (σ i))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact D.first.injective (ha.symm.trans hb)
      · exact absurd (ha.symm.trans hb) (D.2.2.1 a (σ b))
      · exact absurd (hb.symm.trans ha) (D.2.2.1 b (σ a))
      · exact σ.injective (D.second.injective (ha.symm.trans hb))
    rw [hsplit]
    by_cases hp : (Finset.univ.filter fun i => p ∈ s(D.first i, D.second (σ i))).card = 0
    · rw [hp]
      exact D.2.1.2 p
    · obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hi
      have h1 : ends D.outside p = 1 := by
        rcases hi with rfl | rfl
        · exact D.2.2.2.1 i
        · exact D.2.2.2.2 (σ i)
      omega


/-- The diagram with the strands on the second side of the box numbered in another way. -/
def renumber (D : Boxed P n) (τ : Equiv.Perm (Fin n)) : Boxed P n :=
  ⟨(D.outside, D.first, τ.toEmbedding.trans D.second),
    D.2.1, fun i j => D.2.2.1 i (τ j), D.2.2.2.1, fun i => D.2.2.2.2 (τ i)⟩

/-- The numbering of the strands on a side of the box does not matter: the box absorbs a
permutation of its strands. -/
theorem average_renumber (D : Boxed P n) (τ : Equiv.Perm (Fin n)) :
    (renumber D τ).average = D.average := by
  unfold Boxed.average
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

/-- The diagrams that occur in the box are those with the strands joined: the coefficient of
any other diagram is `0`. -/
theorem average_apply_eq_zero (D : Boxed P n) (d : Multiset (Sym2 P))
    (h : ∀ σ : Equiv.Perm (Fin n), D.join σ ≠ d) : D.average d = 0 := by
  rw [Boxed.average, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero fun σ _ => Finsupp.single_eq_of_ne' (h σ), smul_zero]

/-- Every way of joining the strands occurs in the box, with a positive coefficient. -/
theorem average_join_pos (D : Boxed P n) (σ : Equiv.Perm (Fin n)) :
    0 < D.average (D.join σ) := by
  rw [Boxed.average, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n))) ?_
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun τ _ => ?_) (Finset.mem_univ σ))
  · rw [Finsupp.single_eq_same]
    exact one_pos
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num

/-- Every diagram that occurs in the box is a diagram made of strands: the box stands for a
combination of diagrams made of strands. -/
theorem isStrandDiagram_of_average_ne_zero (D : Boxed P n) (d : Multiset (Sym2 P))
    (h : D.average d ≠ 0) : IsStrandDiagram d := by
  by_contra hd
  refine h (average_apply_eq_zero D d fun σ hσ => hd ?_)
  rw [← hσ]
  exact isStrandDiagram_join D σ

/-- The diagrams that occur in the box are exactly the diagrams with the strands joined. -/
theorem average_ne_zero_iff (D : Boxed P n) (d : Multiset (Sym2 P)) :
    D.average d ≠ 0 ↔ ∃ σ : Equiv.Perm (Fin n), D.join σ = d := by
  constructor
  · intro h
    by_contra hd
    exact h (average_apply_eq_zero D d fun σ hσ => hd ⟨σ, hσ⟩)
  · rintro ⟨σ, rfl⟩
    exact (average_join_pos D σ).ne'

/-- A diagram drawn through four points with a box on no strand or on one strand stands for
a combination of diagrams made of strands. -/
theorem isStrandDiagram_average_fin :
    (∀ (D : Boxed (Fin 4) 0) (d : Multiset (Sym2 (Fin 4))),
        D.average d ≠ 0 → IsStrandDiagram d) ∧
      ∀ (D : Boxed (Fin 4) 1) (d : Multiset (Sym2 (Fin 4))),
        D.average d ≠ 0 → IsStrandDiagram d :=
  ⟨fun D d h => isStrandDiagram_of_average_ne_zero D d h,
    fun D d h => isStrandDiagram_of_average_ne_zero D d h⟩

end BoxNotation.Sanity

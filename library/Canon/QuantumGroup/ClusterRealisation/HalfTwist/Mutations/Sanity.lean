/-
Tests for the half Dehn twist of the twice punctured disc.
-/
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Mutations
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistExchange
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistPermutation

/-!
# Tests: the mutations and the permutation of the figure of `Z_2`

The vertices are numbered as in the figure of `Z_2`, counted from `0`.
-/

namespace QuantumGroup.ClusterRealisation.HalfTwist.Mutations.Sanity

open Cluster

/-- The vertices of one `D_2`-quiver in the numbering of its figure, counted from `0`. -/
def discTwo : Fin 10 → DiscVertex 2 :=
  ![⟨false, .of 0 2 1 (by decide), by decide⟩, ⟨false, .of 1 2 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 2 (by decide), by decide⟩, ⟨false, .of 0 1 2 (by decide), by decide⟩,
    ⟨false, .of 1 1 1 (by decide), by decide⟩, ⟨false, .of 2 1 0 (by decide), by decide⟩,
    ⟨true, .of 1 1 1 (by decide), by decide⟩, ⟨true, .of 0 2 1 (by decide), by decide⟩,
    ⟨true, .of 1 2 0 (by decide), by decide⟩, ⟨true, .of 2 1 0 (by decide), by decide⟩]

/-- The vertices of the `Z_2`-quiver by the numbers `1, …, 18` of its figure, counted from `0`. -/
def zVertex : Fin 18 → TwiceVertex 2 :=
  ![amalgMap 2 (.inl (discTwo 0)), amalgMap 2 (.inl (discTwo 1)), amalgMap 2 (.inl (discTwo 2)),
    amalgMap 2 (.inr (discTwo 1)), amalgMap 2 (.inr (discTwo 2)), amalgMap 2 (.inl (discTwo 3)),
    amalgMap 2 (.inl (discTwo 4)), amalgMap 2 (.inl (discTwo 5)), amalgMap 2 (.inl (discTwo 6)),
    amalgMap 2 (.inl (discTwo 7)), amalgMap 2 (.inr (discTwo 4)), amalgMap 2 (.inr (discTwo 5)),
    amalgMap 2 (.inr (discTwo 6)), amalgMap 2 (.inr (discTwo 7)), amalgMap 2 (.inl (discTwo 8)),
    amalgMap 2 (.inl (discTwo 9)), amalgMap 2 (.inr (discTwo 8)), amalgMap 2 (.inr (discTwo 9))]

/-- The numbering of the figure runs over all vertices, each once. -/
theorem zVertex_bijective : Function.Bijective zVertex :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by decide +kernel⟩

/-- The mutations of `Z_2`: four flips of four mutations, the first at `3`, `10`, `9`, `11`. -/
theorem halfTwistMutations_two :
    halfTwistMutations 2 =
      [2, 9, 8, 10, 15, 14, 6, 9, 11, 3, 12, 2, 8, 10, 15, 11].map zVertex := by
  decide +kernel

/-- The sequence has `4 C(n + 2, 3)` terms for `n = 1, 2, 3`. -/
theorem length_halfTwistMutations :
    (halfTwistMutations 1).length = 4 ∧ (halfTwistMutations 2).length = 16 ∧
      (halfTwistMutations 3).length = 40 := by
  decide +kernel

/-- The permutation of the figure, `(2 7 15 17 13 4) (3 16 18) (8 10 12) (9 11)`. -/
def figPerm : Fin 18 → Fin 18 :=
  ![0, 6, 15, 1, 4, 5, 14, 9, 10, 11, 8, 7, 3, 13, 16, 17, 12, 2]

/-- The permutations of the half twist of `Z_2` are those that act as that of the figure. -/
theorem isHalfTwistPermutation_iff (σ : Equiv.Perm (TwiceVertex 2)) :
    IsHalfTwistPermutation 2 σ ↔ ∀ i, σ (zVertex i) = zVertex (figPerm i) := by
  have h₁ : ∀ i, ∃ t p, initialTriangle 2 t p = zVertex i ∧
      twistedTriangle 2 t p = zVertex (figPerm i) := by decide +kernel
  have h₂ : ∀ t p, ∃ i, zVertex i = initialTriangle 2 t p ∧
      zVertex (figPerm i) = twistedTriangle 2 t p := by decide +kernel
  constructor
  · intro h i
    obtain ⟨t, p, e, e'⟩ := h₁ i
    rw [← e, h t p, e']
  · intro h t p
    obtain ⟨i, e, e'⟩ := h₂ t p
    rw [← e, h i, e']

/-- There is one for `Z_2`, and it is not the identity. -/
theorem exists_isHalfTwistPermutation :
    (∃ σ, IsHalfTwistPermutation 2 σ) ∧ ¬ IsHalfTwistPermutation 2 1 := by
  refine ⟨⟨(Equiv.ofBijective zVertex zVertex_bijective).permCongr
    (Equiv.ofBijective figPerm ((Fintype.bijective_iff_injective_and_card _).2
      ⟨by decide +kernel, rfl⟩)), ?_⟩, fun h => ?_⟩
  · rw [isHalfTwistPermutation_iff]
    intro i
    simp [Equiv.permCongr_apply]
  · exact absurd ((isHalfTwistPermutation_iff 1).1 h 1) (by decide +kernel)

/-- For every `n` exactly one permutation is that of the half twist. -/
theorem existsUnique_isHalfTwistPermutation (n : ℕ) :
    ∃! σ : Equiv.Perm (TwiceVertex n), IsHalfTwistPermutation n σ := by
  obtain ⟨σ, hσ⟩ := ClusterRealisation.exists_isHalfTwistPermutation n
  exact ⟨σ, hσ, fun _ h => isHalfTwistPermutation_unique h hσ⟩

/-- For every `n` the permutation of the half twist is an isomorphism of the quiver with the
mutated one, preserves all frozen variables, and is the only one with its defining property. -/
theorem isHalfTwistPermutation_isomorphism {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (TwiceVertex n)} (hσ : IsHalfTwistPermutation n σ) :
    (∀ a b, mutatedExchange (twiceExchange n) (halfTwistMutations n) (σ a) (σ b) =
        twiceExchange n a b) ∧
      (∀ a, IsFrozen a → σ a = a) ∧ ∀ τ, IsHalfTwistPermutation n τ → τ = σ := by
  refine ⟨mutatedExchange_halfTwist hn hσ, ?_,
    fun τ hτ => isHalfTwistPermutation_unique hτ hσ⟩
  rintro a (⟨⟨s, p, hp⟩, he, hs, hb⟩ | ⟨⟨s, p, hp⟩, he, hs, hb⟩) <;>
    obtain rfl : s = _ := hs <;> (
      have := p.sum_eq
      have := p.x_lt
      change p.x = 0 at hb
      conv_lhs => rw [← initialTriangle_vertex a]
      rw [hσ]
      refine vertexCode_injective ?_
      conv_rhs => rw [vertexCode, he]
      simp only [he, vertexTriangle, vertexPoint, Bool.false_eq_true,
        if_false, if_true, twistedTriangle, Matrix.cons_val, thirdPair, secondPair, firstPair,
        Flip.upper, Flip.lower, TriangleVertex.fromBCA, TriangleVertex.fromCAB,
        apply_dite vertexCode,
        code_initial_zero, code_initial_one, code_initial_two, code_initial_three]
      simp (disch := omega) only [dif_pos, if_pos]
      simp [Prod.ext_iff]
      omega)

/-- For `n = 1` the half twist carries the quiver to the mutated one. -/
theorem mutatedExchange_one (t t' : Fin 4) (p p' : TriangleVertex 2) :
    mutatedExchange (twiceExchange 1) (halfTwistMutations 1) (twistedTriangle 1 t p)
        (twistedTriangle 1 t' p') =
      twiceExchange 1 (initialTriangle 1 t p) (initialTriangle 1 t' p') := by
  revert t t' p p'
  decide +kernel

end QuantumGroup.ClusterRealisation.HalfTwist.Mutations.Sanity

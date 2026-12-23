import Canon.Published2.Braid.BrunnianWord
import Canon.Knot.GoussarovMove.Sanity

/-!
# Tests for the words of the Brunnian braids

* Values: the words of `B_0` and `B_1`, the length of the word of `B_n`.
* The braid of the word of `B_(n + 1)` is a commutator of the braid of the word of `B_n` with a
  clasp, so `B_n` is an `n`-fold commutator of pure braids.
* The braid is Brunnian: deleting any strand leaves the trivial braid.  It is not trivial itself.
* The library's move `M_n` puts the braid of this word in place of parallel strands.
-/

namespace Published2.Braid.BrunnianWordSanity

open scoped Manifold commutatorElement

open _root_.Braid Knot Knot.GoussarovMoveSanity

/-- The word of `B_0` is the clasp of two strands. -/
theorem brunnianWord_zero : brunnianWord 0 = [(0, true), (0, true)] := rfl

/-- The word of `B_1` is the commutator of the two clasps of three strands. -/
theorem brunnianWord_one :
    brunnianWord 1 = [(0, true), (0, true), (1, true), (1, true), (0, false), (0, false),
      (1, false), (1, false)] := rfl

/-- The word of `B_n` has `3 * 2 ^ (n + 1) - 4` letters. -/
theorem length_brunnianWord (n : ℕ) : (brunnianWord n).length + 4 = 3 * 2 ^ (n + 1) :=
  Knot.GoussarovMoveSanity.length_brunnianWord n

/-- The braid `B_(n + 1)` is the commutator of the braid `B_n`, with one straight strand added on
the right, and the clasp of the last two strands. -/
theorem mk_brunnianWord_succ (n : ℕ) :
    BraidGroup.mk (n + 1 + 2) (FreeGroup.mk (brunnianWord (n + 1))) =
      ⁅BraidGroup.inclSucc (n + 2) (BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n))),
        BraidGroup.σ (⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1)) ^ 2⁆ :=
  Knot.GoussarovMoveSanity.mk_brunnianWord_succ n

/-- The braid `B_n` is pure, and it is an `n`-fold commutator: it lies in the term `γ_(n + 1)` of
the lower central series of the pure braid group, which starts with `γ_1`. -/
theorem mk_brunnianWord_mem_lowerCentralSeries (n : ℕ) :
    BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) ∈
      (PureBraidGroup (n + 2)).lowerCentralSeries n :=
  Knot.GoussarovMoveSanity.mk_brunnianWord_mem_lowerCentralSeries n

/-- The braid `B_n` is Brunnian: when one of its `n + 2` strands is deleted, the remaining word is
a word in the generators of the braid group on `n + 1` strands, and its braid is trivial. -/
theorem isBrunnian_brunnianWord (n p : ℕ) (hp : p ≤ n + 1) :
    (∀ a ∈ deleteStrand p (natWord (brunnianWord n)), a.1 < n) ∧
      FreeGroup.lift (Combing.gen (n + 1))
        (FreeGroup.mk (deleteStrand p (natWord (brunnianWord n)))) = 1 :=
  lift_gen_deleteStrand_brunnianWord n p hp

/-- The braid `B_1` is not trivial: it is `(σ 0 * (σ 1)⁻¹) ^ 3`, whose closure is the link of the
Borromean rings. -/
theorem mk_brunnianWord_one_eq_pow_and_ne_one :
    BraidGroup.mk (1 + 2) (FreeGroup.mk (brunnianWord 1)) =
        (BraidGroup.σ (0 : Fin (1 + 2 - 1)) * (BraidGroup.σ (1 : Fin (1 + 2 - 1)))⁻¹) ^ 3 ∧
      BraidGroup.mk (1 + 2) (FreeGroup.mk (brunnianWord 1)) ≠ 1 :=
  ⟨mk_brunnianWord_one_eq_pow, mk_brunnianWord_one_ne_one⟩

/-- The word is the one of the library's move `M_n`: two knots are in position for the move when
the first meets the box of the braids on `n + 2` strands in the braid of this word, the second
meets it in vertical segments, and they agree outside the box. -/
theorem inPosition_iff (n : ℕ)
    (k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsGoussarovMove.InPosition n k₁ k₂ ↔
      k₁.carrier ∩ braidBox (n + 2) = geometricBraid (brunnianWord n) ∧
      k₂.carrier ∩ braidBox (n + 2) = geometricBraid ([] : List (Fin (n + 2 - 1) × Bool)) ∧
      ∀ t : ℝ, k₁ 0 t ∉ braidBox (n + 2) ∨ k₂ 0 t ∉ braidBox (n + 2) → k₁ 0 t = k₂ 0 t :=
  Iff.rfl

end Published2.Braid.BrunnianWordSanity

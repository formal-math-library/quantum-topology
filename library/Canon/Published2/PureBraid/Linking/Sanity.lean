/-
Tests for `Canon.Published2.PureBraid.Linking`: crossing counts of pure braids and the
abelianisation of the pure braid group.
-/
import Canon.Lemmas.Braid.PureInclusion
import Canon.Published2.Braid.Strands
import Canon.Published2.PureBraid.Linking
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Tests for the abelianisation of the pure braid group

* The full twist of two strands counts two for the pair of their colours and nothing for another
  pair; the count is always even; with one colour it is the exponent sum; on a word for the braid it
  is the signed number of crossings of two sets of strands.
* The classes of the full twists of two different strands are a basis of the abelianisation, and the
  coordinates of a pure braid are half its crossing counts.
-/

namespace Published2.PureBraid.LinkingSanity

open _root_.Braid BraidGroup

noncomputable section

variable {n : ℕ}

/-- The pure braid `A i j`. -/
def twist (i j : Fin n) : ↥(PureBraidGroup n) :=
  ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩

/-- The full twists generate the pure braid group. -/
theorem twist_induction {C : ↥(PureBraidGroup n) → Prop} (β : ↥(PureBraidGroup n))
    (twist : ∀ i j, i < j → C (twist i j)) (one : C 1) (mul : ∀ x y, C x → C y → C (x * y))
    (inv : ∀ x, C x → C x⁻¹) : C β := by
  have hβ : β ∈ Subgroup.closure {x : ↥(PureBraidGroup n) |
      ∃ i j : Fin n, i < j ∧ (x : BraidGroup n) = PureBraidGroup.A i j} := by
    rw [PureBraidGroup.closure_mk_A_of_lt]
    trivial
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, hx⟩ := hx
    obtain rfl : LinkingSanity.twist i j = x := Subtype.ext hx.symm
    exact twist i j hij
  | one => exact one
  | mul x y _ _ hx hy => exact mul x y hx hy
  | inv x _ hx => exact inv x hx

/-- The full twist of two different strands counts two for the pair of their colours, and zero for
every other pair. -/
theorem crossingHom_twist {κ : Type*} [DecidableEq κ] {i j : Fin n} (h : i ≠ j) (f : Fin n → κ)
    (z : Sym2 κ) :
    (crossingHom f z (twist i j)).toAdd = if s(f i, f j) = z then 2 else 0 := by
  rcases h.lt_or_gt with h | h
  · exact crossingCount_A_of_lt h f z
  · refine Eq.trans (congrArg (Export.crossingCount · f z) (PureBraidGroup.A_symm i j)) ?_
    rw [crossingCount_A_of_lt h, Sym2.eq_swap]

/-- The class of the full twist does not depend on the order of the two strands. -/
theorem twistClass_symm (i j : Fin n) : twistClass i j = twistClass j i :=
  congrArg Abelianization.of (Subtype.ext (PureBraidGroup.A_symm i j))

/-- On the diagonal the class is trivial. -/
theorem twistClass_self (i : Fin n) : twistClass i i = 1 :=
  (congrArg Abelianization.of (Subtype.ext (PureBraidGroup.A_self i))).trans (map_one _)

/-- The pairs of strands `i < j`. -/
abbrev Pair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- The crossing count between the strands `i` and `j`, on the abelianisation. -/
def count (i j : Fin n) : Additive (Abelianization ↥(PureBraidGroup n)) →+ ℤ :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (crossingHom id s(i, j)))

theorem count_twistClass (p q : Pair n) :
    count p.1.1 p.1.2 (.ofMul (twistClass q.1.1 q.1.2)) = if q = p then 2 else 0 := by
  refine (crossingHom_twist q.2.ne id s(p.1.1, p.1.2)).trans (if_congr ?_ rfl rfl)
  rw [Sym2.eq_iff, Subtype.ext_iff, Prod.ext_iff]
  refine or_iff_left fun h => ?_
  have h1 := p.2
  have h2 := q.2
  rw [← h.1, ← h.2] at h1
  exact absurd h1 h2.not_gt

/-- **The abelianisation is free** on the classes of the full twists of two different strands. -/
theorem exists_basis (n : ℕ) :
    ∃ b : Module.Basis (Pair n) ℤ (Additive (Abelianization ↥(PureBraidGroup n))),
      ∀ p, b p = .ofMul (twistClass p.1.1 p.1.2) := by
  have hi : LinearIndependent ℤ fun p : Pair n =>
      (.ofMul (twistClass p.1.1 p.1.2) : Additive (Abelianization ↥(PureBraidGroup n))) := by
    rw [linearIndependent_iff']
    intro s g hg p hp
    have h := congrArg (count p.1.1 p.1.2) hg
    rw [map_sum, map_zero] at h
    simp only [map_zsmul, count_twistClass, smul_ite, smul_zero, Finset.sum_ite_eq', hp,
      if_true] at h
    simpa using h
  refine ⟨Module.Basis.mk hi (top_le_iff.2 (Submodule.eq_top_iff'.2 fun x => ?_)),
    fun p => Module.Basis.mk_apply _ _ p⟩
  induction x using QuotientGroup.induction_on with
  | H β =>
    induction β using twist_induction with
    | twist i j hij => exact Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩
    | one => exact zero_mem _
    | mul x y hx hy => exact add_mem hx hy
    | inv x hx => exact neg_mem hx

/-- The coordinates of a pure braid in this basis are the linking numbers of its strands, half the
crossing counts. -/
theorem two_mul_repr (b : Module.Basis (Pair n) ℤ (Additive (Abelianization ↥(PureBraidGroup n))))
    (hb : ∀ p, b p = .ofMul (twistClass p.1.1 p.1.2)) (β : ↥(PureBraidGroup n)) (p : Pair n) :
    2 * b.repr (.ofMul (Abelianization.of β)) p = (crossingHom id s(p.1.1, p.1.2) β).toAdd := by
  have h : count p.1.1 p.1.2 (.ofMul (Abelianization.of β)) =
      (crossingHom id s(p.1.1, p.1.2) β).toAdd := rfl
  rw [← h]
  conv_rhs => rw [← b.sum_repr (.ofMul (Abelianization.of β))]
  simp [hb, count_twistClass, mul_comm]

/-- When all strands have the same colour, every crossing counts, and the number is the exponent
sum. -/
theorem crossingHom_const (β : ↥(PureBraidGroup n)) :
    crossingHom (fun _ => ()) s((), ()) β = exponentSum n β := by
  induction β using twist_induction with
  | twist i j h =>
    refine Eq.trans ?_ (PureBraidGroup.exponentSum_A h.ne).symm
    exact (crossingHom_twist h.ne _ _).trans (if_pos rfl)
  | one => rw [map_one, OneMemClass.coe_one, map_one]
  | mul x y hx hy => rw [map_mul, hx, hy, Subgroup.coe_mul, map_mul]
  | inv x hx => rw [map_inv, hx, Subgroup.coe_inv, map_inv]

/-- The number of crossings between strands of two colours is even. -/
theorem even_crossingHom {κ : Type*} (f : Fin n → κ) (z : Sym2 κ) (β : ↥(PureBraidGroup n)) :
    Even (crossingHom f z β).toAdd := by
  classical
  induction β using twist_induction with
  | twist i j h =>
    rw [crossingHom_twist h.ne]
    split_ifs
    · exact even_two
    · exact Even.zero
  | one => rw [map_one]; exact Even.zero
  | mul x y hx hy => rw [map_mul]; exact hx.add hy
  | inv x hx => rw [map_inv]; exact hx.neg

/-- The crossing count on a braid word is the signed number of crossings of two sets of strands. -/
theorem crossingCount_eq_crossingSum {κ : Type*} [DecidableEq κ] (w : List (Fin (n - 1) × Bool))
    (f : Fin n → κ) (x y : κ) :
    Export.crossingCount (mk n (FreeGroup.mk w)) f s(x, y) =
      Braid.crossingSum {i | f i = x} {i | f i = y} w := by
  rw [crossingCount_mk]
  induction w generalizing f with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨i, b⟩ := g
    have h (x : κ) : Braid.afterCrossing {i | f i = x} i =
        ({j | (f ∘ adjSwap n i) j = x} : Finset (Fin n)) := by
      ext j
      simp only [Braid.afterCrossing, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.comp_apply]
      rw [adjSwap, Equiv.symm_swap]
    rw [weightedExponent_cons, Braid.crossingSum, h, h, ih]
    congr 1
    cases b
    · simp [and_comm, or_comm, apply_ite Neg.neg]
    · simp

/-- On a word for a pure braid, the number is the signed number of crossings
`Published2.Braid.crossingSum` of the strands of the one colour with those of the other. -/
theorem crossingHom_mk {κ : Type*} [DecidableEq κ] {w : List (Fin (n - 1) × Bool)}
    (hw : mk n (FreeGroup.mk w) ∈ PureBraidGroup n) (f : Fin n → κ) (x y : κ) :
    (crossingHom f s(x, y) ⟨_, hw⟩).toAdd =
      Braid.crossingSum {i | f i = x} {i | f i = y} w :=
  crossingCount_eq_crossingSum w f x y

end

end Published2.PureBraid.LinkingSanity

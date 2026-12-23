import Canon.RepresentationTheory.Hecke.WeightFunction

noncomputable section

namespace TwoParameterWeightWidening

open CoxeterSystem

/-- The values on generators of the character of `W(B_n)` with `s_i ↦ 1` for `i < n`, `s_n ↦ −1`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
def lastSign (n : ℕ) (i : Fin n) : ℤˣ := if (i : ℕ) + 1 = n then -1 else 1

/-- `lastSign` respects the Coxeter relations of type `B_n` (the bonds at `s_n` are `4` or `2`).

See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
theorem isLiftable_lastSign (n : ℕ) : (CoxeterMatrix.B n).IsLiftable (lastSign n) := by
  intro i i'
  have hi := i.isLt
  have hi' := i'.isLt
  by_cases hii : i = i'
  · subst hii
    unfold lastSign
    split_ifs <;> simp
  have hv : (i : ℕ) ≠ i' := fun h ↦ hii (Fin.ext h)
  unfold lastSign
  by_cases h1 : (i : ℕ) + 1 = n <;> by_cases h2 : (i' : ℕ) + 1 = n
  · omega
  · rw [if_pos h1, if_neg h2, mul_one]
    apply Even.neg_one_pow
    simp only [CoxeterMatrix.B, Matrix.of_apply, if_neg hii]
    split_ifs <;> first | decide | omega
  · rw [if_neg h1, if_pos h2, one_mul]
    apply Even.neg_one_pow
    simp only [CoxeterMatrix.B, Matrix.of_apply, if_neg hii]
    split_ifs <;> first | decide | omega
  · rw [if_neg h1, if_neg h2, mul_one, one_pow]

/-- The chosen reduced expression of a simple reflection `s_i` (`Classical.choose` of
`cs.exists_isReduced`) is a single letter `j` with `s_j = s_i`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
theorem choose_exists_isReduced_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    ∃ j, (cs.exists_isReduced (cs.simple i)).choose = [j] ∧ cs.simple j = cs.simple i := by
  have hspec := (cs.exists_isReduced (cs.simple i)).choose_spec
  generalize (cs.exists_isReduced (cs.simple i)).choose = ω at hspec ⊢
  obtain ⟨hred, hprod⟩ := hspec
  have h1 : cs.length (cs.wordProd ω) = ω.length := hred
  rw [← hprod, cs.length_simple] at h1
  rcases ω with _ | ⟨j, _ | ⟨k, t⟩⟩
  · simp only [List.length_nil] at h1
    omega
  · exact ⟨j, rfl, by simpa using hprod.symm⟩
  · simp only [List.length_cons] at h1
    omega

/-- `L(s_i) = a` for `i < n` and `L(s_n) = b` (`s_n` the index `n - 1`, at the bond `4`), for all
integers `a, b`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
theorem twoParameterWeight_simple {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B n) W) (a b : ℤ) (i : Fin n) :
    cs.twoParameterWeight a b (cs.simple i) = if (i : ℕ) + 1 = n then b else a := by
  obtain ⟨j, hj, hji⟩ := choose_exists_isReduced_simple cs i
  have hsign : lastSign n j = lastSign n i := by
    rw [← cs.lift_apply_simple (isLiftable_lastSign n),
      ← cs.lift_apply_simple (isLiftable_lastSign n), hji]
  unfold twoParameterWeight
  rw [hj]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold lastSign at hsign
  split_ifs at hsign ⊢ <;>
    first | rfl | exact absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) hsign) (by norm_num)

/-- The instance: Mathlib's Coxeter group of type `B_2` (the group presented by the Coxeter
matrix `CoxeterMatrix.B 2`) with its standard Coxeter system; `s_2` is the index `1`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
def typeB2 : CoxeterSystem (CoxeterMatrix.B 2) (CoxeterMatrix.B 2).Group :=
  (CoxeterMatrix.B 2).toCoxeterSystem

/-- The widening: in type `B_2` the declaration at `a = -1`, `b = 2` gives `L(s_1) = -1` and
`L(s_2) = 2`, while the source's assumption `a > 0` (§22.11)
fails at `a = -1`. The stated values `-1` and `2` differ and neither is `0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
theorem twoParameterWeight_neg_one_two :
    typeB2.twoParameterWeight (-1) 2 (typeB2.simple 0) = -1 ∧
      typeB2.twoParameterWeight (-1) 2 (typeB2.simple 1) = 2 ∧
      ¬ (0 < (-1 : ℤ)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [twoParameterWeight_simple]
    decide
  · rw [twoParameterWeight_simple]
    decide

/-- The print's regime given back: at `a = 2`, `b = 1` (both `> 0`) the values on the generators of
type `B_2` are `L(s_1) = 2 > 0` and `L(s_2) = 1 > 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
theorem twoParameterWeight_two_one :
    typeB2.twoParameterWeight 2 1 (typeB2.simple 0) = 2 ∧
      typeB2.twoParameterWeight 2 1 (typeB2.simple 1) = 1 ∧
      0 < typeB2.twoParameterWeight 2 1 (typeB2.simple 0) ∧
      0 < typeB2.twoParameterWeight 2 1 (typeB2.simple 1) := by
  simp only [twoParameterWeight_simple]
  decide

end TwoParameterWeightWidening

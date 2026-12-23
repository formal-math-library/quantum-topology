import Canon.Other.Proofs.QuantumGroup.Idempotented
import Canon.Other.Proofs.QuantumGroup.Sl2RootDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation

/-!
# The idempotented quantum group of `sl₂`

Lusztig's canonical basis of the idempotented quantum group of `sl₂`, in Lauda's notation.
-/

noncomputable section

namespace Canon

namespace sl2RootDatum

open RootDatum

@[simp] lemma root_eq (i : Fin 1) : sl2RootDatum.root i = 2 := rfl

@[simp] lemma coroot_apply (i : Fin 1) (n : ℤ) : sl2RootDatum.coroot i n = n := rfl

/-- The exponents of `E^(a) F^(b)`, read as a sequence of divided powers. -/
def efExponents (a b : ℕ) : List (SignedIndex (Fin 1) × ℕ) := [(.pos 0, a), (.neg 0, b)]

/-- The exponents of `F^(b) E^(a)`, read as a sequence of divided powers. -/
def feExponents (a b : ℕ) : List (SignedIndex (Fin 1) × ℕ) := [(.neg 0, b), (.pos 0, a)]

lemma add_seqWeight_efExponents {n m : ℤ} {a b : ℕ} (h : n + 2 * a - 2 * b = m) :
    n + sl2RootDatum.seqWeight (expandDivided (efExponents a b)) = m := by
  simp [efExponents]
  omega

lemma add_seqWeight_feExponents {n m : ℤ} {a b : ℕ} (h : n + 2 * a - 2 * b = m) :
    n + sl2RootDatum.seqWeight (expandDivided (feExponents a b)) = m := by
  simp [feExponents]
  omega

/-- The element `E^(a) F^(b) 1_n` of `1_m U̇ 1_n`, where `m = n + 2a - 2b`.

-/
def divEF {n m : ℤ} (a b : ℕ) (h : n + 2 * a - 2 * b = m) : sl2RootDatum.IdempotentedHom n m :=
  sl2RootDatum.dividedMonomial (efExponents a b) (add_seqWeight_efExponents h)

/-- The element `F^(b) E^(a) 1_n` of `1_m U̇ 1_n`, where `m = n + 2a - 2b`.

-/
def divFE {n m : ℤ} (a b : ℕ) (h : n + 2 * a - 2 * b = m) : sl2RootDatum.IdempotentedHom n m :=
  sl2RootDatum.dividedMonomial (feExponents a b) (add_seqWeight_feExponents h)

/-- At `n = b - a` the two products of divided powers agree. -/
lemma divEF_eq_divFE {n m : ℤ} {a b : ℕ} (h : n + 2 * a - 2 * b = m) (hn : n = (b : ℤ) - a) :
    divEF a b h = divFE a b h := by
  have key := sl2RootDatum.residue_pos_pow_mul_neg_pow_comm (lam := n) (0 : Fin 1) a b []
    (by simp [hn])
  rw [residue_eq_residue, word_nil, mul_one, mul_one, ← word_replicate, ← word_replicate,
    ← word_append, ← word_append] at key
  simp only [divEF, divFE, dividedMonomial, efExponents, feExponents, expandDivided_cons,
    expandDivided_nil, List.append_nil, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, SignedIndex.index]
  rw [mul_comm]
  congr 1
  exact sub_eq_zero.1 (((map_sub _ _ _).symm).trans (sl2RootDatum.toHom_eq_zero.2 key))

/-- Lusztig's canonical basis of `1_m U̇ 1_n` for `sl₂`: the elements `E^(a) F^(b) 1_n` with
`n ≤ b - a` and `F^(b) E^(a) 1_n` with `n ≥ b - a`, where `m = n + 2a - 2b`.



-/
def canonicalBasis (n m : ℤ) : Set (sl2RootDatum.IdempotentedHom n m) :=
  {x | ∃ (a b : ℕ) (h : n + 2 * a - 2 * b = m),
    (n ≤ (b : ℤ) - a ∧ x = divEF a b h) ∨ ((b : ℤ) - a ≤ n ∧ x = divFE a b h)}

lemma canonicalBasis_subset_integralForm (n m : ℤ) :
    canonicalBasis n m ⊆ sl2RootDatum.integralForm n m := by
  rintro x ⟨a, b, h, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
    exact sl2RootDatum.dividedMonomial_mem_integralForm _ _

end sl2RootDatum

end Canon

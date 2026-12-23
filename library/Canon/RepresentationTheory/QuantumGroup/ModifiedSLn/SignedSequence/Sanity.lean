import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Datum

section

noncomputable section

open QuantumGroup (ratParam cartanOfGram balancedDividedPower
  SignedSequence DividedPowerSignedSequence slRootDatum
  IsSymmetrisableGram gramSymmetriser isSymmetrisableGram_A)
open scoped Matrix

namespace QuantumGroup.SignedSequenceSanity

variable {ι : Type*}

theorem neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := fun h => by
  have := congrArg Units.val h
  norm_num at this

theorem cartanA_diag (n : ℕ) (i : Fin n) : CartanMatrix.A n i i = 2 :=
  congrFun (CartanMatrix.A_diag n) i

theorem expand_cons (p : ℤˣ × ι × ℕ+) (s : DividedPowerSignedSequence ι) :
    DividedPowerSignedSequence.expand (p :: s) =
      List.replicate p.2.2 (p.1, p.2.1) ++ DividedPowerSignedSequence.expand s := by
  simp [DividedPowerSignedSequence.expand]

theorem sum_weight_of_isPositive :
    ∀ s : DividedPowerSignedSequence ι, s.IsPositive →
      Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ) s.weight =
        (DividedPowerSignedSequence.length s : ℤ)
  | [], _ => by simp [DividedPowerSignedSequence.weight, DividedPowerSignedSequence.length]
  | p :: s, h => by
    have hp : p.1 = 1 := h p (List.mem_cons_self ..)
    have ih := sum_weight_of_isPositive s fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [DividedPowerSignedSequence.weight, DividedPowerSignedSequence.length,
      List.map_cons, List.sum_cons, map_add, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.id_apply, hp] at ih ⊢
    rw [ih]
    push_cast
    ring

end QuantumGroup.SignedSequenceSanity

namespace QuantumGroup

variable {ι : Type*}

namespace SignedSequence

/-- `|(+i, -j)| = i - j`: catches a support sum that ignores the signs.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem supportSum_pair (i j : ι) :
    supportSum [(1, i), (-1, j)] = Finsupp.single i 1 - Finsupp.single j 1 := by
  simp [supportSum, sub_eq_add_neg, Finsupp.single_neg]

/-- `|∅| = 0`: catches a support sum with a nonzero base value.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem supportSum_nil : supportSum ([] : SignedSequence ι) = 0 := by
  simp [supportSum]

/-- `|i j| = |i| + |j|`: catches a support sum that is not additive under concatenation.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem supportSum_append (s t : SignedSequence ι) :
    supportSum (s ++ t) = supportSum s + supportSum t := by
  simp [supportSum]

/-- `|-i| = -|i|`: catches a sign reversal that does not flip every sign.
Catalogue: qt-def-negative-sequence-sign-reversal-and-concatenation-of-sequenc. -/
theorem supportSum_neg (s : SignedSequence ι) : supportSum (neg s) = -supportSum s := by
  induction s with
  | nil => simp [supportSum, neg]
  | cons p s ih =>
    simp only [supportSum, neg, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Units.val_neg, Finsupp.single_neg, neg_add]

/-- `-(+i, -j) = (-i, +j)`: catches a sign reversal that also reverses the order of the terms.
Catalogue: qt-def-negative-sequence-sign-reversal-and-concatenation-of-sequenc. -/
theorem neg_pair (i j : ι) : neg [(1, i), (-1, j)] = [(-1, i), (1, j)] := by
  simp [neg]

/-- For a positive `i`, `-i` is negative (also for `i = ∅`): catches ⸢some sign `-`⸣.
Catalogue: qt-def-negative-sequence-sign-reversal-and-concatenation-of-sequenc. -/
theorem isNegative_neg_of_isPositive {s : SignedSequence ι} (h : s.IsPositive) :
    (neg s).IsNegative := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  simp [h q hq]

/-- The empty sequence is both positive and negative: catches ⸢some sign⸣ versions.
Catalogue: qt-def-positive-sequence-sseq-and-seq-nu. -/
theorem isPositive_nil_and_isNegative_nil :
    IsPositive ([] : SignedSequence ι) ∧ IsNegative ([] : SignedSequence ι) :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- `(+i, -j)` is neither positive nor negative: catches ⸢some sign⸣ versions.
Catalogue: qt-def-positive-sequence-sseq-and-seq-nu. -/
theorem not_isPositive_pair (i j : ι) :
    ¬ IsPositive [(1, i), (-1, j)] ∧ ¬ IsNegative [(1, i), (-1, j)] :=
  ⟨fun h => QuantumGroup.SignedSequenceSanity.neg_one_ne_one (h (-1, j) (by simp)),
    fun h => QuantumGroup.SignedSequenceSanity.neg_one_ne_one (h (1, i) (by simp)).symm⟩

/-- `(+i) ∈ Seq(i)` and `(+i, +i) ∈ Seq(2i)`: catches a wrong index count.
Catalogue: qt-def-positive-sequence-sseq-and-seq-nu. -/
theorem mem_seq (i : ι) : [(1, i)] ∈ seq (Finsupp.single i 1) ∧
    [(1, i), (1, i)] ∈ seq (Finsupp.single i 2) := by
  refine ⟨⟨by simp [IsPositive], by simp [Finsupp.toMultiset_single]⟩,
    ⟨by simp [IsPositive], ?_⟩⟩
  simp [Finsupp.toMultiset_single, Multiset.nsmul_singleton, Multiset.replicate_succ]
  rfl

/-- `(-i) ∉ Seq(i)` and `(+i) ∉ Seq(2i)`: catches a `Seq(ν)` without positivity or one that
records which indices occur but not how often.
Catalogue: qt-def-positive-sequence-sseq-and-seq-nu. -/
theorem not_mem_seq (i : ι) : [(-1, i)] ∉ seq (Finsupp.single i 1) ∧
    [(1, i)] ∉ seq (Finsupp.single i 2) := by
  refine ⟨fun h =>
    QuantumGroup.SignedSequenceSanity.neg_one_ne_one (h.1 _ (List.mem_singleton_self _)),
    fun h => ?_⟩
  have := congrArg Multiset.card h.2
  simp [Finsupp.toMultiset_single] at this

/-- There are `(2n) ^ m` signed sequences of length `m` over `n` indices: every entry has one of
two signs and one of the `n` indices. -/
theorem card_length_eq (n m : ℕ) :
    Nat.card {s : SignedSequence (Fin n) // s.length = m} = (2 * n) ^ m := by
  show Nat.card (List.Vector (ℤˣ × Fin n) m) = _
  simp [Nat.card_eq_fintype_card, card_vector, Fintype.card_units_int]

/-- Only the empty sequence is its own reversal of signs, as no sign is its own opposite. -/
theorem isPositive_and_isNegative_of_neg_eq (s : SignedSequence ι) (h : neg s = s) :
    IsPositive s ∧ IsNegative s := by
  cases s with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons p t =>
    rcases Int.units_eq_one_or p.1 with hp | hp <;> simp [neg, Prod.ext_iff, hp] at h

end SignedSequence

namespace DividedPowerSignedSequence

/-- `|(+i^{(2)}, -j^{(1)})| = 2i - j`: catches a weight ignoring exponents or signs.
Catalogue: qt-def-divided-powers-signed-sequence. -/
theorem weight_pair (i j : ι) :
    weight [(1, i, 2), (-1, j, 1)] = Finsupp.single i 2 - Finsupp.single j 1 := by
  simp [weight, sub_eq_add_neg, Finsupp.single_neg]

/-- `‖(+i^{(2)}, -j^{(3)})‖ = 5`: catches a length counting the terms `m`.
Catalogue: qt-def-divided-powers-signed-sequence. -/
theorem length_pair (i j : ι) : length [(1, i, 2), (-1, j, 3)] = 5 := rfl

/-- `‖i‖ = 0` only for the empty dpss: catches exponents allowed to be `0`.
Catalogue: qt-def-divided-powers-signed-sequence. -/
theorem length_eq_zero_iff (s : DividedPowerSignedSequence ι) : length s = 0 ↔ s = [] := by
  cases s with
  | nil => simp [length]
  | cons p s => simp [length, p.2.2.ne_zero]

/-- Two dpss of length `0` are equal, both being empty: catches exponents allowed to be `0`, for
which `(+i^{(0)})` is a second dpss of length `0`.
Catalogue: qt-def-divided-powers-signed-sequence. -/
theorem eq_of_length_eq_zero (s t : DividedPowerSignedSequence ι) (hs : length s = 0)
    (ht : length t = 0) : s = t := by
  rw [(length_eq_zero_iff s).1 hs, (length_eq_zero_iff t).1 ht]

/-- The least exponent that a term of a dpss can carry is `1`: the exponents are positive
integers; catches exponents allowed to be `0`.
Catalogue: qt-def-divided-powers-signed-sequence. -/
theorem bot_exponent_eq_one :
    ([(1, (), ⊥)] : DividedPowerSignedSequence Unit) = [(1, (), 1)] := by
  decide

/-- The expansion of `(-i^{(2)})` is `(-i, -i)`: catches dropped repetitions or signs.
Catalogue: qt-def-expansion-of-a-divided-powers-signed-sequence. -/
theorem expand_single (i : ι) : expand [(-1, i, 2)] = [(-1, i), (-1, i)] := by
  simp [expand, List.replicate_succ]

/-- `|î| = |i|`: catches an expansion or weight that loses the exponents.
Catalogue: qt-def-expansion-of-a-divided-powers-signed-sequence. -/
theorem supportSum_expand (s : DividedPowerSignedSequence ι) :
    (expand s).supportSum = s.weight := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [QuantumGroup.SignedSequenceSanity.expand_cons, SignedSequence.supportSum_append, ih]
    simp [SignedSequence.supportSum, weight, List.map_replicate, List.sum_replicate,
      Finsupp.smul_single, mul_comm]

/-- `‖i‖` is the number of terms of `î`: catches an expansion keeping one copy per term.
Catalogue: qt-def-expansion-of-a-divided-powers-signed-sequence. -/
theorem length_expand (s : DividedPowerSignedSequence ι) :
    List.length (expand s) = length s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [QuantumGroup.SignedSequenceSanity.expand_cons, List.length_append, List.length_replicate,
      ih]
    simp [length]

/-- `[]` is positive and `(+i^{(1)}, -i^{(1)})` is not: catches ⸢some sign `+`⸣.
Catalogue: qt-def-set-sseqd-of-all-divided-powers-signed-sequences. -/
theorem isPositive_nil_not_isPositive_pair (i : ι) :
    IsPositive ([] : DividedPowerSignedSequence ι) ∧ ¬ IsPositive [(1, i, 1), (-1, i, 1)] :=
  ⟨fun _ h => absurd h List.not_mem_nil,
    fun h => QuantumGroup.SignedSequenceSanity.neg_one_ne_one (h (-1, i, 1) (by simp))⟩

/-- A dpss `i` is positive iff `î` is: `SSeqd+` is the preimage of `SSeq+`.
Catalogue: qt-def-set-sseqd-of-all-divided-powers-signed-sequences. -/
theorem isPositive_iff_isPositive_expand (s : DividedPowerSignedSequence ι) :
    s.IsPositive ↔ (expand s).IsPositive := by
  simp only [IsPositive, SignedSequence.IsPositive, expand, List.mem_flatMap,
    List.mem_replicate]
  constructor
  · rintro h _ ⟨p, hp, -, rfl⟩
    exact h p hp
  · intro h p hp
    exact h (p.1, p.2.1) ⟨p, hp, p.2.2.ne_zero, rfl⟩

/-- `(+i^{(2)}) ∈ Seqd(2i)`: catches a `Seqd(ν)` comparing `ν` with the unweighted sum.
Catalogue: qt-def-seqd-positive-divided-power-sequences-of-weight. -/
theorem mem_seqd (i : ι) : [(1, i, 2)] ∈ seqd (Finsupp.single i 2) :=
  ⟨by simp [IsPositive], by simp [weight]⟩

/-- `(-i^{(1)}, +i^{(2)}) ∉ Seqd(i)` although its weight is `i`: catches dropped positivity.
Catalogue: qt-def-seqd-positive-divided-power-sequences-of-weight. -/
theorem not_mem_seqd (i : ι) : [(-1, i, 1), (1, i, 2)] ∉ seqd (Finsupp.single i 1) :=
  fun h => QuantumGroup.SignedSequenceSanity.neg_one_ne_one (h.1 (-1, i, 1) (by simp))

/-- `Seqd(0) = {∅}`: every `a_r ≥ 1`, so the empty dpss is the only positive one of weight `0`;
catches exponents allowed to be `0` and dropped positivity (`(-i^{(1)}, +i^{(1)})` has weight `0`).
Catalogue: qt-def-seqd-positive-divided-power-sequences-of-weight. -/
theorem seqd_zero : seqd (0 : ι →₀ ℕ) = {[]} := by
  ext s
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hw⟩
    have h := QuantumGroup.SignedSequenceSanity.sum_weight_of_isPositive s hpos
    rw [hw, Finsupp.mapRange_zero, map_zero] at h
    exact (length_eq_zero_iff s).1 (by exact_mod_cast h.symm)
  · rintro rfl
    exact ⟨fun _ h => absurd h List.not_mem_nil, by simp [weight]⟩

end DividedPowerSignedSequence

end QuantumGroup

namespace Matrix.RootDatum

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [DecidableEq X]
  {A : Matrix ι ι ℤ} (D : (cartanOfGram A)ᵀ.RootDatum X (ι → ℤ)) (k : Type*) [Field k]

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
/-- `(+i, -j)_X = i_X - j_X`: catches a weight that ignores the signs.
Catalogue: qt-not-the-product-e-i-e-i-1-lambda-and-the-weight-i-x-of-a-signed. -/
theorem weightX_pair (i j : ι) :
    D.weightX [(1, i), (-1, j)] = D.simpleRoot i - D.simpleRoot j := by
  simp [weightX, sub_eq_add_neg]

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
/-- The weight of a concatenation is the sum of the weights.
Catalogue: qt-not-the-product-e-i-e-i-1-lambda-and-the-weight-i-x-of-a-signed. -/
theorem weightX_append (s t : SignedSequence ι) :
    D.weightX (s ++ t) = D.weightX s + D.weightX t := by
  simp [weightX]

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
/-- `i_X` is the image of the element `∑ ε_k i_k` of `ℤ[I]` under `i ↦ i_X`.
Catalogue: qt-not-the-product-e-i-e-i-1-lambda-and-the-weight-i-x-of-a-signed. -/
theorem weightX_eq_linearCombination_supportSum (s : SignedSequence ι) :
    D.weightX s = Finsupp.linearCombination ℤ D.simpleRoot s.supportSum := by
  induction s with
  | nil => simp [weightX, SignedSequence.supportSum]
  | cons p s ih =>
    simp only [weightX, SignedSequence.supportSum, List.map_cons, List.sum_cons, map_add,
      Finsupp.linearCombination_single] at ih ⊢
    rw [ih]

namespace SignedSequenceAlgebra

omit [Fintype ι] [DecidableEq ι]

/-- The product (2.40) on basis vectors: `E_{i'} 1_μ · E_i 1_λ = E_{i'i} 1_λ` if
`μ = λ + i_X`, else `0`; catches the opposite concatenation, a flipped weight condition and a
rescaled basis.
Catalogue: qt-con-the-algebra-u-with-basis-ei-1. -/
theorem basis_mul_basis (a b : SignedSequence ι × X) :
    basis D k a * basis D k b =
      if a.2 = b.2 + D.weightX b.1 then basis D k (a.1 ++ b.1, b.2) else 0 := by
  change Finsupp.sum (α := SignedSequence ι × X) (M := RatFunc k)
      (N := SignedSequence ι × X →₀ RatFunc k) (Finsupp.single a 1) (fun a x =>
        Finsupp.sum (α := SignedSequence ι × X) (M := RatFunc k) (Finsupp.single b 1)
          fun b y => if a.2 = b.2 + D.weightX b.1 then Finsupp.single (a.1 ++ b.1, b.2) (x * y)
            else 0) = _
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp only [mul_one]; rfl
  all_goals simp

/-- `1_λ 1_λ = 1_λ` and `1_{λ'} 1_λ = 0` for `λ' ≠ λ` in `′U`.
Catalogue: qt-con-the-algebra-u-with-basis-ei-1. -/
theorem basis_nil_mul_basis_nil (l l' : X) :
    basis D k ([], l) * basis D k ([], l) = basis D k ([], l) ∧
      (l' ≠ l → basis D k ([], l') * basis D k ([], l) = 0) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [basis_mul_basis, if_pos (by simp [weightX])]; rfl
  · rw [basis_mul_basis, if_neg (by simpa [weightX] using h)]

/-- `E_{(+i)} 1_{λ + j_X} · E_{(+j)} 1_λ = E_{(+i, +j)} 1_λ` in `′U`.
Catalogue: qt-con-the-algebra-u-with-basis-ei-1. -/
theorem basis_mul_basis_concat (i j : ι) (l : X) :
    basis D k ([(1, i)], l + D.simpleRoot j) * basis D k ([(1, j)], l) =
      basis D k ([(1, i), (1, j)], l) := by
  rw [basis_mul_basis, if_pos (by simp [weightX])]; rfl

/-- `E_{(+i)} 1_λ · E_{(+j)} 1_λ = 0` in `′U` (the weights do not match: `j_X ≠ 0`).
Catalogue: qt-con-the-algebra-u-with-basis-ei-1. -/
theorem basis_mul_basis_eq_zero (i j : ι) (l : X) :
    basis D k ([(1, i)], l) * basis D k ([(1, j)], l) = 0 := by
  have h0 : D.simpleRoot j ≠ 0 := fun h0 => by
    have h2 := D.pairing_simpleCoroot_simpleRoot j j
    rw [h0, map_zero, D.isGeneralizedCartan.diag] at h2
    norm_num at h2
  rw [basis_mul_basis, if_neg (fun h => h0 (by simpa [weightX] using h))]

end SignedSequenceAlgebra

end Matrix.RootDatum

namespace Matrix.RootDatum

/-- `i_X` at the `sl_2` root datum, whose coweight lattice is `Y = Hom(ℤ, ℤ)`, not `ℤ^I`: with
`α = 2`, `(+•, +•)_X = 4`; catches a weight stated only for `Y = ℤ^I`.
Catalogue: qt-not-the-product-e-i-e-i-1-lambda-and-the-weight-i-x-of-a-signed. -/
theorem weightX_sl2_pair :
    QuantumGroup.sl2WeightDatum.weightX [((1 : ℤˣ), ()), ((1 : ℤˣ), ())] = (4 : ℤ) := by
  simp only [weightX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Units.val_one,
    one_smul]
  rfl

end Matrix.RootDatum

namespace QuantumGroup

open Matrix.RootDatum

variable (k : Type*) [Field k]

/-- `sl_2`: the simple root is `1_X = 2 ∈ ℤ¹`: catches the opposite weight-sign convention.
Catalogue: qt-def-quantized-enveloping-algebra-of-sl-n. -/
theorem slRootDatum_two_simpleRoot : (slRootDatum 2).simpleRoot 0 = 2 := by
  funext j; fin_cases j; decide

end QuantumGroup

namespace QuantumGroup

namespace SignedSequence

variable {ι : Type*}

/-- Agreement of the partial-sequence notation `…i″…` with `List.IsInfix`: writing `…i″…`
for a signed sequence `i` says exactly that `i = i′ i″ i‴` for some unlabelled flanking
pieces `i′, i‴`, i.e. `i″ <:+: i`.
Catalogue: qt-not-partial-sequence-notation-i. -/
theorem isInfix_iff_exists_flanking (i'' i : SignedSequence ι) :
    List.IsInfix i'' i ↔ ∃ i' i''' : SignedSequence ι, i' ++ i'' ++ i''' = i :=
  Iff.rfl

/-- The notation on an explicit sequence: `(+1)` sits in `(-0, +1, +0)` as `…(+1)…` with
flanks `(-0)` and `(+0)`, while `(-1)` does not (the sign is part of the term).
Catalogue: qt-not-partial-sequence-notation-i. -/
theorem isInfix_example :
    List.IsInfix ([(1, 1)] : SignedSequence (Fin 2)) [(-1, 0), (1, 1), (1, 0)] ∧
      ¬ List.IsInfix ([(-1, 1)] : SignedSequence (Fin 2)) [(-1, 0), (1, 1), (1, 0)] := by
  refine ⟨(isInfix_iff_exists_flanking _ _).2 ⟨[(-1, 0)], [(1, 0)], rfl⟩, ?_⟩
  rw [List.singleton_infix_iff]
  simp

end SignedSequence

end QuantumGroup

namespace QuantumGroup.GramSanity

/-- The Gram matrix `(i · j)` of a Cartan datum satisfies `IsSymmetrisableGram`: a Cartan datum
in the sense of `CartanDatum` gives a Gram matrix accepted by `gramSymmetriser`.
Catalogue: qt-def-cartan-datum. -/
theorem isSymmetrisableGram_of_cartanDatum {I : Type*} (D : CartanDatum I) :
    IsSymmetrisableGram (Matrix.of D.pairing) where
  symm i j := D.isSymm.eq _ _
  diag_pos i := by
    obtain ⟨m, hm, h⟩ := D.exists_form_single_self i
    simp only [Matrix.of_apply, CartanDatum.pairing, h]; omega
  two_dvd_diag i := by
    obtain ⟨m, -, h⟩ := D.exists_form_single_self i
    exact ⟨m, by simp only [Matrix.of_apply, CartanDatum.pairing, h]⟩
  diag_dvd i j := by
    by_cases hij : i = j
    · subst hij; exact dvd_mul_left _ _
    · obtain ⟨n, hn⟩ := D.exists_d i j hij
      have h : Matrix.of D.pairing i i ∣ -2 * Matrix.of D.pairing i j :=
        ⟨n, by simp only [Matrix.of_apply, CartanDatum.pairing, hn]; ring⟩
      rw [show 2 * Matrix.of D.pairing i j = -(-2 * Matrix.of D.pairing i j) by ring]
      exact dvd_neg.mpr h

/-- For a Cartan datum, `(cartanOfGram (i · j))ᵀ` is the Cartan matrix `CartanDatum.cartanMatrix`:
the root data of `ModifiedSLn` have the same Cartan matrix as the Cartan datum.
Catalogue: qt-def-cartan-datum. -/
theorem cartanOfGram_pairing_transpose {I : Type*} (D : CartanDatum I) :
    (cartanOfGram (Matrix.of D.pairing))ᵀ = D.cartanMatrix := by
  ext i j
  simp only [Matrix.transpose_apply, cartanOfGram, CartanDatum.cartanMatrix, Matrix.of_apply,
    CartanDatum.pairing, D.isSymm.eq (Finsupp.single j 1)]

/-- The Gram matrix of `B₂`: `α₀ · α₀ = 2`, `α₁ · α₁ = 4`, `α₀ · α₁ = -2`. These are the values of
the `B₂` row of the standard models of qt-def-cartan-datum.
Catalogue: qt-def-cartan-datum. -/
def gramB2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -2, 4]

/-- The `B₂` Gram matrix satisfies `IsSymmetrisableGram`: a non-simply-laced inhabitant.
Catalogue: qt-def-cartan-datum. -/
theorem isSymmetrisableGram_gramB2 : IsSymmetrisableGram gramB2 where
  symm i j := by fin_cases i <;> fin_cases j <;> decide
  diag_pos := by decide
  two_dvd_diag := by decide
  diag_dvd := by decide

/-- The Cartan matrix of `gramB2` is `!![2, -2; -1, 2]`, the matrix `cartanB2` of the companion of
`TwoKacMoody.QuantumGroup`.
Catalogue: qt-def-cartan-datum. -/
theorem cartanOfGram_gramB2 : (cartanOfGram gramB2)ᵀ = !![2, -2; -1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Catalogue: qt-def-cartan-datum. -/
theorem gramSymmetriser_gramB2 :
    (gramSymmetriser isSymmetrisableGram_gramB2 : Fin 2 → ℕ) = ![1, 2] := by
  funext i; fin_cases i <;> rfl

/-- `(1)` is not accepted: its diagonal entry is odd.
Catalogue: qt-def-cartan-datum. -/
theorem not_isSymmetrisableGram_one : ¬ IsSymmetrisableGram !![(1 : ℤ)] :=
  fun h => absurd (h.two_dvd_diag 0) (by decide)

/-- `!![2, -1; -2, 2]` is not accepted: it is not symmetric.
Catalogue: qt-def-cartan-datum. -/
theorem not_isSymmetrisableGram_asymm : ¬ IsSymmetrisableGram !![(2 : ℤ), -1; -2, 2] :=
  fun h => absurd (h.symm 0 1) (by decide)

/-- `!![4, -1; -1, 2]` is not accepted: `4` does not divide `2 · (-1)`.
Catalogue: qt-def-cartan-datum. -/
theorem not_isSymmetrisableGram_diag_dvd : ¬ IsSymmetrisableGram !![(4 : ℤ), -1; -1, 2] :=
  fun h => absurd (h.diag_dvd 0 1) (by decide)

/-- The Gram matrix `CartanMatrix.A 1` of `sl₂` satisfies `IsSymmetrisableGram`: a simply laced
inhabitant, with `d = 1`.
Catalogue: qt-def-cartan-datum. -/
theorem isSymmetrisableGram_sl2 : IsSymmetrisableGram (CartanMatrix.A (2 - 1)) :=
  isSymmetrisableGram_A _

/-- With `ι` finite and a root datum of type `(cartanOfGram A)ᵀ`, a Gram matrix accepted by
`IsSymmetrisableGram` is the Gram matrix `(i · j)` of a Cartan datum: the root datum supplies the
sign `A i j ≤ 0` for `i ≠ j`, which `IsSymmetrisableGram` does not ask.
Catalogue: qt-def-cartan-datum. -/
theorem exists_cartanDatum_of_isSymmetrisableGram {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {A : Matrix ι ι ℤ} (hA : IsSymmetrisableGram A)
    (D : (cartanOfGram A)ᵀ.RootDatum X Y) :
    ∃ C : CartanDatum ι, Matrix.of C.pairing = A := by
  classical
  have := Fintype.ofFinite ι
  let b : Module.Basis ι ℤ (ι →₀ ℤ) := Finsupp.basisSingleOne
  have hb : ∀ i, b i = Finsupp.single i 1 := fun i => by
    rw [Finsupp.coe_basisSingleOne]
  have hB : ∀ i j, Matrix.toLinearMap₂ b b A (Finsupp.single i 1) (Finsupp.single j 1) = A i j :=
    fun i j => by rw [← hb, ← hb, Matrix.toLinearMap₂_apply_basis]
  refine ⟨{ finite := inferInstance
            form := Matrix.toLinearMap₂ b b A
            isSymm := ?_
            exists_form_single_self := ?_
            exists_d := ?_ }, ?_⟩
  · refine LinearMap.BilinForm.isSymm_iff_flip.2
      (LinearMap.BilinForm.ext_basis b fun i j => ?_)
    rw [LinearMap.BilinForm.flip_apply, hb, hb, hB, hB, hA.symm]
  · intro i
    obtain ⟨m, hm⟩ := hA.two_dvd_diag i
    have hpos := hA.diag_pos i
    refine ⟨m.toNat, by omega, ?_⟩
    rw [hB, hm, Int.toNat_of_nonneg (by omega)]
  · intro i j hij
    obtain ⟨c, hc⟩ := hA.diag_dvd i j
    have hpos := hA.diag_pos i
    have hC : (cartanOfGram A)ᵀ i j = c := by
      rw [Matrix.transpose_apply, cartanOfGram, Matrix.of_apply, hA.symm j i, hc,
        Int.mul_ediv_cancel_left _ hpos.ne']
    have hneg := D.isGeneralizedCartan.nonpos i j hij
    rw [hC] at hneg
    refine ⟨(-c).toNat, ?_⟩
    rw [hB, hB, Int.toNat_of_nonneg (by omega)]
    linarith
  · ext i j
    exact hB i j

end QuantumGroup.GramSanity

end
end

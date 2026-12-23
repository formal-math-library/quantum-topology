import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Freezing
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Isolated
import Canon.Other.Proofs.QuantumGroup.Cluster.XMutation

/-!
# Muller's criterion for the equality of cluster and upper cluster algebras

Two adjacent variables of which one belongs to a sink or a source generate the unit left ideal of
the cluster algebra. So, by induction on the number of mutable indices, the upper cluster algebra
is contained in the cluster algebra for every class of exchange types that can be reduced at such
pairs to isolated types.
-/

universe u

namespace Canon.QuantumSeed

open Set

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

omit [DecidableEq ι] [Fintype ι] in
/-- If two quasi-commuting elements of a subalgebra jointly detect membership, so do their
powers. -/
lemma mem_of_pow_mul_mem {A : Subalgebra k F} {a b : F} {c d : k}
    (hab : a * b = c • (b * a)) (hba : b * a = d • (a * b))
    (hdetect : ∀ y, a * y ∈ A → b * y ∈ A → y ∈ A) (hb : b ∈ A) (ha : a ∈ A) :
    ∀ (N M : ℕ) (x : F), a ^ N * x ∈ A → b ^ M * x ∈ A → x ∈ A := by
  have hpow : ∀ {a b : F} {c : k}, a * b = c • (b * a) → ∀ m : ℕ,
      a * b ^ m = c ^ m • (b ^ m * a) := fun {a b c} h m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
        ← pow_succ, ← mul_assoc]
  have hstep : ∀ (M : ℕ) (x : F), a * x ∈ A → b ^ M * x ∈ A → x ∈ A := fun M => by
    induction M with
    | zero => intro x _ h; simpa using h
    | succ m ih =>
      intro x h₁ h₂
      refine ih x h₁ (hdetect _ ?_ ?_)
      · rw [← mul_assoc, hpow hab m, smul_mul_assoc, mul_assoc]
        exact A.smul_mem (mul_mem (pow_mem hb m) h₁) _
      · rwa [← mul_assoc, ← pow_succ']
  intro N
  induction N with
  | zero => intro M x h _; simpa using h
  | succ n ih =>
    intro M x h₁ h₂
    refine ih M x (hstep M _ (by rwa [← mul_assoc, ← pow_succ']) ?_) h₂
    have hcomm : b ^ M * a ^ n = (d ^ M) ^ n • (a ^ n * b ^ M) := by
      refine hpow (?_ : b ^ M * a = d ^ M • (a * b ^ M)) n
      clear h₂
      induction M with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_assoc, ihm, mul_smul_comm, ← mul_assoc, hba, smul_mul_assoc, smul_smul,
          mul_assoc, pow_succ d]
    rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc]
    exact A.smul_mem (mul_mem (pow_mem ha n) h₂) _

/-- An element that two variables carry into the cluster algebra lies there, if in the exchange at
the second one monomial has frozen variables only and the other contains the first variable. -/
lemma mem_of_mul_mem_of_exchange (S : QuantumSeed v F ex) (i j : ex) {g h : ι → ℤ}
    (hX : S.exchangeSum j = S.M g + S.M h)
    (hg : ∀ l ∈ ex, (g + Pi.single (j : ι) 1 : ι → ℤ) l = 0)
    (hh : ∀ l ∈ ex, 0 ≤ (h + Pi.single (j : ι) 1 : ι → ℤ) l)
    (hi : 0 < (h + Pi.single (j : ι) 1 : ι → ℤ) i)
    {y : F} (hyi : S.M (Pi.single (i : ι) 1) * y ∈ S.quantumClusterAlgebra)
    (hyj : S.M (Pi.single (j : ι) 1) * y ∈ S.quantumClusterAlgebra) :
    y ∈ S.quantumClusterAlgebra := by
  set g' := g + Pi.single (j : ι) 1
  set h' := h + Pi.single (j : ι) 1
  have hXA : S.exchangeSum j ∈ S.quantumClusterAlgebra := by
    rw [quantumClusterAlgebra_eq_of_equivalent
      (.rel _ _ (.inl ⟨j, S.isMutationAt_mutate j⟩)), ← S.mutatedFrame_single j]
    exact (S.mutate j).M_mem_quantumClusterAlgebra _ fun l _ => by
      by_cases e : l = j <;> simp [e]
  have hh'A : S.M (h' - Pi.single (i : ι) 1) ∈ S.quantumClusterAlgebra :=
    S.M_mem_quantumClusterAlgebra _ fun l hl => by
      rcases eq_or_ne l (i : ι) with rfl | hli
      · simp; omega
      · simpa [Pi.single_eq_of_ne hli] using hh l hl
  have hsum := mul_mem hXA hyj
  rw [hX, ← mul_assoc, add_mul, M_mul_M, M_mul_M, add_mul, smul_mul_assoc, smul_mul_assoc] at hsum
  have hmul : S.M h' * y ∈ S.quantumClusterAlgebra := by
    rw [← sub_add_cancel h' (Pi.single (i : ι) 1), M_add, smul_mul_assoc, mul_assoc]
    exact Subalgebra.smul_mem _ (mul_mem hh'A hyi) _
  have hgy := sub_mem hsum (Subalgebra.smul_mem _ hmul
    ((v ^ S.pairing h (Pi.single (j : ι) 1) : kˣ) : k))
  rw [add_sub_cancel_right] at hgy
  have := mul_mem (S.M_mem_quantumClusterAlgebra (-g') fun l hl => by simp [hg l hl])
    (Subalgebra.smul_mem _ hgy ((v ^ (-S.pairing g (Pi.single (j : ι) 1)) : kˣ) : k))
  rwa [units_zpow_smul_smul, neg_add_cancel, units_zpow_zero_smul, ← mul_assoc, M_mul_M,
    neg_add_cancel, M_zero,
    show S.pairing (-g') g' = 0 by rw [pairing_comm, pairing_neg_right, pairing_self]; simp,
    units_zpow_zero_smul, one_mul] at this

/-- Muller's Lemma 8.10: if `j` is a sink or a source and `i` is adjacent to it, an element that
the two variables carry into the cluster algebra lies there. -/
lemma mem_of_mul_mem_of_sink_or_source (S : QuantumSeed v F ex) (i j : ex) (hij : S.B i j ≠ 0)
    (hs : (∀ l : ex, 0 ≤ S.B l j) ∨ ∀ l : ex, S.B l j ≤ 0)
    {y : F} (hyi : S.M (Pi.single (i : ι) 1) * y ∈ S.quantumClusterAlgebra)
    (hyj : S.M (Pi.single (j : ι) 1) * y ∈ S.quantumClusterAlgebra) :
    y ∈ S.quantumClusterAlgebra := by
  rcases hs with h | h
  · refine S.mem_of_mul_mem_of_exchange i j (g := S.exchangeNeg j) (h := S.exchangePos j)
      (add_comm _ _) (fun l hl => ?_) (fun l hl => ?_) ?_ hyi hyj
    · simpa [exchangeNeg] using h ⟨l, hl⟩
    · simp [exchangePos]
    · have := h i
      simp [exchangePos]; omega
  · refine S.mem_of_mul_mem_of_exchange i j (g := S.exchangePos j) (h := S.exchangeNeg j)
      rfl (fun l hl => ?_) (fun l hl => ?_) ?_ hyi hyj
    · simpa [exchangePos] using h ⟨l, hl⟩
    · simp [exchangeNeg]
    · have := h i
      simp [exchangeNeg]; omega

/-- A sequence of matrix mutations of the principal part is followed by a mutation equivalent
seed. -/
lemma exists_equivalent_of_reflTransGen_mutateForm {m : Type u} [Fintype m] [DecidableEq m]
    {A A' : Matrix m m ℤ} (h : Relation.ReflTransGen (fun X Y => ∃ a, Y = mutateForm X a) A A')
    (S : QuantumSeed v F ex) (e : m ≃ ex) (he : ∀ a b, S.B (e a) (e b) = A a b) :
    ∃ T, MutationEquivalent S T ∧ ∀ a b, T.B (e a) (e b) = A' a b := by
  induction h with
  | refl => exact ⟨S, .refl S, he⟩
  | tail _ hstep ih =>
    obtain ⟨T, hT, hA⟩ := ih
    obtain ⟨c, rfl⟩ := hstep
    refine ⟨T.mutate (e c), hT.trans _ _ _ (.rel _ _ (.inl ⟨_, T.isMutationAt_mutate _⟩)),
      fun a b => ?_⟩
    change mutateExchangeMatrix T.B (e c) (e a) (e b) = _
    simp [mutateForm, mutateExchangeMatrix, ← hA]

/-- Muller's Lemma 8.13, the inclusion of the upper cluster algebra in the cluster algebra:
let `P` be a class of matrices in which every non-zero member can be mutated to a matrix with an
entry `(i, j)` that is not zero, `j` a sink or a source, both deletions at `i` and at `j` again in
`P`; then a seed with principal part in `P` has upper cluster algebra inside its cluster algebra. -/
theorem quantumUpperClusterAlgebra_le_of_mem_class (P : ∀ m : Type u, Matrix m m ℤ → Prop)
    (hP : ∀ (m : Type u) [Fintype m] [DecidableEq m] (A : Matrix m m ℤ), P m A → A ≠ 0 →
      ∃ A', Relation.ReflTransGen (fun X Y => ∃ a, Y = mutateForm X a) A A' ∧
        ∃ i j, A' i j ≠ 0 ∧ ((∀ l, 0 ≤ A' l j) ∨ ∀ l, A' l j ≤ 0) ∧
          ∀ d, d = i ∨ d = j → ∃ (n : Type u) (A'' : Matrix n n ℤ) (e : n ≃ {x : m // x ≠ d}),
            P n A'' ∧ ∀ a b, A'' a b = A' (e a) (e b))
    (S : QuantumSeed v F ex) {m : Type u} (e : m ≃ ex) {A : Matrix m m ℤ} (hA : P m A)
    (he : ∀ a b, S.B (e a) (e b) = A a b) :
    S.quantumUpperClusterAlgebra ≤ S.quantumClusterAlgebra := by
  induction hn : ex.card using Nat.strong_induction_on generalizing ex m with
  | _ n ih =>
    classical
    let : Fintype m := Fintype.ofEquiv _ e.symm
    by_cases h0 : A = 0
    · refine S.quantumUpperClusterAlgebra_le_of_isolated fun a b => ?_
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      simp [he, h0]
    obtain ⟨A', hmut, i, j, hij, hs, hdel⟩ := hP m A hA h0
    obtain ⟨T, hT, hA'⟩ := exists_equivalent_of_reflTransGen_mutateForm hmut S e he
    rw [quantumClusterAlgebra_eq_of_equivalent hT,
      quantumUpperClusterAlgebra_eq_of_equivalent hT]
    intro x hx
    have hfreeze : ∀ d, d = i ∨ d = j →
        ∃ N : ℕ, T.M (Pi.single (e d : ι) 1) ^ N * x ∈ T.quantumClusterAlgebra := by
      intro d hd
      obtain ⟨n', A'', f, hP'', hA''⟩ := hdel d hd
      let g : {z : m // z ≠ d} ≃ ↥(ex.erase (e d : ι)) :=
        { toFun := fun z => ⟨e z, Finset.mem_erase.2
            ⟨fun h => z.2 (e.injective (Subtype.ext h)), (e z).2⟩⟩
          invFun := fun z => ⟨e.symm ⟨z, Finset.mem_of_mem_erase z.2⟩,
            fun h => Finset.ne_of_mem_erase z.2
              (congrArg (fun a : ex => (a : ι)) (e.symm_apply_eq.1 h))⟩
          left_inv := fun z => by simp
          right_inv := fun z => by simp }
      have hcard : (ex.erase (e d : ι)).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem (e d).2
      refine T.exists_pow_mul_mem_of_mem_freeze (e d) ?_
      refine ih _ hcard (T.freeze (e d)) (f.trans g) hP'' (fun a b => ?_) rfl
        (T.quantumUpperClusterAlgebra_le_freeze (e d) hx)
      simp [freeze, g, hA', hA'']
    obtain ⟨N, hN⟩ := hfreeze i (.inl rfl)
    obtain ⟨M, hM⟩ := hfreeze j (.inr rfl)
    have hij' : T.B (e i) (e j) ≠ 0 := by rwa [hA']
    have hs' : (∀ l : ex, 0 ≤ T.B l (e j)) ∨ ∀ l : ex, T.B l (e j) ≤ 0 :=
      hs.imp (fun h l => by simpa [← hA'] using h (e.symm l))
        fun h l => by simpa [← hA'] using h (e.symm l)
    have hvar : ∀ a : ex, T.M (Pi.single (a : ι) 1) ∈ T.quantumClusterAlgebra := fun a =>
      T.M_mem_quantumClusterAlgebra _ fun l _ => by by_cases h : l = a <;> simp [h]
    exact mem_of_pow_mul_mem (T.M_mul_comm _ _) (T.M_mul_comm _ _)
      (fun y => T.mem_of_mul_mem_of_sink_or_source (e i) (e j) hij' hs') (hvar _) (hvar _)
      N M x hN hM

/-- A seed with the exchange type of another is equivalent to a seed with the same principal
part as that one, after a relabelling of the mutable indices. -/
lemma exists_equivalent_of_sameExchangeType {κ : Type u} [Fintype κ] [DecidableEq κ]
    {ex' : Finset κ} {k' : Type*} [CommRing k'] {v' : k'ˣ} {F' : Type*} [DivisionRing F']
    [Algebra k' F'] {S : QuantumSeed v F ex} {T : QuantumSeed v' F' ex'}
    (h : S.SameExchangeType T) :
    ∃ (S' : QuantumSeed v F ex) (e : ex' ≃ ex),
      MutationEquivalent S S' ∧ ∀ a b : ex', S'.B (e a) (e b) = T.B a b := by
  obtain ⟨S₁, T₁, hS₁, hT₁, e, he⟩ := h
  have hseq := mutationEquivalent_iff_reflTransGen.1 (hT₁.symm _ _)
  clear hT₁
  induction hseq with
  | refl => exact ⟨S₁, e.symm, hS₁, fun a b => by rw [← he]; simp⟩
  | @tail b c _ hstep ih =>
    obtain ⟨S', e', hS', h'⟩ := ih
    rcases hstep with ⟨l, hl⟩ | ⟨σ, hσ⟩
    · refine ⟨S'.mutate (e' l), e',
        hS'.trans _ _ _ (.rel _ _ (.inl ⟨_, S'.isMutationAt_mutate _⟩)), fun a a' => ?_⟩
      rw [hl.exchangeMatrix_eq]
      change mutateExchangeMatrix S'.B (e' l) (e' a) (e' a') = _
      simp [mutateExchangeMatrix, h']
    · let τ : ex' ≃ ex' := σ.subtypeEquiv fun j => (hσ.mem_iff j).symm
      refine ⟨S', τ.symm.trans e', hS', fun a a' => ?_⟩
      obtain ⟨a, rfl⟩ := τ.surjective a
      obtain ⟨a', rfl⟩ := τ.surjective a'
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, h']
      exact (hσ.exchangeMatrix_eq a a' (τ a').2).symm

end Canon.QuantumSeed

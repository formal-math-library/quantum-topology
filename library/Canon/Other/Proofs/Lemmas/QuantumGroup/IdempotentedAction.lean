import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Actions of an idempotented quantum group

A space with distinguished subspaces for the weights and operators that satisfy the defining
relations there receives an action of `U̇`. For one simple index we build the modules with a
finite string of weights.
-/

noncomputable section

namespace Canon

namespace RootDatum

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)
variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- Evaluation of combinations of words at operators attached to the signed indices. -/
def evalWord (g : SignedIndex I → Module.End (RatFunc ℚ) V) :
    FreeWord I →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V :=
  MonoidAlgebra.lift _ _ _ (FreeMonoid.lift g)

lemma evalWord_word (g : SignedIndex I → Module.End (RatFunc ℚ) V) (w : SignedSequence I) :
    evalWord g (word w) = (w.map g).prod := by
  rw [evalWord, word, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList]

/-- Weight subspaces and operators on a space that satisfy the relations of `U̇`. -/
structure UdotAction (R : RootDatum D X) (V : Type*) [AddCommGroup V] [Module (RatFunc ℚ) V] where
  /-- The subspace of a weight. -/
  space : X → Submodule (RatFunc ℚ) V
  /-- The operator of a signed index. -/
  op : SignedIndex I → Module.End (RatFunc ℚ) V
  op_mem : ∀ s ν v, v ∈ space ν → op s v ∈ space (R.signedRoot s + ν)
  relation : ∀ ν r, R.IsUdotRelation ν r → ∀ v ∈ space ν, evalWord op r v = 0

variable {R} (A : R.UdotAction V)

lemma UdotAction.word_mem {lam : X} {v : V} (hv : v ∈ A.space lam) :
    ∀ w : SignedSequence I, evalWord A.op (word w) v ∈ A.space (R.seqWeight w + lam)
  | [] => by simpa using hv
  | s :: w => by
    rw [show s :: w = [s] ++ w from rfl, word_append, map_mul, Module.End.mul_apply,
      evalWord_word A.op [s]]
    simpa [add_assoc] using A.op_mem s _ _ (UdotAction.word_mem hv w)

lemma UdotAction.eval_eq_zero {lam : X} {x : FreeWord I} (hx : x ∈ R.relationSpan lam) {v : V}
    (hv : v ∈ A.space lam) : evalWord A.op x v = 0 := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, w, r, hr, rfl⟩ := ha
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      A.relation _ r hr _ (by simpa [add_comm] using A.word_mem hv w), map_zero]
  | zero => simp
  | add b c _ _ hb hc => simp [hb, hc]
  | smul t b _ hb => simp [hb]

/-- The action of `1_μ U̇ 1_λ` on a vector of weight `λ`. -/
def UdotAction.act {lam : X} (mu : X) {v : V} (hv : v ∈ A.space lam) :
    R.IdempotentedHom lam mu →ₗ[RatFunc ℚ] V :=
  Submodule.liftQ _
    (((LinearMap.applyₗ v).comp (evalWord A.op).toLinearMap).comp (R.wordSpan lam mu).subtype)
    fun _ hx => A.eval_eq_zero hx hv

lemma UdotAction.act_toHom {lam mu : X} {v : V} (hv : v ∈ A.space lam) (x : R.wordSpan lam mu) :
    A.act mu hv (R.toHom lam mu x) = evalWord A.op x v := rfl

lemma UdotAction.act_ofSeq {lam mu : X} {v : V} (hv : v ∈ A.space lam) (w : SignedSequence I)
    (h : lam + R.seqWeight w = mu) :
    A.act mu hv (R.ofSeq w h) = (w.map A.op).prod v := by
  rw [ofSeq, A.act_toHom, evalWord_word]

lemma UdotAction.act_dividedMonomial {lam mu : X} {v : V} (hv : v ∈ A.space lam)
    (s : List (SignedIndex I × ℕ)) (h : lam + R.seqWeight (expandDivided s) = mu) :
    A.act mu hv (R.dividedMonomial s h) =
      (s.map fun p => (qFactorial (qVar ^ D.d p.1.index) p.2 : RatFunc ℚ)⁻¹).prod •
        ((expandDivided s).map A.op).prod v := by
  rw [dividedMonomial, map_smul, A.act_ofSeq]

variable (R)

/-- The trivial action: a line of weight `0` on which every generator is zero. -/
def trivialAction : R.UdotAction (RatFunc ℚ) where
  space ν := ⨆ _ : ν = 0, ⊤
  op _ := 0
  op_mem s ν v _ := by simp
  relation ν r hr v hv := by
    by_cases hν : ν = 0
    · subst hν
      cases hr with
      | commute i j h => simp [evalWord_word]
      | commutator i => simp [evalWord_word, qInt, qNat]
      | serrePos i j h => simp [CartanDatum.quantumSerre, map_sum, evalWord_word]
      | serreNeg i j h => simp [CartanDatum.quantumSerre, map_sum, evalWord_word]
    · simp [hν] at hv
      simp [hv]

lemma mem_trivialAction_space (c : RatFunc ℚ) : c ∈ R.trivialAction.space 0 := by
  simp [trivialAction]

end RootDatum

/-! ### Strings of weights for one simple index -/

section RankOne

variable {D : CartanDatum (Fin 1)} (R : RootDatum D ℤ) (N : ℕ)

/-- The operator `v_j ↦ [N - j + 1] v_{j - 1}` on sequences, killing `v_0`. -/
def raiseOp (Q : (RatFunc ℚ)ˣ) : Module.End (RatFunc ℚ) (ℕ →₀ RatFunc ℚ) :=
  Finsupp.linearCombination _ fun j =>
    if j = 0 then 0 else qInt Q ((N : ℤ) - j + 1) • Finsupp.single (j - 1) 1

/-- The operator `v_j ↦ [j + 1] v_{j + 1}` on sequences, killing `v_j` for `j ≥ N`. -/
def lowerOp (Q : (RatFunc ℚ)ˣ) : Module.End (RatFunc ℚ) (ℕ →₀ RatFunc ℚ) :=
  Finsupp.linearCombination _ fun j =>
    if j < N then qInt Q ((j : ℤ) + 1) • Finsupp.single (j + 1) 1 else 0

@[simp] lemma raiseOp_single (Q : (RatFunc ℚ)ˣ) (j : ℕ) :
    raiseOp N Q (Finsupp.single j 1) =
      if j = 0 then 0 else qInt Q ((N : ℤ) - j + 1) • Finsupp.single (j - 1) 1 := by
  simp [raiseOp]

@[simp] lemma lowerOp_single (Q : (RatFunc ℚ)ˣ) (j : ℕ) :
    lowerOp N Q (Finsupp.single j 1) =
      if j < N then qInt Q ((j : ℤ) + 1) • Finsupp.single (j + 1) 1 else 0 := by
  simp [lowerOp]

/-- The string of weights `N, N - 2, …, -N` for a root datum with root `2` on `ℤ`. -/
def stringAction (hr : R.root 0 = 2) (hc : ∀ n, R.coroot 0 n = n) :
    R.UdotAction (ℕ →₀ RatFunc ℚ) where
  space ν := Finsupp.supported _ _ {j | j ≤ N ∧ (N : ℤ) - 2 * j = ν}
  op
    | .pos _ => raiseOp N (qVar ^ D.d 0)
    | .neg _ => lowerOp N (qVar ^ D.d 0)
  op_mem s ν v hv := by
    rw [Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, ⟨hjN, hjν⟩, rfl⟩ := hx
      rcases s with i | i <;>
        (obtain rfl : i = 0 := Subsingleton.elim _ _) <;>
        simp only [raiseOp_single, lowerOp_single] <;> split_ifs with h <;>
        first
        | exact zero_mem _
        | (refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ ⟨by omega, ?_⟩)
           simp only [RootDatum.signedRoot_pos, RootDatum.signedRoot_neg, hr]
           omega)
    | zero => simp
    | add b c _ _ hb hc => simpa using add_mem hb hc
    | smul t b _ hb => simpa using Submodule.smul_mem _ t hb
  relation ν r hrel v hv := by
    cases hrel with
    | commute i j h => exact absurd (Subsingleton.elim i j) h
    | serrePos i j h => exact absurd (Subsingleton.elim i j) h
    | serreNeg i j h => exact absurd (Subsingleton.elim i j) h
    | commutator i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hq := fun n hn => qVar_pow_zpow_ne_one (D.d_pos 0).ne' (n := n) hn
      rw [Finsupp.supported_eq_span_single] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, ⟨hjN, hjν⟩, rfl⟩ := hx
        simp only [map_sub, map_smul, map_one, RootDatum.evalWord_word, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, LinearMap.sub_apply,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, raiseOp_single,
          lowerOp_single, hc, ← hjν]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rcases Nat.eq_zero_or_pos N with rfl | hN
          · simp [qInt, qNat]
          · simp only [hN, if_true, map_smul, raiseOp_single]
            simp [qInt, qNat]
        · have h1 : qInt (qVar ^ D.d 0) ((j : ℤ) + 1) * qInt (qVar ^ D.d 0) ((N : ℤ) - j) -
              qInt (qVar ^ D.d 0) ((N : ℤ) - j + 1) * qInt (qVar ^ D.d 0) (j : ℤ) =
                qInt (qVar ^ D.d 0) ((N : ℤ) - 2 * j) := by
            have h2 := qInt_add_mul_qInt_add _ hq ((N : ℤ) - 2 * j) 1 (j : ℤ)
            rw [show (N : ℤ) - 2 * j + j = (N : ℤ) - j by ring,
              show (1 : ℤ) + j = (j : ℤ) + 1 by ring,
              show (N : ℤ) - 2 * j + 1 + j = (N : ℤ) - j + 1 by ring,
              show qInt (qVar ^ D.d 0) 1 = 1 by simp [qInt, qNat]] at h2
            linear_combination h2
          rw [if_neg hj.ne', map_smul, lowerOp_single, if_pos (show j - 1 < N by omega),
            Nat.sub_add_cancel hj, show ((j - 1 : ℕ) : ℤ) + 1 = j by omega, smul_smul]
          by_cases hjN' : j < N
          · rw [if_pos hjN', map_smul, raiseOp_single, if_neg (Nat.succ_ne_zero j),
              Nat.add_sub_cancel, smul_smul, ← sub_smul, ← sub_smul]
            push_cast
            rw [show (N : ℤ) - ((j : ℤ) + 1) + 1 = (N : ℤ) - j by ring, h1, sub_self, zero_smul]
          · obtain rfl : j = N := by omega
            rw [if_neg hjN', map_zero, zero_sub, ← neg_smul, ← sub_smul, ← h1, sub_self,
              show qInt (qVar ^ D.d 0) 0 = 0 by simp [qInt, qNat], mul_zero, zero_sub, sub_self,
              zero_smul]
      | zero => simp
      | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
      | smul t b _ hb => rw [map_smul, hb, smul_zero]

lemma single_mem_stringAction (hr : R.root 0 = 2) (hc : ∀ n, R.coroot 0 n = n) {j : ℕ}
    (hj : j ≤ N) {ν : ℤ} (hν : (N : ℤ) - 2 * j = ν) :
    Finsupp.single j (1 : RatFunc ℚ) ∈ (stringAction R N hr hc).space ν :=
  Finsupp.single_mem_supported _ _ ⟨hj, hν⟩

end RankOne

end Canon

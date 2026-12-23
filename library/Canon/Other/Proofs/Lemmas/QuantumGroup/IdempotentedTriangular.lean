import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Other.Proofs.QuantumGroup.NegativeHalf
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Products of an upper and a lower part in `U̇ 1_λ`

On `U̇ 1_λ` the `E`s and the `F`s act from the left by `f`, so `a ⊗ b ↦ a⁺ b⁻ 1_λ` is a map from
`f ⊗ f`; the commutation relations show that its image is all of `U̇ 1_λ`.

## Main definitions

* `Canon.RootDatum.upperLowerProduct`: the map.
* `Canon.RootDatum.toResidue`: the inclusion of `1_μ U̇ 1_λ` in `U̇ 1_λ`.

## Main statements

* `Canon.RootDatum.residue_mem_span_posNeg`: words with all `E`s on the left span.
-/

noncomputable section

open TensorProduct

namespace Canon

namespace RootDatum

open NegativeHalf SignedIndex

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X) (lam : X)

/-- Left multiplication on `U̇ 1_λ`. -/
def leftMul : FreeWord I →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (FreeWord I ⧸ R.relationSpan lam) :=
  AlgHom.ofLinearMap
    { toFun := fun z => Submodule.mapQ _ _ (LinearMap.mulLeft (RatFunc ℚ) z)
        fun _ hy => R.mul_mem_relationSpan z hy
      map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg Submodule.Quotient.mk (add_mul a b y))
      map_smul' := fun c a => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg Submodule.Quotient.mk (smul_mul_assoc c a y)) }
    (Submodule.linearMap_qext _ (LinearMap.ext fun y => by simp))
    fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
      congrArg Submodule.Quotient.mk (mul_assoc a b y))

lemma leftMul_residue (z x : FreeWord I) :
    R.leftMul lam z (R.residue lam x) = R.residue lam (z * x) :=
  rfl

lemma leftMul_eq_zero {r : FreeWord I} (h : ∀ ν, R.IsUdotRelation ν r) :
    R.leftMul lam r = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  show R.residue lam (r * x) = R.residue lam 0
  rw [residue_eq_residue, sub_zero]
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    exact Submodule.subset_span ⟨[], FreeMonoid.toList g, r, h _,
      by rw [word_nil, one_mul]; rfl⟩
  | add a b ha hb => simpa [mul_add] using add_mem ha hb
  | smul t a ha => simpa using Submodule.smul_mem _ t ha

/-- `f` acting by the `E`s. -/
def upperAction :
    NegativeHalf D →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (FreeWord I ⧸ R.relationSpan lam) :=
  NegativeHalf.lift (fun i => R.leftMul lam (word [pos i])) fun i j h => by
    rw [← CartanDatum.map_quantumSerre, R.leftMul_eq_zero lam fun _ => .serrePos i j h]

/-- `f` acting by the `F`s. -/
def lowerAction :
    NegativeHalf D →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (FreeWord I ⧸ R.relationSpan lam) :=
  NegativeHalf.lift (fun i => R.leftMul lam (word [neg i])) fun i j h => by
    rw [← CartanDatum.map_quantumSerre, R.leftMul_eq_zero lam fun _ => .serreNeg i j h]

/-- The map `a ⊗ b ↦ a⁺ b⁻ 1_λ`. -/
def upperLowerProduct :
    NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ]
      FreeWord I ⧸ R.relationSpan lam :=
  TensorProduct.lift ((R.upperAction lam).toLinearMap.compl₂
    ((R.lowerAction lam).toLinearMap.flip (R.residue lam 1)))

lemma lowerAction_prod (q : List I) :
    R.lowerAction lam (q.map theta).prod (R.residue lam 1) =
      R.residue lam (word (q.map neg)) := by
  induction q with
  | nil => simp
  | cons i q ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih]
    rw [lowerAction, lift_theta, leftMul_residue, ← word_append]
    rfl

lemma upperAction_prod (p : List I) (w : SignedSequence I) :
    R.upperAction lam (p.map theta).prod (R.residue lam (word w)) =
      R.residue lam (word (p.map pos ++ w)) := by
  induction p with
  | nil => simp
  | cons i p ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih]
    rw [upperAction, lift_theta, leftMul_residue, ← word_append]
    rfl

lemma upperLowerProduct_tmul_prod (p q : List I) :
    R.upperLowerProduct lam ((p.map theta).prod ⊗ₜ (q.map theta).prod) =
      R.residue lam (word (p.map pos ++ q.map neg)) := by
  rw [← upperAction_prod, ← lowerAction_prod]
  rfl

/-- `1_μ U̇ 1_λ` inside `U̇ 1_λ`. -/
def toResidue (mu : X) :
    R.IdempotentedHom lam mu →ₗ[RatFunc ℚ] FreeWord I ⧸ R.relationSpan lam :=
  Submodule.mapQ _ _ (R.wordSpan lam mu).subtype le_rfl

lemma toResidue_ofSeq {mu : X} (w : SignedSequence I) (h : lam + R.seqWeight w = mu) :
    R.toResidue lam mu (R.ofSeq w h) = R.residue lam (word w) :=
  rfl

lemma toResidue_injective (mu : X) : Function.Injective (R.toResidue lam mu) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := R.toHom_surjective lam mu x
  exact R.toHom_eq_zero.2 ((Submodule.Quotient.mk_eq_zero _).1 hx)

/-- The combinations of the words with all `E`s on the left that have the weight of `w`. -/
def posNegSpan (a : X) : Submodule (RatFunc ℚ) (FreeWord I ⧸ R.relationSpan lam) :=
  Submodule.span (RatFunc ℚ) {y | ∃ p q : List I, R.seqWeight (p.map pos ++ q.map neg) = a ∧
    y = R.residue lam (word (p.map pos ++ q.map neg))}

variable {R lam}

lemma leftMul_pos_mem {a : X} (i : I) {y : FreeWord I ⧸ R.relationSpan lam}
    (hy : y ∈ R.posNegSpan lam a) :
    R.leftMul lam (word [pos i]) y ∈ R.posNegSpan lam (a + R.root i) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, q, hw, rfl⟩ := hy
    rw [leftMul_residue, ← word_append]
    refine Submodule.subset_span ⟨i :: p, q, ?_, rfl⟩
    rw [← hw, List.map_cons, List.cons_append, seqWeight_cons, signedRoot_pos]
    abel
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

lemma residue_neg_cons_mem (i : I) : ∀ (p q : List I),
    R.residue lam (word (neg i :: (p.map pos ++ q.map neg))) ∈
      R.posNegSpan lam (R.seqWeight (neg i :: (p.map pos ++ q.map neg)))
  | [], q => Submodule.subset_span ⟨[], i :: q, rfl, rfl⟩
  | j :: p, q => by
    set w := p.map pos ++ q.map neg
    have hword : ∀ (a b : SignedIndex I) (v : SignedSequence I),
        word (a :: b :: v) = word [a, b] * word v := fun a b v => word_append [a, b] v
    have key : R.residue lam (word (pos j :: neg i :: w)) ∈
        R.posNegSpan lam (R.seqWeight (neg i :: pos j :: w)) := by
      have h := leftMul_pos_mem j (residue_neg_cons_mem i p q)
      rw [leftMul_residue, ← word_append, List.singleton_append] at h
      convert h using 2
      simp only [seqWeight_cons, signedRoot_pos, signedRoot_neg, w]
      abel
    show R.residue lam (word (neg i :: pos j :: w)) ∈ _
    by_cases hij : j = i
    · subst hij
      have hr : R.residue lam (word (neg j :: pos j :: w)) =
          R.residue lam (word (pos j :: neg j :: w)) -
            qInt (qVar ^ D.d j) (R.coroot j (lam + R.seqWeight w)) • R.residue lam (word w) := by
        rw [← map_smul, ← map_sub, residue_eq_residue]
        have h : word [] * (word [pos j, neg j] - word [neg j, pos j]
            - qInt (qVar ^ D.d j) (R.coroot j (lam + R.seqWeight w)) • (1 : FreeWord I)) * word w ∈
            R.relationSpan lam :=
          Submodule.subset_span ⟨[], w, _, IsUdotRelation.commutator j, rfl⟩
        convert neg_mem h using 1
        rw [hword (neg j) (pos j) w, hword (pos j) (neg j) w]
        simp only [word_nil, one_mul, sub_mul, smul_mul_assoc]
        abel
      rw [hr]
      refine sub_mem key (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, q, ?_, rfl⟩))
      simp only [List.map_cons, List.cons_append, seqWeight_cons, signedRoot_pos, signedRoot_neg]
      abel
    · have hr : R.residue lam (word (neg i :: pos j :: w)) =
          R.residue lam (word (pos j :: neg i :: w)) := by
        rw [residue_eq_residue]
        have h : word [] * (word [pos j, neg i] - word [neg i, pos j]) * word w ∈
            R.relationSpan lam :=
          Submodule.subset_span ⟨[], w, _, IsUdotRelation.commute j i hij, rfl⟩
        convert neg_mem h using 1
        rw [hword (neg i) (pos j) w, hword (pos j) (neg i) w]
        simp only [word_nil, one_mul, sub_mul]
        abel
      rw [hr]
      exact key

/-- Words with all `E`s on the left span `U̇ 1_λ`. -/
theorem residue_mem_span_posNeg : ∀ w : SignedSequence I,
    R.residue lam (word w) ∈ R.posNegSpan lam (R.seqWeight w)
  | [] => Submodule.subset_span ⟨[], [], rfl, rfl⟩
  | pos i :: w => by
    have h := leftMul_pos_mem i (residue_mem_span_posNeg w)
    rw [leftMul_residue, ← word_append, List.singleton_append] at h
    convert h using 2
    rw [seqWeight_cons, signedRoot_pos]
    abel
  | SignedIndex.neg i :: w => by
    suffices h : ∀ y ∈ R.posNegSpan lam (R.seqWeight w),
        R.leftMul lam (word [neg i]) y ∈ R.posNegSpan lam (R.seqWeight (neg i :: w)) by
      have h' := h _ (residue_mem_span_posNeg w)
      rwa [leftMul_residue, ← word_append] at h'
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, q, hw, rfl⟩ := hy
      rw [leftMul_residue, ← word_append, List.singleton_append]
      convert residue_neg_cons_mem i p q using 2
      rw [seqWeight_cons, seqWeight_cons, hw]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

end RootDatum

end Canon

end

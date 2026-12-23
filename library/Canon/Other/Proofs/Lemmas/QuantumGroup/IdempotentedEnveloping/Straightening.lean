import Canon.Other.Proofs.QuantumGroup.IdempotentedEnveloping
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# Moving a divided `E` past a divided `F` in `U 1_λ`

For operators `E`, `F` and a grading of vectors by the eigenvalue of the coroot with
`E F v = F E v + n v` on vectors of degree `n`, the divided powers satisfy
`E^(a) F^(b) v = ∑ (a - b + n).choose t • F^(b-t) E^(a-t) v`. We apply this to `U 1_λ`.

## Main definitions

* `Canon.GeneralizedRootDatum.straighteningCoeff`: the coefficients.
* `Canon.GeneralizedRootDatum.envelopingLeftMul`: left multiplication on `U 1_λ`.

## Main statements

* `Canon.GeneralizedRootDatum.residue_straighten`: the rule in `U 1_λ`.
-/

noncomputable section

open Finset

namespace Canon

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- An `E` moves past a power of `F` by the commutation rule of `sl₂`. -/
lemma raise_lower_pow {E F : Module.End ℚ M} {P : ℤ → M → Prop}
    (hF : ∀ n v, P n v → P (n - 2) (F v))
    (hEF : ∀ n v, P n v → E (F v) = F (E v) + (n : ℚ) • v) (b : ℕ) : ∀ (n : ℤ) (v : M), P n v →
      E ((F ^ (b + 1)) v) = (F ^ (b + 1)) (E v) + (((b : ℚ) + 1) * (n - b)) • (F ^ b) v := by
  induction b with
  | zero => intro n v hv; simpa using hEF n v hv
  | succ b ih =>
    intro n v hv
    rw [pow_succ F (b + 1), Module.End.mul_apply, Module.End.mul_apply, ih _ _ (hF n v hv),
      hEF n v hv, map_add, map_smul, ← Module.End.mul_apply (F ^ b) F, ← pow_succ]
    push_cast
    module

/-- The rule for moving a divided power of `E` past one of `F`. -/
lemma raise_pow_lower_pow {E F : Module.End ℚ M} {P : ℤ → M → Prop}
    (hE : ∀ n v, P n v → P (n + 2) (E v)) (hF : ∀ n v, P n v → P (n - 2) (F v))
    (hEF : ∀ n v, P n v → E (F v) = F (E v) + (n : ℚ) • v) {n : ℤ} {v : M} (hv : P n v)
    (a b : ℕ) :
    ((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) • (E ^ a) ((F ^ b) v) =
      ∑ t ∈ range (a + 1), if t ≤ b then ((Ring.choose ((a : ℤ) - b + n) t : ℤ) : ℚ) •
        ((((b - t).factorial : ℚ))⁻¹ * (((a - t).factorial : ℚ))⁻¹) •
          (F ^ (b - t)) ((E ^ (a - t)) v)
        else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    set m : ℤ := (a : ℤ) - b + n
    rw [show ((a + 1 : ℕ) : ℤ) - b + n = m + 1 by simp [m]; ring]
    let T : ℕ → M := fun t => if t ≤ b then
      ((((b - t).factorial : ℚ))⁻¹ * (((a + 1 - t).factorial : ℚ))⁻¹) •
        (F ^ (b - t)) ((E ^ (a + 1 - t)) v) else 0
    have hterm : ∀ t ∈ range (a + 1), E (if t ≤ b then ((Ring.choose m t : ℤ) : ℚ) •
        ((((b - t).factorial : ℚ))⁻¹ * (((a - t).factorial : ℚ))⁻¹) •
          (F ^ (b - t)) ((E ^ (a - t)) v) else 0) =
        (((Ring.choose m t : ℤ) : ℚ) * ((a : ℚ) + 1 - t)) • T t +
          (((Ring.choose m t : ℤ) : ℚ) * ((m : ℚ) + a - t + 1)) • T (t + 1) := by
      intro t ht
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 ht))
      have hu : ∀ (k : ℕ), P (n + 2 * (k : ℤ)) ((E ^ k) v) := fun k => by
        induction k with
        | zero => simpa using hv
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply,
            show (n + 2 * ((k + 1 : ℕ) : ℤ)) = n + 2 * (k : ℤ) + 2 by push_cast; ring]
          exact hE _ _ ih
      rcases le_or_gt t b with htb | htb
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le htb
        rw [if_pos htb]
        simp only [T, if_pos htb, Nat.add_sub_cancel_left, show t + u + 1 - t = u + 1 by omega]
        cases s with
        | zero =>
          rw [if_neg (by omega), pow_zero, smul_zero, add_zero, map_smul, map_smul,
            Module.End.one_apply, Module.End.one_apply, pow_succ' E u, Module.End.mul_apply,
            Nat.factorial_succ u]
          simp only [smul_smul]
          congr 1
          push_cast
          field_simp
          ring
        | succ s =>
          rw [if_pos (by omega), show t + (s + 1) - (t + 1) = s by omega,
            show t + u + 1 - (t + 1) = u by omega, map_smul, map_smul,
            raise_lower_pow hF hEF s _ _ (hu u), pow_succ' E u, Module.End.mul_apply,
            Nat.factorial_succ u, Nat.factorial_succ s]
          simp only [smul_add, smul_smul, m]
          congr 2
          · push_cast
            field_simp
            ring
          · push_cast
            field_simp
            ring
      · simp [T, Nat.not_le.2 htb, show ¬t + 1 ≤ b by omega]
    have hl : (((a + 1).factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) • (E ^ (a + 1)) ((F ^ b) v) =
        ((a : ℚ) + 1)⁻¹ •
          E (((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) • (E ^ a) ((F ^ b) v)) := by
      rw [map_smul, smul_smul, pow_succ', Module.End.mul_apply, Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
    have hr : ∀ t, (if t ≤ b then ((Ring.choose (m + 1) t : ℤ) : ℚ) •
        ((((b - t).factorial : ℚ))⁻¹ * (((a + 1 - t).factorial : ℚ))⁻¹) •
          (F ^ (b - t)) ((E ^ (a + 1 - t)) v) else 0) =
        ((Ring.choose (m + 1) t : ℤ) : ℚ) • T t := by
      intro t
      simp only [T]
      split_ifs <;> simp
    rw [hl, ih, map_sum, sum_congr rfl hterm, sum_add_distrib, sum_congr rfl fun t _ => hr t,
      inv_smul_eq_iff₀ (by positivity)]
    have hext : ∑ t ∈ range (a + 1), (((Ring.choose m t : ℤ) : ℚ) * ((a : ℚ) + 1 - t)) • T t =
        ∑ t ∈ range (a + 1 + 1), (((Ring.choose m t : ℤ) : ℚ) * ((a : ℚ) + 1 - t)) • T t := by
      rw [sum_range_succ _ (a + 1)]
      simp
    rw [hext, sum_range_succ' _ (a + 1), sum_range_succ' _ (a + 1), smul_add, smul_sum,
      add_right_comm, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      rw [smul_smul, ← add_smul]
      congr 1
      have h := Ring.choose_smul_choose m (Nat.le_succ t)
      rw [Nat.choose_succ_self_right, Nat.succ_sub (le_refl t), Nat.sub_self,
        Ring.choose_one_right, nsmul_eq_mul] at h
      have h' := congrArg (fun z : ℤ => (z : ℚ)) h
      push_cast at h'
      simp only [Nat.succ_eq_add_one] at h'
      rw [Ring.choose_succ_succ]
      push_cast
      linear_combination -h'
    · simp

namespace GeneralizedRootDatum

open SignedIndex

variable {I X : Type*} [AddCommGroup X] {C : GeneralizedCartanMatrix I}
  (R : GeneralizedRootDatum C X) (lam : X)

open scoped Classical in
/-- The coefficient of `F_j^(b-t) E_i^(a-t) 1_ν` in `E_i^(a) F_j^(b) 1_ν`: zero for `b < t`, the
Kronecker delta for `i ≠ j`, and `(a - b + ⟨h_i, ν⟩).choose t` for `i = j`. -/
def straighteningCoeff (ν : X) (i j : I) (a b t : ℕ) : ℤ :=
  if b < t then 0 else if i = j then Ring.choose ((a : ℤ) - b + R.coroot i ν) t
  else if t = 0 then 1 else 0

/-- Left multiplication on `U 1_λ`. -/
def envelopingLeftMul :
    RationalWord I →ₐ[ℚ] Module.End ℚ (RationalWord I ⧸ R.envelopingRelationSpan lam) :=
  AlgHom.ofLinearMap
    { toFun := fun z => Submodule.mapQ _ _ (LinearMap.mulLeft ℚ z) fun y hy => by
        induction z using MonoidAlgebra.induction_on with
        | of g =>
          exact R.mul_mem_envelopingRelationSpan_left (lam := lam) (mu := lam)
            (R.rationalWord_mem_span (w := FreeMonoid.toList g) rfl) hy
        | add p q hp hq =>
          show (p + q) * y ∈ R.envelopingRelationSpan lam
          rw [add_mul]
          exact add_mem hp hq
        | smul c p hp =>
          show (c • p) * y ∈ R.envelopingRelationSpan lam
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ c hp
      map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg Submodule.Quotient.mk (add_mul a b y))
      map_smul' := fun c a => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg Submodule.Quotient.mk (smul_mul_assoc c a y)) }
    (Submodule.linearMap_qext _ (LinearMap.ext fun y => congrArg Submodule.Quotient.mk (one_mul y)))
    fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
      congrArg Submodule.Quotient.mk (mul_assoc a b y))

lemma envelopingLeftMul_mk (z x : RationalWord I) :
    R.envelopingLeftMul lam z (Submodule.Quotient.mk x) = Submodule.Quotient.mk (z * x) := rfl

lemma rationalWord_replicate (n : ℕ) (s : SignedIndex I) :
    rationalWord (List.replicate n s) = rationalWord [s] ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, ← List.singleton_append, rationalWord_append, ih,
      pow_succ']

/-- The rule for moving `E_i^(a)` past `F_j^(b)` in `U 1_λ`. -/
theorem residue_straighten (i j : I) (a b : ℕ) :
    ((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) •
      (Submodule.Quotient.mk (rationalWord (expandDivided [(pos i, a), (neg j, b)])) :
        RationalWord I ⧸ R.envelopingRelationSpan lam) =
      ∑ t ∈ range (a + 1), (R.straighteningCoeff lam i j a b t : ℚ) •
        ((((b - t).factorial : ℚ))⁻¹ * (((a - t).factorial : ℚ))⁻¹) •
          Submodule.Quotient.mk
            (rationalWord (expandDivided [(neg j, b - t), (pos i, a - t)])) := by
  let L := R.envelopingLeftMul lam
  let v₀ : RationalWord I ⧸ R.envelopingRelationSpan lam := Submodule.Quotient.mk 1
  let E := L (rationalWord [pos i])
  let F := L (rationalWord [neg j])
  let P : ℤ → (RationalWord I ⧸ R.envelopingRelationSpan lam) → Prop := fun n v =>
    ∃ w : SignedSequence I, R.coroot i (lam + R.seqWeight w) = n ∧
      v = Submodule.Quotient.mk (rationalWord w)
  have hword : ∀ (p q : ℕ) (s s' : SignedIndex I),
      (Submodule.Quotient.mk (rationalWord (expandDivided [(s, p), (s', q)])) :
        RationalWord I ⧸ R.envelopingRelationSpan lam) =
        (L (rationalWord [s]) ^ p) ((L (rationalWord [s']) ^ q) v₀) := by
    intro p q s s'
    rw [← map_pow, ← map_pow, ← rationalWord_replicate, ← rationalWord_replicate]
    simp [v₀, L, envelopingLeftMul_mk, rationalWord_append]
  have hrel : ∀ (w : SignedSequence I) (r : RationalWord I),
      R.IsEnvelopingRelation (lam + R.seqWeight w) r →
        L r (Submodule.Quotient.mk (rationalWord w)) = 0 := fun w r hr => by
    rw [envelopingLeftMul_mk, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨[], w, r, hr, by rw [rationalWord_nil, one_mul]⟩
  simp only [hword]
  by_cases hij : i = j
  · subst hij
    have hstep : ∀ (s : SignedIndex I) n v, P n v →
        P (n + R.coroot i (R.signedRoot s)) (L (rationalWord [s]) v) := by
      rintro s n v ⟨w, rfl, rfl⟩
      refine ⟨s :: w, ?_, ?_⟩
      · rw [seqWeight_cons, map_add, map_add, map_add]; ring
      · rw [envelopingLeftMul_mk, ← rationalWord_append]; rfl
    have h2 : R.coroot i (R.root i) = 2 := by rw [R.coroot_root, C.a_self]
    refine (raise_pow_lower_pow (E := E) (F := F) (P := P)
      (fun n v hv => by simpa [h2] using hstep (pos i) n v hv)
      (fun n v hv => by simpa [h2, sub_eq_add_neg] using hstep (neg i) n v hv)
      ?_ (n := R.coroot i lam) (v := v₀) ⟨[], by simp, by simp [v₀]⟩ a b).trans ?_
    · rintro n v ⟨w, rfl, rfl⟩
      have h := hrel w _ (IsEnvelopingRelation.commutator i)
      rw [map_sub, map_sub, map_smul, map_one] at h
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h
      rw [show rationalWord [pos i, neg i] = rationalWord [pos i] * rationalWord [neg i] from
          (rationalWord_append [pos i] [neg i]),
        show rationalWord [neg i, pos i] = rationalWord [neg i] * rationalWord [pos i] from
          (rationalWord_append [neg i] [pos i]), map_mul, map_mul] at h
      simp only [Module.End.mul_apply, sub_sub, sub_eq_zero] at h
      exact h
    · refine sum_congr rfl fun t _ => ?_
      by_cases ht : t ≤ b
      · simp [straighteningCoeff, ht, Nat.not_lt.2 ht, E, F]
      · simp [straighteningCoeff, ht, Nat.lt_of_not_le ht]
  · have hc : Commute E F := by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
      show E (F (Submodule.Quotient.mk y)) = F (E (Submodule.Quotient.mk y))
      induction y using MonoidAlgebra.induction_on with
      | of g =>
        have h := hrel (FreeMonoid.toList g) _ (IsEnvelopingRelation.commute i j hij)
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
          show rationalWord [pos i, neg j] = rationalWord [pos i] * rationalWord [neg j] from
            rationalWord_append [pos i] [neg j],
          show rationalWord [neg j, pos i] = rationalWord [neg j] * rationalWord [pos i] from
            rationalWord_append [neg j] [pos i], map_mul, map_mul] at h
        exact h
      | add p q hp hq => simp only [Submodule.Quotient.mk_add, map_add, hp, hq]
      | smul c p hp => simp only [Submodule.Quotient.mk_smul, map_smul, hp]
    rw [sum_eq_single 0 (fun t _ ht => by simp [straighteningCoeff, hij, ht]) (by simp)]
    have h := DFunLike.congr_fun (hc.pow_pow a b).eq v₀
    simp only [Module.End.mul_apply, E, F] at h
    simp [straighteningCoeff, hij, h, mul_comm]

end GeneralizedRootDatum

end Canon

end

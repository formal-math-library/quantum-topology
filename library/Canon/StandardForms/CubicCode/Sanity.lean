import Canon.StandardForms.CubicCode
import Canon.Lemmas.StandardForms.CubicCode.Logical
import Canon.Lemmas.Quantum.PauliString
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Tests for commutation with the stabilizer group of the cubic code

For operators of finite support the notion says that there are no excitations, and it does not
depend on the choice of generators of the group. Operators that repeat one Pauli matrix on every
qubit are examples of infinite support; a single `σˣ`, a single `σᶻ` and the plane of `σˣ` on
one kind of qubit are no examples. On a finite register a vector is a product of Pauli matrices:
the sum of two vectors is their product up to sign, and only the zero vector is a scalar.
-/

namespace StandardForms

namespace CubicCode

namespace Tests

open Quantum Quantum.CubicCode

/-- The commutation form is symmetric. -/
theorem pauliForm_symm (P Q : Qubit ℤ →₀ ZMod 2 × ZMod 2) : pauliForm P Q = pauliForm Q P := by
  classical
  rw [pauliForm, pauliForm, Finsupp.sum_of_support_subset P
      (Finset.subset_union_left (s₂ := Q.support)) _ (by simp),
    Finsupp.sum_of_support_subset Q (Finset.subset_union_right (s₁ := P.support)) _ (by simp)]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- For an operator of finite support the notion says that no generator anticommutes with it,
that is, that it has no excitation. -/
theorem commutesWithStabilizer_coe_iff (P : Qubit ℤ →₀ ZMod 2 × ZMod 2) :
    CommutesWithStabilizer P ↔ excitation P = ∅ := by
  have h1 : ∀ x : ZMod 2, x = 0 ↔ x ≠ 1 := by decide
  rw [Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun t => ?_
  rw [excitation, Set.mem_ofPred_eq, pauliForm_symm, pauliForm]
  exact h1 _

/-- An operator commutes with the generators exactly when it commutes with every element of the
group that they generate. -/
theorem commutesWithStabilizer_iff_forall_closure (l : PauliVector (Qubit ℤ)) :
    CommutesWithStabilizer l ↔ ∀ Q ∈ AddSubgroup.closure (Set.range generator),
      (Q.sum fun q a => a.1 * (l q).2 + a.2 * (l q).1) = 0 := by
  classical
  refine ⟨fun h Q hQ => ?_, fun h t => h _ (AddSubgroup.subset_closure ⟨t, rfl⟩)⟩
  induction hQ using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact h t
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring),
      hx, hy, add_zero]
  | neg x _ hx =>
    rw [Finsupp.sum_neg_index (by simp)]
    simpa using hx

/-- An operator that repeats the same Pauli matrix on every qubit commutes with the group: each
generator meets it on an even number of qubits. -/
theorem commutesWithStabilizer_const (a : ZMod 2 × ZMod 2) :
    CommutesWithStabilizer fun _ => a := by
  rintro (v | v)
  · rw [sum_generator_inl, _root_.CubicCode.syndrome]
    generalize a.2 = x; revert x; decide
  · rw [sum_generator_inr, _root_.CubicCode.syndrome]
    generalize a.1 = x; revert x; decide

/-- A single `σˣ` does not commute with the group: it anticommutes with `B_v` at its site. -/
theorem not_commutesWithStabilizer_x :
    ¬ CommutesWithStabilizer fun q => if q = (0, 0) then (1, 0) else 0 := fun h => by
  have h1 := h (Sum.inr 0)
  rw [sum_generator_inr] at h1
  simp [_root_.CubicCode.syndrome] at h1

/-- A single `σᶻ` does not commute with the group: it anticommutes with `A_v` at its site. -/
theorem not_commutesWithStabilizer_z :
    ¬ CommutesWithStabilizer fun q => if q = (0, 1) then (0, 1) else 0 := fun h => by
  have h1 := h (Sum.inl 0)
  rw [sum_generator_inl] at h1
  simp [_root_.CubicCode.syndrome] at h1

/-- The plane of `σˣ` on the qubits `1` across the first axis has infinite support and does not
commute with the group: `B_v` at a site of the plane meets it three times. -/
theorem not_commutesWithStabilizer_plane :
    ¬ CommutesWithStabilizer fun q => if q.1 0 = 0 ∧ q.2 = 0 then (1, 0) else 0 := fun h => by
  have h1 := h (Sum.inr 0)
  rw [sum_generator_inr] at h1
  simp [_root_.CubicCode.syndrome] at h1
  revert h1; decide

/-- Operators that commute with the group are closed under products. -/
theorem commutesWithStabilizer_add {l l' : PauliVector (Qubit ℤ)}
    (h : CommutesWithStabilizer l) (h' : CommutesWithStabilizer l') :
    CommutesWithStabilizer (l + l') := fun t => by
  have e := congrArg₂ (· + ·) (h t) (h' t)
  simp only [← Finsupp.sum_add, add_zero] at e
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) e
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

/-- The operator `X(x-bits) Z(z-bits)` of a vector on a finite register. -/
noncomputable def operatorOf {ι : Type*} [Fintype ι] [DecidableEq ι] (a : PauliVector ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  pauliXString (fun i => (a i).1) * pauliZString (fun i => (a i).2)

/-- Addition of vectors is multiplication of operators up to a sign. -/
theorem operatorOf_add {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : PauliVector ι) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ operatorOf a * operatorOf b = c • operatorOf (a + b) := by
  refine ⟨if (fun i => (a i).2) ⬝ᵥ (fun i => (b i).1) = 0 then 1 else -1,
    by split_ifs <;> simp, ?_⟩
  simp only [operatorOf, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  rw [mul_assoc, ← mul_assoc (pauliZString _), pauliZString_mul_pauliXString]
  refine ContinuousLinearMap.ext fun ψ => ?_
  simp only [mul_apply_eq_comp, smul_apply, map_smul]
  rw [← Pi.add_def, ← pauliXString_mul, ← Pi.add_def, ← pauliZString_mul]
  simp only [mul_apply_eq_comp]

/-- Only the zero vector gives a multiple of the identity: it is the identity up to phase, and
every other vector a different operator. -/
theorem operatorOf_eq_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (a : PauliVector ι) :
    (∃ c : ℂ, operatorOf a = c • 1) ↔ a = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hx : (fun i => (a i).1) = 0 := by
      by_contra hne
      have h0 := congrArg (fun O => (O (EuclideanSpace.single 0 1)) (fun i => (a i).1)) hc
      simp [operatorOf, pauliZString_apply_single, pauliXString_apply,
        PiLp.single_apply, ZModModule.add_self, hne] at h0
    have hz : (fun i => (a i).2) = 0 := by
      refine funext fun i => ?_
      have h0 := congrArg (fun O => (O (EuclideanSpace.single 0 1)) 0) hc
      have h1 :=
        congrArg (fun O => (O (EuclideanSpace.single (Pi.single i 1) 1)) (Pi.single i 1)) hc
      simp [operatorOf, hx, pauliXString_zero, pauliZString_apply_single] at h0 h1
      rw [← h0] at h1
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (a i).2 with h | h
      · exact h
      · rw [h] at h1
        norm_num at h1
    exact funext fun i => Prod.ext (congrFun hx i) (congrFun hz i)
  · rintro rfl
    exact ⟨1, by simp [operatorOf, ← Pi.zero_def, pauliXString_zero, pauliZString_zero]⟩

/-- `σˣ` on every qubit has infinite support. -/
theorem exists_infinite_support : ∃ l : PauliVector (Qubit ℤ), {q | l q ≠ 0}.Infinite :=
  ⟨fun _ => (1, 0), by simpa using Set.infinite_univ⟩

/-- As nothing is asked of the support, there are uncountably many vectors on the lattice, while
only countably many have finite support. -/
theorem not_countable_pauliVector : ¬ Countable (PauliVector (Qubit ℤ)) := by
  intro h
  classical
  let e : Set ℕ → PauliVector (Qubit ℤ) := fun S q => if (q.1 0).natAbs ∈ S then (1, 0) else 0
  have he : Function.Injective e := fun S T hST => Set.ext fun n => by
    have hq := congrFun hST (fun _ => (n : ℤ), 0)
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp_all [e, Prod.ext_iff]
  have : Countable (Set ℕ) := Function.Injective.countable he
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end Tests

end CubicCode

end StandardForms

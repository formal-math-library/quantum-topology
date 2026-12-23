/-
Tests for the scalars of the quasi-idempotents of the Hecke algebra.
-/
import Canon.Published2.YoungDiagram.HookScalar
import Canon.Published2.YoungDiagram.Hook.Sanity
import Canon.Lemmas.Hecke.Seminormal.YoungScalarHook
import Canon.Lemmas.Homfly.SUNSkein.YoungLink
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Tests for the scalars of the quasi-idempotents

The quasi-idempotent of a Young diagram in the Hecke algebra is multiplied by the scalar when it is
squared.  The scalars of the diagrams with two cells and of the hook with three cells; conjugate
diagrams have scalars at inverse parameters; at the parameter `1` the scalar is the product of the
hook lengths.
-/

namespace Published2.YoungDiagram.HookScalarSanity

open Finset HeckeAlgebraB.ContentRep

/-- A product of powers. -/
theorem prod_zpow_eq {R ι : Type*} [CommRing R] (s : Rˣ) (S : Finset ι) (f : ι → ℤ) :
    ∏ c ∈ S, ((s ^ f c : Rˣ) : R) = ((s ^ ∑ c ∈ S, f c : Rˣ) : R) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih => rw [prod_insert hc, sum_insert hc, ih, zpow_add, Units.val_mul]

/-- The square of the quasi-idempotent of a Young diagram in the Hecke algebra at `s ^ 2`. -/
theorem youngElt_mul_self {k : Type*} [Field k] {m : ℕ} (s : kˣ)
    {P Q : _root_.YoungDiagram.Std (m + 1)}
    (hP : ∀ i j : Fin (m + 1), i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin (m + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) {β : Equiv.Perm (Fin (m + 1))} (hβ : ∀ a, P.box (β a) = Q.box a)
    {Y : HeckeAlgebraB k (((s * s : kˣ) : k) - 1) ((s * s : kˣ) : k) (m + 1)}
    (hY : permT (s * s) β * Y = 1) :
    youngElt (s * s) P Q β Y * youngElt (s * s) P Q β Y =
      hookScalar s P.shape • youngElt (s * s) P Q β Y := by
  rw [youngElt_mul_self_hookLength (s * s) hP hQ hPQ hβ hY, Homfly.hookScalar_eq, hookScalar,
    prod_mul_distrib, prod_zpow_eq, mul_comm (Homfly.hookProduct s _), Homfly.hookProduct]

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The hook lengths of a hook. -/
theorem hookLength_hook (a b i j : ℕ) : (hook a b).hookLength (i, j) =
    (if i = 0 then a + 1 else if i ≤ b then 1 else 0) +
      (if j = 0 then b + 1 else if j ≤ a then 1 else 0) - i - j - 1 := by
  rw [YoungDiagram.hookLength, HookSanity.rowLen_hook, ← YoungDiagram.rowLen_transpose,
    HookSanity.transpose_hook, HookSanity.rowLen_hook]

/-- The scalars of the row and the column with two cells. -/
theorem hookScalar_two : hookScalar s (hook 1 0) = (s : R) * QuantumGroup.qInt s 2 ∧
    hookScalar s (hook 0 1) = ((s⁻¹ : Rˣ) : R) * QuantumGroup.qInt s 2 := by
  have h1 : (hook 1 0).cells = {(0, 0), (0, 1)} := by decide
  have h2 : (hook 0 1).cells = {(0, 0), (1, 0)} := by decide
  have h3 : QuantumGroup.qInt s 1 = 1 := by simp [QuantumGroup.qInt]
  constructor
  · rw [hookScalar, h1, prod_pair (by decide), hookLength_hook, hookLength_hook]
    simp [h3, mul_comm]
  · rw [hookScalar, h2, prod_pair (by decide), hookLength_hook, hookLength_hook]
    simp [h3, mul_comm]

/-- The scalar of the hook with three cells. -/
theorem hookScalar_hook_one_one : hookScalar s (hook 1 1) = QuantumGroup.qInt s 3 := by
  have h1 : (hook 1 1).cells = {(0, 0), (0, 1), (1, 0)} := by decide
  have h3 : QuantumGroup.qInt s 1 = 1 := by simp [QuantumGroup.qInt]
  rw [hookScalar, h1, prod_insert (by decide), prod_pair (by decide), hookLength_hook,
    hookLength_hook, hookLength_hook]
  simp [h3]

/-- The scalar of the conjugate diagram. -/
theorem hookScalar_transpose (μ : YoungDiagram) :
    hookScalar s μ.transpose = hookScalar s⁻¹ μ := by
  refine (prod_equiv (Equiv.prodComm ℕ ℕ) (fun c => ?_) fun c _ => ?_).symm
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    rfl
  · rw [QuantumGroup.qInt_inv, inv_zpow', YoungDiagram.hookLength, YoungDiagram.hookLength,
      YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, neg_sub, Nat.add_comm (μ.rowLen _),
      Nat.sub_right_comm (μ.colLen _ + _)]

/-- At the parameter `1` the scalar is the product of the hook lengths. -/
theorem hookScalar_one (μ : YoungDiagram) :
    hookScalar (1 : Rˣ) μ = ∏ c ∈ μ.cells, (μ.hookLength c : R) := by
  refine prod_congr rfl fun c _ => ?_
  rcases Nat.eq_zero_or_pos (μ.hookLength c) with h | h
  · simp [h, QuantumGroup.qInt]
  · simp [QuantumGroup.qInt, Int.sign_natCast_of_ne_zero h.ne']

end Published2.YoungDiagram.HookScalarSanity

import Canon.Other.Proofs.Lemmas.Algebra.CompletedSeparation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.TraceFunctional
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Value

/-!
# The bead value of a closed word as the trace of a product of matrices

In a matrix representation the beads of a word, followed by the permutation of the positions, are
the product of the matrices of its letters, later letters to the left. So for a combination of
traces the value of a closed word is the sum over the colourings of the components of the traces of
this product against the colours and the closing beads.

## Main definitions

* `Canon.BraidBeads.beadMatrix`: the Kronecker product of a representation on the beads.
* `Canon.BraidBeads.positionPerm`: the permutation of the positions.

## Main results

* `Canon.BraidBeads.positionPerm_mul_beadMatrix_wordBeads`
* `Canon.BraidBeads.closedWordValue_sum_trace`
-/

noncomputable section

open scoped TensorProduct
open Function Matrix

namespace Canon.BraidBeads

open BraidGroup CableFormula

variable {k H S : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype S] [DecidableEq S]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : H →ₐ[k] Matrix S S k)

/-- Beads as matrices on the tensor product of the copies of a representation. -/
def beadMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (⨂[k] _ : ι, H) →ₐ[k] Matrix (ι → S) (ι → S) k :=
  PiTensorProduct.liftAlgHom
    ((piKronecker k fun _ : ι => S).toLinearMap.compMultilinearMap
      ((PiTensorProduct.tprod k).compLinearMap fun _ => ρ.toLinearMap))
    (by
      show piKronecker k (fun _ : ι => S) (PiTensorProduct.tprod k fun _ => ρ 1) = 1
      simp only [map_one]
      exact map_one _)
    fun f f' => by
      show piKronecker k (fun _ : ι => S) (PiTensorProduct.tprod k fun p => ρ (f p * f' p)) =
        piKronecker k (fun _ : ι => S) (PiTensorProduct.tprod k fun p => ρ (f p)) *
          piKronecker k (fun _ : ι => S) (PiTensorProduct.tprod k fun p => ρ (f' p))
      rw [← map_mul, PiTensorProduct.tprod_mul_tprod]
      exact congrArg _ (congrArg _ (funext fun p => map_mul ρ _ _))

@[simp]
theorem beadMatrix_tprod (f : ι → H) :
    beadMatrix ρ ι (PiTensorProduct.tprod k f) =
      piKronecker k (fun _ : ι => S) (PiTensorProduct.tprod k fun p => ρ (f p)) := by
  simp [beadMatrix]

variable (k S) in
/-- The matrix of a permutation of the positions. -/
def positionPerm (π : Equiv.Perm ι) : Matrix (ι → S) (ι → S) k :=
  (1 : Matrix (ι → S) (ι → S) k).submatrix (fun x => x ∘ π.symm) id

theorem positionPerm_mul_apply (π : Equiv.Perm ι) (M : Matrix (ι → S) (ι → S) k) (x a : ι → S) :
    (positionPerm k S π * M) x a = M (x ∘ π.symm) a := by
  simp [positionPerm, Matrix.mul_apply, Matrix.one_apply]

theorem mul_positionPerm_apply (π : Equiv.Perm ι) (M : Matrix (ι → S) (ι → S) k) (x a : ι → S) :
    (M * positionPerm k S π) x a = M x (a ∘ π) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a ∘ π)]
  · simp [positionPerm, Matrix.one_apply, comp_assoc]
  · intro b _ hb
    have : ¬(b ∘ π.symm = a) := fun e => hb (by rw [← e]; funext p; simp)
    simp [positionPerm, this]
  · simp

theorem positionPerm_mul_positionPerm (π π' : Equiv.Perm ι) :
    positionPerm k S π * positionPerm k S π' = positionPerm k S (π' * π) := by
  refine Matrix.ext fun x a => ?_
  rw [positionPerm_mul_apply]
  simp only [positionPerm, Matrix.submatrix_apply]
  rfl

omit [Fintype S] [DecidableEq ι] in
@[simp]
theorem positionPerm_one : positionPerm k S (1 : Equiv.Perm ι) = 1 := rfl

/-- A permutation of the positions renames the beads. -/
theorem positionPerm_mul_beadMatrix_rename (π : Equiv.Perm ι) (z : ⨂[k] _ : ι, H) :
    positionPerm k S π * beadMatrix ρ ι (rename π z) =
      beadMatrix ρ ι z * positionPerm k S π := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc]
    congr 1
    refine Matrix.ext fun x a => ?_
    rw [positionPerm_mul_apply, mul_positionPerm_apply, rename_tprod, beadMatrix_tprod,
      beadMatrix_tprod, piKronecker_tprod, piKronecker_tprod, ← Equiv.prod_comp π]
    refine Finset.prod_congr rfl fun p _ => ?_
    show ρ (f (π.symm (π p))) (x (π.symm (π p))) (a (π p)) = ρ (f p) (x p) (a (π p))
    rw [π.symm_apply_apply]
  | add y z hy hz => simp [mul_add, add_mul, hy, hz]

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) {n : ℕ} [NeZero n]

/-- The beads of a word, followed by its permutation, are the product of those of its letters,
later letters to the left. -/
theorem positionPerm_mul_beadMatrix_wordBeads : ∀ w : BraidWord n,
    positionPerm k S (toPerm (ofWord w)) * beadMatrix ρ (Fin n) (wordBeads hv w) =
      ((w.reverse : BraidWord n).map fun a => positionPerm k S (Equiv.swap (left a.1) (right a.1)) *
        beadMatrix ρ (Fin n) (letterBeads hv a.2 (left a.1) (right a.1))).prod
  | [] => by simp [wordBeads, natLetters, ofWord_nil]
  | a :: w => by
    have e : wordBeads hv (a :: w : BraidWord n) =
        rename (toPerm (ofWord [a])) (wordBeads hv w) * wordBeads hv [a] :=
      wordBeads_append hv [a] w
    have hπ : toPerm (ofWord [a]) = Equiv.swap (left a.1) (right a.1) := by
      rw [toPerm_ofWord_cons, ofWord_nil, map_one, mul_one]
    have hb : wordBeads hv [a] = letterBeads hv a.2 (left a.1) (right a.1) := by
      have h₁ : topName (n := n) (a.1 : ℕ) = left a.1 := topName_val (left a.1)
      have h₂ : topName (n := n) ((a.1 : ℕ) + 1) = right a.1 := topName_val (right a.1)
      simp [wordBeads, natLetters, strandBeads, h₁, h₂]
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← positionPerm_mul_beadMatrix_wordBeads w, e, map_mul, ← mul_assoc,
      toPerm_ofWord_cons, ← positionPerm_mul_positionPerm, mul_assoc (positionPerm k S _) _
        (beadMatrix ρ _ _), ← hπ, positionPerm_mul_beadMatrix_rename, hb]
    simp only [mul_assoc]

/-- **The value of a closed word for a combination of traces** is the sum over the colourings of
the components of the traces of the product of the letters against the closing beads and the
colours. -/
theorem closedWordValue_sum_trace {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (P : J → Matrix S S k) (hP : ∀ j, P j * P j = P j) (hc : ∀ j x, Commute (ρ x) (P j))
    (c : J → k) (w : BraidWord n) {l : Fin n → K} (hl : Surjective l)
    (hσ : ∀ p q, l p = l q ↔ (toPerm (ofWord w))⁻¹.SameCycle p q) :
    closedWordValue hv (∑ j, c j • (Matrix.traceLinearMap S k k ∘ₗ
        LinearMap.mulRight k (P j) ∘ₗ ρ.toLinearMap)) w =
      ∑ g : K → J, (∏ i, c (g i)) *
        (((w.reverse : BraidWord n).map fun a =>
            positionPerm k S (Equiv.swap (left a.1) (right a.1)) *
              beadMatrix ρ (Fin n) (letterBeads hv a.2 (left a.1) (right a.1))).prod *
          piKronecker k (fun _ : Fin n => S) (PiTensorProduct.tprod k fun p =>
            ρ (HopfAlgebra.antipode k (balancedElement hv)) * P (g (l p)))).trace := by
  set π := toPerm (ofWord w)
  have hlin : ∀ T : ⨂[k] _ : Fin n, H,
      cycleTrace (∑ j, c j • (Matrix.traceLinearMap S k k ∘ₗ
          LinearMap.mulRight k (P j) ∘ₗ ρ.toLinearMap)) π⁻¹ T =
        ∑ g : K → J, (∏ i, c (g i)) * (positionPerm k S π * (beadMatrix ρ (Fin n) T *
          piKronecker k (fun _ : Fin n => S)
            (PiTensorProduct.tprod k fun p => P (g (l p))))).trace := fun T => by
    induction T using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, ← Finset.smul_sum]
      congr 1
      rw [cycleTrace_sum_trace ρ P hP hc c hl hσ f]
      refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.diag_apply, positionPerm_mul_apply, beadMatrix_tprod, ← map_mul,
        PiTensorProduct.tprod_mul_tprod, piKronecker_tprod]
      rfl
    | add y z hy hz =>
      simp only [map_add, add_mul, mul_add, Matrix.trace_add, Finset.sum_add_distrib, hy, hz]
  rw [closedWordValue, hlin]
  refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
  have hC : positionPerm k S π * beadMatrix ρ (Fin n) (closingBeads hv (Fin n)) =
      beadMatrix ρ (Fin n) (closingBeads hv (Fin n)) * positionPerm k S π := by
    conv_lhs => rw [← rename_closingBeads hv π]
    rw [positionPerm_mul_beadMatrix_rename]
  set K' := piKronecker k (fun _ : Fin n => S)
    (PiTensorProduct.tprod k fun p => P (g (l p))) with hK'
  rw [map_mul, ← mul_assoc, ← mul_assoc, hC, mul_assoc (beadMatrix ρ _ _) (positionPerm k S π),
    positionPerm_mul_beadMatrix_wordBeads, mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  refine congrArg (fun M => Matrix.trace (_ * M)) ?_
  rw [closingBeads, beadMatrix_tprod, hK', ← map_mul, PiTensorProduct.tprod_mul_tprod]
  exact congrArg _ (congrArg _ (funext fun p => (hc _ _).eq.symm))

end Canon.BraidBeads

end

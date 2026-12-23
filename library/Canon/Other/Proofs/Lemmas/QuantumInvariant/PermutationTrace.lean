import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Traces of permutations of tensor factors

A permutation of the factors of a tensor power of a sum, cut down on every factor to one summand,
has as trace the product over its cycles of the dimensions of the summands.
-/

noncomputable section

open TensorProduct Module

namespace Canon

variable (k : Type*) [CommRing k] (M : Type*) [AddCommGroup M] [Module k M]

/-- The permutations of the factors of a tensor power, as a homomorphism. -/
def factorPermutation (ι : Type*) : Equiv.Perm ι →* (Module.End k (⨂[k] _ : ι, M))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun π => (PiTensorProduct.reindex k (fun _ : ι => M) π).toLinearMap
      map_one' := PiTensorProduct.ext (MultilinearMap.ext fun v =>
        PiTensorProduct.reindex_tprod _ _)
      map_mul' := fun π π' => PiTensorProduct.ext (MultilinearMap.ext fun v => by
        simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
          PiTensorProduct.reindex_tprod]
        rfl) }

lemma factorPermutation_tprod {ι : Type*} (π : Equiv.Perm ι) (v : ι → M) :
    (factorPermutation k M ι π : Module.End k (⨂[k] _ : ι, M)) (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun p => v (π.symm p)) :=
  PiTensorProduct.reindex_tprod _ _

variable {k M}

/-- A transposition of two factors is the flip on their places. -/
lemma factorPermutation_swap {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (factorPermutation k M (Fin n) (Equiv.swap i j) : Module.End k (⨂[k] _ : Fin n, M)) =
      pairMap (TensorProduct.comm k M M).toLinearMap h := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, factorPermutation_tprod, pairMap_tprod,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, insertPair_tmul]
  refine congrArg _ (funext fun p => ?_)
  rcases eq_or_ne p j with rfl | hj
  · simp
  rcases eq_or_ne p i with rfl | hi
  · simp [Function.update_of_ne hj]
  simp [Function.update_of_ne hj, Function.update_of_ne hi, Equiv.swap_apply_of_ne_of_ne hi hj]

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J] {U : J → Type*}
  [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)] [∀ j, FiniteDimensional k (U j)]

/-- A permutation of the factors, cut down to the summand `c p` on the factor `p`, has the trace
`∏ j, dim U j` when the fibres of `c` are the cycles of the permutation. -/
lemma trace_factorPermutation_mul_projection {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin n → J)
    (hc : ∀ p, c (π p) = c p) (hsurj : Function.Surjective c)
    (hcycle : ∀ p q, c p = c q → π.SameCycle p q) :
    LinearMap.trace k (⨂[k] _ : Fin n, ∀ j, U j)
        ((factorPermutation k (∀ j, U j) (Fin n) π : Module.End k (⨂[k] _ : Fin n, ∀ j, U j)) *
          PiTensorProduct.map fun p => LinearMap.single k U (c p) ∘ₗ LinearMap.proj (c p)) =
      ∏ j, (finrank k (U j) : k) := by
  classical
  let b := fun j => Module.finBasis k (U j)
  let B := Pi.basis b
  rw [LinearMap.trace_eq_matrix_trace k (Basis.piTensorProduct fun _ => B), Matrix.trace]
  have hP : ∀ (j : J) (a : Σ j, Fin (finrank k (U j))),
      (LinearMap.single k U j ∘ₗ LinearMap.proj j) (B a) = if a.1 = j then B a else 0 := by
    rintro j ⟨i, x⟩
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, B, Pi.basis_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  have hdiag : ∀ g : Fin n → Σ j, Fin (finrank k (U j)),
      LinearMap.toMatrix (Basis.piTensorProduct fun _ => B) (Basis.piTensorProduct fun _ => B)
        ((factorPermutation k (∀ j, U j) (Fin n) π : Module.End k (⨂[k] _ : Fin n, ∀ j, U j)) *
          PiTensorProduct.map fun p => LinearMap.single k U (c p) ∘ₗ LinearMap.proj (c p)) g g =
      if (∀ p, (g p).1 = c p) ∧ ∀ p, g (π p) = g p then 1 else 0 := fun g => by
    rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, Module.End.mul_apply,
      PiTensorProduct.map_tprod]
    simp only [hP]
    by_cases h1 : ∀ p, (g p).1 = c p
    · simp only [h1, if_true, factorPermutation_tprod,
        Basis.piTensorProduct_repr_tprod_apply, Basis.repr_self, Finsupp.single_apply]
      rw [Fintype.prod_ite_zero]
      simp only [Finset.prod_const_one]
      refine if_congr ⟨fun h => ⟨fun _ => trivial, fun p => ?_⟩, fun h p => ?_⟩ rfl rfl
      · simpa using (h (π p)).symm
      · simpa using (h.2 (π.symm p)).symm
    · obtain ⟨p, hp⟩ := not_forall.1 h1
      rw [if_neg fun h => h1 h.1, factorPermutation_tprod,
        Basis.piTensorProduct_repr_tprod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (π p)) (by simp [hp])
  simp only [Matrix.diag, hdiag]
  rw [Finset.sum_boole]
  have key : ∀ (g : Fin n → Σ j, Fin (finrank k (U j))), (∀ p, g (π p) = g p) →
      ∀ p q, π.SameCycle p q → g p = g q := fun g hg p q h => by
    obtain ⟨m, -, -, rfl⟩ := h.exists_pow_eq''
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]
  rw [← Nat.cast_prod]
  congr 1
  rw [← Fintype.card_subtype, show ∏ j, finrank k (U j) = Fintype.card (∀ j, Fin (finrank k (U j)))
    by simp]
  have hpre : ∀ j, ∃ p, c p = j := hsurj
  choose sec hsec using hpre
  refine Fintype.card_congr
    { toFun := fun g j => Fin.cast (by rw [g.2.1, hsec]) (g.1 (sec j)).2
      invFun := fun G => ⟨fun p => ⟨c p, G (c p)⟩, fun _ => rfl, fun p =>
        congrArg (fun j => (⟨j, G j⟩ : Σ j, Fin (finrank k (U j)))) (hc p)⟩
      left_inv := fun g => Subtype.ext (funext fun p => ?_)
      right_inv := fun G => funext fun j => Fin.ext ?_ }
  · have e := key g.1 g.2.2 (sec (c p)) p (hcycle _ _ (hsec _))
    refine Sigma.ext (g.2.1 p).symm ((Fin.heq_ext_iff (by rw [g.2.1 p])).2 ?_)
    simp only [Fin.val_cast]
    rw [e]
  · exact congrArg (fun i => (G i : ℕ)) (hsec j)

end Canon

end

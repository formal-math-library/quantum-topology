/-
Frames of finite families of vector spaces and sums over the indices of a closed chain.
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Trace

/-!
# Frames and closed chains of endomorphisms

A frame of a vector space is a family of vectors with a family of functionals that resolve the
identity.  A finite family of spaces has frames with one index type.  Summing over the indices on
the edges of a closed chain of endomorphisms the products of their entries gives the trace of the
product of the chain.

## Main definitions

* `HandleCalculus.Frame`: a frame.

## Main results

* `HandleCalculus.Frame.sum_chain`: an open chain.
* `HandleCalculus.Frame.sum_cycle`: a closed chain gives the trace.
-/

noncomputable section

open Function

namespace HandleCalculus

universe u v

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]

/-- Vectors and functionals with the index type `ι` that resolve the identity. -/
structure Frame (ι : Type*) [Fintype ι] where
  /-- The vectors. -/
  vec : ι → V
  /-- The functionals. -/
  cov : ι → Module.Dual k V
  /-- They resolve the identity. -/
  sum_cov_smul_vec : ∀ x, ∑ j, cov j x • vec j = x

variable {k V}

/-- A space of dimension at most `M` has a frame with `M` vectors. -/
theorem nonempty_frame [FiniteDimensional k V] {M : ℕ} (h : Module.finrank k V ≤ M) :
    Nonempty (Frame k V (Fin M)) := by
  refine ⟨⟨fun j => if hj : j.val < Module.finrank k V then Module.finBasis k V ⟨j, hj⟩ else 0,
    fun j => if hj : j.val < Module.finrank k V then (Module.finBasis k V).coord ⟨j, hj⟩ else 0,
    fun x => ?_⟩⟩
  refine (Finset.sum_of_injOn (fun i : Fin (Module.finrank k V) => Fin.castLE h i)
    (Fin.castLE_injective h).injOn (by simp) (fun j _ hj => ?_) fun i _ => ?_).symm.trans
    ((Module.finBasis k V).sum_repr x)
  · have hlt : ¬ j.val < Module.finrank k V := fun hlt =>
      hj ⟨⟨j, hlt⟩, by simp, Fin.ext rfl⟩
    simp [hlt]
  · simp [i.isLt]

variable {ι : Type*} [Fintype ι] (F : Frame k V ι)

namespace Frame

/-- The entries of an endomorphism in a frame. -/
def entry (A : Module.End k V) (j l : ι) : k := F.cov j (A (F.vec l))

/-- A functional is resolved by the frame. -/
theorem sum_apply_smul_cov (φ : Module.Dual k V) : ∑ j, φ (F.vec j) • F.cov j = φ := by
  refine LinearMap.ext fun x => ?_
  conv_rhs => rw [← F.sum_cov_smul_vec x, map_sum]
  simp [mul_comm]

/-- Entries multiply as matrices. -/
theorem entry_mul (A B : Module.End k V) (j l : ι) :
    F.entry (A * B) j l = ∑ a, F.entry A j a * F.entry B a l := by
  simp only [entry, Module.End.mul_apply]
  conv_lhs => rw [← F.sum_cov_smul_vec (B (F.vec l)), map_sum, map_sum]
  simp [mul_comm]

/-- The trace is the sum of the diagonal entries. -/
theorem sum_entry_eq_trace [FiniteDimensional k V] (A : Module.End k V) :
    ∑ j, F.entry A j j = LinearMap.trace k V A := by
  have hA : A = ∑ j, dualTensorHom k V V ((F.cov j ∘ₗ A) ⊗ₜ[k] F.vec j) := by
    refine LinearMap.ext fun x => ?_
    simp [LinearMap.sum_apply, F.sum_cov_smul_vec]
  conv_rhs => rw [hA, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.trace_eq_contract_apply]; rfl

/-- An open chain: summed over the inner indices, the products of the entries are the entries of
the product of the chain, the first endomorphism to the right. -/
theorem sum_chain : ∀ {N : ℕ} (M : Fin (N + 1) → Module.End k V) (l j : ι),
    ∑ f : Fin N → ι, ∏ q, F.entry (M q) ((Fin.snoc f j : Fin (N + 1) → ι) q)
      ((Fin.cons l f : Fin (N + 1) → ι) q) =
      F.entry (List.ofFn fun q : Fin (N + 1) => M q.rev).prod j l
  | 0, M, l, j => by simp [Fin.snoc]
  | N + 1, M, l, j => by
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => ι).sum_comp, Fintype.sum_prod_type]
    have hlist : (List.ofFn fun q : Fin (N + 2) => M q.rev).prod =
        (List.ofFn fun q : Fin (N + 1) => M q.rev.succ).prod * M 0 := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
      simp [Fin.rev_castSucc]
    rw [hlist, entry_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_chain (fun q => M q.succ) a j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ (n := N + 1), mul_comm]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun q _ => ?_)
    · simp
    · simp [← Fin.cons_snoc_eq_snoc_cons]

/-- A closed chain: summed over all indices, the products of the entries give the trace of the
product of the chain. -/
theorem sum_cycle [FiniteDimensional k V] {N : ℕ} (hN : 0 < N) (M : Fin N → Module.End k V) :
    ∑ f : Fin N → ι, ∏ q, F.entry (M q) (f q) (f ((finRotate N).symm q)) =
      LinearMap.trace k V (List.ofFn fun q => M q.rev).prod := by
  obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [← F.sum_entry_eq_trace, ← (Fin.snocEquiv fun _ : Fin (N + 1) => ι).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← F.sum_chain M j j]
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun q _ => ?_
  refine congrArg₂ (F.entry (M q)) rfl ?_
  refine Fin.cases ?_ (fun q => ?_) q
  · have h : (finRotate (N + 1)).symm 0 = Fin.last N := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    simp [h, Fin.snocEquiv]
  · have h : (finRotate (N + 1)).symm q.succ = q.castSucc := by
      rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
    simp [h, Fin.snocEquiv]

end Frame

end HandleCalculus

end

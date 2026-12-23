import Canon.Published.StringNet.GroundSpace
import Canon.YangLee.StringNet.Sanity

/-!
# Tests of the ground states of the golden string-net models

The ground states are the states of energy zero, and on a large torus they form a space of dimension
four, in the Fibonacci model and in the Yang-Lee model alike.
-/

noncomputable section

namespace Published.StringNet.GroundSpaceSanity

open YangLee.StringNet

variable {L : ℕ} [NeZero L]

/-- A ground state is fixed by every plaquette operator. -/
theorem mem_groundSpace_iff (s : ℂ) (v : EuclideanSpace ℂ (Labelling L)) :
    v ∈ groundSpace L s ↔ ∀ p, plaquetteOperator s p v = v := by
  simp only [groundSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero]
  exact forall_congr' fun p => eq_comm

/-- The eigenvalues of a sum of commuting idempotents are natural numbers. -/
theorem exists_nat_of_sum_idempotents {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    {f : ι → Module.End ℂ V} (hf : ∀ i, IsIdempotentElem (f i)) (hc : ∀ i j, Commute (f i) (f j))
    (s : Finset ι) : ∀ (μ : ℂ) (w : V), w ≠ 0 → ∑ i ∈ s, f i w = μ • w → ∃ n : ℕ, μ = n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro μ w hw h
    exact ⟨0, by simpa [hw] using h.symm⟩
  | insert j t hj ih =>
    intro μ w hw h
    rw [Finset.sum_insert hj] at h
    by_cases h0 : f j w = 0
    · exact ih μ w hw (by rw [← h, h0, zero_add])
    · have hjj : f j (f j w) = f j w := DFunLike.congr_fun (hf j) w
      obtain ⟨n, hn⟩ := ih (μ - 1) (f j w) h0 (by
        have h' := congrArg (f j) h
        rw [map_add, map_sum, map_smul, hjj] at h'
        rw [sub_smul, one_smul, ← h', add_sub_cancel_left]
        exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hc i j) w)
      exact ⟨n + 1, by push_cast; rw [← hn, sub_add_cancel]⟩

/-- For `s⁴ = s² + 1` and `L ≥ 3` the ground states are the states of energy zero. -/
theorem groundSpace_eq_eigenspace (p : YangLeeNet.Param ℂ) (hL : 3 ≤ L) {J : ℂ} (hJ : J ≠ 0) :
    groundSpace L p.s = Module.End.eigenspace (hamiltonian (L := L) J p.s) 0 := by
  have h1 : L ≠ 1 := by omega
  have hf : ∀ q, IsIdempotentElem (1 - plaquetteOperator (L := L) p.s q) := fun q =>
    (YangLee.StringNetSanity.isIdempotentElem_plaquetteOperator p h1 q).one_sub
  have hc : ∀ q r, Commute (1 - plaquetteOperator (L := L) p.s q) (1 - plaquetteOperator p.s r) :=
    fun q r => (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      (YangLee.StringNetSanity.commute_plaquetteOperator p hL q r))
  ext v
  rw [Module.End.mem_eigenspace_iff, zero_smul, hamiltonian, LinearMap.smul_apply,
    smul_eq_zero_iff_right hJ, LinearMap.sum_apply]
  simp only [groundSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h => Finset.sum_eq_zero fun q _ => h q, fun h r => ?_⟩
  by_contra hr
  have hrr : (1 - plaquetteOperator p.s r) ((1 - plaquetteOperator p.s r) v) =
    (1 - plaquetteOperator p.s r) v := DFunLike.congr_fun (hf r) v
  obtain ⟨n, hn⟩ := exists_nat_of_sum_idempotents hf hc (Finset.univ.erase r) (-1) _ hr (by
    have h' := congrArg (1 - plaquetteOperator p.s r : Module.End ℂ _) h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), map_add, map_sum, map_zero, hrr] at h'
    rw [neg_smul, one_smul, eq_neg_iff_add_eq_zero, add_comm, ← h']
    exact congrArg _ (Finset.sum_congr rfl fun q _ => DFunLike.congr_fun (hc q r) v))
  exact Nat.cast_add_one_ne_zero (R := ℂ) n (by rw [← hn, neg_add_cancel])

/-- For `s⁴ = s² + 1` and `L ≥ 3` the ground states on the torus form a space of dimension four. -/
theorem finrank_groundSpace (p : YangLeeNet.Param ℂ) (hL : 3 ≤ L) :
    Module.finrank ℂ (groundSpace L p.s) = 4 := by
  rw [groundSpace_eq_eigenspace p hL one_ne_zero]
  exact (YangLee.StringNetSanity.spectrum_hamiltonian p hL 1 one_ne_zero).2

/-- The state without strings is not a ground state. -/
theorem single_empty_notMem_groundSpace {s : ℂ} (hs : s ≠ 0) :
    EuclideanSpace.single ⟨fun _ => false, YangLee.StringNetSanity.isAdmissible_const false⟩ 1 ∉
      groundSpace L s := by
  intro h
  have h' := (YangLee.StringNetSanity.plaquetteOperator_empty (L := L) s (0, 0)).symm.trans
    (congrArg (fun v => v ⟨fun _ => false, YangLee.StringNetSanity.isAdmissible_const false⟩)
      ((mem_groundSpace_iff s _).1 h (0, 0)))
  have h4 : (1 : ℂ) + s ^ 4 ≠ 0 := fun h0 => by simp [h0] at h'
  rw [div_eq_iff h4] at h'
  simp [hs] at h'

end Published.StringNet.GroundSpaceSanity

end

import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidDescent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Lattice

/-!
# The antipode and the adjoint action on rescaled sums

The antipode takes sums of rescaled PBW monomials into the elements with divisible defects, and
the adjoint action keeps the latter. No formula for the values on the root vectors is needed: the
inverse image of a rescaled subring under a ring map is one.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.antipodeHom_mem_defectLattice`
* `Canon.FormalQuantumGroup.IsStandardData.adjointE_mem_defectLattice`,
  `adjointF_mem_defectLattice`, `adjointH_mem_defectLattice`
* `Canon.FormalQuantumGroup.IsStandardData.adjoint_mem_defectLattice`: the whole adjoint action
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w w' : List I} (h : IsStandardData D d w)
  {c : PBWIndex w' → PowerSeries k} {x : FormalQuantumGroup D.a d}

/-- The antipode takes sums of rescaled monomials of any word to divisible defects. -/
theorem antipodeHom_mem_defectLattice
    (hsym : ∀ i j, (d i : k) * (D.a i j : k) = (d j : k) * (D.a j i : k))
    (hoff : ∀ i j, i ≠ j → D.a i j ≤ 0)
    (hx : HasAdicSum (X : PowerSeries k)
      (fun J ↦ (c J * X ^ J.degree) • pbwMonomial D d w' J.1 J.2.1 J.2.2) x) :
    (antipodeHom hsym hoff x).unop ∈ h.defectLattice := by
  have hP := h.isRescaledSubring_defectSubring
  exact ((hP.op_comp_antipodeSeries d).comap (g := (antipodeHom hsym hoff).toRingHom)
    (f := (FormalQuantumGroup.mk D.a d).toRingHom) hP.central_X).mem_of_hasAdicSum hx

omit [DecidableEq I]

/-- The adjoint action of `H i` keeps divisible defects. -/
theorem adjointH_mem_defectLattice (i : I) (hx : x ∈ h.defectLattice) :
    H D.a d i * x - x * H D.a d i ∈ h.defectLattice :=
  h.isRescaledSubring_defectSubring.lie_symbol_mem (Sum.inl i) hx

/-- The adjoint action of `E i` keeps divisible defects. -/
theorem adjointE_mem_defectLattice (i : I) (hx : x ∈ h.defectLattice) :
    E D.a d i * x - FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) * x *
      FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i)) * E D.a d i ∈ h.defectLattice :=
  h.isRescaledSubring_defectSubring.adjoint_E_mem d i hx

/-- The adjoint action of `F i` keeps divisible defects. -/
theorem adjointF_mem_defectLattice (i : I) (hx : x ∈ h.defectLattice) :
    (F D.a d i * x - x * F D.a d i) * FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) ∈
      h.defectLattice :=
  h.isRescaledSubring_defectSubring.adjoint_F_mem d i hx

/-- The adjoint action of every element keeps divisible defects. -/
theorem adjoint_mem_defectLattice (u : FormalQuantumGroup D.a d) (hx : x ∈ h.defectLattice) :
    h.adjoint u x ∈ h.defectLattice := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) u
  change h.adjoint (FormalQuantumGroup.mk D.a d u) x ∈ h.defectLattice
  have hC : ∀ (y : Free I k) (z : FormalQuantumGroup D.a d), z ∈ h.defectLattice →
      h.adjoint (FormalQuantumGroup.mk D.a d (PowerSeries.C y)) z ∈ h.defectLattice := fun y ↦ by
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      intro z hz
      rw [show FormalQuantumGroup.mk D.a d (PowerSeries.C (algebraMap k (Free I k) r)) =
          algebraMap (PowerSeries k) _ (PowerSeries.C r) from congrArg (FormalQuantumGroup.mk D.a d)
            (PowerSeries.map_C (algebraMap k (Free I k)) r).symm, AlgHom.commutes,
        Module.algebraMap_end_apply]
      exact h.defectLattice.smul_mem _ hz
    | grade1 g =>
      intro z hz
      rcases g with j | j | j
      · rw [show FormalQuantumGroup.mk D.a d (PowerSeries.C (FreeAlgebra.ι k (Sum.inl j))) =
          H D.a d j from rfl, h.adjoint_H]
        exact h.adjointH_mem_defectLattice j hz
      · rw [show FormalQuantumGroup.mk D.a d (PowerSeries.C (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))
          = E D.a d j from rfl, h.adjoint_E, IsStandardData.antipode, antipodeHom_E, mul_neg,
          ← sub_eq_add_neg, ← mul_assoc]
        exact h.adjointE_mem_defectLattice j hz
      · rw [show FormalQuantumGroup.mk D.a d (PowerSeries.C (FreeAlgebra.ι k (Sum.inr (Sum.inr j))))
          = F D.a d j from rfl, h.adjoint_F, IsStandardData.antipode, antipodeHom_F, mul_neg,
          ← sub_eq_add_neg, ← mul_assoc, ← sub_mul]
        exact h.adjointF_mem_defectLattice j hz
    | mul p p' hp hp' =>
      intro z hz
      rw [map_mul PowerSeries.C, map_mul (FormalQuantumGroup.mk D.a d), map_mul h.adjoint,
        Module.End.mul_apply]
      exact hp _ (hp' _ hz)
    | add p p' hp hp' =>
      intro z hz
      rw [map_add PowerSeries.C, map_add (FormalQuantumGroup.mk D.a d), map_add h.adjoint,
        LinearMap.add_apply]
      exact add_mem (hp _ hz) (hp' _ hz)
  have hstep : ∀ (N : ℕ) (v : PowerSeries (Free I k)), ∃ y ∈ h.defectLattice, ∃ z,
      h.adjoint (FormalQuantumGroup.mk D.a d v) x - y = (X : PowerSeries k) ^ N • z := fun N ↦ by
    induction N with
    | zero => exact fun v ↦ ⟨0, zero_mem _, h.adjoint (FormalQuantumGroup.mk D.a d v) x, by simp⟩
    | succ N ih =>
      intro v
      obtain ⟨y, hy, z, e⟩ := ih (divX v)
      refine ⟨h.adjoint (FormalQuantumGroup.mk D.a d (PowerSeries.C (constantCoeff v))) x +
        (X : PowerSeries k) • y, add_mem (hC _ _ hx) (h.defectLattice.smul_mem _ hy), z, ?_⟩
      have hX : FormalQuantumGroup.mk D.a d (PowerSeries.X * divX v) =
          (X : PowerSeries k) • FormalQuantumGroup.mk D.a d (divX v) := by
        rw [map_mul, Algebra.smul_def]
        congr 1
        refine congrArg (FormalQuantumGroup.mk D.a d) ?_
        simp [scalarSeries, PowerSeries.map_X]
      have hv : v = PowerSeries.C (constantCoeff v) + PowerSeries.X * divX v := by
        refine PowerSeries.ext fun m ↦ ?_
        rcases m with _ | m <;> simp [coeff_succ_X_mul, divX]
      have hsplit : h.adjoint (FormalQuantumGroup.mk D.a d v) x =
          h.adjoint (FormalQuantumGroup.mk D.a d (PowerSeries.C (constantCoeff v))) x +
            (X : PowerSeries k) • h.adjoint (FormalQuantumGroup.mk D.a d (divX v)) x := by
        conv_lhs => rw [hv, map_add (FormalQuantumGroup.mk D.a d), hX, map_add h.adjoint,
          map_smul h.adjoint, LinearMap.add_apply, LinearMap.smul_apply]
      rw [hsplit, pow_succ', mul_smul, ← e, smul_sub]
      abel
  exact h.mem_defectLattice_of_forall_sub fun N ↦ hstep N u

end Canon.FormalQuantumGroup.IsStandardData

end

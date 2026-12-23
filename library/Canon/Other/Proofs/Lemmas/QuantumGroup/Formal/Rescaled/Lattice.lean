import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.ClosedSubring
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.TorsionFree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete

/-!
# The rescaled lattice lies in the lattice of divisible defects

For standard data the elements of `U_ℏ` with divisible defects form a rescaled subring, so contain
the sums of the rescaled PBW monomials of the word, read in `U_ℏ` or in its first completed tensor
power.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.isRescaledSubring_defectSubring`
* `Canon.FormalQuantumGroup.IsStandardData.mem_defectLattice_of_tensorLeg_mem`
* `Canon.FormalQuantumGroup.tensorLeg_bijective`: `U_ℏ` is its first tensor power.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section OneLeg

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

omit [Algebra ℚ k] in
/-- A series in the single leg comes from one over the symbols. -/
private theorem legSeries_oneLeg_eq (v : PowerSeries (⨂[k] _ : Fin 1, Free I k)) :
    legSeries (k := k) 0 (oneLeg v) = v := by
  refine PowerSeries.ext fun m ↦ ?_
  have e : (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ Free I k) 0).comp
      (tensorPowerLift (fun _ ↦ AlgHom.id k (Free I k))
        fun i j hij _ _ ↦ absurd (Subsingleton.elim i j) hij) = AlgHom.id k _ := by
    refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
    rw [Subsingleton.elim i 0]
    simp [tensorPowerLift_single, -PiTensorProduct.singleAlgHom_apply]
  simpa [oneLeg, legSeries, PowerSeries.mapAlgHom_apply] using
    DFunLike.congr_fun e (coeff m v)

/-- The first completed tensor power is `U_ℏ`. -/
theorem tensorLeg_bijective :
    Function.Bijective (tensorLeg (k := k) a d (0 : Fin 1)) := by
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
    obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) y
    have h' : legSeries (k := k) (0 : Fin 1) (u - v) ∈ relationIdeal d a 1 := by
      rw [map_sub]
      exact tensorMk_eq_tensorMk_iff.1 h
    refine mk_eq_mk_iff.2 ?_
    rw [← oneLeg_legSeries (u - v)]
    exact oneLeg_mem h'
  · obtain ⟨v, rfl⟩ := tensorMk_surjective z
    exact ⟨mk a d (oneLeg v), by rw [tensorLeg_mk, legSeries_oneLeg_eq]⟩

end OneLeg

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

namespace IsStandardData

/-- The elements with divisible defects, as a subring. -/
abbrev defectSubring (h : IsStandardData D d w) : Subring (FormalQuantumGroup D.a d) :=
  (h.defectLattice.toSubalgebra h.one_mem_defectLattice
    fun _ _ ↦ h.defectLattice_mul_mem).toSubring

omit [DecidableEq I] in
/-- The elements with divisible defects form a rescaled subring. -/
theorem isRescaledSubring_defectSubring (h : IsStandardData D d w) :
    IsRescaledSubring (FormalQuantumGroup.mk D.a d).toRingHom h.defectSubring := by
  have hX : FormalQuantumGroup.mk D.a d X =
      algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) X := by
    refine congrArg (FormalQuantumGroup.mk D.a d) ?_
    simp [scalarSeries, PowerSeries.map_X]
  refine ⟨fun z ↦ ?_, fun s ↦ h.algebraMap_mem_defectLattice s, fun x hx ↦
    h.mem_defectLattice_of_forall_sub fun N ↦ ?_,
    fun x hx y hy z e ↦ h.mem_defectLattice_of_X_smul_eq hx hy ?_, fun s ↦ ?_⟩
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX]
    exact Algebra.commutes _ z
  · obtain ⟨y, hy, z, e⟩ := hx N
    refine ⟨y, hy, z, e.trans ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, Algebra.smul_def, map_pow]
  · rw [e, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, Algebra.smul_def]
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hX, ← Algebra.smul_def]
    rcases s with i | i | i
    exacts [h.X_smul_H_mem_defectLattice i, h.X_smul_E_mem_defectLattice i,
      h.X_smul_F_mem_defectLattice i]

/-- The sums of rescaled monomials of any word have divisible defects. -/
theorem mem_defectLattice_of_hasAdicSum_pbwMonomial (h : IsStandardData D d w) {w' : List I}
    {c : PBWIndex w' → PowerSeries k} {x : FormalQuantumGroup D.a d}
    (hx : HasAdicSum (X : PowerSeries k)
      (fun J ↦ (c J * X ^ J.degree) • pbwMonomial D d w' J.1 J.2.1 J.2.2) x) :
    x ∈ h.defectLattice :=
  h.isRescaledSubring_defectSubring.mem_of_hasAdicSum hx

/-- An element of the rescaled lattice of any word, read in `U_ℏ`, has divisible defects. -/
theorem mem_defectLattice_of_tensorLeg_mem (h : IsStandardData D d w) {w' : List I}
    (h' : IsStandardData D d w') {x : FormalQuantumGroup D.a d}
    (hx : tensorLeg D.a d (0 : Fin 1) x ∈ rescaledLattice D d w' h' 1) : x ∈ h.defectLattice := by
  obtain ⟨c, hc⟩ := (mem_rescaledLattice_iff h').1 hx
  refine h.mem_defectLattice_of_hasAdicSum_pbwMonomial (c := fun J ↦ c fun _ ↦ J) fun N ↦ ?_
  obtain ⟨s, hs⟩ := hc N
  refine ⟨s.image fun J ↦ J 0, fun s' hs' ↦ ?_⟩
  classical
  obtain ⟨y, hy⟩ := hs (s'.map (Equiv.funUnique (Fin 1) (PBWIndex w')).symm.toEmbedding)
    fun J hJ ↦ Finset.mem_map.2 ⟨J 0, hs' (Finset.mem_image_of_mem _ hJ),
      (Equiv.funUnique (Fin 1) (PBWIndex w')).symm_apply_apply J⟩
  obtain ⟨y', rfl⟩ := tensorLeg_bijective.2 y
  refine ⟨y', tensorLeg_bijective.1 ?_⟩
  rw [map_smul, ← hy, map_sub, Finset.sum_map, map_sum]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun J _ ↦ ?_)
  have e : (Equiv.funUnique (Fin 1) (PBWIndex w')).symm.toEmbedding J = fun _ ↦ J := by
    funext i
    rw [Subsingleton.elim i default]
    simp
  simp [e, pbwTensor]

end IsStandardData

end Canon.FormalQuantumGroup

end

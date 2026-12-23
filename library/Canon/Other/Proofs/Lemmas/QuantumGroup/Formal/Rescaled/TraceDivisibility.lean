import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Powers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.TraceVanishing

/-!
# Divisibility of traces on the rescaled lattice

Let `φ` be a continuous functional on the lattice of elements with divisible defects, with values
in series in `t = √ℏ`, semilinear for `ℏ = t ^ 2`. If it is invariant against the rescaled
generators it is a trace, as the elements against which it is invariant form a rescaled subring;
so if a power of `t` divides its values at the rescaled Cartan monomials, it divides all of them.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.apply_mul_comm_of_generators`: traces from generators.
* `Canon.FormalQuantumGroup.IsStandardData.X_pow_dvd_of_trace`: divisibility of traces.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)
  (φ : FormalQuantumGroup D.a d →ₗ[k] PowerSeries k)
  (hsq : ∀ v ∈ h.defectLattice, φ ((X : PowerSeries k) • v) = X ^ 2 * φ v)
  (hcont : ∀ N : ℕ, ∀ v ∈ h.defectLayer N, (X : PowerSeries k) ^ N ∣ φ v)

include hsq hcont

/-- A functional invariant against the rescaled generators is a trace on the lattice. -/
theorem apply_mul_comm_of_generators
    (hgen : ∀ s : I ⊕ I ⊕ I, ∀ v ∈ h.defectLattice,
      φ (FormalQuantumGroup.mk D.a d (X * C (FreeAlgebra.ι k s)) * v) =
        φ (v * FormalQuantumGroup.mk D.a d (X * C (FreeAlgebra.ι k s))))
    {a b : FormalQuantumGroup D.a d} (ha : a ∈ h.defectLattice) (hb : b ∈ h.defectLattice) :
    φ (a * b) = φ (b * a) := by
  let S : Subring (FormalQuantumGroup D.a d) :=
    { carrier := {a | a ∈ h.defectLattice ∧ ∀ v ∈ h.defectLattice, φ (a * v) = φ (v * a)}
      one_mem' := ⟨h.one_mem_defectLattice, fun v _ ↦ by rw [one_mul, mul_one]⟩
      zero_mem' := ⟨zero_mem _, fun v _ ↦ by rw [zero_mul, mul_zero]⟩
      neg_mem' := fun {a} ha ↦ ⟨neg_mem ha.1, fun v hv ↦ by
        rw [neg_mul, mul_neg, map_neg, map_neg, ha.2 v hv]⟩
      add_mem' := fun {a b} ha hb ↦ ⟨add_mem ha.1 hb.1, fun v hv ↦ by
        rw [add_mul, mul_add, map_add, map_add, ha.2 v hv, hb.2 v hv]⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨h.defectLattice_mul_mem ha.1 hb.1, fun v hv ↦ by
        rw [mul_assoc, ha.2 _ (h.defectLattice_mul_mem hb.1 hv), mul_assoc b,
          hb.2 _ (h.defectLattice_mul_mem hv ha.1), mul_assoc]⟩ }
  have hV := h.isRescaledSubring_defectSubring
  have hX : ∀ (N : ℕ) (z : FormalQuantumGroup D.a d),
      (FormalQuantumGroup.mk D.a d).toRingHom X ^ N * z = (X : PowerSeries k) ^ N • z :=
    fun N z ↦ by
      rw [Algebra.smul_def, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      congr 2
      refine congrArg (FormalQuantumGroup.mk D.a d) ?_
      simp [scalarSeries, PowerSeries.map_X]
  have hS : IsRescaledSubring (FormalQuantumGroup.mk D.a d).toRingHom S := by
    refine ⟨hV.central_X, fun s ↦ ⟨hV.scalar_mem s, fun v _ ↦ congrArg φ (Algebra.commutes s v)⟩,
      fun x hx ↦ ?_, fun x hx y hy z e ↦ ?_, fun s ↦ ⟨hV.symbol_mem s, hgen s⟩⟩
    · have hxV : x ∈ h.defectLattice := hV.closed x fun N ↦ by
        obtain ⟨y, hy, z, hz⟩ := hx N
        exact ⟨y, hy.1, z, hz⟩
      refine ⟨hxV, fun v hv ↦ ?_⟩
      rw [← sub_eq_zero]
      refine PowerSeries.ext fun N ↦ ?_
      obtain ⟨y, hy, z, hz⟩ := hx (N + 1)
      rw [hX] at hz
      have e : φ (x * v) - φ (v * x) = φ ((x - y) * v) - φ (v * (x - y)) := by
        rw [sub_mul, mul_sub, map_sub, map_sub, hy.2 v hv]
        ring
      have hdvd : (X : PowerSeries k) ^ (N + 1) ∣ φ (x * v) - φ (v * x) := by
        rw [e]
        refine dvd_sub (hcont _ _ (h.mem_defectLayer_iff.2 ⟨h.defectLattice_mul_mem
          (sub_mem hxV hy.1) hv, z * v, ?_⟩)) (hcont _ _ (h.mem_defectLayer_iff.2
          ⟨h.defectLattice_mul_mem hv (sub_mem hxV hy.1), v * z, ?_⟩))
        · rw [hz, smul_mul_assoc]
        · rw [hz, mul_smul_comm]
      rw [map_zero]
      exact X_pow_dvd_iff.1 hdvd N (Nat.lt_succ_self N)
    · have hzV : z ∈ h.defectLattice := hV.div_mem x hx.1 y hy.1 z e
      refine ⟨hzV, fun v hv ↦ mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := k))) ?_⟩
      have hmem : (X : PowerSeries k) • z ∈ S := by
        have := S.sub_mem (S.mul_mem hx hy) (S.mul_mem hy hx)
        rwa [e, ← pow_one ((FormalQuantumGroup.mk D.a d).toRingHom X), hX, pow_one] at this
      rw [← hsq _ (h.defectLattice_mul_mem hzV hv), ← hsq _ (h.defectLattice_mul_mem hv hzV),
        ← smul_mul_assoc, ← mul_smul_comm, hmem.2 v hv]
  obtain ⟨c, hc⟩ := h.tensorLeg_mem_rescaledLattice_iff.1
    (h.mem_defectLattice_iff_tensorLeg_mem.1 ha)
  exact (hS.mem_of_hasAdicSum hc).2 b hb

/-- **Divisibility of traces**: a power of `t` dividing the values of a trace at the rescaled
Cartan monomials divides all its values. -/
theorem X_pow_dvd_of_trace
    (htr : ∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice, φ (a * b) = φ (b * a)) {L : ℕ}
    (hcartan : ∀ κ : I → ℕ, (X : PowerSeries k) ^ L ∣
      φ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ))
    {v : FormalQuantumGroup D.a d} (hv : v ∈ h.defectLattice) :
    (X : PowerSeries k) ^ L ∣ φ v := by
  suffices key : ∀ n, n ≤ L → ∀ v ∈ h.defectLattice, (X : PowerSeries k) ^ n ∣ φ v from
    key L le_rfl v hv
  intro n
  induction n with
  | zero => exact fun _ v _ ↦ by simp
  | succ n ih =>
    intro hn v hv
    have ih' := ih (by omega)
    refine X_pow_dvd_iff.2 fun m hm ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · exact X_pow_dvd_iff.1 (ih' v hv) m hlt
    refine h.eq_zero_of_bracket_eq_zero (PowerSeries.coeff (R := k) m ∘ₗ φ) (fun u hu ↦ ?_)
      (fun a ha b hb z e ↦ ?_) ⟨m + 1, fun u hu ↦ X_pow_dvd_iff.1 (hcont _ u hu) m (by omega)⟩
      (fun κ ↦ X_pow_dvd_iff.1 (hcartan κ) m (by omega)) hv
    · rw [LinearMap.comp_apply, hsq u hu, PowerSeries.coeff_X_pow_mul']
      split_ifs with h2
      · exact X_pow_dvd_iff.1 (ih' u hu) _ (by omega)
      · rfl
    · have e0 : φ z = 0 := by
        have e' := congrArg φ e
        rw [hsq z (h.mem_defectLattice_of_X_smul_eq ha hb e), map_sub, htr a ha b hb,
          sub_self] at e'
        exact (mul_eq_zero.1 e').resolve_left (pow_ne_zero 2 X_ne_zero)
      rw [LinearMap.comp_apply, e0, map_zero]

end Canon.FormalQuantumGroup.IsStandardData

end

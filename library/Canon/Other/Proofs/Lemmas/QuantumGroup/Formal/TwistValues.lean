import Canon.Other.Proofs.Lemmas.Algebra.Adic.DoubleSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistUniqueness

/-!
# The values of the twist forms on the core subalgebra

For standard data both twist forms have exactly one
value on each element of the core subalgebra, and their tensor products one on each element of its
completed tensor powers; these values are linear and continuous.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.existsUnique_isTwistFormValue`: the twist forms.
* `Canon.FormalQuantumGroup.IsStandardData.existsUnique_isTwistTensorValue`: their products.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

namespace IsStandardData

variable (h : IsStandardData D d w)

/-- Both twist forms are the clasp pairings with fixed expansions in the dual family. -/
theorem exists_twistExpansion (ε : ℤˣ) :
    ∃ r x : RootPower D.a d 1, IsRibbonSum D d w r ∧
      (if ε = 1 then x = r else x * r = 1 ∧ r * x = 1) ∧
      ∃ e : PBWIndex w → PowerSeries k,
        HasAdicSum (X : PowerSeries k) (fun J ↦ e J • claspDual D d w h J) x := by
  obtain ⟨r, hr⟩ := exists_isRibbonSum d D w h
  obtain ⟨x, hx, hx'⟩ := hr.exists_inverse
  by_cases hε : ε = 1
  · exact ⟨r, r, hr, by rw [if_pos hε],
      exists_claspExpansion h (mem_coreClosure_iff.1 hr.mem_coreClosure)⟩
  · exact ⟨r, x, hr, by rw [if_neg hε]; exact ⟨hx, hx'⟩,
      exists_claspExpansion h (mem_coreClosure_iff.1 (hr.inverse_mem_coreClosure hx))⟩

/-- Each element of the core subalgebra has exactly one value of each twist form. -/
theorem existsUnique_isTwistFormValue (ε : ℤˣ) {y : RootPower D.a d 1}
    (hy : y ∈ coreTensorPower D d w h 1) : ∃! z, IsTwistFormValue D d w ε y z := by
  obtain ⟨r, x, hr, hx, e, he⟩ := h.exists_twistExpansion ε
  obtain ⟨c, hc, hsum⟩ := hy
  set σ : PBWIndex w ≃ (Fin 1 → PBWIndex w) := (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  have hnull : IsAdicNull (X : PowerSeries k) (c ∘ σ) := fun N ↦
    (hc N).preimage σ.injective.injOn
  obtain ⟨z, hz⟩ := exists_hasAdicSum_series hnull e
  refine ⟨z, ⟨r, x, hr, hx, h, e, c ∘ σ, he, hnull, hsum.comp_equiv σ, ?_⟩,
    fun z' hz' ↦ hz'.unique h.isTopologicalBasis h.isUnit_det
      ⟨r, x, hr, hx, h, e, c ∘ σ, he, hnull, hsum.comp_equiv σ, ?_⟩⟩ <;>
    simpa [mul_comm] using hz

/-- Each element of a completed tensor power of the core subalgebra has exactly one value of the
product of twist forms. -/
theorem existsUnique_isTwistTensorValue {n : ℕ} (ε : Fin n → ℤˣ) {x : RootPower D.a d n}
    (hx : x ∈ coreTensorPower D d w h n) : ∃! z, IsTwistTensorValue D d w ε x z := by
  obtain ⟨c, hc, hsum⟩ := hx
  choose t ht using fun i J ↦ (h.existsUnique_isTwistFormValue (ε i)
    (h.coreTensorBasis_mem_coreTensorPower fun _ : Fin 1 ↦ J)).exists
  obtain ⟨z, hz⟩ := exists_hasAdicSum_series hc fun J ↦ ∏ i, t i (J i)
  have hv : IsTwistTensorValue D d w ε x z :=
    ⟨h, c, t, hc, hsum, ht, by simpa using hz⟩
  exact ⟨z, hv, fun z' hz' ↦ hz'.unique h.isTopologicalBasis h.isUnit_det hv⟩

end IsStandardData

omit [CharZero k] in
/-- A value of a product of twist forms is defined on the completed tensor power only. -/
theorem IsTwistTensorValue.mem {n : ℕ} {ε : Fin n → ℤˣ} {x : RootPower D.a d n} {z : PowerSeries k}
    (hz : IsTwistTensorValue D d w ε x z) (h : IsStandardData D d w) :
    x ∈ coreTensorPower D d w h n := by
  obtain ⟨_, c, _, hc, hsum, -, -⟩ := hz
  exact ⟨c, hc, hsum⟩

/-- The products of twist forms are additive. -/
theorem IsTwistTensorValue.add {n : ℕ} {ε : Fin n → ℤˣ} {x y : RootPower D.a d n}
    {z z' : PowerSeries k} (hx : IsTwistTensorValue D d w ε x z)
    (hy : IsTwistTensorValue D d w ε y z') : IsTwistTensorValue D d w ε (x + y) (z + z') := by
  obtain ⟨h, c, t, hc, hsum, ht, hz⟩ := hx
  obtain ⟨_, c', t', hc', hsum', ht', hz'⟩ := hy
  obtain rfl : t = t' := funext fun l ↦ funext fun J ↦
    (ht l J).unique h.isTopologicalBasis h.isUnit_det (ht' l J)
  exact ⟨h, c + c', t, hc.add hc', by simpa [Pi.add_def, add_smul] using hsum.add hsum', ht,
    by simpa [Pi.add_def, add_mul] using hz.add hz'⟩

omit [CharZero k] in
/-- The products of twist forms are homogeneous. -/
theorem IsTwistTensorValue.smul {n : ℕ} {ε : Fin n → ℤˣ} {x : RootPower D.a d n}
    {z : PowerSeries k} (hx : IsTwistTensorValue D d w ε x z) (a : PowerSeries k) :
    IsTwistTensorValue D d w ε (a • x) (a * z) := by
  obtain ⟨h, c, t, hc, hsum, ht, hz⟩ := hx
  exact ⟨h, a • c, t, hc.smul a, by simpa [Pi.smul_def, smul_smul] using hsum.smul a, ht,
    by simpa [Pi.smul_def, mul_assoc] using hz.smul a⟩

end Canon.FormalQuantumGroup

end

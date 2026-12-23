import Canon.Other.Proofs.Algebra.CompletedRMatrix
import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication

/-!
# Universal R-matrices of the quantum group as congruences

The axioms of `IsUniversalRMatrixFor`, equations in the completed tensor powers, are congruences
of series modulo the relations; it is enough to ask the exchange on the symbols, and the hexagons
on one series representing the R-matrix.

## Main results

* `Canon.FormalQuantumGroup.isUniversalRMatrixFor_iff`: the axioms as congruences.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {Δ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k)}
  {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
  {Δ' : FormalQuantumGroup a d →ₐ[PowerSeries k] TensorPower a d 2}

/-- A comultiplication which respects the relations respects their closed ideal. -/
theorem extend_mem_relationIdeal (hΔ : ∀ r, Rel d a r → HAdic.extend Δ r ∈ relationIdeal d a 2)
    {u : PowerSeries (Free I k)} (hu : u ∈ definingIdeal a d) :
    HAdic.extend Δ u ∈ relationIdeal d a 2 :=
  HAdic.map_mem_closedSpan (HAdic.extend Δ).toRingHom (HAdic.extend_X _)
    (fun _ hr ↦ hΔ _ hr) hu

/-- An algebra map over `k[[ℏ]]` on `U_ℏ` is given by a comultiplication exactly when this
respects the relations. -/
theorem exists_comul_iff :
    (∃ Δ' : FormalQuantumGroup a d →ₐ[PowerSeries k] TensorPower a d 2,
        ∀ u, Δ' (mk a d u) = tensorMk a d (HAdic.extend Δ u)) ↔
      ∀ r, Rel d a r → HAdic.extend Δ r ∈ relationIdeal d a 2 := by
  refine ⟨fun ⟨Δ', h⟩ r hr ↦ ?_, fun h ↦ ?_⟩
  · have h0 : mk a d r = 0 := by
      rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
      exact HAdic.subset_closedSpan _ hr
    have := h r
    rw [h0, map_zero, ← map_zero (tensorMk (n := 2) a d)] at this
    simpa using tensorMk_eq_tensorMk_iff.1 this.symm
  · let g : FormalQuantumGroup a d →ₐ[k] TensorPower a d 2 :=
      (definingIdeal a d).ringCon.liftₐ ((tensorMk a d).comp (HAdic.extend Δ)) fun x y hxy ↦
        tensorMk_eq_tensorMk_iff.2 (by
          simp only [RingHom.coe_coe]
          rw [← map_sub]
          exact extend_mem_relationIdeal h ((TwoSidedIdeal.rel_iff _ _ _).1 hxy))
    refine ⟨{ g.toRingHom with commutes' := fun r ↦ ?_ }, fun u ↦ rfl⟩
    exact congrArg (tensorMk a d) (HAdic.extend_scalarSeries Δ r)

/-- The axioms of a universal R-matrix, at the class of a series `R`, as congruences on `R`, the
exchange on the symbols. -/
theorem isUniversalRMatrixFor_iff :
    (∃ Δ', IsUniversalRMatrixFor a d Δ (tensorMk a d R) Δ') ↔
      (∀ r, Rel d a r → HAdic.extend Δ r ∈ relationIdeal d a 2) ∧
        HAdic.IsUniversalRMatrix (relationIdeal d a) Δ R := by
  constructor
  · rintro ⟨Δ', h⟩
    obtain ⟨v, hv⟩ := h.isUnit
    obtain ⟨R', hR'⟩ := tensorMk_surjective (v⁻¹).val
    refine ⟨exists_comul_iff.1 ⟨Δ', h.comul_mk⟩, ⟨R', ?_, ?_⟩, fun x ↦ ?_, ?_, ?_⟩
    · rw [← tensorMk_eq_tensorMk_iff, map_mul, map_one, hR', ← hv, Units.mul_inv]
    · rw [← tensorMk_eq_tensorMk_iff, map_mul, map_one, hR', ← hv, Units.inv_mul]
    · have := h.flip_comul_mul (PowerSeries.C x)
      rw [HAdic.extend_apply_C] at this
      rw [← tensorMk_eq_tensorMk_iff, map_mul, map_mul, this]
    · rw [← tensorMk_eq_tensorMk_iff, map_mul, h.comul_first R rfl]
    · rw [← tensorMk_eq_tensorMk_iff, map_mul, h.comul_second R rfl]
  · rintro ⟨hΔ, ⟨R', h₁, h₂⟩, hflip, hfirst, hsecond⟩
    obtain ⟨Δ', hΔ'⟩ := exists_comul_iff.2 hΔ
    have hleg : ∀ r, tensorMk a d r = tensorMk a d R → ∀ σ : Fin 2 ↪ Fin 3,
        tensorMk a d (mapAlgHom (placeLegs σ) r) = tensorMk a d (mapAlgHom (placeLegs σ) R) :=
      fun r e σ ↦ by
        rw [tensorMk_eq_tensorMk_iff, ← map_sub]
        exact mapAlgHom_placeLegs_mem σ (tensorMk_eq_tensorMk_iff.1 e)
    refine ⟨Δ', hΔ', ?_, fun u ↦ ?_, fun r e ↦ ?_, fun r e ↦ ?_⟩
    · rw [← tensorMk_eq_tensorMk_iff, map_mul, map_one] at h₁ h₂
      exact ⟨⟨_, tensorMk a d R', h₁, h₂⟩, rfl⟩
    · rw [← map_mul, ← map_mul, tensorMk_eq_tensorMk_iff,
        show HAdic.flip (HAdic.extend Δ u) = HAdic.extend (HAdic.flip.comp Δ) u from
          (HAdic.extend_map_left _ Δ u).symm]
      exact HAdic.extend_mul_sub_mul_extend_mem_closedSpan
        (F := HAdic.flip.comp Δ) (G := Δ) (fun x ↦ hflip x) u
    · have h : tensorMk a d (HAdic.extend (comulFirst Δ) r) =
          tensorMk a d (HAdic.extend (comulFirst Δ) R) := by
        rw [tensorMk_eq_tensorMk_iff, ← map_sub]
        exact (extend_oneLeg_comul_mem hΔ (tensorMk_eq_tensorMk_iff.1 e)).1
      rw [h, HAdic.leg13, HAdic.leg23, hleg r e, hleg r e, ← map_mul, tensorMk_eq_tensorMk_iff]
      exact hfirst
    · have h : tensorMk a d (HAdic.extend (comulSecond Δ) r) =
          tensorMk a d (HAdic.extend (comulSecond Δ) R) := by
        rw [tensorMk_eq_tensorMk_iff, ← map_sub]
        exact (extend_oneLeg_comul_mem hΔ (tensorMk_eq_tensorMk_iff.1 e)).2
      rw [h, HAdic.leg12, HAdic.leg13, hleg r e, hleg r e, ← map_mul, tensorMk_eq_tensorMk_iff]
      exact hsecond

/-- The comultiplication respects the relations. -/
theorem IsUniversalRMatrixFor.comul_rel {R : TensorPower a d 2}
    (h : IsUniversalRMatrixFor a d Δ R Δ') {r} (hr : Rel d a r) :
    HAdic.extend Δ r ∈ relationIdeal d a 2 :=
  exists_comul_iff.1 ⟨Δ', h.comul_mk⟩ r hr

/-- The axioms modulo the relations. -/
theorem IsUniversalRMatrixFor.isUniversalRMatrix
    (h : IsUniversalRMatrixFor a d Δ (tensorMk a d R) Δ') :
    HAdic.IsUniversalRMatrix (relationIdeal d a) Δ R :=
  (isUniversalRMatrixFor_iff.1 ⟨Δ', h⟩).2

end Canon.FormalQuantumGroup

end

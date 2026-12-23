import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.IntegralColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.CentralShift

/-!
# The weights of a colour

The idempotent of a colour has, on each weight space, a trace that is the colour's scalar times a
natural number: one at the highest weight and zero away from the weights below it. So the trace of
a diagonal operator times the idempotent is a Laurent polynomial with a known top term.

## Main statements

* `Canon.RepQFd.IsColour.exists_weight_traces`
* `Canon.RepQFd.isDominant_weight`: highest weights are dominant.
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X} {d : ℕ}
  {V : RepQFd R d} {e : V ⟶ V} {r : ℤ[T;T⁻¹]} {μ : X} {w₀ : V.obj.space}

/-- Highest weights are dominant. -/
theorem isDominant_weight (hd : 0 < d) {V : RepQFd R d} (h : (extension V).HighestVector) :
    R.IsDominant h.weight := fun i => by
  let := (extension V).toWeightLattice.toModule (extension_parameter_pow_ne_one hd)
  have := (extension V).toWeightLattice.isScalarTower (extension_parameter_pow_ne_one hd)
  have : FiniteDimensional (FractionRing ℤ[T;T⁻¹]) (extension V).toWeightLattice.space :=
    (extension V).finite
  exact QuantumGroup.isDominant_of_singular (extension_parameter_pow_ne_one hd)
    (h.isHighestWeightVector _) i

/-- The trace of a projection of a finite-dimensional space is the dimension of its image. -/
theorem trace_of_isProj {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {p : Submodule K M} {f : Module.End K M}
    (h : LinearMap.IsProj p f) : LinearMap.trace K M f = Module.finrank K p :=
  h.trace

namespace IsColour

variable (hc : IsColour V e r μ w₀)

include hc in
/-- The weights of a colour lie below its highest weight. -/
theorem weightProj_apply_eq_zero {ν : X}
    (h : ∀ η : I →₀ ℤ, 0 ≤ η → ν ≠ μ - R.rootHom η) (x : V.obj.space) :
    V.obj.weightProj ν (e.hom.toLinearMap x) = 0 := by
  let U : Submodule ℤ[T;T⁻¹] V.obj.space :=
    ⨅ l ∈ {l : X | ∀ η : I →₀ ℤ, 0 ≤ η → l ≠ μ - R.rootHom η}, LinearMap.ker (V.obj.weightProj l)
  have hU : ∀ v, v ∈ U ↔ ∀ l, (∀ η : I →₀ ℤ, 0 ≤ η → l ≠ μ - R.rootHom η) →
      V.obj.weightProj l v = 0 := fun v => by simp [U]
  refine (hU _).1 (hc.generated U ((hU _).2 fun l hl => V.obj.weightProj_ne
    (fun e => hl 0 le_rfl (by rw [map_zero, sub_zero, e])) hc.mem) (fun i v hv =>
      (hU _).2 fun l hl =>
      ?_) (fun c v hc0 hv => (hU _).2 fun l hl => ?_) (LinearMap.mem_range_self _ x)) ν h
  · have e₁ := LinearMap.congr_fun (V.obj.weightProj_mul_F i (l + R.root i)) v
    simp only [Module.End.mul_apply, add_sub_cancel_right] at e₁
    rw [e₁, (hU v).1 hv _ fun η hη e => ?_, map_zero]
    refine hl (η + Finsupp.single i 1) (add_nonneg hη (Finsupp.single_nonneg.2 zero_le_one)) ?_
    rw [map_add, RootDatum.rootHom_single, one_smul, ← sub_sub, ← e, add_sub_cancel_right]
  · have := (hU _).1 hv l hl
    rw [map_smul, smul_eq_zero] at this
    exact this.resolve_left hc0

include hc in
/-- The traces of a colour on the weight spaces. -/
theorem exists_weight_traces : ∃ n : X → ℕ, n μ = 1 ∧
    (∀ ν, n ν ≠ 0 → ∃ η : I →₀ ℤ, 0 ≤ η ∧ ν = μ - R.rootHom η) ∧
    ∀ ν, LinearMap.trace ℤ[T;T⁻¹] V.obj.space (V.obj.weightProj ν * e.hom.toLinearMap) =
      r * (n ν : ℤ[T;T⁻¹]) := by
  classical
  let φ : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] := algebraMap _ _
  have hφ : φ r ≠ 0 := by simpa [φ] using hc.scalar_ne_zero
  set A : X → Module.End (FractionRing ℤ[T;T⁻¹]) (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] V.obj.space) :=
    fun ν => (φ r)⁻¹ • (V.obj.weightProj ν * e.hom.toLinearMap).baseChange (FractionRing ℤ[T;T⁻¹])
    with hA
  have hsq : e.hom.toLinearMap * e.hom.toLinearMap = r • e.hom.toLinearMap :=
    congrArg (fun f : V ⟶ V => f.hom.toLinearMap) hc.comp_self
  have hcomm : ∀ ν, e.hom.toLinearMap * V.obj.weightProj ν =
      V.obj.weightProj ν * e.hom.toLinearMap := fun ν => V.obj.ext_weight fun l v hv => by
    rcases eq_or_ne l ν with rfl | hl
    · simp [V.obj.weightProj_self hv, V.obj.weightProj_self (e.hom.map_mem l v hv)]
    · simp [V.obj.weightProj_ne hl hv, V.obj.weightProj_ne hl (e.hom.map_mem l v hv)]
  have hproj : ∀ ν, LinearMap.IsProj (LinearMap.range (A ν)) (A ν) := fun ν => by
    refine ⟨fun x => LinearMap.mem_range_self _ x, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h₁ : (V.obj.weightProj ν * e.hom.toLinearMap) * (V.obj.weightProj ν * e.hom.toLinearMap) =
        r • (V.obj.weightProj ν * e.hom.toLinearMap) := by
      rw [mul_assoc, ← mul_assoc e.hom.toLinearMap, hcomm, mul_assoc (V.obj.weightProj ν) _
        e.hom.toLinearMap, hsq, mul_smul_comm, mul_smul_comm, ← mul_assoc]
      congr 2
      exact LinearMap.ext fun v => V.obj.weightProj_self (V.obj.weightProj_mem ν v)
    have h₂ := LinearMap.congr_fun (congrArg
      (LinearMap.baseChange (FractionRing ℤ[T;T⁻¹])) h₁) x
    rw [LinearMap.baseChange_mul, LinearMap.baseChange_smul, Module.End.mul_apply,
      LinearMap.smul_apply, ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) r] at h₂
    simp only [hA, LinearMap.smul_apply, map_smul, h₂, smul_smul]
    change ((φ r)⁻¹ * ((φ r)⁻¹ * φ r)) • _ = _
    rw [inv_mul_cancel₀ hφ, mul_one]
  have htr : ∀ ν, φ (LinearMap.trace ℤ[T;T⁻¹] V.obj.space
      (V.obj.weightProj ν * e.hom.toLinearMap)) =
      φ r * (Module.finrank (FractionRing ℤ[T;T⁻¹]) (LinearMap.range (A ν)) : ℕ) := fun ν => by
    have h := trace_of_isProj (hproj ν)
    rw [map_smul, LinearMap.trace_baseChange, smul_eq_mul] at h
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hφ, one_mul]
  refine ⟨fun ν => Module.finrank (FractionRing ℤ[T;T⁻¹]) (LinearMap.range (A ν)), ?_, ?_,
    fun ν => IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (by
      refine (htr ν).trans ?_
      simp [φ])⟩
  · -- the range at the highest weight is the line of the vector
    have h0 : (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] w₀ ≠ 0 := fun h =>
      hc.ne_zero (tmul_one_injective (K := FractionRing ℤ[T;T⁻¹])
        (h.trans (TensorProduct.tmul_zero _ _).symm))
    have hrange : LinearMap.range (A μ) =
        Submodule.span (FractionRing ℤ[T;T⁻¹]) {(1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] w₀} := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1 ⊗ₜ w₀, ?_⟩)
      · rintro _ ⟨x, rfl⟩
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
        | tmul a v =>
          obtain ⟨s, t, hs, hst⟩ := hc.line _ (V.obj.weightProj_mem μ v)
          rw [LinearMap.smul_apply, LinearMap.baseChange_tmul]
          refine Submodule.smul_mem _ _ ?_
          rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
          refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨(φ s)⁻¹ * φ t, ?_⟩)
          have hsφ : φ s ≠ 0 := by simpa [φ] using hs
          rw [mul_smul, algebraMap_smul, ← TensorProduct.tmul_smul, ← hst, TensorProduct.tmul_smul,
            ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) s, smul_smul, inv_mul_cancel₀ hsφ, one_smul,
            ← Module.End.mul_apply e.hom.toLinearMap, hcomm]
      · rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, Module.End.mul_apply, hc.apply_vec,
          map_smul, V.obj.weightProj_self hc.mem, TensorProduct.tmul_smul,
          ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) r, smul_smul, inv_mul_cancel₀ hφ, one_smul]
    change Module.finrank _ (LinearMap.range (A μ)) = 1
    rw [hrange]
    exact finrank_span_singleton h0
  · intro ν hν
    by_contra! hη
    refine hν ?_
    have hz : A ν = 0 := by
      rw [hA]
      simp only
      rw [show V.obj.weightProj ν * e.hom.toLinearMap = 0 from
        LinearMap.ext fun x => hc.weightProj_apply_eq_zero hη x, LinearMap.baseChange_zero,
        smul_zero]
    change Module.finrank _ (LinearMap.range (A ν)) = 0
    rw [hz, LinearMap.range_zero, finrank_bot]

end IsColour

end Canon.RepQFd

end

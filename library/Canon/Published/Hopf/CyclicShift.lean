import Canon.Agreement.Hopf.FirstFormula
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.IndicatorCyclic

/-!
# The cyclic shift on the invariants of a tensor power

Let `A` be an involutory Hopf algebra, for instance a semisimple Hopf algebra over an algebraically
closed field of characteristic zero, and let `V` be a representation of `A`.  The shift
`v₁ ⊗ v₂ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁` of the tensor power `V^{⊗m}` need not commute with the action
of `A`, but it maps the invariants of `V^{⊗m}` to themselves.  For a semisimple Hopf algebra over an
algebraically closed field of characteristic zero, its trace on the invariants is the `m`-th
Frobenius–Schur indicator of `V`.

## Main definitions

* `Published.Hopf.cyclicShiftOnInvariants`: the shift of the invariants of `V^{⊗m}`.

## Main results

* `Published.Hopf.comm_mem_invariants`: the flip maps the invariants of `V ⊗ W` to those of `W ⊗ V`.
* `Published.Hopf.cyclicShift_mem_invariants`: the shift maps the invariants of `V^{⊗m}` to
  themselves.
-/

namespace Published.Hopf

open Coalgebra HopfAlgebra RefAgreement.Hopf WithConv
open scoped TensorProduct

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- On an invariant of `V ⊗ W`, an element `a` acts in the second factor as its antipode does in
the first. -/
theorem extTensorRep_one_tmul_of_mem_invariants {ρ : A →ₐ[R] Module.End R V}
    {σ : A →ₐ[R] Module.End R W} {z : V ⊗[R] W} (hz : z ∈ invariants (Hopf.tensorRep ρ σ)) (a : A) :
    Hopf.extTensorRep ρ σ (1 ⊗ₜ[R] a) z = Hopf.extTensorRep ρ σ (antipode R a ⊗ₜ[R] 1) z := by
  set i₁ : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  set i₂ : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  have h1 : toConv (comul : A →ₗ[R] A ⊗[R] A) = toConv i₁.toLinearMap * toConv i₂.toLinearMap := by
    ext c
    rw [(ℛ R c).convMul_apply]
    simp [i₁, i₂, (ℛ R c).eq]
  have h2 : toConv (i₁.toLinearMap ∘ₗ antipode R) * toConv (comul : A →ₗ[R] A ⊗[R] A) =
      toConv i₂.toLinearMap := by
    rw [h1, ← mul_assoc, Hopf.toConv_comp_antipode_mul, one_mul]
  have h3 : ∑ i ∈ (ℛ R a).index, (antipode R ((ℛ R a).left i) ⊗ₜ[R] (1 : A)) *
      comul ((ℛ R a).right i) = 1 ⊗ₜ[R] a := by
    have h := congrArg (fun f => f.ofConv a) h2
    simp only at h
    rw [(ℛ R a).convMul_apply] at h
    simpa [i₁, i₂] using h
  have h4 : ∑ i ∈ (ℛ R a).index, counit (R := R) ((ℛ R a).right i) • antipode R ((ℛ R a).left i) =
      antipode R a := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using congr(TensorProduct.rid R A
      $(sum_map_tmul_counit_eq (R := R) (antipode R) a (repr := ℛ R a)))
  rw [← h3, ← h4, map_sum, LinearMap.sum_apply, TensorProduct.sum_tmul, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Module.End.mul_apply, ← Hopf.tensorRep_eq_extTensorRep, hz, map_smul,
    ← LinearMap.smul_apply, ← map_smul, TensorProduct.smul_tmul']

/-- For an involutory Hopf algebra, the flip maps the invariants of `V ⊗ W` to those of `W ⊗ V`. -/
theorem comm_mem_invariants (hA : Hopf.IsInvolutory R A) {ρ : A →ₐ[R] Module.End R V}
    {σ : A →ₐ[R] Module.End R W} {z : V ⊗[R] W} (hz : z ∈ invariants (Hopf.tensorRep ρ σ)) :
    TensorProduct.comm R V W z ∈ invariants (Hopf.tensorRep σ ρ) := fun a => by
  have h1 : ∀ (b c : A) (y : V ⊗[R] W), TensorProduct.map (σ b) (ρ c) (TensorProduct.comm R V W y) =
      TensorProduct.comm R V W (Hopf.extTensorRep ρ σ ((c ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b)) y) :=
    fun b c y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v w => simp
  have h2 : ∑ i ∈ (ℛ R a).index, (ℛ R a).right i * antipode R ((ℛ R a).left i) =
      counit (R := R) a • (1 : A) := by
    have h := congrArg (antipode R) (sum_mul_antipode_eq_smul (R := R) (ℛ R a))
    simpa [map_sum, antipode_mul_antidistrib, hA _, antipode_one] using h
  rw [Hopf.tensorRep_eq_sum, LinearMap.sum_apply]
  simp only [h1, map_mul, Module.End.mul_apply, extTensorRep_one_tmul_of_mem_invariants hz]
  simp only [← Module.End.mul_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← map_sum, ← LinearMap.sum_apply, ← TensorProduct.sum_tmul, h2]
  simp [← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def]

/-- For an involutory Hopf algebra, the shift `v₁ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁` maps the invariants
of `V^{⊗m}` to themselves. -/
theorem cyclicShift_mem_invariants (hA : Hopf.IsInvolutory R A) (ρ : A →ₐ[R] Module.End R V) :
    ∀ (m : ℕ), ∀ x ∈ invariants (Hopf.tensorPowerRep ρ m),
      cyclicShift R V m x ∈ invariants (Hopf.tensorPowerRep ρ m)
  | 0, x, hx => by
    have h : cyclicShift R V 0 = LinearMap.id := by
      ext f
      simp [cyclicShift]
    rwa [h]
  | n + 1, x, hx => by
    obtain ⟨z, rfl⟩ := (Hopf.firstFactorEquiv R V n).surjective x
    have hz : z ∈ invariants (Hopf.tensorRep ρ (Hopf.tensorPowerRep ρ n)) := fun a =>
      (Hopf.firstFactorEquiv R V n).injective <| by
        rw [map_smul, ← hx a]
        exact (Hopf.isRepHom_firstFactorEquiv ρ n).apply a z
    have e : cyclicShift R V (n + 1) (Hopf.firstFactorEquiv R V n z) =
        Hopf.lastFactorEquiv R V n (TensorProduct.comm R V _ z) :=
      (Hopf.cyclicShift R V (n + 1)).apply_symm_apply _
    intro a
    rw [e, ← map_smul, ← comm_mem_invariants hA hz a]
    exact ((Hopf.isRepHom_lastFactorEquiv ρ n).apply a _).symm

/-- The *cyclic shift* `α` on the invariants of the tensor power `V^{⊗m}` of a representation of an
involutory Hopf algebra: the restriction to them of the map
`v₁ ⊗ v₂ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁`.

See more: ksz-higher-frobenius-schur-indicators p.12
Convention: any representation of any involutory Hopf algebra over a commutative semiring (source: semisimple over an algebraically closed field of characteristic zero, which makes it involutory); for `m = 0` it is the identity. -/
noncomputable def cyclicShiftOnInvariants (hA : Hopf.IsInvolutory R A)
    (ρ : A →ₐ[R] Module.End R V) (m : ℕ) :
    Module.End R (invariants (Hopf.tensorPowerRep ρ m)) :=
  (cyclicShift R V m).restrict (cyclicShift_mem_invariants hA ρ m)

end Published.Hopf

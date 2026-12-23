import Canon.RingTheory.ZPlusRing.Grading
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

noncomputable section

namespace ZPlusRingGradingRegime

/-- A map `deg : ι → G` is the degree map of a grading exactly when, for all `i, j`, the product
`bᵢ bⱼ` is a `ℤ₊`-combination of the basis elements of degree `deg i * deg j`: it lies in their
`ℤ`-span and all its coefficients are non-negative. -/
theorem exists_grading_iff {ι A : Type*} [Ring A] {G : Type*} [Group G] (R : BasedRing ι A)
    (deg : ι → G) :
    (∃ gr : R.Grading G, gr.deg = deg) ↔
      ∀ i j, R.basis i * R.basis j ∈ Submodule.span ℤ (R.basis '' {k | deg k = deg i * deg j}) ∧
        ∀ k, 0 ≤ R.basis.repr (R.basis i * R.basis j) k := by
  constructor
  · rintro ⟨gr, rfl⟩ i j
    refine ⟨(Module.Basis.mem_span_image R.basis).2 fun k hk => ?_, R.isZPlusBasis i j⟩
    exact gr.deg_mul i j k (Finsupp.mem_support_iff.1 hk)
  · intro h
    refine ⟨⟨deg, fun i j k hk => ?_⟩, rfl⟩
    exact (Module.Basis.mem_span_image R.basis).1 (h i j).1 (Finsupp.mem_support_iff.2 hk)

/-- The definitions below have an inhabitant: `ℤ^{Fin 2}` with the standard basis `e₀, e₁` and the
identity involution is a based ring. -/
theorem pi_basedRing_exists :
    ∃ R : BasedRing (Fin 2) (Fin 2 → ℤ), (∀ i, R.basis i = Pi.single i 1) ∧ ∀ i, R.dual i = i := by
  classical
  let Z : ZPlusRing (Fin 2) (Fin 2 → ℤ) :=
    { basis := Pi.basisFun ℤ (Fin 2)
      isZPlusBasis := fun i j k => by
        rw [Pi.basisFun_repr, Pi.basisFun_apply, Pi.basisFun_apply]
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
      repr_one_nonneg := fun i => by rw [Pi.basisFun_repr]; exact zero_le_one }
  have hb : ∀ i, Z.basis i = Pi.single i 1 := Pi.basisFun_apply ℤ (Fin 2)
  have hmul : ∀ i, Z.basis i * Z.basis i = Z.basis i := fun i => by
    rw [hb, ← Pi.single_mul, mul_one]
  have hne : ∀ i j, i ≠ j → Z.basis i * Z.basis j = 0 := fun i j h => by
    rw [hb, hb]
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl h | simp
  have htau : ∀ i, Z.tau (Z.basis i) = 1 := fun i => by
    rw [ZPlusRing.tau, Module.Basis.constr_basis, Set.indicator_of_mem, Pi.one_apply]
    show (Pi.basisFun ℤ (Fin 2)).repr 1 i ≠ 0
    rw [Pi.basisFun_repr]
    exact one_ne_zero
  have hid : Z.dualMap id = LinearMap.id := Z.basis.ext fun i => by
    rw [ZPlusRing.dualMap, Module.Basis.constr_basis]
    rfl
  refine ⟨{ toZPlusRing := Z
            dual := id
            dual_involutive := fun _ => rfl
            dualMap_mul := fun a b => by rw [hid]; exact mul_comm a b
            tau_mul_dual := fun i => by
              show Z.tau (Z.basis i * Z.basis i) = 1
              rw [hmul, htau]
            tau_mul_of_ne := fun i j h => by
              show Z.tau (Z.basis i * Z.basis j) = 0
              rw [hne i j h, map_zero] }, hb, fun _ => rfl⟩

/-- The diagonal based ring `ℤ^{Fin 2}` with the standard basis is not unital: `1 = e₀ + e₁` is
not a basis element. -/
theorem pi_not_isUnital (R : BasedRing (Fin 2) (Fin 2 → ℤ))
    (hb : ∀ i, R.basis i = Pi.single i 1) : ¬ R.IsUnital := by
  rintro ⟨i, hi⟩
  rw [hb] at hi
  have h0 := congrFun hi 0
  have h1 := congrFun hi 1
  fin_cases i <;> simp at h0 h1

/-- Off the unital regime: the non-unital diagonal ring `ℤ^{Fin 2}` (standard basis) has a
grading by every group, and every grading of it is trivial, because `eᵢ eᵢ = eᵢ`. -/
theorem pi_grading_trivial {G : Type*} [Group G] (R : BasedRing (Fin 2) (Fin 2 → ℤ))
    (hb : ∀ i, R.basis i = Pi.single i 1) :
    (∃ gr : R.Grading G, ∀ i, gr.deg i = 1) ∧ ∀ gr : R.Grading G, ∀ i, gr.deg i = 1 := by
  classical
  have hmul : ∀ i, R.basis i * R.basis i = R.basis i := fun i => by
    rw [hb, ← Pi.single_mul, mul_one]
  refine ⟨⟨⟨fun _ => 1, fun _ _ _ _ => (mul_one (1 : G)).symm⟩, fun _ => rfl⟩, fun gr i => ?_⟩
  have h := gr.deg_mul i i i (by
    rw [hmul, Module.Basis.repr_self, Finsupp.single_eq_same]; exact one_ne_zero)
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

end ZPlusRingGradingRegime

end

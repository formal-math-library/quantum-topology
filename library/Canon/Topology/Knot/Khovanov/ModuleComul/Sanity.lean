/-
Tests for the comultiplication map of a module over `A = R[X]/(X²)`: its values on `A` itself,
where it is the comultiplication of the Frobenius algebra, the counit and coassociativity laws
of a comodule, its degree, and the case `R = ℤ[c]` of the source.
-/
import Canon.Topology.Knot.Khovanov.ModuleComul
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Polynomial.Basic

namespace Khovanov.ModuleComulSanity

open DualNumber
open scoped TensorProduct

variable {R : Type*} [CommRing R] (c : R)

/-! ### The formula -/

/-- The value of the map: `Δ_M t = X ⊗ t + 1 ⊗ X t + c X ⊗ X t`. -/
theorem moduleComul_apply (M : Type*) [AddCommGroup M] [Module R M] [Module (DualNumber R) M]
    [IsScalarTower R (DualNumber R) M] (t : M) :
    moduleComul c M t =
      (eps : DualNumber R) ⊗ₜ[R] t + (1 : DualNumber R) ⊗ₜ[R] ((eps : DualNumber R) • t) +
        (c • (eps : DualNumber R)) ⊗ₜ[R] ((eps : DualNumber R) • t) :=
  rfl

/-- If `X` kills `t`, then `Δ_M t = X ⊗ t`. -/
theorem moduleComul_of_eps_smul_eq_zero (M : Type*) [AddCommGroup M] [Module R M]
    [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M] (t : M)
    (h : (eps : DualNumber R) • t = 0) :
    moduleComul c M t = (eps : DualNumber R) ⊗ₜ[R] t := by
  rw [moduleComul_apply, h, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero, add_zero]

/-- The map of a module of the form `X • M` is `t ↦ X ⊗ t`: here `Δ_M (X t) = X ⊗ X t`. -/
theorem moduleComul_eps_smul (M : Type*) [AddCommGroup M] [Module R M] [Module (DualNumber R) M]
    [IsScalarTower R (DualNumber R) M] (t : M) :
    moduleComul c M ((eps : DualNumber R) • t) =
      (eps : DualNumber R) ⊗ₜ[R] ((eps : DualNumber R) • t) :=
  moduleComul_of_eps_smul_eq_zero c M _ (by rw [smul_smul, eps_mul_eps, zero_smul])

/-! ### The module `A` itself: the comultiplication of the Frobenius algebra -/

/-- `Δ 1 = X ⊗ 1 + 1 ⊗ X + c X ⊗ X`. -/
theorem moduleComul_self_one :
    moduleComul c (DualNumber R) 1 =
      (eps : DualNumber R) ⊗ₜ[R] (1 : DualNumber R) + (1 : DualNumber R) ⊗ₜ[R] eps +
        (c • (eps : DualNumber R)) ⊗ₜ[R] eps := by
  rw [moduleComul_apply, smul_eq_mul, mul_one]

/-- `Δ X = X ⊗ X`. -/
theorem moduleComul_self_eps :
    moduleComul c (DualNumber R) eps = (eps : DualNumber R) ⊗ₜ[R] (eps : DualNumber R) :=
  moduleComul_of_eps_smul_eq_zero c _ _ (by rw [smul_eq_mul, eps_mul_eps])

/-- The map is linear over `A` acting on the second factor: `Δ_M (a t) = (1 ⊗ a) Δ_M t`. -/
theorem moduleComul_smul (M : Type*) [AddCommGroup M] [Module R M] [Module (DualNumber R) M]
    [IsScalarTower R (DualNumber R) M] (a : DualNumber R) (t : M) :
    moduleComul c M (a • t) =
      (DistribSMul.toLinearMap R M a).lTensor (DualNumber R) (moduleComul c M t) := by
  simp only [moduleComul_apply, map_add, LinearMap.lTensor_tmul, DistribSMul.toLinearMap_apply,
    smul_comm a (eps : DualNumber R) t]

/-- On `A` the map is the comultiplication of the Frobenius algebra:
`Δ a = (X ⊗ 1 + 1 ⊗ X + c X ⊗ X) a`, with `a` multiplied into the second factor. -/
theorem moduleComul_self_eq_mul (a : DualNumber R) :
    moduleComul c (DualNumber R) a =
      (LinearMap.mulLeft R a).lTensor (DualNumber R)
        ((eps : DualNumber R) ⊗ₜ[R] (1 : DualNumber R) + (1 : DualNumber R) ⊗ₜ[R] eps +
          (c • (eps : DualNumber R)) ⊗ₜ[R] eps) := by
  simp only [moduleComul_apply, map_add, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
    mul_one, smul_eq_mul, mul_comm a (eps : DualNumber R)]

/-- For `c = 0` this is the comultiplication `Δ 1 = X ⊗ 1 + 1 ⊗ X` of `R[X]/(X²)`. -/
theorem moduleComul_zero_self_one :
    moduleComul (0 : R) (DualNumber R) 1 =
      (eps : DualNumber R) ⊗ₜ[R] (1 : DualNumber R) + (1 : DualNumber R) ⊗ₜ[R] eps := by
  rw [moduleComul_self_one, zero_smul, TensorProduct.zero_tmul, add_zero]

/-! ### The comodule laws -/

/-- The counit of the Frobenius algebra `A` with parameter `c`: `ε 1 = -c` and `ε X = 1`. -/
noncomputable def counit : DualNumber R →ₗ[R] R :=
  TrivSqZeroExt.sndHom R R - c • (TrivSqZeroExt.fstHom R R R).toLinearMap

theorem counit_one : counit c (1 : DualNumber R) = -c := by
  simp [counit]

theorem counit_eps : counit c (eps : DualNumber R) = 1 := by
  simp [counit]

/-- The counit law `(ε ⊗ id) ∘ Δ_M = id`, with `R ⊗ M` read as `M`. -/
theorem counit_rTensor_moduleComul (M : Type*) [AddCommGroup M] [Module R M]
    [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M] (t : M) :
    TensorProduct.lid R M ((counit c).rTensor M (moduleComul c M t)) = t := by
  simp only [moduleComul_apply, map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    map_smul, counit_eps, counit_one, smul_eq_mul, mul_one, one_smul, neg_smul]
  abel

/-- Coassociativity `(Δ ⊗ id) ∘ Δ_M = (id ⊗ Δ_M) ∘ Δ_M`, with `(A ⊗ A) ⊗ M` read as
`A ⊗ (A ⊗ M)`; here `Δ` is the map of the module `A`. -/
theorem moduleComul_coassoc (M : Type*) [AddCommGroup M] [Module R M]
    [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M] (t : M) :
    TensorProduct.assoc R (DualNumber R) (DualNumber R) M
        ((moduleComul c (DualNumber R)).rTensor M (moduleComul c M t)) =
      (moduleComul c M).lTensor (DualNumber R) (moduleComul c M t) := by
  simp only [moduleComul_apply c M t, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    map_smul, moduleComul_self_eps, moduleComul_self_one, moduleComul_eps_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul,
    TensorProduct.smul_tmul']
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

/-! ### Degrees -/

/-- The part of degree `d` of `A ⊗ M` for a family `𝓜` of additive subgroups of `M`, where `1`
has degree `1` and `X` has degree `-1`: generated by the `1 ⊗ m` with `m` of degree `d - 1` and
the `X ⊗ m` with `m` of degree `d + 1`. -/
def tensorDegree {M : Type*} [AddCommGroup M] [Module R M] (𝓜 : ℤ → AddSubgroup M) (d : ℤ) :
    AddSubgroup (DualNumber R ⊗[R] M) :=
  AddSubgroup.closure
    ({x | ∃ m ∈ 𝓜 (d - 1), x = (1 : DualNumber R) ⊗ₜ[R] m} ∪
      {x | ∃ m ∈ 𝓜 (d + 1), x = (eps : DualNumber R) ⊗ₜ[R] m})

/-- The map lowers degrees by `1`: if `X` lowers the degrees of `M` by `2` and `c` raises them
by `2`, then `Δ_M` sends the part of degree `n` of `M` to the part of degree `n - 1` of
`A ⊗ M`. -/
theorem moduleComul_mem_tensorDegree (M : Type*) [AddCommGroup M] [Module R M]
    [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M] (𝓜 : ℤ → AddSubgroup M)
    (hX : ∀ n, ∀ t ∈ 𝓜 n, (eps : DualNumber R) • t ∈ 𝓜 (n - 2))
    (hc : ∀ n, ∀ t ∈ 𝓜 n, c • t ∈ 𝓜 (n + 2)) (n : ℤ) (t : M) (ht : t ∈ 𝓜 n) :
    moduleComul c M t ∈ tensorDegree (R := R) 𝓜 (n - 1) := by
  rw [moduleComul_apply]
  refine add_mem (add_mem ?_ ?_) ?_
  · refine AddSubgroup.subset_closure (Or.inr ⟨t, ?_, rfl⟩)
    rwa [sub_add_cancel]
  · refine AddSubgroup.subset_closure (Or.inl ⟨_, ?_, rfl⟩)
    have h := hX n t ht
    rwa [show n - 1 - 1 = n - 2 by ring]
  · refine AddSubgroup.subset_closure (Or.inr ⟨c • (eps : DualNumber R) • t, ?_, ?_⟩)
    · have h := hc _ _ (hX n t ht)
      rwa [show n - 2 + 2 = n - 1 + 1 by ring] at h
    · rw [TensorProduct.smul_tmul]

/-! ### The source's ground ring `ℤ[c]` -/

/-- Over `ℤ[c]` the term `c X ⊗ X` of `Δ 1` does not vanish: `Δ 1` is not `X ⊗ 1 + 1 ⊗ X`. -/
theorem moduleComul_polynomial_self_one_ne :
    moduleComul (Polynomial.X : Polynomial ℤ) (DualNumber (Polynomial ℤ)) 1 ≠
      (eps : DualNumber (Polynomial ℤ)) ⊗ₜ[Polynomial ℤ] (1 : DualNumber (Polynomial ℤ)) +
        (1 : DualNumber (Polynomial ℤ)) ⊗ₜ[Polynomial ℤ] eps := by
  intro h
  rw [moduleComul_self_one, add_eq_left] at h
  have h2 := congrArg (fun x => TensorProduct.lid (Polynomial ℤ) (Polynomial ℤ)
    ((TrivSqZeroExt.sndHom (Polynomial ℤ) (Polynomial ℤ)).rTensor _
      ((TrivSqZeroExt.sndHom (Polynomial ℤ) (Polynomial ℤ)).lTensor _ x))) h
  simp at h2

end Khovanov.ModuleComulSanity

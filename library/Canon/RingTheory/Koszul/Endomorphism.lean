import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Koszul differentials on exterior powers

For a finite family of endomorphisms `f_1, …, f_d` of an `R`-module `M`, the maps
`⋀^p Rᵈ ⊗ M → ⋀^(p+1) Rᵈ ⊗ M`, `ω ⊗ m ↦ ∑_i (e_i ∧ ω) ⊗ f_i m`, and their composition law for
commuting families. The Koszul complexes of a family indexed by any totally ordered set are
`AddMonoid.End.koszulComplexes`.
-/

noncomputable section

open TensorProduct

universe u

namespace Module.End

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {d : ℕ}

/-- The Koszul differential `⋀^p Rᵈ ⊗ M → ⋀^(p+1) Rᵈ ⊗ M` of a family `f_1, …, f_d` of
endomorphisms of `M`, indexed by `Fin d`: `ω ⊗ m ↦ ∑_i (e_i ∧ ω) ⊗ f_i m`. On the summands
indexed by `S = {i_1 < ⋯ < i_p}` and `T = {j_1 < ⋯ < j_{p+1}} ⊇ S`, its component is
`(-1)^(k-1) f_{j_k}`, where `j_k ∉ S`, and it is zero when `S ⊄ T`. Commutation of the `f_i` is
not assumed here; it is needed only for `d ∘ d = 0`. -/
def koszulDifferential (f : Fin d → Module.End R M) (p : ℕ) :
    ⋀[R]^p (Fin d → R) ⊗[R] M →ₗ[R] ⋀[R]^(p + 1) (Fin d → R) ⊗[R] M :=
  ∑ i, TensorProduct.map
    ((LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single i 1 : Fin d → R))).restrict
      fun x hx => by
        change x ∈ LinearMap.range (ExteriorAlgebra.ι R : (Fin d → R) →ₗ[R] _) ^ p at hx
        change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : (Fin d → R) →ₗ[R] _) ^ (p + 1)
        rw [pow_succ']
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx)
    (f i)

/-- For pairwise commuting endomorphisms, consecutive Koszul differentials compose to zero: the
terms `(e_i ∧ e_j ∧ ω) ⊗ f_i f_j m` cancel against their transposes. Hence the modules
`⋀^p Rᵈ ⊗ M` with these differentials form a cochain complex. It is the cohomological complex of
`AddMonoid.End.koszulComplexes` on the index set `{1 < ⋯ < d}`, in the coordinates of the ordered
wedges `e_S`. -/
theorem koszulDifferential_comp_koszulDifferential (f : Fin d → Module.End R M)
    (hf : ∀ i j, Commute (f i) (f j)) (p : ℕ) :
    koszulDifferential f (p + 1) ∘ₗ koszulDifferential f p = 0 := by
  refine TensorProduct.ext' fun ω m => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDifferential, LinearMap.sum_apply,
    TensorProduct.map_tmul, map_sum]
  have tz : ∀ {n : ℕ} {x : ⋀[R]^n (Fin d → R)} (y : M), x = 0 → x ⊗ₜ[R] y = 0 :=
    fun y hx => by rw [hx, TensorProduct.zero_tmul]
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution Prod.swap (fun ij => ?_) (fun ij h hij => h ?_)
    (fun _ => Finset.mem_univ _) Prod.swap_swap
  · obtain ⟨a, b⟩ := ij
    have hc : ∀ x y, f y (f x m) = f x (f y m) := fun x y => by
      simpa only [Module.End.mul_apply] using LinearMap.congr_fun (hf y x).eq m
    simp only [Prod.swap_prod_mk, hc, ← TensorProduct.add_tmul]
    apply tz
    apply Subtype.ext
    simp only [Submodule.coe_add, LinearMap.restrict_apply, LinearMap.mulLeft_apply,
      Submodule.coe_zero]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
  · obtain ⟨a, b⟩ := ij
    obtain rfl : b = a := congrArg Prod.fst hij
    dsimp only
    apply tz
    apply Subtype.ext
    simp only [LinearMap.restrict_apply, LinearMap.mulLeft_apply, Submodule.coe_zero]
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

end Module.End

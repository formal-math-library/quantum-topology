import Canon.CategoryTheory.Abelian.ResolutionDeformation
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

noncomputable section

open CategoryTheory Limits

universe u

namespace Module.Dual

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- The Koszul differential `⋀^{p+1} M → ⋀^p M` of a linear form `φ`: the contraction
`φ⌋`, restricted to exterior powers.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 131-132, prose.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §2, prose.
Catalogue: ht-def-koszul-complex. -/
def koszulDifferential (φ : Module.Dual R M) (p : ℕ) : ⋀[R]^(p + 1) M →ₗ[R] ⋀[R]^p M :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ).restrict fun x hx => by
    change x ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ (p + 1) at hx
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ p
    induction p generalizing x with
    | zero =>
      rw [zero_add, pow_one] at hx
      obtain ⟨m, rfl⟩ := hx
      rw [CliffordAlgebra.contractLeft_ι, pow_zero]
      exact Submodule.algebraMap_mem _
    | succ p ih =>
      rw [pow_succ'] at hx ⊢
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem m hm y hy =>
        obtain ⟨a, rfl⟩ := hm
        rw [CliffordAlgebra.contractLeft_ι_mul]
        refine sub_mem (Submodule.smul_mem _ _ ?_)
          (Submodule.mul_mem_mul (LinearMap.mem_range_self _ a) (ih y hy))
        rw [← pow_succ']
        exact hy
      | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

/-- The Koszul complex of a linear form `φ : M → R`: `⋀^p M` in degree `p`, with differential
the contraction `φ⌋`. For `M = Rⁿ` and `φ(v) = ∑ v_j u_j` it is the Koszul complex `K(u)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 131-132, prose.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §2, prose.
Catalogue: ht-def-koszul-complex. -/
def koszulComplex (φ : Module.Dual R M) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun p => ModuleCat.of R (⋀[R]^p M))
    (fun p => ModuleCat.ofHom (φ.koszulDifferential p)) fun p => by
      ext x
      exact CliffordAlgebra.contractLeft_contractLeft _ _

/-- The chain map `K(φ) → K(ψ)` induced by a linear map `f : M → N` with `ψ ∘ f = φ`:
`⋀^p f` in degree `p`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 132, prose.
Catalogue: ht-con-transition-maps-f-i-k-u-i-k-u-i-1-between-powers-of-a-koszul. -/
def koszulComplexMap (f : M →ₗ[R] N) {φ : Module.Dual R M} {ψ : Module.Dual R N}
    (h : ψ ∘ₗ f = φ) : φ.koszulComplex ⟶ ψ.koszulComplex :=
  ChainComplex.ofHom (fun p => ModuleCat.ofHom <|
    (ExteriorAlgebra.map f).toLinearMap.restrict fun x hx => by
      change x ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ p at hx
      change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : N →ₗ[R] _) ^ p
      induction p generalizing x with
      | zero =>
        rw [pow_zero] at hx ⊢
        obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
        simp only [AlgHom.toLinearMap_apply, AlgHom.commutes, Submodule.mem_one,
          ExteriorAlgebra.algebraMap_inj, exists_eq]
      | succ p ih =>
        rw [pow_succ'] at hx ⊢
        induction hx using Submodule.mul_induction_on' with
        | mem_mul_mem m hm y hy =>
          obtain ⟨a, rfl⟩ := hm
          rw [AlgHom.toLinearMap_apply, map_mul, ExteriorAlgebra.map_apply_ι]
          exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (ih y hy)
        | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy)
    fun p => by
      subst h
      simp only [Module.Dual.koszulComplex, ChainComplex.of_d]
      ext ⟨y, hy⟩
      change CliffordAlgebra.contractLeft ψ (ExteriorAlgebra.map f y) =
        ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (ψ ∘ₗ f) y)
      clear hy
      induction y using CliffordAlgebra.left_induction with
      | algebraMap r =>
        simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
      | add y z hy hz => simp only [map_add, hy, hz]
      | ι_mul y m hy =>
        rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
          CliffordAlgebra.contractLeft_ι_mul, hy, map_sub, map_smul, map_mul,
          ExteriorAlgebra.map_apply_ι, LinearMap.comp_apply]

end Module.Dual

namespace ChainComplex

variable {R : Type u} [CommRing R]

/-- The `R`-linear dual `Hom_R(K, R)` of a chain complex of `R`-modules in degrees `≥ 0`, as
Mathlib's cochain complex: `Hom_R(K_p, R)` in degree `p`, differential `ψ ↦ ψ ∘ d`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 132, prose.
Catalogue: ht-def-dual-koszul-complex. -/
def linearDual (K : ChainComplex (ModuleCat.{u} R) ℕ) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of R (Module.Dual R (K.X p)))
    (fun p => ModuleCat.ofHom (K.d (p + 1) p).hom.dualMap) fun p => by
      rw [← ModuleCat.ofHom_comp, LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp,
        K.d_comp_d]
      ext ψ x
      simp only [ModuleCat.hom_zero, ConcreteCategory.hom_ofHom, LinearMap.dualMap_apply,
        LinearMap.zero_apply, map_zero]

/-- The dual `f^* : Hom_R(L, R) → Hom_R(K, R)` of a chain map `f : K → L`, `ψ ↦ ψ ∘ f`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 132, prose.
Catalogue: ht-con-colimit-k-u-of-dual-koszul-complexes. -/
def linearDualMap {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) :
    L.linearDual ⟶ K.linearDual :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom (f.f p).hom.dualMap) fun p => by
    simp only [linearDual, CochainComplex.of_d]
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, LinearMap.dualMap_comp_dualMap,
      LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm]

end ChainComplex

namespace RingTheory

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The Koszul complex `K(u) = K(u_0) ⊗ ⋯ ⊗ K(u_{n-1})` of a sequence `u` in `R`: `⋀^p Rⁿ`
in degree `p`, with
`d(e_{s_1} ∧ ⋯ ∧ e_{s_p}) = ∑_k (-1)^{k-1} u_{s_k} e_{s_1} ∧ ⋯ ê_{s_k} ⋯ ∧ e_{s_p}`
(the contraction with `v ↦ ∑ v_j u_j`). For `n = 0` it is `R` in degree `0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 131-132, prose.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §2, prose.
Catalogue: ht-def-koszul-complex. -/
def koszulComplex (u : Fin n → R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  Module.Dual.koszulComplex (Fintype.linearCombination R u)

/-- The transition map `K(u^{i+1}) → K(u^i)`, Goerss's `f_{i+1}`, where `u^i = (u_0^i, …)`. In
each tensor factor `K(u_j^{i+1}) → K(u_j^i)` it is multiplication by `u_j` in degree `1` and the
identity in degree `0`. On `⋀^p Rⁿ` it is `⋀^p` of `e_j ↦ u_j e_j`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 132, prose.
Catalogue: ht-con-transition-maps-f-i-k-u-i-k-u-i-1-between-powers-of-a-koszul. -/
def koszulComplex.transition (u : Fin n → R) (i : ℕ) :
    koszulComplex (u ^ (i + 1)) ⟶ koszulComplex (u ^ i) :=
  Module.Dual.koszulComplexMap (LinearMap.mulLeft R u) <| LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.mulLeft_apply]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.mul_apply, Pi.pow_apply, smul_eq_mul]; ring

/-- The dual Koszul complex `K*(u) = Hom_R(K(u), R)`, a ℤ-graded chain complex in degrees
`-n ≤ s ≤ 0`: `K*(u)_{-p} = Hom_R(⋀^p Rⁿ, R)`, and it is zero in the other degrees.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 132, prose.
Catalogue: ht-def-dual-koszul-complex. -/
def dualKoszulComplex (u : Fin n → R) : ChainComplex (ModuleCat.{u} R) ℤ :=
  (koszulComplex u).linearDual.extend (ComplexShape.embeddingDownIntLE 0)

/-- The sequence `K*(u^0) → K*(u^1) → K*(u^2) → ⋯` of dual Koszul complexes and the duals
`f_{i+1}^*` of the transition maps.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 132, prose.
Catalogue: ht-con-colimit-k-u-of-dual-koszul-complexes. -/
def dualKoszulSystem (u : Fin n → R) : ℕ ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
  Functor.ofSequence (X := fun i => (koszulComplex (u ^ i)).linearDual)
      (fun i => ChainComplex.linearDualMap (koszulComplex.transition u i)) ⋙
    (ComplexShape.embeddingDownIntLE 0).extendFunctor (ModuleCat.{u} R)

/-- The stable Koszul complex `K*(u^∞) = colim_i K*(u^i)`, the colimit of the dual Koszul
complexes along the duals of the transition maps. For a single `u` it is `R → R[1/u]` in degrees
`0, -1`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 132, prose.
Catalogue: ht-con-colimit-k-u-of-dual-koszul-complexes. -/
def stableKoszulComplex (u : Fin n → R) : ChainComplex (ModuleCat.{u} R) ℤ :=
  colimit (dualKoszulSystem u)

end RingTheory

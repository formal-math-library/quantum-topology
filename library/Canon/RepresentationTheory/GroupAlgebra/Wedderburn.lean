import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Ring.Invertible
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

open scoped MonoidAlgebra TensorProduct

universe u v w

namespace Representation

section BaseChange

variable {k : Type u} {G : Type v} {V : Type w} [CommSemiring k] [Monoid G] [AddCommMonoid V]
  [Module k V]

/-- The base change `K ⊗_k V` of a representation `ρ` along `k → K`: `g` acts by `1 ⊗ ρ(g)`.
See more: webb-finite-group-rep-theory, §9.8, Exercise 5, p. 166.
Catalogue: rt-def-absolutely-indecomposable-module. -/
def baseChange (K : Type*) [CommSemiring K] [Algebra k K] (ρ : Representation k G V) :
    Representation K G (K ⊗[k] V) where
  toFun g := (ρ g).baseChange K
  map_one' := by simp only [map_one, LinearMap.baseChange_one]
  map_mul' g h := by simp only [map_mul, LinearMap.baseChange_mul]

/-- `g` acts on `K ⊗_k V` by the base change of `ρ(g)`.
See more: webb-finite-group-rep-theory, §9.8, Exercise 5, p. 166.
Catalogue: rt-def-absolutely-indecomposable-module. -/
@[simp]
lemma baseChange_apply (K : Type*) [CommSemiring K] [Algebra k K] (ρ : Representation k G V)
    (g : G) : ρ.baseChange K g = (ρ g).baseChange K := rfl

/-- A representation is indecomposable when `V ≠ 0` and, whenever `V` is the direct sum of two
subrepresentations, one of them is zero. The zero representation is not indecomposable.
See more: webb-finite-group-rep-theory, §9.8, Exercise 5, p. 166.
Catalogue: rt-def-absolutely-indecomposable-module. -/
def IsIndecomposable (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ ∀ W₁ W₂ : Subrepresentation ρ, IsCompl W₁ W₂ → W₁ = ⊥ ∨ W₂ = ⊥

end BaseChange

/-- A representation over a field `k` is absolutely indecomposable when `K ⊗_k V` is
indecomposable for every field extension `K` of `k` (in the universe of `k`), `K = k` included.
See more: webb-finite-group-rep-theory, §9.8, Exercise 5, p. 166.
Catalogue: rt-def-absolutely-indecomposable-module. -/
def IsAbsolutelyIndecomposable {k : Type u} {G : Type v} {V : Type w} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], (ρ.baseChange K).IsIndecomposable

end Representation

namespace MonoidAlgebra

variable (k : Type u) (G : Type v) [CommSemiring k] [Group G]

/-- The anti-automorphism `*` of `k[G]`, `(Σ λ_g g)* = Σ λ_g g⁻¹`, as an algebra isomorphism
`k[G] ≃ k[G]ᵐᵒᵖ`. It is the linear extension of `g ↦ g⁻¹`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered (proof of Corollary 12.4.8), p. 242.
Catalogue: rt-con-group-ring-anti-automorphism-g-g-1. -/
def invOpAlgEquiv : k[G] ≃ₐ[k] k[G]ᵐᵒᵖ :=
  let l : k[G] ≃ₗ[k] k[G]ᵐᵒᵖ :=
    (mapDomainLinearEquiv k k (Equiv.inv G)).trans (MulOpposite.opLinearEquiv k)
  let φ : k[G] →ₐ[k] k[G]ᵐᵒᵖ :=
    lift k k[G]ᵐᵒᵖ G ((MonoidHom.op (of k G)).comp (MulEquiv.inv' G).toMonoidHom)
  have h : ∀ x, l x = φ x := fun x => LinearMap.congr_fun
    (show l.toLinearMap = φ.toLinearMap by
      ext g
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, lsingle_apply,
        LinearEquiv.trans_apply, mapDomainLinearEquiv_single, Equiv.inv_apply,
        MulOpposite.coe_opLinearEquiv, MulEquiv.toMonoidHom_eq_coe, AlgHom.coe_toLinearMap,
        lift_single, MonoidHom.coe_comp, MonoidHom.coe_coe, MulEquiv.inv'_apply,
        MulOpposite.op_inv, MonoidHom.op_apply_apply, MulOpposite.unop_inv, MulOpposite.unop_op,
        of_apply, one_smul, l, φ]) x
  AlgEquiv.ofLinearEquiv l (by rw [h, map_one]) (fun x y => by rw [h, h, h, map_mul])

end MonoidAlgebra

namespace SumSwap

variable (T : Type u) (M : Type v) {I : Type w} {J : Type*} [CommRing T] [AddCommGroup M]
  [Module T M] (e : I ≃ J ⊕ J)

/-- The involution `ι` of `⊕_{σ ∈ I} M` exchanging the `σ`- and `σ s_l`-components.
See more: fiebig-upper-bound-exceptional, §6.1, unnumbered, p. 20.
Catalogue: rt-con-invariant-anti-invariant-decomposition-f. -/
def involution : (I → M) →ₗ[T] (I → M) :=
  LinearMap.funLeft T M (e.symm ∘ Sum.swap ∘ e)

/-- The diagonal embedding `Δ : ⊕_{γ ∈ J} M → ⊕_{σ ∈ I} M`, `Δ(z)_γ = Δ(z)_{γ s_l} = z_γ`.
See more: fiebig-upper-bound-exceptional, §6.1, unnumbered, p. 20.
Catalogue: rt-con-invariant-anti-invariant-decomposition-f. -/
def diag : (J → M) →ₗ[T] (I → M) :=
  LinearMap.pi fun σ => Sum.elim (fun γ => (LinearMap.proj γ : (J → M) →ₗ[T] M))
    (fun γ => LinearMap.proj γ) (e σ)

/-- The map `Δ⁻ : ⊕_{γ ∈ J} M → ⊕_{σ ∈ I} M`, `Δ⁻(z)_γ = z_γ = -Δ⁻(z)_{γ s_l}`.
See more: fiebig-upper-bound-exceptional, §6.1, unnumbered, p. 20.
Catalogue: rt-con-invariant-anti-invariant-decomposition-f. -/
def antiDiag : (J → M) →ₗ[T] (I → M) :=
  LinearMap.pi fun σ => Sum.elim (fun γ => (LinearMap.proj γ : (J → M) →ₗ[T] M))
    (fun γ => -LinearMap.proj γ) (e σ)

/-- When `2` is invertible in `T`, the decomposition of `⊕_{σ ∈ I} M` into its `ι`-invariant and
`ι`-anti-invariant parts, each identified with `⊕_{γ ∈ J} M` (by `Δ` and by `Δ⁻`):
`w ↦ (x, y)` with `x_γ = (w_γ + w_{γ s_l}) / 2`, `y_γ = (w_γ - w_{γ s_l}) / 2`; the inverse is
`(x, y) ↦ Δx + Δ⁻y`, written out so that `Δ` and `Δ⁻` can be checked against it.
See more: fiebig-upper-bound-exceptional, §6.1, unnumbered, p. 20.
Catalogue: rt-con-invariant-anti-invariant-decomposition-f. -/
def decomposition [Invertible (2 : T)] : (I → M) ≃ₗ[T] (J → M) × (J → M) :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod
      ((⅟2 : T) • (LinearMap.funLeft T M (e.symm ∘ Sum.inl) +
        LinearMap.funLeft T M (e.symm ∘ Sum.inr)))
      ((⅟2 : T) • (LinearMap.funLeft T M (e.symm ∘ Sum.inl) -
        LinearMap.funLeft T M (e.symm ∘ Sum.inr))))
    (LinearMap.coprod
      (LinearMap.pi fun σ => Sum.elim (fun γ => (LinearMap.proj γ : (J → M) →ₗ[T] M))
        (fun γ => LinearMap.proj γ) (e σ))
      (LinearMap.pi fun σ => Sum.elim (fun γ => (LinearMap.proj γ : (J → M) →ₗ[T] M))
        (fun γ => -LinearMap.proj γ) (e σ)))
    (by
      have h2 : ∀ m : M, (⅟2 : T) • m + (⅟2 : T) • m = m := fun m => by
        rw [← add_smul, invOf_two_add_invOf_two, one_smul]
      refine LinearMap.ext fun ⟨x, y⟩ => Prod.ext (funext fun γ => ?_) (funext fun γ => ?_)
      · simp only [Prod.mk_add_mk, smul_add, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.coprod_apply, LinearMap.prod_apply, LinearMap.coe_smul, Function.prod_apply,
          LinearMap.add_apply, LinearMap.smul_apply, map_add, Pi.smul_apply, LinearMap.sub_apply,
          Pi.add_apply, LinearMap.funLeft_apply, LinearMap.pi_apply, Equiv.apply_symm_apply,
          Sum.elim_inl, LinearMap.coe_proj, Function.eval, Sum.elim_inr, LinearMap.neg_apply,
          smul_neg, LinearMap.id_coe, id_eq]
        linear_combination (norm := module) h2 (x γ)
      · simp only [Prod.mk_add_mk, smul_add, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.coprod_apply, LinearMap.prod_apply, LinearMap.coe_smul, Function.prod_apply,
          LinearMap.add_apply, LinearMap.smul_apply, map_add, Pi.smul_apply, LinearMap.sub_apply,
          Pi.sub_apply, Pi.add_apply, LinearMap.funLeft_apply, LinearMap.pi_apply,
          Equiv.apply_symm_apply, Sum.elim_inl, LinearMap.coe_proj, Function.eval, Sum.elim_inr,
          LinearMap.neg_apply, sub_neg_eq_add, invOf_two_smul_add_invOf_two_smul, sub_self,
          smul_zero, zero_add, LinearMap.id_coe, id_eq])
    (by
      have h2 : ∀ m : M, (⅟2 : T) • m + (⅟2 : T) • m = m := fun m => by
        rw [← add_smul, invOf_two_add_invOf_two, one_smul]
      refine LinearMap.ext fun w => funext fun σ => ?_
      rcases h : e σ with γ | γ
      · obtain rfl : σ = e.symm (Sum.inl γ) := e.eq_symm_apply.mpr h
        simp only [smul_add, LinearMap.coprod_comp_prod, LinearMap.add_apply, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.coe_smul,
          Pi.smul_apply, LinearMap.sub_apply, map_sub, Pi.add_apply, LinearMap.pi_apply,
          Equiv.apply_symm_apply, Sum.elim_inl, LinearMap.coe_proj, Function.eval,
          LinearMap.funLeft_apply, Pi.sub_apply, LinearMap.id_coe, id_eq]
        linear_combination (norm := module) h2 (w (e.symm (Sum.inl γ)))
      · obtain rfl : σ = e.symm (Sum.inr γ) := e.eq_symm_apply.mpr h
        simp only [smul_add, LinearMap.coprod_comp_prod, LinearMap.add_apply, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.coe_smul,
          Pi.smul_apply, LinearMap.sub_apply, map_sub, Pi.add_apply, LinearMap.pi_apply,
          Equiv.apply_symm_apply, Sum.elim_inr, LinearMap.coe_proj, Function.eval,
          LinearMap.funLeft_apply, Pi.sub_apply, LinearMap.neg_apply, sub_neg_eq_add, smul_neg,
          LinearMap.id_coe, id_eq]
        linear_combination (norm := module) h2 (w (e.symm (Sum.inr γ))))

/-- For an endomorphism `f` of `⊕_{γ ∈ J} M`, the endomorphism `Δf` of `⊕_{σ ∈ I} M`: diagonal for
the decomposition and equal to `f` on both summands, `Δf(Δx + Δ⁻y) = Δ(f x) + Δ⁻(f y)`.
See more: fiebig-upper-bound-exceptional, §6.1, unnumbered, p. 20.
Catalogue: rt-con-invariant-anti-invariant-decomposition-f. -/
def diagEndo [Invertible (2 : T)] (f : Module.End T (J → M)) : Module.End T (I → M) :=
  (decomposition T M e).symm.toLinearMap ∘ₗ f.prodMap f ∘ₗ (decomposition T M e).toLinearMap

end SumSwap

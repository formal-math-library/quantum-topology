import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.YangBaxter.SiteOperator
import Canon.RepresentationTheory.QuantumGroup.RMatrix
import Canon.Topology.Knot.Braid
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Partial traces, enhanced Yang–Baxter operators and their braid group representations

An enhanced Yang–Baxter operator on a finite-dimensional vector space `V` is a solution `R` of the
Yang–Baxter equation on `V ⊗ V` together with an automorphism `μ` of `V` and two non-zero scalars
that record the partial traces of `R^{±1} ∘ (id ⊗ μ)`. Such an operator makes every braid group
`B_n` act on the tensor power `V^{⊗n}`.

## Main definitions

* `LinearMap.partialTrace`: the partial trace `End (A ⊗ V) → End A` over the second tensor factor.
* `TensorPower.partialTrace`: the partial trace `End (V^{⊗(k+1)}) → End (V^{⊗k})` over the last
  tensor factor of a tensor power.
* `EnhancedYangBaxterOperator`: the quadruples `(R, μ, a, b)`.
* `EnhancedYangBaxterOperator.braidRepresentation`: the homomorphism `Φ : B_n → GL (V^{⊗n})` with
  `R` acting on two neighbouring tensor factors for each Artin generator.
-/

open TensorProduct

namespace LinearMap

variable (R A V : Type*) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [Module.Projective R A] [Module.Finite R A] [Module.Free R V] [Module.Finite R V]

/-- The partial trace over the second tensor factor: for a finitely generated projective module
`A` and a finitely generated free module `V` over a commutative ring `R`, the `R`-linear map
`End (A ⊗ V) → End A` with the value `tr g • f` on every tensor product of maps `f ⊗ g`. It is the
composite of the inverse of the isomorphism `End A ⊗ End V ≃ End (A ⊗ V)`, of
`id ⊗ tr : End A ⊗ End V → End A ⊗ R` and of the identification `End A ⊗ R ≃ End A`. In bases of
`A` and of `V`, the matrix of the partial trace of `f` has at `(i, i')` the sum over `j` of the
entries of `f` at `((i, j), (i', j))`: the index of the second factor is repeated and summed.

See more: murakami-intro-volume-conjecture p.4
See more: murakami-murakami-colored-jones-volume p.3
Convention: the source's Tr_k on End(V^{⊗k}) is the case A = V^{⊗(k-1)} of this map, carried to tensor powers by `TensorPower.partialTrace`; a finitely generated projective module A and a finitely generated free module V over a commutative ring replace vector spaces with a chosen basis, on which the map does not depend. -/
noncomputable def partialTrace : Module.End R (A ⊗[R] V) →ₗ[R] Module.End R A :=
  (TensorProduct.rid R (Module.End R A)).toLinearMap ∘ₗ (trace R V).lTensor _ ∘ₗ
    (homTensorHomEquiv R A V A V).symm.toLinearMap

end LinearMap

namespace TensorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The partial trace `End (V^{⊗(k+1)}) → End (V^{⊗k})` over the last tensor factor of a tensor
power of a finite-dimensional vector space `V`: the partial trace `LinearMap.partialTrace` over
the second factor of `V^{⊗k} ⊗ V`, read on `V^{⊗(k+1)}` through the isomorphism
`V^{⊗k} ⊗ V ≃ V^{⊗(k+1)}` that joins a pure tensor of length `k` and a vector into a pure tensor
of length `k + 1`. For a basis `e` of `V`, if `f` sends `e_{i_1} ⊗ ⋯ ⊗ e_{i_{k+1}}` to the sum of
the `f^{j_1, …, j_{k+1}}_{i_1, …, i_{k+1}} • e_{j_1} ⊗ ⋯ ⊗ e_{j_{k+1}}`, then `partialTrace k f`
sends `e_{i_1} ⊗ ⋯ ⊗ e_{i_k}` to the sum over `j_1, …, j_k` and `j` of the
`f^{j_1, …, j_k, j}_{i_1, …, i_k, j} • e_{j_1} ⊗ ⋯ ⊗ e_{j_k}`.

See more: murakami-intro-volume-conjecture p.4
See more: murakami-murakami-colored-jones-volume p.3
Convention: `partialTrace k` is the source's Tr_{k+1}, so that the source's k ≥ 1 needs no hypothesis; V^{⊗0} is the tensor power over the empty index type, a copy of the ground field, so that `partialTrace 0` is the trace; the map does not depend on a basis, and none is chosen. -/
noncomputable def partialTrace (k : ℕ) :
    Module.End K (⨂[K]^(k + 1) V) →ₗ[K] Module.End K (⨂[K]^k V) :=
  LinearMap.partialTrace K (⨂[K]^k V) V ∘ₗ
    (TensorProduct.congr (LinearEquiv.refl K _)
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm ≪≫ₗ
        TensorPower.mulEquiv).symm.conj.toLinearMap

end TensorPower

/-- An enhanced Yang–Baxter operator `(R, μ, a, b)` on a non-zero finite-dimensional vector space
`V` over a field `K`: a linear automorphism `R` of `V ⊗ V`, a linear automorphism `μ` of `V` and non-zero
scalars `a`, `b` such that

1. `R` is a Yang–Baxter operator: `(R ⊗ id) (id ⊗ R) (R ⊗ id) = (id ⊗ R) (R ⊗ id) (id ⊗ R)` on
   `V ⊗ V ⊗ V`;
2. `R` commutes with `μ ⊗ μ`;
3. `Sp₂ (R ∘ (id ⊗ μ)) = a b • id` and `Sp₂ (R⁻¹ ∘ (id ⊗ μ)) = a⁻¹ b • id`, where
   `Sp₂ = LinearMap.partialTrace K V V` is the partial trace over the second tensor factor.

See more: murakami-murakami-colored-jones-volume p.2
See more: murakami-murakami-colored-jones-volume p.3
See more: murakami-intro-volume-conjecture p.4
Convention: a field K and a non-zero finite-dimensional space V replace ℂ and ℂ^N, N ≥ 1; the Yang–Baxter equation is written on V ⊗ (V ⊗ V), where R ⊗ id is carried by the associativity isomorphism from (V ⊗ V) ⊗ V; the invertible maps R, μ are linear equivalences and the non-zero scalars a, b are units of K. -/
structure EnhancedYangBaxterOperator (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] where
  /-- The `R`-matrix, a linear automorphism of `V ⊗ V`. -/
  R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V
  /-- The enhancement, a linear automorphism of `V`. -/
  μ : V ≃ₗ[K] V
  /-- The first scalar, non-zero. -/
  a : Kˣ
  /-- The second scalar, non-zero. -/
  b : Kˣ
  /-- The Yang–Baxter equation, on `V ⊗ (V ⊗ V)`. -/
  yangBaxter :
    (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) * R.toLinearMap.lTensor V *
        (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) =
      R.toLinearMap.lTensor V * (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) *
        R.toLinearMap.lTensor V
  /-- `R` commutes with `μ ⊗ μ`. -/
  commute_map_μ : Commute R.toLinearMap (TensorProduct.map μ.toLinearMap μ.toLinearMap)
  /-- The partial trace of `R ∘ (id ⊗ μ)` is `a b • id`. -/
  partialTrace_R : LinearMap.partialTrace K V V (R.toLinearMap * μ.toLinearMap.lTensor V) =
    ((a * b : Kˣ) : K) • 1
  /-- The partial trace of `R⁻¹ ∘ (id ⊗ μ)` is `a⁻¹ b • id`. -/
  partialTrace_R_symm :
    LinearMap.partialTrace K V V (R.symm.toLinearMap * μ.toLinearMap.lTensor V) =
      ((a⁻¹ * b : Kˣ) : K) • 1
  /-- The space is non-zero: `N ≥ 1` for `V = K ^ N`. -/
  nontrivial : Nontrivial V := by infer_instance

namespace EnhancedYangBaxterOperator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The Yang–Baxter equation of an enhanced Yang–Baxter operator, on `(V ⊗ V) ⊗ V`: there
`id ⊗ R` is `YangBaxter.lTensorAssoc K V R`. -/
theorem yangBaxter_lTensorAssoc (S : EnhancedYangBaxterOperator K V) :
    S.R.toLinearMap.rTensor V ∘ₗ YangBaxter.lTensorAssoc K V S.R.toLinearMap ∘ₗ
        S.R.toLinearMap.rTensor V =
      YangBaxter.lTensorAssoc K V S.R.toLinearMap ∘ₗ S.R.toLinearMap.rTensor V ∘ₗ
        YangBaxter.lTensorAssoc K V S.R.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun f : Module.End K (V ⊗[K] (V ⊗[K] V)) =>
    (TensorProduct.assoc K V V V).symm (f (TensorProduct.assoc K V V V x))) S.yangBaxter
  simpa only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, YangBaxter.lTensorAssoc] using h

/-- The Yang–Baxter representation `Φ : B_n → GL (V^{⊗n})` of an enhanced Yang–Baxter operator
`S = (R, μ, a, b)` on `V`: the group homomorphism from the braid group on `n` strands to the
linear automorphisms of the tensor power `V^{⊗n}` that sends the Artin generator `σ i` to
`Id^{⊗i} ⊗ R ⊗ Id^{⊗(n-i-2)}`, which is `R` on the tensor factors `i` and `i + 1` and the
identity on the other factors. It is well defined because `R` satisfies the Yang–Baxter equation.
On the braid of a word it is the product, in the order of the word, of the maps of the letters,
where the inverse of a generator has the map `Id^{⊗i} ⊗ R⁻¹ ⊗ Id^{⊗(n-i-2)}`. Only `R` enters.

See more: murakami-intro-volume-conjecture p.4
Convention: generators and tensor factors are numbered from 0, so that the source's σ_i is `Braid.BraidGroup.σ` at i - 1 and goes to Id^{⊗(i-1)} ⊗ R ⊗ Id^{⊗(n-i-1)}; the product of linear automorphisms is composition, the right factor acting first; a field K and a finite-dimensional V replace ℂ and a complex space. -/
noncomputable def braidRepresentation (S : EnhancedYangBaxterOperator K V) (n : ℕ) :
    Braid.BraidGroup n →* (⨂[K]^n V ≃ₗ[K] ⨂[K]^n V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (⨂[K]^n V)).toMonoidHom.comp
    (Braid.BraidGroup.lift
      (fun i => Units.map (YangBaxter.adjacentSite K V n i).toMonoidHom
        (LinearMap.GeneralLinearGroup.ofLinearEquiv S.R))
      (fun _ _ h => Units.ext (YangBaxter.adjacentSite_commute h _ _).eq)
      (fun _ _ h => Units.ext
        (YangBaxter.adjacentSite_braid h.symm _ S.yangBaxter_lTensorAssoc)))

end EnhancedYangBaxterOperator

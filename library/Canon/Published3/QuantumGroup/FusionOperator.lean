
import Canon.Lemmas.Hopf.TensorPowerRep
import Canon.QuantumGroup.Hopf

/-!
# Fusion operators

Let `M λ` be the Verma module of highest weight `λ` of a quantum group, and `V` another module.
A homomorphism `Φ : M λ → M μ ⊗ V` sends the highest weight vector `x λ` to `x μ ⊗ v` plus terms
with lower vectors of `M μ`. The vector `v` is the leading coefficient `⟨Φ⟩`; for generic `λ` it
determines `Φ`. The leading coefficient of a composite of such homomorphisms is not the tensor
product of the leading coefficients of the factors. The fusion operators measure the difference.

## Main definitions

* `Published3.leadingCoefficient x ξ Φ`: the leading coefficient.
* `Published3.IsHighestWeightRep π x ξ`: a highest weight module of a quantum group, its highest
  weight vector and the coefficient of this vector.
* `Published3.IsFusionOperator π x ξ ρ σ J`: the operators `J λ` are the fusion operators of two
  modules.
* `Published3.IsIteratedFusionOperator π x ξ ρ n J`: the operators `J λ` are the fusion operators of
  `n` copies of a module.
-/

open QuantumGroup TensorProduct

namespace Published3

/-- The **leading coefficient**, or expectation value, `⟨Φ⟩ = (ξ ⊗ id) (Φ x)` in `V` of a linear map
`Φ : M → N ⊗ V`, for a vector `x` of `M` and a linear form `ξ` on `N`. For highest weight modules
`x` is the highest weight vector of `M`, and `ξ` has the value `1` at the highest weight vector `y`
of `N` and vanishes on the lower weight spaces, so that `Φ x` is `y ⊗ ⟨Φ⟩` plus terms with lower
vectors.

See more: standard notion (Etingof and Varchenko, Exchange dynamical quantum groups, expectation value of an intertwining operator) -/
noncomputable def leadingCoefficient {R : Type*} [CommRing R] {M N V : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V] (x : M)
    (ξ : Module.Dual R N) (Φ : M →ₗ[R] N ⊗[R] V) : V :=
  TensorProduct.lid R V (ξ.rTensor V (Φ x))

variable {I : Type*} {X : Type*} [AddCommGroup X] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {R : LatticeDatum C X}

/-- The representation `π` of the quantum group `U_q(𝔤)` on `M` is a **highest weight module** with
the highest weight vector `x`, and `ξ` is the coefficient of `x`: the vector `x` generates `M`, all
the `E i` kill it, every `K μ` multiplies it by a scalar; and the linear form `ξ` has the value `1`
at `x` and the value `0` at the lower vectors, the sums of vectors `F i m`. The highest weight need
not be integral, as in `QuantumGroup.IsHighestWeightModule`.

See more: standard notion (Voigt and Yuncken, Complex semisimple quantum groups and representation theory,
arXiv:1705.05661, §2.3.2; Jeong, Kang, Kashiwara, Crystal bases for quantum generalized Kac-Moody
algebras, arXiv:math/0305390; Perrin, Introduction to Kac-Moody groups and Lie algebras)
Convention: the weight of `x` is given by the scalars for the `K μ`, which need not be powers of `q`; for the Verma module of highest weight `λ` they are `q ^ (μ | λ)`. -/
structure IsHighestWeightRep {M : Type*} [AddCommGroup M] [Module k M]
    (π : Uq k q R →ₐ[k] Module.End k M) (x : M) (ξ : Module.Dual k M) : Prop where
  /-- The vector `x` generates the module. -/
  exists_apply_eq : ∀ m, ∃ u, π u x = m
  /-- The `E i` kill `x`. -/
  E_apply : ∀ i, π (Uq.E k q R i) x = 0
  /-- The vector `x` is a weight vector. -/
  K_apply : ∀ μ, ∃ c : k, π (Uq.K k q R μ) x = c • x
  /-- The coefficient of `x` in `x` is `1`. -/
  coeff_self : ξ x = 1
  /-- The coefficient of `x` in a lower vector is `0`. -/
  coeff_F : ∀ i m, ξ (π (Uq.F k q R i) m) = 0

variable {Λ : Type*} {M : Λ → Type*} [∀ l, AddCommGroup (M l)] [∀ l, Module k (M l)]
  (π : ∀ l, Uq k q R →ₐ[k] Module.End k (M l)) (x : ∀ l, M l) (ξ : ∀ l, Module.Dual k (M l))
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The endomorphisms `J λ` of `V ⊗ W` are the **fusion operators**, or fusion matrices,
`J_{VW}(λ)` of two modules `V` and `W` over a quantum group, with respect to the highest weight
modules `M λ` with their highest weight vectors `x λ`: for all homomorphisms of modules
`Φ : M λ → M μ ⊗ W` and `Ψ : M μ → M ν ⊗ V` the composite `(Ψ ⊗ id) Φ : M λ → M ν ⊗ V ⊗ W` has the
leading coefficient `J λ (⟨Ψ⟩ ⊗ ⟨Φ⟩)`.

See more: standard notion (Etingof and Varchenko, Exchange dynamical quantum groups, fusion matrices)
Convention: in the source `M λ` is the Verma module of highest weight `λ`, for generic `λ`; then the leading coefficients span, so that `J λ` is determined. The modules `M λ` may be any highest weight modules; where the leading coefficients do not span, outside the source, several `J λ` satisfy the condition. -/
structure IsFusionOperator (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W)
    (J : Λ → Module.End k (V ⊗[k] W)) : Prop where
  /-- The `M λ` are highest weight modules. -/
  isHighestWeightRep : ∀ l, IsHighestWeightRep (π l) (x l) (ξ l)
  /-- The leading coefficient of a composite. -/
  leadingCoefficient_comp : ∀ (l m n : Λ) (Φ : M l →ₗ[k] M m ⊗[k] W) (Ψ : M m →ₗ[k] M n ⊗[k] V),
    Hopf.IsRepHom (π l) (Hopf.tensorRep (π m) σ) Φ →
    Hopf.IsRepHom (π m) (Hopf.tensorRep (π n) ρ) Ψ →
      leadingCoefficient (x l) (ξ n)
          ((TensorProduct.assoc k (M n) V W).toLinearMap ∘ₗ Ψ.rTensor W ∘ₗ Φ) =
        J l (leadingCoefficient (x m) (ξ n) Ψ ⊗ₜ leadingCoefficient (x l) (ξ m) Φ)

/-- The composite `M (p n) → M (p 0) ⊗ V^{⊗n}` of linear maps `Φ i : M (p (i + 1)) → M (p i) ⊗ V`
along a path `p` of weights: `Φ (n - 1)` comes first, `Φ 0` last, and `Φ i` gives the factor `i` of
the tensor power. -/
noncomputable def pathComposite {p : ℕ → Λ} (Φ : ∀ i, M (p (i + 1)) →ₗ[k] M (p i) ⊗[k] V) :
    ∀ n, M (p n) →ₗ[k] M (p 0) ⊗[k] ⨂[k]^n V
  | 0 => (TensorProduct.mk k (M (p 0)) (⨂[k]^0 V)).flip (PiTensorProduct.tprod k Fin.elim0)
  | n + 1 => (Hopf.lastFactorEquiv k V n).toLinearMap.lTensor (M (p 0)) ∘ₗ
      (TensorProduct.assoc k (M (p 0)) (⨂[k]^n V) V).toLinearMap ∘ₗ
        (pathComposite Φ n).rTensor V ∘ₗ Φ n

/-- The endomorphisms `J λ` of `V^{⊗n}` are the **iterated fusion operators** `J^{1…n}(λ)` of a
module `V` over a quantum group, with respect to the highest weight modules `M λ` with their highest
weight vectors `x λ`: for every path `p` of weights and all homomorphisms of modules
`Φ i : M (p (i + 1)) → M (p i) ⊗ V` the composite `M (p n) → M (p 0) ⊗ V^{⊗n}` has the leading
coefficient `J (p n) (⟨Φ 0⟩ ⊗ ⋯ ⊗ ⟨Φ (n - 1)⟩)`.

See more: standard notion (Etingof and Varchenko, Exchange dynamical quantum groups, fusion matrices of several modules)
Convention: as for `Published3.IsFusionOperator`, which is the case of two factors; all factors are one module `V`. -/
structure IsIteratedFusionOperator (ρ : Uq k q R →ₐ[k] Module.End k V) (n : ℕ)
    (J : Λ → Module.End k (⨂[k]^n V)) : Prop where
  /-- The `M λ` are highest weight modules. -/
  isHighestWeightRep : ∀ l, IsHighestWeightRep (π l) (x l) (ξ l)
  /-- The leading coefficient of a composite. -/
  leadingCoefficient_pathComposite : ∀ (p : ℕ → Λ) (Φ : ∀ i, M (p (i + 1)) →ₗ[k] M (p i) ⊗[k] V),
    (∀ i < n, Hopf.IsRepHom (π (p (i + 1))) (Hopf.tensorRep (π (p i)) ρ) (Φ i)) →
      leadingCoefficient (x (p n)) (ξ (p 0)) (pathComposite Φ n) =
        J (p n) (PiTensorProduct.tprod k fun i : Fin n =>
          leadingCoefficient (x (p (i + 1))) (ξ (p i)) (Φ i))

end Published3

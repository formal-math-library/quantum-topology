import Canon.RingTheory.HopfAlgebra.Topological.AdInvariant
import Canon.RingTheory.HopfAlgebra.Topological.Quasitriangular.Core

open TensorProduct CompletedTensorProduct

universe u v

noncomputable section

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

namespace TopologicalHopfAlgebra

variable {H : Type v} [Ring H] [Algebra (PowerSeries k) H] (𝓗 : TopologicalHopfAlgebra k H)

/-- `R ∈ H ⊗̂ H` is a universal R-matrix: `R` is invertible, `Δ^op(x) R = R Δ(x)` for all `x`,
`(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and `(id ⊗̂ Δ)(R) = R₁₃ R₁₂` in `H^{⊗̂ 3}`, with `R₁₂ = ∑ α ⊗ β ⊗ 1`,
`R₁₃ = ∑ α ⊗ 1 ⊗ β`, `R₂₃ = ∑ 1 ⊗ α ⊗ β` for `R = ∑ α ⊗ β`.
This is the definition of the source's §2.2 (there: `R Δ(x) R⁻¹ = ∑ x₍₂₎ ⊗ x₍₁₎`). Regime: any
topological Hopf algebra over any field `k` (the source: `ℂ`).
Not claimed: the formula `R = D Θ⁻¹`, `R⁻¹ = Θ D⁻¹` of Equation (71) for `U_h(𝔤)`, which is the
statement of the source. That element is not defined in this module, and that it
satisfies this predicate is not stated here.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, Equation (71).
Catalogue: qt-def-universal-r-matrix. -/
structure IsQuasitriangularElement (R : H ⊗̂[k] H) : Prop where
  isUnit : ∃ R' : H ⊗̂[k] H, completedMul _ R R' = ι _ 1 ∧ completedMul _ R' R = ι _ 1
  comul_op : ∀ x : H, completedMul _ (map (TensorProduct.comm _ H H).toLinearMap (𝓗.comul x)) R =
    completedMul _ R (𝓗.comul x)
  comul_left : tensorMap 𝓗.comul (ι H) R = completedMul _
    (map (TensorProduct.map ((TensorProduct.mk _ H H).flip 1) LinearMap.id) R)
    (map (TensorProduct.map (TensorProduct.mk _ H H 1) LinearMap.id) R)
  comul_right : map (TensorProduct.assoc _ H H H).symm.toLinearMap (tensorMap (ι H) 𝓗.comul R) =
    completedMul _ (map (TensorProduct.map ((TensorProduct.mk _ H H).flip 1) LinearMap.id) R)
      (map ((TensorProduct.mk _ (H ⊗[PowerSeries k] H) H).flip 1) R)

/-- The element `r = ∑ S(α) g β` of `R = ∑ α ⊗ β` and a unit `g`: the source's formula for the
ribbon element of `U_h(𝔤)`, where `g = K_{-2ρ}` is the balanced element.
Regime: any topological Hopf algebra over any field `k`, any `R ∈ H ⊗̂ H` and any unit `g`.
Not claimed: that `r` is a ribbon element (central, invertible, `S(r) = r`), or that `g = u r⁻¹`
with `u` the Drinfeld element. In the source these are facts about `(U_h, R)` and its balanced
element; here they are statements about the formula, and for `R = 0` the formula gives `0`.
Not claimed: `r = J_T` for the bottom tangle `T` of the source's Figure 13.
Regime: the source assumes the quasitriangular Hopf algebra `(U_h, R)` with `R = D Θ⁻¹` and its
balanced element `g = K_{-2ρ}`; here `𝓗`, `R` and the unit `g` are arbitrary; recovered by taking
`𝓗` the topological Hopf algebra `U_h(𝔤)`, `R = D Θ⁻¹` and `g = K_{-2ρ}`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, unnumbered (context
of Equations 71-73).
Catalogue: qt-con-ribbon-element-of-a-ribbon-hopf-algebra. -/
def ribbonElement (R : H ⊗̂[k] H) (g : Hˣ) : H :=
  𝓗.mul (tensorMap (ι H ∘ₗ LinearMap.mulRight _ (g : H) ∘ₗ 𝓗.antipode) (ι H) R)

/-- The element `∑ α g⁻¹ β` of `R = ∑ α ⊗ β` and a unit `g`: the source's formula for the
inverse `r⁻¹` of the ribbon element of `U_h(𝔤)`, where `g⁻¹ = K_{2ρ}`.
Regime: any topological Hopf algebra over any field `k`, any `R ∈ H ⊗̂ H` and any unit `g`.
Not claimed: that this is the inverse of `ribbonElement R g`; in the source that is a fact about
the universal R-matrix of `U_h` and its balanced element. Not claimed: the source's second
formula `r⁻¹ = ∑ β g α`, or that `r⁻¹` is the invariant of the second tangle of its Figure 13.
Regime: the source assumes the quasitriangular Hopf algebra `(U_h, R)` with `R = D Θ⁻¹` and its
balanced element `g = K_{-2ρ}`; here `𝓗`, `R` and the unit `g` are arbitrary; recovered by taking
`𝓗` the topological Hopf algebra `U_h(𝔤)`, `R = D Θ⁻¹` and `g = K_{-2ρ}`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.7.2, unnumbered (context
of Equations 71-73).
Catalogue: qt-con-ribbon-element-of-a-ribbon-hopf-algebra. -/
def ribbonElementInv (R : H ⊗̂[k] H) (g : Hˣ) : H :=
  𝓗.mul (tensorMap (ι H ∘ₗ LinearMap.mulRight _ (↑g⁻¹ : H)) (ι H) R)

variable {V W : Type*} [AddCommGroup V] [Module (PowerSeries k) V] [AddCommGroup W]
  [Module (PowerSeries k) W]

/-- The braiding `ψ : V ⊗̂ W → W ⊗̂ V`, `ψ(v ⊗ w) = ∑ (β ⊲ w) ⊗ (α ⊲ v)`, of `R = ∑ α ⊗ β` for
modules with actions `actV : H ⊗̂ V → V`, `actW : H ⊗̂ W → W`; the source's braiding of `H ⊗̂ H`
is `braiding R ad ad`, `ad` the adjoint action `Hopf.adjointAction`.
Regime: any `R ∈ H ⊗̂ H`, any `k⟦h⟧`-modules `V`, `W` and any linear maps `actV`, `actW` (the
source: the R-matrix of a topological ribbon Hopf algebra and the adjoint action on `V = W = H`).
Not claimed: that `actV`, `actW` are actions of `H`, that `R` is a universal R-matrix, or that
`ψ` is invertible, `H`-linear or satisfies the hexagon identities; for `R = 0` it is `0`.
Regime: the source assumes `R` is the R-matrix of `H` and both factors are `H` with its action
`⊲` on itself; here `R`, `V`, `W`, `actV` and `actW` are arbitrary; recovered by taking a
universal R-matrix `R` and for `actV`, `actW` the adjoint action `Hopf.adjointAction`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.9, unnumbered (Formula 17).
Catalogue: qt-def-braiding-of-a-quasitriangular-hopf-algebra-s-module-category. -/
def braiding (R : H ⊗̂[k] H) (actV : H ⊗̂[k] V →ₗ[PowerSeries k] V)
    (actW : H ⊗̂[k] W →ₗ[PowerSeries k] W) : V ⊗̂[k] W →ₗ[PowerSeries k] W ⊗̂[k] V :=
  extend (ι _ ∘ₗ TensorProduct.map (actW ∘ₗ ι _) (actV ∘ₗ ι _) ∘ₗ
      (TensorProduct.tensorTensorTensorComm _ H H W V).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.comm _ H H).toLinearMap
        (TensorProduct.comm _ V W).toLinearMap) ∘ₗ
    tensor _ _ ∘ₗ TensorProduct.mk _ _ _ R

/-- The map `ψ⁻¹ : W ⊗̂ V → V ⊗̂ W`, `ψ⁻¹(w ⊗ v) = ∑ (S(α) ⊲ v) ⊗ (β ⊲ w)`: the source's formula
for the inverse braiding, with `(S ⊗̂ id)(R)` in the place of `R⁻¹`; on `H ⊗̂ H` with the adjoint
actions, `ψ⁻¹(x ⊗ y) = ∑ S(α) ⊲ y ⊗ β ⊲ x`.
Regime: as for `braiding`: any `R ∈ H ⊗̂ H`, any `k⟦h⟧`-modules `V`, `W` and any linear maps
`actV`, `actW`.
Not claimed: that this is inverse to `braiding R actV actW`. That is a statement about a
universal R-matrix and unital, associative actions; for `actV = actW = 0` both maps are `0`.
Regime: the source assumes `R` is the R-matrix of `H` and both factors are `H` with its action
`⊲` on itself; here `R`, `V`, `W`, `actV` and `actW` are arbitrary; recovered by taking a
universal R-matrix `R` and for `actV`, `actW` the adjoint action `Hopf.adjointAction`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.9, unnumbered (Formula 17).
Catalogue: qt-def-braiding-of-a-quasitriangular-hopf-algebra-s-module-category. -/
def braidingInv (R : H ⊗̂[k] H) (actV : H ⊗̂[k] V →ₗ[PowerSeries k] V)
    (actW : H ⊗̂[k] W →ₗ[PowerSeries k] W) : W ⊗̂[k] V →ₗ[PowerSeries k] V ⊗̂[k] W :=
  extend (ι _ ∘ₗ TensorProduct.map (actV ∘ₗ ι _ ∘ₗ TensorProduct.map 𝓗.antipode LinearMap.id)
      (actW ∘ₗ ι _) ∘ₗ (TensorProduct.tensorTensorTensorComm _ H H V W).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.comm _ W V).toLinearMap) ∘ₗ
    tensor _ _ ∘ₗ TensorProduct.mk _ _ _ R

/-- The braided commutator `Υ = μ[4] (id ⊗̂ ψ ⊗̂ id)(id ⊗̂ S' ⊗̂ S' ⊗̂ id)(Δ' ⊗̂ Δ') : H ⊗̂ H → H`
of the braided Hopf algebra `(H, μ, Δ', S')` with braiding `ψ`: `Υ(x ⊗ y) = ∑ x₍₁₎ ψ(S'(x₍₂₎) ⊗
S'(y₍₁₎)) y₍₂₎`, the middle pair multiplied. As in `rightAdjointAction`, the transmuted `Δ'`, `S'`
and `ψ` are parameters and only the product is taken from `𝓗`.
Regime: any topological Hopf algebra `𝓗` over any field `k` and any `k⟦h⟧`-linear `Δ'`, `S'`, `ψ`.
Not claimed: that `(H, μ, Δ', S', ψ)` is a braided Hopf algebra. No law relating `Δ'`, `S'`, `ψ`
and the product is assumed; the source's `Υ` is the case of the transmutation of `𝓗` with the
braiding (17).
Regime: the source assumes `Δ'`, `S'` and `ψ` are the comultiplication, the antipode and the
braiding of the braided Hopf algebra `H`; here they are any `k⟦h⟧`-linear maps; recovered by
taking the transmuted comultiplication and antipode (19), (20) of `𝓗` and its braiding (17).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.15.2, unnumbered.
Catalogue: qt-def-braided-commutator. -/
def braidedCommutator (Δ' : H →ₗ[PowerSeries k] H ⊗̂[k] H) (S' : H →ₗ[PowerSeries k] H)
    (ψ : H ⊗̂[k] H →ₗ[PowerSeries k] H ⊗̂[k] H) : H ⊗̂[k] H →ₗ[PowerSeries k] H :=
  𝓗.ofCompletion.toLinearMap ∘ₗ map (LinearMap.mul' _ H ∘ₗ TensorProduct.map
      (LinearMap.mul' _ H ∘ₗ TensorProduct.map LinearMap.id (𝓗.mul ∘ₗ ψ ∘ₗ ι _ ∘ₗ
        TensorProduct.map S' S')) LinearMap.id ∘ₗ
      (TensorProduct.assoc _ H (H ⊗[PowerSeries k] H) H).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.assoc _ H H H).symm.toLinearMap ∘ₗ
      (TensorProduct.assoc _ H H (H ⊗[PowerSeries k] H)).toLinearMap) ∘ₗ
    tensorMap Δ' Δ'

/-- `(φ ⊗̂ φ)(x) = y` for a map `φ : H → H`: for every `n`, modulo `hⁿ` the element `x` is a finite
sum `∑ aᵢ ⊗ bᵢ` and `y` is `∑ φ(aᵢ) ⊗ φ(bᵢ)`.
The source writes `φ ⊗̂ φ` and names no such relation. It is this module's device: `φ` is not
`k⟦h⟧`-linear, so `tensorMap` does not apply. For the `φ` of a `MirrorHomomorphism` (semilinear
over `σ` with `σ(h) ∈ (h)`) it is meant as the graph of the continuous extension of `φ ⊗ φ`.
Regime: any function `φ`, not assumed additive or semilinear.
Not claimed: that the relation is single-valued or total. For the constant map `φ = 1` on
`H = k⟦h⟧` it relates `0` both to `0` and to `1 ⊗ 1`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, Definition 1.
Catalogue: qt-def-mirror-homomorphism. -/
def IsTensorSquareImage (φ : H → H) (x y : H ⊗̂[k] H) : Prop :=
  ∀ n : ℕ, ∃ (m : ℕ) (a b : Fin m → H),
    AdicCompletion.eval 𝔥 _ n x = AdicCompletion.eval 𝔥 _ n (ι _ (∑ i, a i ⊗ₜ b i)) ∧
    AdicCompletion.eval 𝔥 _ n y = AdicCompletion.eval 𝔥 _ n (ι _ (∑ i, φ (a i) ⊗ₜ φ (b i)))

variable (H) in
/-- A mirror homomorphism of `H` with R-matrix `R` and balanced element `g`: a ring endomorphism
`φ`, semilinear over a `k`-algebra endomorphism `σ` of `k⟦h⟧` with `σ(h) ∈ (h)` (so `φ` is
`k`-linear and h-adically continuous, but possibly `φ(h) = -h`), with `(φ ⊗̂ φ)(R) = R₂₁⁻¹`,
`(φ ⊗̂ φ)²(R) = R` and `φ(g) = g`.
Regime: narrower than the source in `φ`. The source asks an h-adically continuous `ℂ`-algebra
homomorphism; semilinearity over `σ` is this module's reading, under which `φ ⊗̂ φ` is read
through `IsTensorSquareImage`. Wider in `(H, R, g)`: `H` is any `k⟦h⟧`-algebra over any field
`k`, and `R ∈ H ⊗̂ H`, `g ∈ H` are arbitrary.
Not claimed: that `H` is a topological ribbon Hopf algebra, that `R` is a universal R-matrix or
that `g` is its balanced element; the source's mirror homomorphisms are the terms at such `R`
and `g`. Not claimed: that `scalarMap` is determined by `φ`; it is a field of the structure.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, Definition 1.
Catalogue: qt-def-mirror-homomorphism. -/
structure MirrorHomomorphism (R : H ⊗̂[k] H) (g : H) extends H →+* H where
  /-- The endomorphism `σ` of the scalars, `φ(c x) = σ(c) φ(x)`. -/
  scalarMap : PowerSeries k →+* PowerSeries k
  scalarMap_C : ∀ c : k, scalarMap (PowerSeries.C c) = PowerSeries.C c
  scalarMap_X_mem : scalarMap PowerSeries.X ∈ 𝔥
  map_smul_scalarMap : ∀ (c : PowerSeries k) (x : H), toFun (c • x) = scalarMap c • toFun x
  map_rMatrix : ∃ R' : H ⊗̂[k] H, IsTensorSquareImage toFun R R' ∧ IsTensorSquareImage toFun R' R ∧
    completedMul _ R' (map (TensorProduct.comm _ H H).toLinearMap R) = ι _ 1 ∧
    completedMul _ (map (TensorProduct.comm _ H H).toLinearMap R) R' = ι _ 1
  map_balanced : toFun g = g

end TopologicalHopfAlgebra

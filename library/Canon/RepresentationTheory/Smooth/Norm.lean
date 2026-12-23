import Canon.RepresentationTheory.Smooth.ParabolicLevi.Chamber
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Operations

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TensorProduct

namespace CategoryTheory.ModObj

variable {B : AlgebraicGeometry.Scheme.{u}} {G X Y : Over B} [GrpObj G] [ModObj G X]

/-- The action of the group scheme `G` on `X` preserves the fibres of `p : X → Y` (`G` acts on `X`
over `Y`): `p(gx) = p(x)` on `T`-points, i.e. `a ≫ p = pr₂ ≫ p` on `G × X`.
See more: clay-harmonic-analysis-trace-formula, §18.9, unnumbered, formula (18.9.1).
Catalogue: nt-def-group-acting-on-a-scheme-over-a-base-fiber-preserving-action. -/
def IsFiberPreserving (p : X ⟶ Y) : Prop :=
  ModObj.smul (M := G) (X := X) ≫ p = snd G X ≫ p

/-- The canonical morphism `G × X → X ×_Y X`, `(g, x) ↦ (gx, x)` on `T`-points, of a
fibre-preserving action.
See more: clay-harmonic-analysis-trace-formula, §18.9, unnumbered, formula (18.9.1).
Catalogue: nt-def-group-acting-on-a-scheme-over-a-base-fiber-preserving-action. -/
def actionGraph (p : X ⟶ Y) (h : IsFiberPreserving (G := G) p) :
    (G ⊗ X).left ⟶ pullback p.left p.left :=
  pullback.lift (ModObj.smul (M := G) (X := X)).left (snd G X).left
    (by simpa only [Over.comp_left] using congrArg CommaMorphism.left h)

end CategoryTheory.ModObj

/-- A reduced closed subscheme `Y` of `X = Spec A`, presented by finitely many generators
`f₁, …, f_r` of its ideal `I(Y)`, which is its own radical.
See more: clay-harmonic-analysis-trace-formula, §19.1.
Catalogue: nt-def-norm-n-y-measuring-distance-to-a-closed-subscheme. -/
structure ReducedClosedSubschemeGens (A : Type*) [CommRing A] where
  /-- The generators `f₁, …, f_r` of `I(Y)`. -/
  gens : Finset A
  /-- `I(Y) = (f₁, …, f_r)` is radical: `Y` is reduced. -/
  isRadical : (Ideal.span (gens : Set A)).IsRadical

/-- `N_Y(x) = sup {|f₁(x)|, …, |f_r(x)|}` for `x ∈ X(F) = Hom_F(A, F)`; it vanishes exactly on
`Y(F)`, and is `0` when `r = 0`.
See more: clay-harmonic-analysis-trace-formula, §19.1.
Catalogue: nt-def-norm-n-y-measuring-distance-to-a-closed-subscheme. -/
def ReducedClosedSubschemeGens.norm {F A : Type*} [NormedField F] [CommRing A] [Algebra F A]
    (Y : ReducedClosedSubschemeGens A) (x : A →ₐ[F] F) : ℝ :=
  (Y.gens.sup fun f => ‖x f‖₊ : NNReal)

/-- Generators `f₁, …, f_r` of `A` as an `F`-algebra, all vanishing at `x₀ ∈ X(F)`; they then
generate the maximal ideal `m = {f | f(x₀) = 0}` of `x₀`.
See more: clay-harmonic-analysis-trace-formula, §19.2.
Catalogue: nt-def-the-norm-n-x0-at-a-rational-point-built-from-algebra-generat. -/
structure VanishingAlgebraGenerators {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (x₀ : A →ₐ[F] F) where
  /-- The generators `f₁, …, f_r`. -/
  gens : Finset A
  /-- They generate `A` as an `F`-algebra. -/
  adjoin_eq_top : Algebra.adjoin F (gens : Set A) = ⊤
  /-- Each `f_i` vanishes at `x₀`. -/
  map_eq_zero : ∀ f ∈ gens, x₀ f = 0

/-- `N_{x₀}(x) = sup {|f₁(x)|, …, |f_r(x)|}`, the norm `N_{{x₀}}` built from algebra generators
vanishing at `x₀`.
See more: clay-harmonic-analysis-trace-formula, §19.2.
Catalogue: nt-def-the-norm-n-x0-at-a-rational-point-built-from-algebra-generat. -/
def VanishingAlgebraGenerators.norm {F A : Type*} [NormedField F] [CommRing A] [Algebra F A]
    {x₀ : A →ₐ[F] F} (g : VanishingAlgebraGenerators x₀) (x : A →ₐ[F] F) : ℝ :=
  (g.gens.sup fun f => ‖x f‖₊ : NNReal)

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A Weyl-group-invariant inner product on `a = X_*(A) ⊗_ℤ ℝ` (here `ℝ ⊗[ℤ] N`): a symmetric
positive definite `ℝ`-bilinear form invariant under the coreflections `s_α^∨`, which generate `W`.
See more: clay-harmonic-analysis-trace-formula, §18.11, unnumbered.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
structure WeylInvariantInnerProduct (P : RootPairing ι ℤ M N) where
  /-- The form `(·, ·)` on `a`. -/
  form : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] N)
  /-- Symmetry. -/
  symm : ∀ x y, form x y = form y x
  /-- Positive definiteness. -/
  pos : ∀ x, x ≠ 0 → 0 < form x x
  /-- Invariance under the coreflection `s_α^∨`, extended `ℝ`-linearly. -/
  coreflection : ∀ i x y, form ((P.coreflection i).toLinearMap.baseChange ℝ x)
    ((P.coreflection i).toLinearMap.baseChange ℝ y) = form x y

/-- The Cartan decomposition of a split group over a `p`-adic field `F` (`G(F)` abstract),
`X_*(A) = N`, the Borel `B ⊇ A` given by the base `b`: `K = G(O)`, `ν ↦ π^ν ∈ A(F)`, every
`g ∈ G(F)` lies in `K π^ν K` for exactly one dominant `ν`, and each simple reflection has a
representative in `K` (`N_G(A)(O) ↠ W`) conjugating `π^ν` to `π^{s_i^∨ ν}`.
See more: clay-harmonic-analysis-trace-formula, §18.11, unnumbered.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
structure CartanDecomposition {P : RootPairing ι ℤ M N} (b : P.Base) (G : Type*) [Group G] where
  /-- `K = G(O)`. -/
  K : Subgroup G
  /-- `ν ↦ π^ν = ν(π)`. -/
  uniformizerPow : Multiplicative N →* G
  /-- The Cartan decomposition: `G(F) = ⊔_{ν dominant} K π^ν K`. -/
  existsUnique : ∀ g : G, ∃! ν : N, b.IsDominantCocharacter ν ∧
    g ∈ DoubleCoset.doubleCoset (uniformizerPow (.ofAdd ν)) K K
  /-- Weyl representatives in `K`: for each `i` some `k ∈ K` has `k π^ν k⁻¹ = π^{s_i^∨ ν}`. -/
  weylRepresentative : ∀ i, ∃ k ∈ K, ∀ ν : N,
    k * uniformizerPow (.ofAdd ν) * k⁻¹ = uniformizerPow (.ofAdd (P.coreflection i ν))

namespace CartanDecomposition

variable {P : RootPairing ι ℤ M N} {b : P.Base} {G : Type*} [Group G] (D : CartanDecomposition b G)

/-- The dominant coweight `ν` with `g ∈ K π^ν K`.
See more: clay-harmonic-analysis-trace-formula, §18.11, unnumbered.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
def coweight (g : G) : N := (D.existsUnique g).exists.choose

/-- `‖g‖_G = exp ‖ν‖_E`, `ν` the dominant coweight of `g` and `‖ν‖_E = (1 ⊗ ν, 1 ⊗ ν)^{1/2}`.
See more: clay-harmonic-analysis-trace-formula, §18.11, unnumbered.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
def norm (Q : P.WeylInvariantInnerProduct) (g : G) : ℝ :=
  Real.exp √(Q.form (1 ⊗ₜ D.coweight g) (1 ⊗ₜ D.coweight g))

/-- The norm on `M\G`: `‖Mg‖_{M\G} = inf {‖mg‖_G | m ∈ M}`.
See more: clay-harmonic-analysis-trace-formula, §20.4 (20.4.1).
Catalogue: nt-def-the-quotient-norm-on-m-g-via-an-infimum-over-m. -/
def quotientNorm (Q : P.WeylInvariantInnerProduct) (H : Subgroup G) :
    Quotient (QuotientGroup.rightRel H) → ℝ :=
  Quotient.lift (fun g => ⨅ m : H, D.norm Q (m * g)) fun x y hxy => by
    replace hxy : y * x⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp hxy
    have e : ∀ m : H, D.norm Q (m * y) = D.norm Q ((m * ⟨y * x⁻¹, hxy⟩ : H) * x) := fun m => by
      simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one]
    simp only [e]
    exact ((Equiv.mulRight (⟨y * x⁻¹, hxy⟩ : H)).iInf_comp
      (g := fun m : H => D.norm Q (m * x))).symm

end CartanDecomposition

/-- Root coordinates on the unipotent radical `U(F)` of `P = MU` (`Ψ` the roots of `P`,
`R_U = unipotentRadicalRootSet Ψ`, finite): root subgroups `x_α : G_a ≅ U_α` make
`u ↦ (u_α)_{α ∈ R_U}` a bijection `U(F) → F^{R_U}` sending `e_U` to `0` and `x_α(t)` to `t` times
the `α`-th basis vector, the `u_α` being the components of `u` in the decomposition
`U = ∏_{α ∈ R_U} U_α` for some ordering of `R_U`: `u = ∏_α x_α(u_α)`;
`a ∈ A(F) = Hom(X^*(A), F^×)` acts on `U(F)` by conjugation, with `(a u a⁻¹)_α = α(a) u_α`.
See more: clay-harmonic-analysis-trace-formula, §19.4 (19.4.1)-(19.4.2).
Catalogue: nt-def-the-coordinate-function-n-eu-on-a-unipotent-radical-via-root. -/
structure UnipotentRootCoordinates (P : RootPairing ι ℤ M N) (Ψ : Set ι) (F U : Type*) [Field F]
    [Group U] where
  /-- `u ↦ (u_α)_{α ∈ R_U}`. -/
  coord : U ≃ (P.unipotentRadicalRootSet Ψ → F)
  /-- `e_U` has all coordinates `0`. -/
  coord_one : coord 1 = 0
  /-- `R_U` is finite. -/
  finite_rootSet : Finite (P.unipotentRadicalRootSet Ψ)
  /-- The root subgroups `x_α : G_a → U_α ⊆ U`. -/
  rootHom : P.unipotentRadicalRootSet Ψ → (Multiplicative F →* U)
  /-- `x_α(t)_α = t`. -/
  coord_rootHom_self : ∀ α t, coord (rootHom α (.ofAdd t)) α = t
  /-- `x_α(t)_β = 0` for `β ≠ α`. -/
  coord_rootHom_ne : ∀ α β t, β ≠ α → coord (rootHom α (.ofAdd t)) β = 0
  /-- The conjugation action `u ↦ a u a⁻¹` of `A(F) = Hom(X^*(A), F^×)` on `U(F)`. -/
  torusAct : (Multiplicative M →* Fˣ) →* MulAut U
  /-- `(a u a⁻¹)_α = α(a) u_α`. -/
  coord_torusAct : ∀ a u α,
    coord (torusAct a u) α = (a (.ofAdd (P.root α)) : F) * coord u α
  /-- `U = ∏_{α ∈ R_U} U_α` (19.4.1): for some ordering `α₁, …, α_n` of `R_U`, the element with
  coordinates `f` is `x_{α₁}(f α₁) ⋯ x_{α_n}(f α_n)`. -/
  exists_list_prod : ∃ l : List (P.unipotentRadicalRootSet Ψ), l.Nodup ∧ (∀ α, α ∈ l) ∧
    ∀ f, coord.symm f = (l.map fun α => rootHom α (.ofAdd (f α))).prod

/-- `N_{e_U}(u) = sup {|u_α| | α ∈ R_U}` (a finite supremum); `0` when `R_U = ∅`.
See more: clay-harmonic-analysis-trace-formula, §19.4 (19.4.1)-(19.4.2).
Catalogue: nt-def-the-coordinate-function-n-eu-on-a-unipotent-radical-via-root. -/
def UnipotentRootCoordinates.normAtOne {P : RootPairing ι ℤ M N} {Ψ : Set ι} {F U : Type*}
    [NormedField F] [Group U] (c : P.UnipotentRootCoordinates Ψ F U) (u : U) : ℝ :=
  ⨆ α, ‖c.coord u α‖

end RootPairing

/-- `V ⊆ X` is bounded modulo conjugation: some compact `C ⊆ X` meets the `G`-orbit of every
element of `V`, i.e. `V ⊆ G · C` (the source: `G(F)` acting on `𝔤` by `Ad`).
See more: clay-harmonic-analysis-trace-formula, §15.2, unnumbered.
Catalogue: nt-def-bounded-modulo-conjugation. -/
def MulAction.IsBoundedModuloConjugation (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] (V : Set X) : Prop :=
  ∃ C : Set X, IsCompact C ∧ ∀ v ∈ V, ∃ g : G, g • v ∈ C

/-- `f : X → Y` is locally bounded: every `x ∈ X` has a neighbourhood on which `f` is bounded.
See more: clay-harmonic-analysis-trace-formula, §17.13.
Catalogue: nt-def-locally-bounded-function. -/
def Function.IsLocallyBounded {X Y : Type*} [TopologicalSpace X] [Bornology Y] (f : X → Y) :
    Prop :=
  ∀ x, ∃ U ∈ nhds x, Bornology.IsBounded (f '' U)

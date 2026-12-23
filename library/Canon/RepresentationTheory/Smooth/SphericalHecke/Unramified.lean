import Canon.RepresentationTheory.Smooth.Coefficient
import Canon.RepresentationTheory.Smooth.SphericalHecke.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.LocallyConstant.Basic

open MeasureTheory Matrix

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The spherical vectors `V^K = {v ∈ V | ∀ k ∈ K, ρ(k) v = v}`: Mathlib's invariants of the
restriction of `ρ` to `K`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.3, prose.
See more: frenkel-langlands-loop-groups, §10.3.1, unnumbered, prose.
Catalogue: rt-def-unramified-representation. -/
noncomputable def sphericalVectors (ρ : Representation k G V) (K : Subgroup G) : Submodule k V :=
  invariants (ρ.comp K.subtype)

/-- A representation `π` of `G(K̂)` is unramified if it has a nonzero vector fixed by `K = G(Ô)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.3, prose.
See more: frenkel-langlands-loop-groups, §10.3.1, unnumbered, prose.
Catalogue: rt-def-unramified-representation. -/
def IsSphericalUnramified (ρ : Representation k G V) (K : Subgroup G) : Prop :=
  ρ.sphericalVectors K ≠ ⊥

/-- A smooth representation `(R, π)` of `G(F)` (every vector has an open stabiliser) is
unramified if `R^{K₀} ≠ 0`, `K₀ = G(O)`.
See more: frenkel-langlands-loop-groups, §10.3.1, unnumbered, prose.
Catalogue: rt-def-unramified-representation-2. -/
def IsSmoothUnramified [TopologicalSpace G] (ρ : Representation k G V) (K : Subgroup G) : Prop :=
  (∀ v : V, IsOpen {g : G | ρ g v = v}) ∧ ρ.IsSphericalUnramified K

/-- The matrix-coefficient map `u ↦ f_u`, `f_u(g) = ⟨u, π(g) v⟩`, for a pairing
`⟨ , ⟩ : V × V' → k` and a vector `v` of the representation `ρ'` on `V'` (the contragredient
`R_{γ⁻¹}` with `v` its `K₀`-fixed vector in the source).
See more: frenkel-langlands-loop-groups, §10.3.6, prose.
Catalogue: rt-con-matrix-coefficient-realization-representation. -/
def matrixCoefficient {V' : Type*} [AddCommGroup V'] [Module k V']
    (ρ' : Representation k G V') (B : V →ₗ[k] V' →ₗ[k] k) (v : V') : V →ₗ[k] G → k :=
  LinearMap.pi fun g => B.flip (ρ' g v)

end Representation

/-- `GL_n(O) ≤ GL_n(F)`: the invertible matrices over `F` with entries in `O` whose inverse
also has entries in `O` (the image of `GL_n(O) → GL_n(F)`).
See more: frenkel-lectures-langlands-cft, p. 31, prose.
Catalogue: rt-def-hecke-operators. -/
def Subring.generalLinearGroup (n : Type*) [Fintype n] [DecidableEq n] {F : Type*} [CommRing F]
    (O : Subring F) : Subgroup (GL n F) :=
  (GeneralLinearGroup.map O.subtype).range

/-- The fundamental cocharacter `t ↦ diag(t, …, t, 1, …, 1)` of `GL_n` (`t` in the first `i`
entries), so that `diag(ϖ, …, ϖ, 1, …, 1)` is its value at a uniformiser.
See more: frenkel-lectures-langlands-cft, p. 31, prose.
Catalogue: rt-def-hecke-operators. -/
def Matrix.GeneralLinearGroup.fundamentalCocharacter (F : Type*) [CommRing F] (n i : ℕ) :
    Fˣ →* GL (Fin n) F :=
  (Units.map (diagonalRingHom (Fin n) F).toMonoidHom).comp <| MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun j : Fin n => if (j : ℕ) < i then MonoidHom.id Fˣ else 1)

namespace Representation

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The Hecke operator `H_{i,x}`: the characteristic function of
`GL_n(O) diag(ϖ, …, ϖ, 1, …, 1) GL_n(O)` (`i` entries `ϖ`) acting on `GL_n(O)`-fixed vectors
by `v ↦ ∫ H_{i,x}(g) ρ(g) v dg`, which is `Representation.heckeAct` (`Σ_{gK} f(g) ρ(g) v`,
`vol(K) = 1`) restricted to `V^K`, where the sources apply it. `H_{1,x}, …, H_{n,x}, H_{n,x}⁻¹`
generate the spherical Hecke algebra; their eigenvalues on `v_x` are
`q^{i(n-i)/2} s_i(z₁, …, z_n)`.
See more: frenkel-lectures-langlands-cft, p. 31, prose.
Catalogue: rt-def-hecke-operators. -/
noncomputable def heckeOperatorGL {n : ℕ} {F : Type*} [Field F] (O : Subring F) (ϖ : Fˣ)
    (i : ℕ) (ρ : Representation k (GL (Fin n) F) V) :
    ρ.sphericalVectors (O.generalLinearGroup (Fin n)) → V :=
  fun v => ρ.heckeAct (O.generalLinearGroup (Fin n))
    ((O.generalLinearGroup (Fin n)).cocharacterIndicator k
      (GeneralLinearGroup.fundamentalCocharacter F n i) ϖ) v

/-- The local Hecke operators `H_{i,p} v = ∫_{M^i_2(Z_p)} ρ_p(g) v dg` of `GL_2(Q_p)`,
`i = 1, 2`, with `M^1_2 = GL_2(Z_p) diag(p, 1) GL_2(Z_p)` and
`M^2_2 = GL_2(Z_p) diag(p, p) GL_2(Z_p)`. For other `i`, `i = 0` gives the identity (the unit
`1_{GL_2(Z_p)}`) and `i ≥ 2` gives `H_{2,p}` again.
See more: frenkel-lectures-langlands-cft, equations (1.11)-(1.12), p. 22.
Catalogue: rt-def-hecke-operator. -/
noncomputable def heckeOperatorGL2 (p : ℕ) [Fact p.Prime] (i : ℕ)
    (ρ : Representation k (GL (Fin 2) ℚ_[p]) V) :
    ρ.sphericalVectors ((PadicInt.subring p).generalLinearGroup (Fin 2)) → V :=
  ρ.heckeOperatorGL (PadicInt.subring p)
    (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) i

/-- An irreducible representation `π_p` of `GL_2(Q_p)` is unramified if it has a nonzero vector
fixed by `GL_2(Z_p)`.
See more: frenkel-lectures-langlands-cft, p. 19, prose.
Catalogue: rt-def-unramified-representation-3. -/
def IsUnramifiedGL2 {k : Type*} [Field k] [Module k V] (p : ℕ) [Fact p.Prime]
    (ρ : Representation k (GL (Fin 2) ℚ_[p]) V) : Prop :=
  ρ.IsIrreducible ∧ ρ.IsSphericalUnramified ((PadicInt.subring p).generalLinearGroup (Fin 2))

end Representation

/-- The Frobenius conjugacy class `ν_x` of an unramified parameter `σ_x : W_{F_x} → ^LG`: the
class of `σ_x(Frob)`. Independent of the lift of `Frob` when `σ_x` kills inertia.
See more: frenkel-langlands-loop-groups, §10.5.1, unnumbered (p. 367, prose, equation (10.5-1)).
Catalogue: rt-def-satake-parameter. -/
def MonoidHom.frobeniusClassOf {W L : Type*} [Group W] [Group L] (σ : W →* L) (frob : W) :
    ConjClasses L :=
  ConjClasses.mk (σ frob)

namespace Subgroup

variable {G : Type*} [Group G] (K : Subgroup G) {R : Type*} [CommRing R]

/-- `S` is the spherical function for the character `χ` of `H(G, K)`: `K`-bi-invariant,
`S(1) = 1`, and `f ∗ S = χ(f) S` for all `f ∈ H(G, K)`. For `χ = χ_γ` this is `S_γ`.
Convention: with `Subgroup.heckeConv`, `(f ∗ S)(1) = Σ_{yK} f(y) S(y⁻¹)`, so the source's
(6.3) `∫_G f(x) S_γ(x) dx = χ_γ(f)` reads `∫_G f(x) S(x⁻¹) dx = χ(f)` here.
See more: fgkv-geometric-whittaker, §6.2, prose.
Catalogue: rt-def-spherical-function. -/
def IsSphericalFunction (χ : (G → R) → R) (S : G → R) : Prop :=
  (∀ k ∈ K, ∀ g, S (k * g) = S g) ∧ (∀ k ∈ K, ∀ g, S (g * k) = S g) ∧ S 1 = 1 ∧
    ∀ f ∈ K.heckeAlgebra R, K.heckeConv R f S = χ f • S

/-- `C(G(F)/K₀)`: the locally constant right `K₀`-invariant functions `φ` with
`φ ⋆ h = χ(h) φ` for all `h ∈ H(G, K₀)` (`χ = Tr(γ⁻¹, -)` through Satake in the
source).
See more: frenkel-langlands-loop-groups, formula (10.3-27), prose.
Catalogue: rt-def-spherical-hecke-eigenfunction-space. -/
def heckeEigenfunctions [TopologicalSpace G] (χ : (G → R) → R) : Set (G → R) :=
  {φ | IsLocallyConstant φ ∧ (∀ k ∈ K, ∀ g, φ (g * k) = φ g) ∧
    ∀ h ∈ K.heckeAlgebra R, K.heckeConv R φ h = χ h • φ}

/-- `W` is the Whittaker function for `χ`: right `K`-invariant, `W(1) = 1`, left
`(N, Ψ⁻¹)`-equivariant, `W(n g) = Ψ(n)⁻¹ W(g)`, and `W ⋆ f = χ(f) W` for `f ∈ H(G, K)`.
See more: fgkv-geometric-whittaker, §5.4, prose (before Theorem 5.3).
See more: fgv-whittaker-patterns, §4.13, unnumbered.
Catalogue: rt-def-whittaker-function. -/
def IsWhittakerFunction (N : Subgroup G) (Ψ : N →* Rˣ) (χ : (G → R) → R) (W : G → R) :
    Prop :=
  (∀ k ∈ K, ∀ g, W (g * k) = W g) ∧ W 1 = 1 ∧
    (∀ n : N, ∀ g, W (n * g) = ↑(Ψ n)⁻¹ * W g) ∧
    ∀ f ∈ K.heckeAlgebra R, K.heckeConv R W f = χ f • W

/-- `μ` is a Plancherel measure for the family of characters `γ ↦ χ_γ` of `H(G, K)` over `T`
(`^LT^u` in the source): for `f₁, f₂ ∈ H(G, K)`,
`∫_G f₁ conj(f₂) dg = ∫_T χ_γ(f₁) conj(χ_γ(f₂)) dμ(γ)`.
Transcription: fgkv (6.4) prints `∫_G f₁ f₂ = ∫ χ_γ(f₁) χ_γ(f₂) dμ` without
conjugation, which no measure satisfies for the characters of `GL₁` (`G/K = ℤ`:
`f₁ = δ₁`, `f₂ = δ₋₁` give `0` on the left, `∫ χ(δ₀)² dμ = 1` on the right). The
Hilbert-space form of Macdonald's formula [28] (1.5.1) is transcribed; (6.5)
`f(1) = ∫ χ_γ(f) dμ` still follows from it when `χ_γ(1_K) = 1`.
See more: fgkv-geometric-whittaker, §6.2, prose and formula (6.4), citing [28] (1.5.1).
Catalogue: rt-con-plancherel-measure. -/
def IsPlancherelMeasure {T : Type*} [MeasurableSpace T] (χ : T → (G → ℂ) → ℂ)
    (μ : Measure T) : Prop :=
  ∀ f₁ ∈ K.heckeAlgebra ℂ, ∀ f₂ ∈ K.heckeAlgebra ℂ,
    ∑ᶠ y : G ⧸ K, f₁ y.out * starRingEnd ℂ (f₂ y.out) =
      ∫ t, χ t f₁ * starRingEnd ℂ (χ t f₂) ∂μ

end Subgroup

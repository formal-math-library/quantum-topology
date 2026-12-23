import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

noncomputable section

namespace ComplementaryLemmas

/-- An unramified group `G = G(F)` over a nonarchimedean local field `F` with a hyperspecial
subgroup `K`, in the coordinates of Satake's theorem, beside its complex dual group `Ĝ`, on which
Frobenius acts by `θ`. `B = TN` is a Borel subgroup, `X = X_*(T)` and `ϖ` is a uniformiser. -/
structure SatakeDatum {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) {Ghat : Type*}
    [Group Ghat] (θ : MulAut Ghat) where
  /-- `K` is compact. -/
  isCompact_K : IsCompact (K : Set G)
  /-- `K` is open. -/
  isOpen_K : IsOpen (K : Set G)
  /-- The cocharacters `X_*(T)` of the maximal torus, which are the characters of `T̂`. -/
  X : Type
  [addCommGroup : AddCommGroup X]
  [free : Module.Free ℤ X]
  [finite : Module.Finite ℤ X]
  /-- Frobenius on `X_*(T)`. -/
  frob : X ≃+ X
  /-- The cocharacters over `F`: those of the maximal split torus `A` in `T`. -/
  A : AddSubgroup X
  mem_A (μ : X) : μ ∈ A ↔ frob μ = μ
  /-- The unipotent radical `N(F)`. -/
  N : Subgroup G
  /-- `μ ↦ μ(ϖ)`. -/
  value : Multiplicative A →* G
  /-- `μ(ϖ)` normalises `N(F)`. -/
  conj_mem (μ : Multiplicative A) : ∀ n ∈ N, value μ * n * (value μ)⁻¹ ∈ N
  /-- The Iwasawa decomposition: the `μ` with `g ∈ N μ(ϖ) K`. -/
  position : G → Multiplicative A
  position_mul (μ : Multiplicative A) : ∀ n ∈ N, ∀ k ∈ K, position (n * value μ * k) = μ
  exists_eq_mul (g : G) : ∃ n ∈ N, ∃ k ∈ K, g = n * value (position g) * k
  /-- The dual torus `T̂ = Hom(X_*(T), ℂˣ)` in `Ĝ`. -/
  torus : (Multiplicative X →* ℂˣ) →* Ghat
  torus_injective : Function.Injective torus
  torus_frob (t : Multiplicative X →* ℂˣ) :
    θ (torus t) = torus (t.comp (AddMonoidHom.toMultiplicative frob.symm.toAddMonoidHom))

namespace SatakeDatum

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} {Ghat : Type*} [Group Ghat]
  {θ : MulAut Ghat} (D : SatakeDatum K θ)

instance : AddCommGroup D.X := D.addCommGroup

instance : Module.Free ℤ D.X := D.free

instance : Module.Finite ℤ D.X := D.finite

/-- The modulus `δ_B(μ(ϖ))` of the Borel subgroup: the factor by which conjugation by `μ(ϖ)` changes
the volume of `N(F) ∩ K`. -/
def modulus (μ : Multiplicative D.A) : ℝ :=
  let U := K ⊓ D.N
  let V := U.map (MulAut.conj (D.value μ)).toMonoidHom
  U.relIndex V / V.relIndex U

/-- The spherical vector of the unramified principal series with parameter `t ∈ T̂`: the function
`n μ(ϖ) k ↦ δ_B(μ(ϖ))^{1/2} t(μ)`. -/
def sphericalVector (t : Multiplicative D.X →* ℂˣ) (g : G) : ℂ :=
  Real.sqrt (D.modulus (D.position g)) * t (.ofAdd (D.position g).toAdd)

/-- The Satake transform `f̂(t) = ∫_G f(y) φ_t(y) dy` of a spherical function `f`, where `K` has
volume `1`: the scalar by which `f` acts on the spherical vector `φ_t`. -/
def satake (f : G → ℂ) (t : Multiplicative D.X →* ℂˣ) : ℂ :=
  ∑ᶠ y : G ⧸ K, f y.out * D.sphericalVector t y.out

/-- `t ⋊ Frob` and `t' ⋊ Frob` are conjugate under `Ĝ`. -/
def IsConjugate (t t' : Multiplicative D.X →* ℂˣ) : Prop :=
  ∃ g : Ghat, g * D.torus t * (θ g)⁻¹ = D.torus t'

/-- Satake's theorem for the pair of `G` and `Ĝ`: the spherical functions are, by `f ↦ f̂`, the
finite sums `Σ c_μ t(μ)` over `μ ∈ X_*(A)` that depend on the class of `t ⋊ Frob` under `Ĝ` alone.
It holds when `Ĝ` is the dual group of `G`. -/
structure IsDual : Prop where
  satake_congr : ∀ f ∈ K.sphericalHeckeAlgebra ℂ, ∀ t t', D.IsConjugate t t' →
    D.satake f t = D.satake f t'
  satake_injective : ∀ f ∈ K.sphericalHeckeAlgebra ℂ, (∀ t, D.satake f t = 0) → f = 0
  satake_surjective : ∀ c : D.A →₀ ℂ, (∀ t t', D.IsConjugate t t' →
      (c.sum fun μ a => a * t (.ofAdd μ.1)) = c.sum fun μ a => a * t' (.ofAdd μ.1)) →
    ∃ f ∈ K.sphericalHeckeAlgebra ℂ, ∀ t, D.satake f t = c.sum fun μ a => a * t (.ofAdd μ.1)

end SatakeDatum

end ComplementaryLemmas

end

import Canon.AlgebraicGeometry.Group.Reductive.Split
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.NumberTheory.LocalField.Basic

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- `𝔾_m(R) = Rˣ` is commutative, so `X_*(𝔾_m)` and the apartment of `𝔾_m` are formed.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-apartment-bruhat-tits-building. -/
instance (R : CommAlgCat.{u} k) : IsMulCommutative ((multiplicativeGroup k).obj R) :=
  ⟨⟨fun a b => @mul_comm (R : Type u)ˣ _ a b⟩⟩

/-- `𝔾_m^n(R) = (Rˣ)^n` is commutative, so `X_*(𝔾_m^n)` and the apartment of `𝔾_m^n` (the
diagonal torus of `Sp_2n`) are formed.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-apartment-bruhat-tits-building. -/
instance (n : ℕ) (R : CommAlgCat.{u} k) : IsMulCommutative ((splitTorus k n).obj R) :=
  ⟨⟨fun a b => @mul_comm (Fin n → (R : Type u)ˣ) _ a b⟩⟩

variable (T : CommAlgCat.{u} k ⥤ GrpCat.{u}) [∀ R, IsMulCommutative (T.obj R)]

/-- The cocharacter lattice `X_*(T)` of `T` with commutative points: Canon's cocharacter group
`cocharacterGroup (toCommGrp T _)` (the natural families `Rˣ →* T(R)`, pointwise product),
written additively, `(λ + μ)(t) = λ(t) μ(t)`.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-apartment-bruhat-tits-building. -/
abbrev CocharacterLattice : Type (u + 1) :=
  Additive (cocharacterGroup (toCommGrp T fun _ a b => mul_comm' a b))

/-- The apartment `𝒜 = X_*(A) ⊗_ℤ ℝ` attached to the (maximal split) torus `A`, a real vector
space; for the diagonal torus of `Sp_2n(k)` it is `ℝ^n`.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-apartment-bruhat-tits-building. -/
abbrev Apartment : Type (u + 1) :=
  TensorProduct ℤ ℝ (CocharacterLattice T)

/-- A character `χ : A ⟶ 𝔾_m` as an element of Canon's character group `X^*(A) = characterGroup A`
(the family `(χ_R)_R`), where the group law of `X^*(A)` (sums of roots such as `β + α`) lives.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-relative-root-system. -/
def toCharacterGroup {A : CommAlgCat.{u} k ⥤ GrpCat.{u}} (χ : A ⟶ multiplicativeGroup k) :
    characterGroup A :=
  ⟨fun R => (χ.app R).hom, fun _ _ φ g => congrArg (fun h => h.hom g) (χ.naturality φ)⟩

/-- The relative root system `Φ(G, A)` of `ι : A → G` over an infinite field `k` (the source's
p-adic field; for a split torus `A`, `A(k)` is then Zariski-dense, so tests on `A(k)` are tests on
`A`): characters `χ : A → 𝔾_m`, `χ ≠ 1` on `A(k)`, with `Ad(a) X = a X a⁻¹ = χ(a) • X` for all
`a ∈ A(k)`, for some `X ≠ 0` in `Lie(G) ⊆ G(k[ε])`.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-relative-root-system. -/
def relativeRoots {k : Type u} [Field k] [Infinite k] {G A : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (ι : A ⟶ G) : Set (A ⟶ multiplicativeGroup k) :=
  {χ | (∃ a : A.obj (.of k k), (χ.app (.of k k)).hom a ≠ 1) ∧ ∃ X : lieAlgebra G, X ≠ 1 ∧
    ∀ a : A.obj (.of k k),
      let g := (G.map (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k)))).hom ((ι.app _).hom a)
      g * (X : G.obj (.of k (DualNumber k))) * g⁻¹ =
        ((Units.val (α := k) ((χ.app (.of k k)).hom a) • X : lieAlgebra G) : G.obj _)}

/-- The pairing of a character `χ : A → 𝔾_m` with `X_*(A)` through the valuation
`ν : kˣ → ℤ`, normalised at the uniformiser `ϖ` (`hν : ν(ϖ) = 1`, so `ν(k^×) = ℤ`):
`λ ↦ ν(χ(λ(ϖ)))`, additive in `λ` because the group law of `X_*(A)` is pointwise (it is `⟨λ, χ⟩`
once `End(𝔾_m) ≅ ℤ` is known).
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-affine-root-system. -/
def valuationPairing {A : CommAlgCat.{u} k ⥤ GrpCat.{u}} [∀ R, IsMulCommutative (A.obj R)]
    (ν : kˣ →* Multiplicative ℤ) (ϖ : kˣ) (_hν : ν ϖ = Multiplicative.ofAdd 1)
    (χ : A ⟶ multiplicativeGroup k) : CocharacterLattice A →+ ℤ where
  toFun l := Multiplicative.toAdd (ν ((χ.app (.of k k)).hom ((Additive.toMul l).1 (.of k k) ϖ)))
  map_zero' := by
    change Multiplicative.toAdd (ν ((χ.app (.of k k)).hom 1)) = 0
    erw [map_one, map_one]; rfl
  map_add' l m := by
    change Multiplicative.toAdd (ν ((χ.app (.of k k)).hom
      ((Additive.toMul l).1 (.of k k) ϖ * (Additive.toMul m).1 (.of k k) ϖ))) = _
    erw [map_mul, map_mul]; rfl

/-- The root `χ` read as a real linear functional on the apartment `𝒜 = X_*(A) ⊗ ℝ` through the
valuation `ν` normalised at the uniformiser `ϖ` (`hν : ν(ϖ) = 1`): `λ ⊗ r ↦ r · ν(χ(λ(ϖ)))`.
Clay's `Ψ(G, A, ν)`, facets and alcoves are `affineRoots`, `IsFacet` and `IsAlcove` of
`rootFunctional ν ϖ hν '' relativeRoots ι`.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-affine-root-system. -/
def rootFunctional {A : CommAlgCat.{u} k ⥤ GrpCat.{u}} [∀ R, IsMulCommutative (A.obj R)]
    (ν : kˣ →* Multiplicative ℤ) (ϖ : kˣ) (hν : ν ϖ = Multiplicative.ofAdd 1)
    (χ : A ⟶ multiplicativeGroup k) : Module.Dual ℝ (Apartment A) :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℝ _
    ((Int.castAddHom ℝ).toIntLinearMap ∘ₗ (valuationPairing ν ϖ hν χ).toIntLinearMap))

end AlgebraicGeometry.AffineGroupScheme

namespace BruhatTits

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The affine roots `Ψ = {γ + n | γ ∈ Φ, n ∈ ℤ}` of roots `Φ ⊆ V^*` on the apartment `V` (the
valuation normalised, `ν(k^×) = ℤ`): the affine functions `x ↦ γ(x) + n`.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
See more: fiebig-upper-bound-exceptional, §2.4, unnumbered.
Catalogue: nt-def-affine-root-system. -/
def affineRoots (Φ : Set (Module.Dual ℝ V)) : Set (V →ᵃ[ℝ] ℝ) :=
  {ψ | ∃ γ ∈ Φ, ∃ n : ℤ, ψ = γ.toAffineMap + AffineMap.const ℝ V (n : ℝ)}

/-- `F` is a facet of the polysimplicial decomposition of `V` cut out by the hyperplanes
`H_ψ = {ψ = 0}`, `ψ ∈ Ψ`: a class of `x ~ y ⟺ sign ψ(x) = sign ψ(y)` for every `ψ ∈ Ψ`.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
Catalogue: nt-def-facet-bruhat-tits-building. -/
def IsFacet (Φ : Set (Module.Dual ℝ V)) (F : Set V) : Prop :=
  ∃ x : V, F = {y | ∀ ψ ∈ affineRoots Φ, SignType.sign (ψ y) = SignType.sign (ψ x)}

/-- `F` is an alcove: a facet on which no affine root vanishes (for `0 ∉ Φ`, a maximal facet).
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
See more: bezrukavnikov-mirkovic-noncommutative-springer, p. 21, prose (before Theorem 1.6.3).
See more: lusztig-asterisque-101-q-analog, §2, unnumbered, prose.
Catalogue: nt-def-alcove-bruhat-tits-building. -/
def IsAlcove (Φ : Set (Module.Dual ℝ V)) (F : Set V) : Prop :=
  IsFacet Φ F ∧ ∀ ψ ∈ affineRoots Φ, ∀ x ∈ F, ψ x ≠ 0

end BruhatTits

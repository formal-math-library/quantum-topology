import Canon.RepresentationTheory.GeometricLanglands.Relative.SphericalVariety
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Irreducible

noncomputable section

open scoped Pointwise TensorProduct

namespace AlgebraicGroup

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The abstract Cartan `T = B/U` of `G ≤ GL(V)`: the Borel subgroup `B` modulo its unipotent
radical `U`, the (normal) subgroup of the unipotent elements `b` (`b - 1` nilpotent) of `B`.
Unipotence is intrinsic, `B` being a group of automorphisms of `V`. That `B` is a Borel is the
caller's obligation: for other `B` the quotient need not be a torus (`S₃` by permutation matrices).
See more: zhu-intro-affine-grassmannians, §0.3.5, prose.
See more: fock-goncharov-moduli-local-systems, p. 36-37, prose.
Catalogue: rt-def-abstract-cartan-subgroup. -/
abbrev AbstractCartan (B : Subgroup (LinearMap.GeneralLinearGroup k V)) : Type _ :=
  B ⧸ Subgroup.normalClosure
    {b : B | IsNilpotent (((b : LinearMap.GeneralLinearGroup k V) : Module.End k V) - 1)}

end AlgebraicGroup

namespace SphericalVariety

section Points

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `X` is spherical for the Borel subgroup `B`: `X` is irreducible and `B` has an open orbit.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.2, unnumbered (Example (a)).
Catalogue: rt-def-spherical-variety. -/
def IsSpherical {G : Type*} [Group G] (B : Subgroup G) (X : Type*) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  IrreducibleSpace X ∧ ∃ x : X, IsOpen (MulAction.orbit B x)

/-- The universal Cartan `A_X = B/(B_{x₀}U)` of `X`, for `x₀` in the open `B`-orbit `X°`, with
`B ≤ GL(V)` acting on `X` (the restriction of the `G`-action): the torus acting simply transitively
on `X°/U(X)`, a quotient of `T = B/U`. That `B` is a Borel and `x₀ ∈ X°` are the caller's
obligations.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered, eq. (4.5).
Catalogue: rt-con-universal-cartan-spherical-variety. -/
abbrev UniversalCartan (B : Subgroup (LinearMap.GeneralLinearGroup k V)) {X : Type*}
    [MulAction B X] (x₀ : X) : Type _ :=
  B ⧸ Subgroup.normalClosure
    ({b : B | IsNilpotent (((b : LinearMap.GeneralLinearGroup k V) : Module.End k V) - 1)} ∪
      (MulAction.stabilizer B x₀ : Set B))

end Points

variable (G : Type*) [Group G] (A : Type*) [CommRing A] [MulSemiringAction G A]

/-- The colors of `X = Spec A`: the irreducible `B`-stable divisors that are not `G`-stable, i.e.
the height-one primes `p` of `A` with `b • p = p` for `b ∈ B` and `g • p ≠ p` for some `g ∈ G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose.
Catalogue: rt-def-color. -/
def colors (B : Subgroup G) : Set (Ideal A) :=
  {p | p.IsPrime ∧ p.height = 1 ∧ (∀ b ∈ B, b • p = p) ∧ ∃ g : G, g • p ≠ p}

variable {G A}

/-- The map `r` of the diagram of colors: `D ↦ {α | P_α moves D}` (equivalently `DP_α ⊇ X°`), for
the minimal parabolics `P_α ⊇ B`, `α ∈ Δ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose and diagram.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
def colorRoots {B : Subgroup G} {ι : Type*} (P : ι → Subgroup G) (D : colors G A B) : Set ι :=
  {i | ∃ g ∈ P i, g • D.1 ≠ D.1}

variable (k K : Type*) [Field k] [Field K] [Algebra k K] [MulSemiringAction G K]

omit [MulSemiringAction G A] in
/-- The graph of `v̌`: `φ ∈ X_*(A_X)` is the valuation `f ↦ ord_p f` on `K^(B)` of the prime divisor
`p` of `X = Spec A`, `K = Frac A`, i.e. `v(f) = exp(-φ f)` for a prime-divisor valuation `v` of
centre `p`. `X` is a `k`-variety: `k → A → K` is a scalar tower, so the constants `kˣ` lie in
`A` and every such `v` is `1` on them. That `A → K` is `G`-equivariant is the caller's obligation.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose and diagram.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
def IsDivisorCocharacter [Algebra A K] [IsFractionRing A K] [Algebra k A] [IsScalarTower k A K]
    (B : Subgroup G) (p : Ideal A) (φ : CocharacterLattice k K B) : Prop :=
  ∃ v : Valuation K (WithZero (Multiplicative ℤ)), IsPrimeDivisorValuation A v ∧
    (∀ a : A, v (algebraMap A K a) < 1 ↔ a ∈ p) ∧
    ∀ f : eigenfunctions k K B, v ((f : Kˣ) : K) = WithZero.exp (-φ (Additive.ofMul ↑f))

/-- The map `v̌ : D ↦ v̌_D ∈ X_*(A_X)` of the diagram of colors, chosen from its graph, for
`K = Frac A` and a scalar tower `k → A → K` (`A → K` `G`-equivariant: the caller's obligation).
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose and diagram.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
def colorCocharacter [Algebra A K] [IsFractionRing A K] [Algebra k A] [IsScalarTower k A K]
    {B : Subgroup G} (D : colors G A B) : CocharacterLattice k K B :=
  Classical.epsilon (IsDivisorCocharacter k K B D.1)

/-- The logarithmic differential `f ↦ d log f = f⁻¹ df : Kˣ → Ω_{K/k}`, a homomorphism.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose.
Catalogue: rt-con-g-equivariant-map-x-t-x-borel-eigenfunctions. -/
def logDifferential : Kˣ →* Multiplicative Ω[K⁄k] where
  toFun f := Multiplicative.ofAdd (((f⁻¹ : Kˣ) : K) • KaehlerDifferential.D k K f)
  map_one' := by
    simp only [inv_one, Units.val_one, Derivation.map_one_eq_zero, smul_zero, ofAdd_zero]
  map_mul' f g := by
    have hf := f.ne_zero
    have hg := g.ne_zero
    simp only [Units.val_inv_eq_inv_val, Units.val_mul, Derivation.leibniz, smul_add, smul_smul]
    rw [← ofAdd_add, add_comm]
    congr 3 <;> field_simp

/-- `χ ↦ d log f_χ` on `X^*(A_X) = K^(B)/k^×` (constants have `d log c = 0`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose.
Catalogue: rt-con-g-equivariant-map-x-t-x-borel-eigenfunctions. -/
def weightLogDifferential (B : Subgroup G) : WeightLattice k K B →* Multiplicative Ω[K⁄k] :=
  QuotientGroup.lift _ ((logDifferential k K).comp (eigenfunctions k K B).subtype) (by
    rintro f ⟨c, hc⟩
    have hc' : ((f : Kˣ) : K) = algebraMap k K c := (congrArg Units.val hc).symm
    change Multiplicative.ofAdd (((f : Kˣ)⁻¹ : Kˣ) • KaehlerDifferential.D k K ((f : Kˣ) : K)) = 1
    rw [hc', Derivation.map_algebraMap, smul_zero, ofAdd_zero])

/-- The map `a*_X = k ⊗ X^*(A_X) → Ω_{K/k}`, `c ⊗ χ ↦ c d log f_χ`: the map `a*_X × X° → T*X`
at the generic point of `X°` (`⊗` over `ℕ`, which for abelian groups is `⊗` over `ℤ`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose.
Catalogue: rt-con-g-equivariant-map-x-t-x-borel-eigenfunctions. -/
def aStarLogDifferential (B : Subgroup G) :
    k ⊗[ℕ] Additive (WeightLattice k K B) →ₗ[k] Ω[K⁄k] :=
  (MonoidHom.toAdditiveLeft (weightLogDifferential k K B)).toNatLinearMap.liftBaseChange k

/-- The little Weyl group `W_X`: the linear automorphisms `w` of `a*_X` over the Chevalley map
`π : a*_X → c*_X` (`π ∘ w = π`), the group with `a*_X / W_X = c*_X`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose.
Catalogue: rt-def-little-weyl-group. -/
def littleWeylGroup {V C : Type*} [AddCommGroup V] [Module k V] (π : V → C) :
    Subgroup (V ≃ₗ[k] V) where
  carrier := {w | ∀ v, π (w v) = π v}
  one_mem' _ := rfl
  mul_mem' {w w'} hw hw' v := (hw (w' v)).trans (hw' v)
  inv_mem' {w} hw v := by
    rw [← hw (w⁻¹ v)]
    exact congrArg π (w.apply_symm_apply v)

end SphericalVariety

namespace SymplecticVariety

variable {R : Type*} [CommRing R] (H2 H4 : AddSubgroup R) (c₂ : R)

/-- `M` is strongly anomaly free: `c₂(TM) = 0` in `H^4_G(M, ℤ) ⊗ ℤ/2`, i.e. `c₂ ∈ 2 H^4`, for
`R = H^*_G(M, ℤ)` with degree-`4` part `H4`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 5.1.2.
Catalogue: rt-def-anomaly-free-strongly-anomaly-free-symplectic-g-variety. -/
def IsStronglyAnomalyFree : Prop := ∃ γ ∈ H4, c₂ = 2 • γ

/-- `M` is anomaly free: `c₂(TM) ≡ β²` mod `2` for an integral `β ∈ H^2_G(M, ℤ)`, i.e.
`c₂ - β² ∈ 2 H^4`, for `R = H^*_G(M, ℤ)` with degree-`2` and degree-`4` parts `H2`, `H4`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 5.1.2.
Catalogue: rt-def-anomaly-free-strongly-anomaly-free-symplectic-g-variety. -/
def IsAnomalyFree : Prop := ∃ β ∈ H2, ∃ γ ∈ H4, c₂ = β ^ 2 + 2 • γ

end SymplecticVariety

namespace HahnSeries

variable (k : Type*) [Field k]

/-- The valuation `val : k((t))ˣ → ℤ`, the order in `t`, so that `val t = 1`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.4, prose, formula (7.12).
Catalogue: rt-con-degree-map-deg-automorphic-shearing. -/
def orderUnitsHom : (HahnSeries ℤ k)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (u : HahnSeries ℤ k).order
  map_one' := by rw [Units.val_one, order_one, ofAdd_zero]
  map_mul' u v := by rw [Units.val_mul, order_mul u.ne_zero v.ne_zero, ofAdd_add]

end HahnSeries

namespace GeometricLanglands

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ]

/-- The degree `deg_η = val ∘ η : G(F) → G_m(F) → ℤ` of the eigencharacter `η`, `F = k((t))`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.4, prose, formula (7.12).
Catalogue: rt-con-degree-map-deg-automorphic-shearing. -/
def degreeMap (η : Γ →* (HahnSeries ℤ k)ˣ) : Γ →* Multiplicative ℤ :=
  (HahnSeries.orderUnitsHom k).comp η

end GeometricLanglands

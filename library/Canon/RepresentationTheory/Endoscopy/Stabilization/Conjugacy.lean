import Canon.RepresentationTheory.Endoscopy.Kappa
import Canon.RepresentationTheory.Endoscopy.StableConjugacy
import Canon.NumberTheory.Automorphic.TraceFormula.Setup
import Canon.NumberTheory.ClassFieldTheory.ClassFormation
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Algebra.Group.Basic

universe u

open CategoryTheory

noncomputable section

namespace Subgroup

variable {G L : Type*} [Group G] [MulAction G L]

/-- The map `β : (T\G) × 𝔱 → 𝔤`, `β(Tg, X) = g⁻¹Xg = g⁻¹ • X`, defined on right cosets because
`T` fixes `𝔱` pointwise (`h𝔱`); it is `G`-equivariant: `β(Tgh, X) = h⁻¹ • β(Tg, X)`.
See more: clay-harmonic-analysis-trace-formula, §7.2, unnumbered (equation 7.2.1), p. 422.
Catalogue: nt-con-the-map-g-x-g-1-xg. -/
def cosetConjMap (T : Subgroup G) (𝔱 : Set L) (h𝔱 : ∀ t ∈ T, ∀ X ∈ 𝔱, t • X = X) :
    Quotient (QuotientGroup.rightRel T) × 𝔱 → L :=
  fun p => p.1.liftOn' (fun g => g⁻¹ • (p.2 : L)) fun a b hab => by
    have hX := h𝔱 _ (T.inv_mem (QuotientGroup.rightRel_apply.1 hab)) _ p.2.2
    calc a⁻¹ • (p.2 : L) = a⁻¹ • ((b * a⁻¹)⁻¹ • (p.2 : L)) := by rw [hX]
      _ = b⁻¹ • (p.2 : L) := by rw [smul_smul, mul_inv_rev, inv_inv, inv_mul_cancel_left]

end Subgroup

namespace LieSubalgebra

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

/-- The Weyl discriminant `D(X) = det(ad X ; 𝔤/𝔱)` of `X ∈ 𝔱`, the determinant of `dβ` at `(1, X)`:
`ad X` preserves the subalgebra `𝔱` and so acts on `𝔤/𝔱`.
See more: clay-harmonic-analysis-trace-formula, §7.2, unnumbered (equation 7.2.2), p. 422.
Catalogue: nt-def-weyl-discriminant-3. -/
def weylDiscriminant (t : LieSubalgebra F L) (X : t) : F :=
  LinearMap.det (t.toSubmodule.mapQ t.toSubmodule (LieAlgebra.ad F L X) fun _ => t.lie_mem X.2)

end LieSubalgebra

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable]

variable {k : Type u} [Field k] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The deeper congruence subgroup `A(R)^+ = {a | ν(χ(a) - 1) > 0 ∀ χ ∈ X^*(A)}` of `A(k)`, for the
valuation `v` of `k` written multiplicatively (`v(χ(a) - 1) < 1`).
See more: clay-harmonic-analysis-trace-formula, §3.2, prose, p. 534.
Catalogue: nt-def-deeper-congruence-subgroup-a-r-of-the-torus. -/
def deeperCongruenceSubgroup (A : CommAlgCat.{u} k ⥤ GrpCat.{u}) (v : Valuation k Γ₀) :
    Subgroup (A.obj (.of k k)) where
  carrier := {a | ∀ χ : A ⟶ multiplicativeGroup k,
    v (Units.val (α := k) ((χ.app (.of k k)).hom a) - 1) < 1}
  one_mem' χ := by
    rw [map_one]
    exact (show v (((1 : kˣ) : k) - 1) < 1 by
      simp only [Units.val_one, sub_self, map_zero, zero_lt_one])
  mul_mem' {a b} ha hb χ := by
    have key (x y : kˣ) (hx : v ((x : k) - 1) < 1) (hy : v ((y : k) - 1) < 1) :
        v (((x * y : kˣ) : k) - 1) < 1 := by
      have h1 := v.map_one_add_of_lt hx
      rw [add_sub_cancel] at h1
      rw [Units.val_mul, show (x : k) * y - 1 = x * (y - 1) + (x - 1) by ring]
      refine v.map_add_lt ?_ hx
      rwa [map_mul, h1, one_mul]
    rw [map_mul]; exact key _ _ (ha χ) (hb χ)
  inv_mem' {a} ha χ := by
    have key (x : kˣ) (hx : v ((x : k) - 1) < 1) : v (((x⁻¹ : kˣ) : k) - 1) < 1 := by
      have h1 := v.map_one_add_of_lt hx
      rw [add_sub_cancel] at h1
      rw [Units.val_inv_eq_inv_val, show (x : k)⁻¹ - 1 = -((x : k)⁻¹ * (x - 1)) by
        rw [mul_sub, inv_mul_cancel₀ x.ne_zero, mul_one, neg_sub], Valuation.map_neg, map_mul,
        map_inv₀, h1, inv_one, one_mul]
      exact hx
    rw [map_inv]; exact key _ (ha χ)

end AlgebraicGeometry.AffineGroupScheme

namespace DirectSum

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] {B : V → Type*}
  [∀ v, AddCommGroup (B v)] [∀ v, Module R (B v)]

/-- The cokernel of the diagonal map `A → ⊕_v B_v`, `a ↦ (loc_v a)_v`: `⊕_v B_v` modulo the
families `(b_v)` with `b_v = loc_v a` for one `a` and all `v`.
See more: clay-harmonic-analysis-trace-formula, (27.5), p. 197.
See more: arthur-intro-trace-formula, (27.5), §27, p. 197.
Catalogue: nt-con-characterization-of-the-cokernel-coker-1-f-t-via-tate-nakaya. -/
abbrev diagonalCoker (loc : ∀ v, A →ₗ[R] B v) : Type _ :=
  (⨁ v, B v) ⧸ (LinearMap.range (LinearMap.pi loc)).comap (coeFnLinearMap R)

end DirectSum

namespace GaloisCohomology

variable {Γ 𝒢 : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] (ρ : Γ →* MulAut 𝒢)

/-- `D(T) = D(T/k) = ker(H¹(k, T) → H¹(k, G))`: the classes of `H¹(Γ, T(k̄))` whose image in the
pointed set `H¹(Γ, G(k̄))` is the class of the trivial cocycle.
See more: arthur-intro-trace-formula, (27.4), §27, p. 196.
See more: clay-harmonic-analysis-trace-formula, (27.4), p. 196.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered, p. 196.
Catalogue: nt-def-the-kernel-d-t-and-subgroup-e-t-classifying-rational-conjuga. -/
def kernelToGroup (T : Subgroup 𝒢) : Set (H1 ρ T) :=
  {x | H1.map ρ (le_top : T ≤ ⊤) x = Quotient.mk _ ⟨1, by exact IsLocallyConstant.const 1,
    fun _ => trivial, fun σ τ => by simp only [Pi.one_apply, map_one, mul_one]⟩}

/-- `E(T) = E(T/k) = im(H¹(k, T_sc) → H¹(k, T))`, `T_sc = π⁻¹(T)` for `π : G_sc(k̄) → G(k̄)`
equivariant for the Galois actions `ρsc`, `ρ`; cocycles are pushed forward along `π`.
See more: arthur-intro-trace-formula, (27.4), §27, p. 196.
See more: clay-harmonic-analysis-trace-formula, (27.4), p. 196.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered, p. 196.
Catalogue: nt-def-the-kernel-d-t-and-subgroup-e-t-classifying-rational-conjuga. -/
def imageFromSimplyConnected {𝒢sc : Type*} [Group 𝒢sc] {ρsc : Γ →* MulAut 𝒢sc} (π : 𝒢sc →* 𝒢)
    (hπ : ∀ σ x, π (ρsc σ x) = ρ σ (π x)) (T : Subgroup 𝒢) : Set (H1 ρ T) :=
  {x | ∃ y : H1 ρsc (T.comap π), @Quotient.map _ _ (cohomologous ρsc _) (cohomologous ρ T)
    (fun c => ⟨fun σ => π (c.1 σ), c.2.1.comp π, fun σ => c.2.2.1 σ, fun σ τ => by
      show π (c.1 (σ * τ)) = π (c.1 σ) * ρ σ (π (c.1 τ)); rw [c.2.2.2 σ τ, map_mul, hπ]⟩)
    (fun _ _ ⟨a, ha, e⟩ => ⟨π a, ha, fun σ => by
      show π _ = (π a)⁻¹ * π _ * ρ σ (π a); rw [e σ, map_mul, map_mul, map_inv, hπ]⟩) y = x}

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {V : Type*}
  {Γv : V → Type} [∀ v, Group (Γv v)] [∀ v, TopologicalSpace (Γv v)]
  [∀ v, IsTopologicalGroup (Γv v)]

/-- `coker¹(F, T) = coker(H¹(F, T) → ⊕_v H¹(F_v, T))` (27.5): `H¹(F, T) = H¹(Γ, M)`, `M = T(F̄)`,
localised along `f v : Γ_v → Γ` and `φ v : T(F̄) → T(F̄_v)`.
See more: clay-harmonic-analysis-trace-formula, (27.5), p. 197.
See more: arthur-intro-trace-formula, (27.5), §27, p. 197.
Catalogue: nt-con-characterization-of-the-cokernel-coker-1-f-t-via-tate-nakaya. -/
abbrev cokerOne (M : DiscreteRep ℤ Γ) (Mv : ∀ v, DiscreteRep ℤ (Γv v)) (f : ∀ v, Γv v →ₜ* Γ)
    (φ : ∀ v, Rep.res (f v).toMonoidHom M.obj ⟶ (Mv v).obj) : Type _ :=
  DirectSum.diagonalCoker fun v => (DiscreteRep.cohomologyMap (f v) (φ v) 1).hom

end GaloisCohomology

namespace Endoscopy

variable {Γ T : Type*} [Group Γ] [CommGroup T] (ρ : Γ →* MulAut T)

/-- The coboundary `x ↦ (σ ↦ x⁻¹ σ(x))` on the dual torus `T̂`, a homomorphism (`T̂` commutative);
its value at a lift `x` of `x̄ ∈ (T̂/Z)^Γ` is the cocycle of the connecting image of `x̄`.
See more: arthur-intro-trace-formula, §27, p. 197, unnumbered.
Catalogue: nt-def-the-groups-k-t-f-v-and-k-t-f-refining-the-tate-nakayama-desc. -/
def dualCoboundary : T →* (Γ → T) where
  toFun x σ := x⁻¹ * ρ σ x
  map_one' := funext fun σ => by simp only [inv_one, map_one, mul_one, Pi.one_apply]
  map_mul' x y := funext fun σ => by
    simp only [Pi.mul_apply, map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _

/-- `(T̂/Z)^Γ`: the image in `T̂/Z` of the `x` with `x⁻¹ σ(x) ∈ Z` for every `σ ∈ Γ`.
See more: arthur-intro-trace-formula, §27, p. 197, unnumbered.
Catalogue: nt-def-the-groups-k-t-f-v-and-k-t-f-refining-the-tate-nakayama-desc. -/
def fixedQuotient (Z : Subgroup T) : Subgroup (T ⧸ Z) :=
  Subgroup.map (QuotientGroup.mk' Z) ((Subgroup.pi Set.univ fun _ => Z).comap (dualCoboundary ρ))

/-- `K(T/F)`: the elements of `π₀((T̂/Z(Ĝ))^Γ)` represented by an `x̄` whose image in `H¹(Γ, Z)`
is trivial on every decomposition group `D v` (`x⁻¹ σ(x) = z⁻¹ σ(z)` on `D v`, some `z ∈ Z`).
`K(T/F_v)` is the case `Γ = Γ_v`, `V = Unit`, `D = ⊤`.
See more: arthur-intro-trace-formula, §27, p. 197, unnumbered.
Catalogue: nt-def-the-groups-k-t-f-v-and-k-t-f-refining-the-tate-nakayama-desc. -/
def kottwitzK [TopologicalSpace T] [IsTopologicalGroup T] (Z : Subgroup T) {V : Type*}
    (D : V → Subgroup Γ) :
    Subgroup (fixedQuotient ρ Z ⧸ Subgroup.connectedComponentOfOne (fixedQuotient ρ Z)) :=
  Subgroup.map (QuotientGroup.mk' _) ((((Subgroup.pi Set.univ fun _ => Z).comap (dualCoboundary ρ) ⊓
    ⨅ v, (Z.map (dualCoboundary ρ) ⊔ Subgroup.pi (D v) fun _ => ⊥).comap (dualCoboundary ρ)).map
      (QuotientGroup.mk' Z)).subgroupOf (fixedQuotient ρ Z))

end Endoscopy

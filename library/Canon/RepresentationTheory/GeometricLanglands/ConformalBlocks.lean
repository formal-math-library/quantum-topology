import Canon.RepresentationTheory.GeometricLanglands.LocSys.Betti
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Topology.UnitInterval

universe u v w

open CategoryTheory Limits

noncomputable section

namespace LieModule

open TensorProduct

variable (k : Type u) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra k 𝔤] {L : ι → Type u} [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra k (L i)] (ρ : ∀ i, 𝔤 →ₗ⁅k⁆ L i) (M : ι → Type u) [∀ i, AddCommGroup (M i)]
  [∀ i, Module k (M i)] [∀ i, LieRingModule (L i) (M i)]

/-- The space of conformal blocks `C_A(M₁, …, Mₙ)`: the linear functionals `φ` on `⨂ᵢ Mᵢ`
invariant under the Lie algebra `𝔤` of chiral fields of `A` on the curve minus the points `xᵢ`,
where `ξ ∈ 𝔤` acts on `⨂ᵢ Mᵢ` by the Leibniz rule through its expansions `ρ i ξ ∈ L i` in the
local chiral Lie algebras at the points, the `Mᵢ` being Lie modules over `k` (the Ward
identities): for all `ξ` and pure tensors, `∑ᵢ φ(v₁ ⊗ ⋯ ⊗ ρᵢ(ξ)·vᵢ ⊗ ⋯ ⊗ vₙ) = 0`.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §7.2, pp. 76–77.
Catalogue: rt-def-space-conformal-blocks. -/
def conformalBlocks [∀ i, LieModule k (L i) (M i)] :
    Submodule k ((⨂[k] i, M i) →ₗ[k] k) where
  carrier := {φ | ∀ (ξ : 𝔤) (v : ∀ i, M i),
    ∑ i, φ (PiTensorProduct.tprod k (Function.update v i ⁅ρ i ξ, v i⁆)) = 0}
  add_mem' ha hb ξ v := by
    simp only [LinearMap.add_apply, Finset.sum_add_distrib, ha ξ v, hb ξ v,
      add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, LinearMap.zero_apply, Finset.sum_const_zero, implies_true]
  smul_mem' c φ hφ ξ v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, hφ ξ v,
      mul_zero]

/-- Membership in `conformalBlocks` is the Ward identity on pure tensors.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §7.2, pp. 76–77.
Catalogue: rt-def-space-conformal-blocks. -/
@[simp] theorem mem_conformalBlocks [∀ i, LieModule k (L i) (M i)]
    (φ : (⨂[k] i, M i) →ₗ[k] k) :
    φ ∈ conformalBlocks k 𝔤 ρ M ↔ ∀ (ξ : 𝔤) (v : ∀ i, M i),
      ∑ i, φ (PiTensorProduct.tprod k (Function.update v i ⁅ρ i ξ, v i⁆)) = 0 :=
  Iff.rfl

end LieModule

namespace AlgebraicGeometry.bettiLocalSystems

variable {C : Type*} [Category C] (G : C ⥤ GrpCat.{v})

/-- Restriction of Betti local systems along a continuous map `f : X → Y`: the morphism of
prestacks `Loc_Ǧ(Y) → Loc_Ǧ(X)` which on `c`-points precomposes a functor `Π₁Y ⥤ BǦ(c)` with
`Π₁(f)`.
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def restrict {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    bettiLocalSystems G Y ⟶ bettiLocalSystems G X where
  app _ := ((Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map f)).toCatHom
  naturality _ _ _ := rfl

end AlgebraicGeometry.bettiLocalSystems

namespace TopCat

open AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory

/-- A closed loop `γ(θ) = tube (θ, 0)` in `S` with trivial normal bundle, presented by an open
embedding of the annulus `S¹ × ℝ` (its tubular neighbourhood).
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
structure FramedLoop (S : TopCat.{u}) where
  /-- The tubular neighbourhood `S¹ × ℝ ↪ S`. -/
  tube : C(Real.Angle × ℝ, S)
  /-- The tubular neighbourhood is an open embedding: `tube` is injective and open, so `γ` has a
  trivial normal bundle and the band `tube (S¹ × ℝ)` is open in `S`. -/
  isOpenEmbedding : Topology.IsOpenEmbedding tube

namespace FramedLoop

variable {S : TopCat.{u}} (γ : FramedLoop S)

/-- The open solid torus of radius `1/4` around `γ × {1/2}` in `S × [0, 1]`.
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def solidTorus : Set (S × unitInterval) :=
  {p | ∃ θ x, γ.tube (θ, x) = p.1 ∧ x ^ 2 + ((p.2 : ℝ) - 1 / 2) ^ 2 < 1 / 16}

/-- The 3-manifold `(S × [0, 1]) ∖ solidTorus`, with boundary `S ⊔ S ⊔ T²`.
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def complement : TopCat.{u} := TopCat.of {p : S × unitInterval // p ∉ γ.solidTorus}

/-- The boundary component `S × {0}`.
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def bottom : C(S, γ.complement) :=
  have h (s : S) : (s, (0 : unitInterval)) ∉ γ.solidTorus := by
    rintro ⟨θ, x, -, h⟩
    norm_num only [Set.Icc.coe_zero, zero_sub] at h
    nlinarith [sq_nonneg x]
  ⟨fun s => ⟨(s, 0), h s⟩, (continuous_id.prodMk continuous_const).subtype_mk h⟩

/-- The boundary component `S × {1}`.
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def top : C(S, γ.complement) :=
  have h (s : S) : (s, (1 : unitInterval)) ∉ γ.solidTorus := by
    rintro ⟨θ, x, -, h⟩
    norm_num only [Set.Icc.coe_one] at h
    nlinarith [sq_nonneg x]
  ⟨fun s => ⟨(s, 1), h s⟩, (continuous_id.prodMk continuous_const).subtype_mk h⟩

/-- The boundary torus `T² = γ × S¹ → ∂(solid torus)`,
`(θ, φ) ↦ (tube(θ, cos φ / 4), 1/2 + sin φ / 4)`.
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def torus : C(Real.Angle × Real.Angle, γ.complement) :=
  have hI (φ : Real.Angle) : 1 / 2 + Real.Angle.sin φ / 4 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [Real.Angle.cos_sq_add_sin_sq φ, sq_nonneg (Real.Angle.cos φ)]
  have hT (p : Real.Angle × Real.Angle) :
      (γ.tube (p.1, Real.Angle.cos p.2 / 4), (⟨_, hI p.2⟩ : unitInterval)) ∉ γ.solidTorus := by
    rintro ⟨θ, x, h, hx⟩
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (γ.isOpenEmbedding.injective h)
    have := Real.Angle.cos_sq_add_sin_sq p.2
    simp only at hx
    nlinarith
  ⟨fun p => ⟨_, hT p⟩, ((γ.tube.continuous.comp (continuous_fst.prodMk
      ((Real.Angle.continuous_cos.comp continuous_snd).div_const 4))).prodMk
      ((continuous_const.add ((Real.Angle.continuous_sin.comp continuous_snd).div_const
        4)).subtype_mk fun p => hI p.2)).subtype_mk hT⟩

/-- The Verlinde loop operators: the correspondence of Betti prestacks
`Loc_Ǧ(T²) × Loc_Ǧ(S) ← Loc_Ǧ((S × [0,1]) ∖ N(γ × {1/2})) → Loc_Ǧ(S)` (restriction to the
boundary torus and the bottom, resp. the top), through which `Loc_Ǧ(T²)` acts on `Loc_Ǧ(S)` by
modifications of local systems along `γ`. The torus is lifted to the universe of `S`.
See more: Ben-Zvi, Nadler, Betti geometric Langlands, §3.8.2.
Catalogue: rt-con-verlinde-loop-operators. -/
def verlindeLoopCorrespondence {C : Type*} [Category C] (G : C ⥤ GrpCat.{v}) :
    bettiLocalSystems G γ.complement ⟶
      (bettiLocalSystems G (ULift.{u} (Real.Angle × Real.Angle)) ⊗ bettiLocalSystems G S) ⊗
        bettiLocalSystems G S :=
  lift (lift (bettiLocalSystems.restrict G (γ.torus.comp ⟨ULift.down, continuous_uliftDown⟩))
    (bettiLocalSystems.restrict G γ.bottom)) (bettiLocalSystems.restrict G γ.top)

end FramedLoop

end TopCat

namespace CategoryTheory.Abelian

/-- An object `M` of an abelian category (a vector bundle in `X.Modules`) is very unstable if
`M ≅ M₁ ⊞ M₂` with `M₁, M₂ ≠ 0` and `Ext¹(M₁, M₂) = 0`, the latter in Yoneda form: every short
exact sequence `0 → M₂ → E → M₁ → 0` splits.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands correspondence,
§8.1.
See more: Frenkel, Gaitsgory, Vilonen, Whittaker patterns in the geometry of moduli spaces of
bundles on curves, §3.2.
Catalogue: rt-def-very-unstable-bundle. -/
def IsVeryUnstable {C : Type*} [Category C] [Abelian C] (M : C) : Prop :=
  ∃ M₁ M₂ : C, ¬ IsZero M₁ ∧ ¬ IsZero M₂ ∧ Nonempty (M ≅ M₁ ⊞ M₂) ∧
    ∀ S : ShortComplex C, S.ShortExact → Nonempty (S.X₁ ≅ M₂) → Nonempty (S.X₃ ≅ M₁) →
      Nonempty S.Splitting

end CategoryTheory.Abelian

end

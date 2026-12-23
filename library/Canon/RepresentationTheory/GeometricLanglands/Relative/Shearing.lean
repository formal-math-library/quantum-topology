import Canon.RepresentationTheory.GeometricLanglands.Relative.MomentMap
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Derivation.Lie

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The squaring `t ↦ t²` of a monoid object `M`: Mathlib's product `𝟙 M * 𝟙 M` in the
hom-monoid `M ⟶ M` (`lift (𝟙 M) (𝟙 M) ≫ μ`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.6.4, unnumbered, eq. (11.27)-(11.28).
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
abbrev MonObj.square (M : C) [MonObj M] : M ⟶ M :=
  𝟙 M * 𝟙 M

/-- Restriction of a `𝔾_m`-action along the squaring, `t · x := t² x`: the squaring action of
`𝔾_m` on `A¹[-1]` is this functor applied to `A¹[-1]` with its weight-one scaling action.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.6.4, unnumbered, eq. (11.27)-(11.28).
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
abbrev Mod.squareRestrict (Gm : CommMon C) : Mod C Gm.X ⥤ Mod C Gm.X :=
  haveI : IsMonHom (MonObj.square Gm.X) := by
    simp only [MonObj.square, Hom.mul_def]; infer_instance
  Mod.comap (MonObj.square Gm.X)

variable (C) in
/-- A shearing formalism over `𝔾_m`: a sheared ind-coherent formalism (`ShearedIndCohFormalism`)
on `𝔾_m`-spaces, giving the sheared categories `QC^!(Y)^♮`, the sheared `!`-pullbacks `f^!_♮`
and pushforwards `f_{*,♮}` along equivariant maps with their functoriality, and the dualizing
sheaves; together with categories `QC^!(Y)` of spaces and, for the trivial action, the
identification `QC^!(Y)^♮ ≃ QC^!(Y)` given by the trivialization of the action (Example 6.3.8).
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.6.4, unnumbered, eq. (11.27)-(11.28).
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
structure ShearingFormalism (Gm : CommMon C) extends ShearedIndCohFormalism.{w} (Mod C Gm.X) where
  /-- `QC^!(Y)`. -/
  QC : C → Type w
  /-- `QC^!(Y)` is a category. -/
  [qcCategory : ∀ Y, Category.{w} (QC Y)]
  /-- `QC^!(Y)^♮ ≃ QC^!(Y)` for the trivial action on `Y`. -/
  trivialEquiv (Y : C) : D (Mod.trivialAction ⟨Gm.X⟩ Y) ≌ QC Y

attribute [instance] ShearingFormalism.qcCategory

end CategoryTheory

namespace GeometricLanglands

section Sheared

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {Gm : CommMon C} {LocX LocGa A1 : Mod C Gm.X}

/-- The composite `𝔾_m`-equivariant map `Ψ_C : Loc^X̌ → Loc_{G_a} → A¹[-1]` (squaring action on
the target), of `ψ : Loc^X̌ → Loc_{G_a}` (from the affine bundle `Ψ → X̌`) and `τ` (11.26).
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.6.4, unnumbered, eq. (11.27)-(11.28).
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
abbrev compositeMap (ψ : LocX ⟶ LocGa) (τ : LocGa ⟶ (Mod.squareRestrict Gm).obj A1) :
    LocX ⟶ (Mod.squareRestrict Gm).obj A1 :=
  ψ ≫ τ

/-- The sheared pullback `(Ψ_C)^!_♮ : QC^!(A¹[-1])^♮ ⥤ QC^!(Loc^X̌)^♮` of (11.28).
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.6.4, unnumbered, eq. (11.27)-(11.28).
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
def shearedPullback (S : ShearingFormalism.{w} C Gm) (ψ : LocX ⟶ LocGa)
    (τ : LocGa ⟶ (Mod.squareRestrict Gm).obj A1) :
    S.D ((Mod.squareRestrict Gm).obj A1) ⥤ S.D LocX :=
  S.upperShriek (compositeMap ψ τ)

/-- The sheared pushforward `QC^!(Loc^X̌)^♮ ⥤ QC^!(Loc_Ǧ)^♮ ≃ QC^!(Loc_Ǧ)` of (11.28): `q_{*,♮}` for
`q : Loc^X̌ → Loc_Ǧ` (trivial action on `Loc_Ǧ`), then the trivialization of Example 6.3.8.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.6.4, unnumbered, eq. (11.27)-(11.28).
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
def shearedPushforward (S : ShearingFormalism.{w} C Gm) {LocG : C}
    (q : LocX ⟶ Mod.trivialAction ⟨Gm.X⟩ LocG) : S.D LocX ⥤ S.QC LocG :=
  S.pushStar q ⋙ (S.trivialEquiv LocG).functor

end Sheared

end GeometricLanglands

namespace Derivation

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The connection `∇ = d + ω` on the trivial line bundle `𝒪` of `Spec R` attached to a 1-form
`ω` (an `R`-linear function on vector fields): `∇_ξ f = ξ f + ω(ξ) f`, `R`-linear in `ξ`.
See more: gaitsgory-seminar-notes-2009, §2.1, unnumbered.
Catalogue: rt-con-hecke-eigensheaf-oper-g-m-invariant-1-form. -/
def twistedConnection (ω : Derivation k R R →ₗ[R] R) : Derivation k R R →ₗ[R] R →ₗ[k] R where
  toFun ξ := (ξ : R →ₗ[k] R) + ω ξ • LinearMap.id
  map_add' ξ₁ ξ₂ := by ext f; simp only [LinearMap.add_apply, coeFn_coe, add_apply, map_add,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring
  map_smul' a ξ := by
    have h : ω (a • ξ) = a * ω ξ := ω.map_smul a ξ
    ext f; simp only [LinearMap.add_apply, coeFn_coe, smul_apply, h, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, RingHom.id_apply]; ring

end Derivation

namespace GeometricLanglands

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The Hecke eigensheaf `F_E` of the `G_m`-oper `E = (𝒪_X, d + ν)`: the trivial line bundle on
(a chart `Spec R` of) `Pic(X)` with the flat connection `d + ν̃`, where `ν̃ = toPic ν` is the
invariant 1-form on `Pic(X)` corresponding to `ν` (the isomorphism of the preceding proposition).
`toPic` lands in closed forms (`_hclosed`: `dν̃ = 0`), so `d + ν̃` is flat.
See more: gaitsgory-seminar-notes-2009, §2.1, unnumbered.
Catalogue: rt-con-hecke-eigensheaf-oper-g-m-invariant-1-form. -/
def gmOperEigensheaf {Ω : Type*} [AddCommGroup Ω] [Module k Ω]
    (toPic : Ω →ₗ[k] Derivation k R R →ₗ[R] R)
    (_hclosed : ∀ (ν : Ω) (ξ ζ : Derivation k R R),
      ξ (toPic ν ζ) - ζ (toPic ν ξ) - toPic ν ⁅ξ, ζ⁆ = 0)
    (ν : Ω) : Derivation k R R →ₗ[R] R →ₗ[k] R :=
  Derivation.twistedConnection (toPic ν)

/-- The nilpotent Whittaker sheaf `F_O ∈ Shv_N(Bun_G(X))`: the object corresponding to the structure
sheaf `O = Ξ(𝟙_{QC})` of `QC^!_N(Loc_{G∨}(X))` under the (conjectural) Betti geometric Langlands
equivalence `𝕃 : Shv_N(Bun_G(X)) ≃ QC^!_N(Loc_{G∨}(X))`, i.e. `F_O = 𝕃⁻¹(O)`.
See more: ben-zvi-nadler-betti, Remark 1.6.
Catalogue: rt-def-f-o-nilpotent-whittaker-sheaf. -/
def nilpotentWhittakerSheaf {Shv : Type*} [Category Shv] (nilp : ObjectProperty Shv)
    {QC QCN : Type*} [Category QC] [MonoidalCategory QC] [Category QCN] (Ξ : QC ⥤ QCN)
    (L : nilp.FullSubcategory ≌ QCN) : nilp.FullSubcategory :=
  L.inverse.obj (Ξ.obj (𝟙_ QC))

end GeometricLanglands

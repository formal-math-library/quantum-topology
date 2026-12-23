import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.LinearAlgebra.ExteriorPower.DetLine
import Canon.RepresentationTheory.GeometricLanglands.LocSys
import Canon.RepresentationTheory.GeometricLanglands.Relative
import Canon.RepresentationTheory.GeometricLanglands.Plancherel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.MulAction

universe u

open CategoryTheory MonoidalCategory Module

noncomputable section

namespace CategoryTheory.Functor

variable {k : Type u} [Field k] {𝒢 : Type*} [Category 𝒢] [IsGroupoid 𝒢]

/-- The determinant line bundle `x ↦ det F(x) = ⋀^{dim F(x)} F(x)` (`Module.detLine`) of a family
`F` of vector spaces over a groupoid; `f` acts by `⋀^{top} F(f)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.10, unnumbered, prose, p. 250.
Catalogue: rt-con-determinant-cohomology. -/
def topExteriorPower (F : 𝒢 ⥤ ModuleCat.{u} k) : 𝒢 ⥤ ModuleCat.{u} k where
  obj x := ModuleCat.of k (detLine k (F.obj x))
  map {x y} f := ModuleCat.ofHom <|
    ((ExteriorAlgebra.map (F.map f).hom).toLinearMap.restrict fun v hv => by
      have key : ∀ n, ⋀[k]^n (F.obj x) ≤
          (⋀[k]^n (F.obj y)).comap (ExteriorAlgebra.map (F.map f).hom).toLinearMap := fun n => by
        rw [← exteriorPower.ιMulti_span_fixedDegree, Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply,
          ExteriorAlgebra.map_apply_ιMulti]
        exact ExteriorAlgebra.ιMulti_range k n ⟨_, rfl⟩
      have hn : finrank k (F.obj x) = finrank k (F.obj y) :=
        (F.mapIso (asIso f)).toLinearEquiv.finrank_eq
      exact hn ▸ key _ hv : detLine k (F.obj x) →ₗ[k] detLine k (F.obj y))
  map_id x := by
    ext v
    refine Subtype.ext ?_
    simp only [map_id, ModuleCat.hom_id, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id]
    rfl
  map_comp f g := by
    ext v
    refine Subtype.ext ?_
    simp only [map_comp, ModuleCat.hom_comp, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_toLinearMap]
    rfl

/-- The dual determinant line bundle `x ↦ (det F(x))^∨`; `f` acts by the transpose of `det F(f⁻¹)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.10, unnumbered, prose, p. 250.
Catalogue: rt-con-determinant-cohomology. -/
def topExteriorPowerDual (F : 𝒢 ⥤ ModuleCat.{u} k) : 𝒢 ⥤ ModuleCat.{u} k where
  obj x := ModuleCat.of k (Dual k ((topExteriorPower F).obj x))
  map f := ModuleCat.ofHom ((topExteriorPower F).map (CategoryTheory.inv f)).hom.dualMap
  map_id x := by
    ext φ v
    simp only [IsIso.inv_id, map_id, ModuleCat.hom_id, LinearMap.dualMap_id, ModuleCat.ofHom_id,
      LinearMap.id_coe, id_eq]
  map_comp f g := by
    ext φ v
    simp only [IsIso.inv_comp, map_comp, map_inv, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom,
      LinearMap.dualMap_apply, LinearMap.coe_comp, Function.comp_apply]

/-- The alternating determinant `det H⁰ ⊗ (det H¹)^∨ ⊗ det H²` of a complex with cohomology `H`
in degrees `0, 1, 2` (a curve), a line bundle on the groupoid.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.10, unnumbered, prose, p. 250.
Catalogue: rt-con-determinant-cohomology. -/
def alternatingDet (H : ℕ → 𝒢 ⥤ ModuleCat.{u} k) : 𝒢 ⥤ ModuleCat.{u} k :=
  topExteriorPower (H 0) ⊗ topExteriorPowerDual (H 1) ⊗ topExteriorPower (H 2)

/-- Functors into a groupoid form a groupoid, e.g. Betti `Loc_Ǧ(k) = (SingleObj π ⥤ SingleObj Ǧ)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.10, unnumbered, prose, p. 250.
Catalogue: rt-con-determinant-cohomology. -/
instance isGroupoidOfGroupoidTarget {C D : Type*} [Category C] [Groupoid D] :
    IsGroupoid (C ⥤ D) where
  all_isIso f := NatIso.isIso_of_isIso_app f

end CategoryTheory.Functor

namespace Rep

variable {k G : Type u} [Field k] [Group G] (π : Type u) [Group π] (A : Rep.{u} k G)

/-- The local system `X̌_σ = X̌ ∘ σ` of `π`-representations attached to a `Ǧ`-representation `X̌`,
as a functor on `Loc_Ǧ(k)`. A morphism `g : σ ⟶ τ` acts by `X̌(g)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.10, unnumbered, prose, p. 250.
Catalogue: rt-con-determinant-cohomology. -/
def localSystem : (SingleObj π ⥤ SingleObj G) ⥤ Rep.{u} k π where
  obj σ := Rep.of (A.ρ.comp ((SingleObj.mapHom π G).symm σ))
  map {σ τ} α := Rep.ofHom
    { toLinearMap := A.ρ (α.app (SingleObj.star π))
      isIntertwining' := fun γ => by
        have h := α.naturality (X := SingleObj.star π) (Y := SingleObj.star π) γ
        simp only [SingleObj.comp_as_mul] at h
        change A.ρ _ * A.ρ (σ.map γ) = A.ρ (τ.map γ) * A.ρ _
        rw [← map_mul, ← map_mul, h] }
  map_id σ := by
    ext v
    simp only [NatTrans.id_app, SingleObj.id_as_one, map_one, ConcreteCategory.hom_ofHom,
      End.one_apply, hom_id, Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_coe, id_eq]
  map_comp α β := by
    ext v
    simp only [NatTrans.comp_app, SingleObj.comp_as_mul, map_mul, ConcreteCategory.hom_ofHom,
      End.mul_apply, hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.coe_comp,
      Function.comp_apply]

/-- `det H^*(X̌)`, the determinant of the cohomology of `Σ` with coefficients in the local system
`X̌_σ`, as a line bundle on `Loc_Ǧ(k)`. Its fibre at `σ` is
`det H⁰(π, X̌_σ) ⊗ (det H¹(π, X̌_σ))^∨ ⊗ det H²(π, X̌_σ)`. This is `det H^*(Σ, X̌_σ)` only for
`π = π₁(Σ_g)` with `g ≥ 1` (then `Σ` is a `K(π, 1)`); `π` and `Ǧ` are arbitrary groups here, and
for other `π` it is the truncation at degree `2` (for `π = 1` it is not `det H^*(P¹, X̌_σ)`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.10, unnumbered, prose, p. 250.
Catalogue: rt-con-determinant-cohomology. -/
def detCohomology : (SingleObj π ⥤ SingleObj G) ⥤ ModuleCat.{u} k :=
  Functor.alternatingDet fun n => A.localSystem π ⋙ groupCohomology.functor k π n

end Rep

namespace Representation

variable {k M P : Type u} [Field k] [Group M] [AddCommGroup P] [Module k P]
  [FiniteDimensional k P]

/-- The character `2ρ̌_P : M̌ → G_m`, the determinant of the adjoint action `ad` of `M̌` on `p̌`.
See more: gaitsgory-outline-gl2, §6.4.8, unnumbered (description of ľ_{M,G}).
Catalogue: rt-def-line-bundle-m-g-locsys-m. -/
def detCharacter (ad : Representation k M P) : M →* kˣ :=
  (LinearMap.det.comp ad).toHomUnits

/-- The line bundle `ľ_{M,G}` on `LocSys_M̌`. It is the pullback of the line bundle `ℓ` on `Pic`
attached to `ω_X^{1/2}` along `LocSys_M̌ → LocSys_{G_m} → Pic`, where the first map is induction
along `2ρ̌_P = det ∘ ad` and the second is `forget`. Only the first map is constructed: `forget`
and `ℓ` are parameters standing in for the map to `Pic = Bun_{G_m}` and for the line bundle on
`Pic` attached to `ω_X^{1/2}`, and `_hℓ` requires `ℓ` to be a line bundle (rank-one fibres).
See more: gaitsgory-outline-gl2, §6.4.8, unnumbered (description of ľ_{M,G}).
Catalogue: rt-def-line-bundle-m-g-locsys-m. -/
def detCharacterLineBundle (π : Type u) [Group π] (ad : Representation k M P) {Pic : Type*}
    [Category Pic] (forget : (SingleObj π ⥤ SingleObj kˣ) ⥤ Pic) (ℓ : Pic ⥤ ModuleCat.{u} k)
    (_hℓ : ∀ L, finrank k (ℓ.obj L) = 1) : (SingleObj π ⥤ SingleObj M) ⥤ ModuleCat.{u} k :=
  (Functor.whiskeringRight _ _ _).obj (SingleObj.mapHom M kˣ ad.detCharacter) ⋙ forget ⋙ ℓ

end Representation

namespace MeasureTheory
open scoped Pointwise NNReal ENNReal

/-- A normalised unramified `(G(f), η)`-eigenmeasure on `X(f)`. The topological group `G(f)` acts
continuously on the right on the space `X(f)` (Borel σ-algebra), and the locally finite measure
satisfies `μ(A·g) = η(g) μ(A)` and `μ(X(o)) = (|X(F_q)|/|G(F_q)|) q^{dim G - dim X}` for the
compact open `X(o)`. The junk cases `q ≤ 1` (e.g. `0^{-1} = 0`) and `|G(F_q)| = 0` (volume `0`)
are excluded. The algebro-geometric data (`X` spherical, `η` extending the modular character, the
point counts and dimensions) are not derived from `X` here: they are the caller's obligation.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.1, eq. (9.3).
Catalogue: rt-con-normalized-unramified-eigenmeasure-x-volume-x. -/
structure NormalizedEigenmeasure (G Xf : Type*) [Group G] [TopologicalSpace G]
    [MulAction Gᵐᵒᵖ Xf] [TopologicalSpace Xf] [ContinuousSMul Gᵐᵒᵖ Xf] [MeasurableSpace Xf]
    [BorelSpace Xf] (η : G →* ℝ≥0) (Xo : Set Xf) (q cardX cardG dimG dimX : ℕ) where
  /-- The measure `dx` on `X(f)`. -/
  measure : Measure Xf
  /-- `dx` is locally finite (a Radon measure on the locally compact `X(f)`). -/
  isLocallyFiniteMeasure : IsLocallyFiniteMeasure measure
  /-- `X(o)` is compact. -/
  isCompact_Xo : IsCompact Xo
  /-- `X(o)` is open. -/
  isOpen_Xo : IsOpen Xo
  /-- `q` is the size of a residue field, so `q > 1`. -/
  one_lt_q : 1 < q
  /-- `|G(F_q)| > 0`. -/
  cardG_pos : 0 < cardG
  /-- The eigen-law `μ(A·g) = η(g) μ(A)`. -/
  smul_apply (g : G) (A : Set Xf) : measure (MulOpposite.op g • A) = η g * measure A
  /-- The normalisation (9.3) of `vol(X(o))`. -/
  measure_integral :
    measure Xo = (((cardX : ℝ≥0) / cardG * (q : ℝ≥0) ^ ((dimG : ℤ) - dimX) : ℝ≥0) : ℝ≥0∞)

/-- The unitary action of `G(f)` on functions on `X(f)`: `(g · f)(x) = η(g)^{1/2} f(x·g)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §9.1, eq. (9.3).
Catalogue: rt-con-normalized-unramified-eigenmeasure-x-volume-x. -/
def NormalizedEigenmeasure.unitaryAction {G Xf : Type*} [Group G] [MulAction Gᵐᵒᵖ Xf]
    (η : G →* ℝ≥0) (g : G) (f : Xf → ℂ) : Xf → ℂ :=
  fun x => ((NNReal.sqrt (η g) : ℝ) : ℂ) * f (MulOpposite.op g • x)

end MeasureTheory

namespace HalfTwist

variable {ι : Type*} [Fintype ι]

/-- The total half-twist `∏ᵢ r^{w i}` of a datum whose constituents carry `w i` half-twists, for a
choice `r` of the square root `a^{1/2}` (of `q`, or of `ω_X` in `Pic`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.7, equation (2.9).
Catalogue: rt-def-parity-extra-structure-causing-half-twists-cancel. -/
def total {A : Type*} [CommGroup A] (w : ι → ℤ) (r : A) : A := ∏ i, r ^ w i

/-- The parity constraint under which the half-twists of weights `w i` cancel: the total weight
`∑ w i` is even. This is a property of the weights, not extra structure: the source's upstream
extra structure that produces it (e.g. weight `≡` cohomological degree mod `2`) is not realised.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.7, equation (2.9).
Catalogue: rt-def-parity-extra-structure-causing-half-twists-cancel. -/
def Cancels (w : ι → ℤ) : Prop :=
  Even (∑ i, w i)

end HalfTwist

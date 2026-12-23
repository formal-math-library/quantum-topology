import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.CenterModule
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.WakimotoCritical
import Canon.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel
import Canon.RepresentationTheory.HarishChandraBimodule.Kostant
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Center.Preadditive
import Mathlib.CategoryTheory.Linear.FunctorCategory

universe u v w

open CategoryTheory
noncomputable section

namespace CategoryTheory.CatCenter

variable {C : Type*} [Category C] [Preadditive C] {k Z : Type*} [CommRing k] [Ring Z]
  [Algebra k Z]

/-- `X` lies over the `k`-point `χ` of `Spec Z`: each `z ∈ Z` acts on `X` as the scalar `χ(z)`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.1, unnumbered.
Catalogue: rt-con-fibering-abelian-category-spectrum-center. -/
def IsOverPoint (ζ : Z →+* CatCenter C) (χ : Z →ₐ[k] k) : ObjectProperty C :=
  fun X ↦ ∀ z : Z, (ζ z).app X = (ζ (algebraMap k Z (χ z))).app X

/-- The fibre `C_χ` of `C` over the point `χ` of `Spec Z` (for `ζ = id`: of `Spec Z(C)`).
See more: Frenkel, Langlands correspondence for loop groups, §2.1.1, unnumbered.
Catalogue: rt-con-fibering-abelian-category-spectrum-center. -/
abbrev Fiber (ζ : Z →+* CatCenter C) (χ : Z →ₐ[k] k) : Type _ :=
  (IsOverPoint ζ χ).FullSubcategory

/-- `X` lies over the closed subscheme `V(I) ⊆ Spec Z`: the ideal `I` acts on `X` by `0`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
def IsOverClosed (ζ : Z →+* CatCenter C) (I : Ideal Z) : ObjectProperty C :=
  fun X ↦ ∀ z ∈ I, (ζ z).app X = 0

/-- The base change `C_Y` of `C` along the closed embedding `Y = V(I) → Spec Z`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
abbrev BaseChange (ζ : Z →+* CatCenter C) (I : Ideal Z) : Type _ :=
  (IsOverClosed ζ I).FullSubcategory

section Linear

variable [Linear k C]

variable (k) in
/-- An action of the `k`-algebra `Z` on an object of the `k`-linear category `C` makes it a `Z`-module
object (of `QCoh(Spec Z) ⊗ C`, the tensor product over `k`) if it is additive and the scalars `k`
inside `Z` act as the scalars of `C`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §4.6.6–4.6.8, (4.15)–(4.18).
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
def IsModuleObject : ObjectProperty (Action C Z) :=
  fun A ↦ (∀ a b : Z, A.ρ (a + b) = A.ρ a + A.ρ b) ∧
    ∀ r : k, A.ρ (algebraMap k Z r) = r • 𝟙 A.V

variable (C k Z) in
/-- The category of `Z`-module objects of `C`, the affine abelian shadow of `QCoh(Spec Z) ⊗ C`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §4.6.6–4.6.8, (4.15)–(4.18).
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
abbrev ModuleObject : Type _ :=
  (IsModuleObject k (C := C) (Z := Z)).FullSubcategory

/-- The coaction `coact : C → QCoh(Spec Z) ⊗ C`, `X ↦ (X, z ↦ ζ(z)_X)`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §4.6.6–4.6.8, (4.15)–(4.18).
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
def coaction (ζ : Z →ₐ[k] CatCenter C) : C ⥤ ModuleObject C k Z :=
  ObjectProperty.lift _
    { obj X := ⟨X, { toFun := fun z ↦ (ζ z).app X
                     map_one' := by rw [map_one]; rfl
                     map_mul' := fun a b ↦ by rw [map_mul]; rfl }⟩
      map f := ⟨f, fun z ↦ ((ζ z).naturality f).symm⟩ }
    fun X ↦ ⟨fun a b ↦ by
      show (ζ (a + b)).app X = (ζ a).app X + (ζ b).app X
      rw [map_add, app_add], fun r ↦ by
      show (ζ (algebraMap k Z r)).app X = r • 𝟙 X
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rfl⟩

/-- `X`, an `A`-module object for `f : Z → A`, lies over `Y = Spec A → Spec Z`: `Z` acts on `X`
through `f` as through `ζ` (`ĝ_c-mod_Y`, for `ζ = FF`: modules with a compatible `Fun Y`-action).
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
def IsOverAffine {A : Type*} [CommRing A] [Algebra k A] (ζ : Z →ₐ[k] CatCenter C)
    (f : Z →ₐ[k] A) : ObjectProperty (ModuleObject C k A) :=
  fun X ↦ ∀ z : Z, X.obj.ρ (f z) = (ζ z).app X.obj.V

/-- The base change `C_Y` of `C` along an affine `Y = Spec A → Spec Z` (`f : Z → A`).
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
abbrev AffineBaseChange {A : Type*} [CommRing A] [Algebra k A] (ζ : Z →ₐ[k] CatCenter C)
    (f : Z →ₐ[k] A) : Type _ :=
  (IsOverAffine ζ f).FullSubcategory

end Linear

end CategoryTheory.CatCenter

namespace LieAlgebra

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]

namespace FormalAffineKacMoody

variable (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- The universal property of `V_κ(𝔤) = U_κ(ĝ) ⊗_{U(𝔤[[t]] ⊕ k1)} k`: the `U_κ(ĝ)`-linear map
`V_κ(𝔤) → W`, `[a] ↦ a·v`, for a vector `v` killed by `𝔤[[t]]` (the map through which Frenkel
defines `w_κ`, for `W = M_𝔤 ⊗ π_0` and `v` its vacuum).
See more: Frenkel, Langlands correspondence for loop groups, §7.1, unnumbered (formula 7.1-1).
Catalogue: rt-not-notation-w-free-field-realization-homomorphism. -/
def VacuumModule.lift (W : Type*) [AddCommGroup W] [Module (Enveloping k g κ hκ hκs) W]
    (v : W) (hv : ∀ u ∈ FormalLoopAlgebra.congruence k g 0, loop k g κ hκ hκs u • v = 0) :
    VacuumModule k g κ hκ hκs →ₗ[Enveloping k g κ hκ hκs] W :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton _ W v) <| Submodule.span_le.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    exact hv u hu

end FormalAffineKacMoody

variable (k g) [FiniteDimensional k g]

/-- `ĝ_c-mod`, smooth modules at the critical level `κc`, in `ModuleCat.{max u v}`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-category-c-mod-critical-level-modules-central-character. -/
abbrev CriticalSmoothModule : Type _ :=
  FormalAffineKacMoody.SmoothModule.{u, v, max u v} k g (kacMoodyForm k g)
    (fun x y z ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

variable {k g} {O : Type*} [CommRing O] [Algebra k O]

/-- `ĝ_c-mod_χ` for an oper `χ ∈ Op_{^LG}(D°)` (a `k`-character of `O = Fun Op_{^LG}(D°)`):
critical-level modules on which `Z_c(ĝ) ≅ O` (through `FF`) acts by the character `χ`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.6, unnumbered.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §5.2.7–5.2.8.
Catalogue: rt-def-category-c-mod-critical-level-modules-central-character. -/
abbrev CriticalFiber (FF : O ≃ₐ[k] CatCenter (CriticalSmoothModule k g)) (χ : O →ₐ[k] k) :
    Type _ :=
  CatCenter.Fiber FF.toAlgHom.toRingHom χ

/-- `ĝ_c-mod_Y` for `Y = V(I) ⊆ Op_{^LG}(D°)` closed: `I ⊆ Fun Op ≅ Z_c(ĝ)` acts by `0`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
abbrev CriticalBaseChange (FF : O ≃ₐ[k] CatCenter (CriticalSmoothModule k g)) (I : Ideal O) :
    Type _ :=
  CatCenter.BaseChange FF.toAlgHom.toRingHom I

end LieAlgebra

namespace UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra.reesAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

set_option hygiene false in local notation "Uℏ" => ↥(reesAlgebra R L)

/-- `ψ` is normalised on the family `f` as in Bezrukavnikov–Finkelberg: `ψ (f i) = 1` for every
`i`, where `f` generates the Lie algebra `N` (in the role of `ň⁻`) and is independent modulo
`[N, N]` (the `f_α`, `α` simple). Only `ψ(f_α) = 1` is stated in the source; the span and
independence clauses are our reading of "`α` simple", not stated as such.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
def _root_.LieAlgebra.LieCharacter.IsBFNormalised {N : Type*} [LieRing N] [LieAlgebra R N]
    {ι : Type*} (ψ : LieAlgebra.LieCharacter R N) (f : ι → N) : Prop :=
  LieSubalgebra.lieSpan R N (Set.range f) = ⊤ ∧
    LinearIndependent R ((LieAlgebra.derivedSeries R N 1 : Submodule R N).mkQ ∘ f) ∧
    ∀ i, ψ (f i) = 1

variable (M : Type w) [AddCommGroup M] [Module R M] [Module Uℏᵐᵒᵖ M]
  (𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫')

/-- The relations `m ỹ − ψ(y) m` (`y ∈ ň⁻`) of `M ⊗_{Uℏ(ň⁻)₂} (−ψ)` (`ỹ₂ m = −m ỹ`):
`ψ`-twisted coinvariants, any `ψ` (at `ψ = 0` the untwisted ones `m ỹ`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
def kostantRelations [Module Uℏ M] [IsScalarTower R Uℏ M] [IsScalarTower R Uℏᵐᵒᵖ M]
    [SMulCommClass Uℏ Uℏᵐᵒᵖ M] : Submodule R M :=
  Submodule.span R {m | ∃ (y : 𝔫') (m' : M), m = MulOpposite.op (gen R (y : L)) • m' - ψ y • m'}

/-- `dρ(y)` on `M ⊗_{Uℏ(ň⁻)₂} (−ψ)`, for the `Ň⁻`-action `dρ` (Leibniz for the right action):
on the `ψ`-twisted coinvariants, any `ψ`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
def kostantAd [Module Uℏ M] [IsScalarTower R Uℏ M] [IsScalarTower R Uℏᵐᵒᵖ M]
    [SMulCommClass Uℏ Uℏᵐᵒᵖ M]
    (dρ : 𝔫' →ₗ⁅R⁆ Module.End R M) (hdρ : ∀ (y y' : 𝔫') (m : M),
    dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
      MulOpposite.op (gen R ((⁅y, y'⁆ : 𝔫') : L)) • m) (y : 𝔫') :
    (M ⧸ kostantRelations M 𝔫' ψ) →ₗ[R] M ⧸ kostantRelations M 𝔫' ψ :=
  Submodule.mapQ _ _ (dρ y) <| Submodule.span_le.2 <| by
    rintro _ ⟨y', m, rfl⟩
    have e : dρ y (MulOpposite.op (gen R (y' : L)) • m - ψ y' • m) =
        (MulOpposite.op (gen R (y' : L)) • dρ y m - ψ y' • dρ y m) +
          (MulOpposite.op (gen R ((⁅y, y'⁆ : 𝔫') : L)) • m - ψ ⁅y, y'⁆ • m) := by
      rw [map_sub, LinearMap.map_smul (dρ y) (ψ y') m, hdρ, LieAlgebra.lieCharacter_apply_lie,
        zero_smul, sub_zero]
      abel
    rw [SetLike.mem_coe, Submodule.mem_comap, e]
    exact add_mem (Submodule.subset_span ⟨y', _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

/-- The Kostant functor `κℏ(M) = (M ⊗_{Uℏ(ň⁻)₂} (−ψ))^{Ň⁻}` of an ℏ-HC bimodule `M` (`Ň⁻`
acting by `dρ`, a Lie action with `ℏ dρ(y) = [ỹ, −]`, Leibniz, locally finite): the
`dρ(ň⁻)`-invariants, for `ψ` with `ψ(f_α) = 1` for every simple root `α` (`IsBFNormalised`,
on the family `f` of the `f_α`). The hypothesis on `ψ` is added here: the source states none,
so `ψ = 0` would otherwise be admitted.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
def kostant [Module Uℏ M] [IsScalarTower R Uℏ M] [IsScalarTower R Uℏᵐᵒᵖ M]
    [SMulCommClass Uℏ Uℏᵐᵒᵖ M] {ι : Type*} (f : ι → 𝔫') (_hψ : ψ.IsBFNormalised f)
    (dρ : 𝔫' →ₗ⁅R⁆ Module.End R M)
    (_hℏ : ∀ (y : 𝔫') (m : M), hbar R L • dρ y m =
      gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
    (hdρ : ∀ (y y' : 𝔫') (m : M),
      dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
        MulOpposite.op (gen R ((⁅y, y'⁆ : 𝔫') : L)) • m)
    (_hfin : ∀ m : M, ∃ V : Submodule R M, m ∈ V ∧ Module.Finite R V ∧
      ∀ (y : 𝔫'), ∀ v ∈ V, dρ y v ∈ V) :
    Submodule R (M ⧸ kostantRelations M 𝔫' ψ) :=
  ⨅ y : 𝔫', LinearMap.ker (kostantAd M 𝔫' ψ dρ hdρ y)

end UniversalEnvelopingAlgebra

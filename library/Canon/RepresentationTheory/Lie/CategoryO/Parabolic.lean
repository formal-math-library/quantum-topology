import Canon.AlgebraicGeometry.DModule.Basic
import Canon.RepresentationTheory.Hecke.KazhdanLusztig
import Canon.RepresentationTheory.Lie.CategoryO.Verma
import Canon.RepresentationTheory.Lie.ParabolicWeights
import Canon.RepresentationTheory.Soergel.Rouquier
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

universe u w
open CategoryTheory LieAlgebra Module TensorProduct
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

open Classical in
/-- A rational weight `λ ∈ X* ⊗ ℚ` is dominant regular if it lies on no coroot hyperplane shifted
by `-ρ` (`⟨λ + ρ, α̌⟩ ≠ 0` for every root `α`, `⟨ρ, α̌⟩ = ½ Σ_{β > 0} ⟨β, α̌⟩`) and `⟨λ, α̌⟩` is
not a negative integer for any positive coroot `α̌`. With no roots every weight is.
See more: bezrukavnikov-finkelberg-ostrik-character-dmodules, §2.1, unnumbered.
Catalogue: rt-def-dominant-regular-rational-weight. -/
def IsDominantRegularRational (b : P.Base) (l : N →+ ℚ) : Prop :=
  (∀ j, l (P.coroot j) + (∑ i ∈ Finset.univ.filter b.IsPos, (P.pairing i j : ℚ)) / 2 ≠ 0) ∧
    ∀ j, b.IsPos j → ∀ n : ℕ, l (P.coroot j) ≠ -(n + 1)

end RootPairing.Base

/-- The monodromy parameter `ζ = exp(2πiλ) ∈ Ť(ℂ) = Hom(X_*, ℂˣ)` of a rational weight
`λ : X_* →+ ℚ`: the character `n ↦ exp(2πi λ(n))`; it is `1` exactly on integral weights.
See more: bezrukavnikov-finkelberg-ostrik-character-dmodules, §2.1, unnumbered.
Catalogue: rt-def-dominant-regular-rational-weight. -/
noncomputable def AddMonoidHom.expTwoPiI {N : Type*} [AddCommGroup N] (l : N →+ ℚ) :
    AddChar N ℂ where
  toFun n := Complex.exp (2 * Real.pi * Complex.I * (l n : ℂ))
  map_zero_eq_one' := by simp only [map_zero, Rat.cast_zero, mul_zero, Complex.exp_zero]
  map_add_eq_mul' a c := by rw [map_add, Rat.cast_add, mul_add, Complex.exp_add]

/-- The exponential `exp(f) v = Σ_{k < n} f^k v / k!` of an operator `f` locally nilpotent at `v`,
`n` least with `f^n v = 0` (`0` if there is none): for `f = x ∈ 𝔫₀` the action of `exp x ∈ N₀`.
Characteristic zero, so that every `k!` is invertible (the source works over `ℂ`).
See more: milicic-localization-book, p. 94, unnumbered.
Catalogue: rt-con-identification-highest-weight-modules-subcategory-mfg. -/
noncomputable def Module.End.locallyNilpotentExp {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) (v : V) : V :=
  ∑ k ∈ Finset.range (sInf {n | (f ^ n) v = 0}), ((k.factorial : K)⁻¹) • (f ^ k) v

namespace UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]

/-- A `𝔤`-module is a highest weight module (for `𝔟₀`) if it is finitely generated and
`U(𝔟₀)`-finite: every `v` lies in a finite-dimensional `𝔟₀`-stable subspace (`U(𝔟₀)v` is
finite-dimensional).
See more: milicic-localization-book, §1, unnumbered (opening of Chapter 5).
Catalogue: rt-def-highest-weight-module. -/
def highestWeightModule (𝔟 : LieSubalgebra K L) :
    ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) := fun M =>
  Module.Finite (UniversalEnvelopingAlgebra K L) M ∧ ∀ m : M, ∃ V : Submodule K M,
    m ∈ V ∧ FiniteDimensional K V ∧ ∀ x ∈ 𝔟, ∀ v ∈ V, ι K x • v ∈ V

variable (K L) in
/-- `Z(𝔤)`-finite: killed by an ideal of finite codimension of `Z(𝔤) = Z(U(𝔤))` (cuts out `HW` in
`Mfg(𝔤, N₀)`).
See more: milicic-localization-book, p. 94, unnumbered.
Catalogue: rt-con-identification-highest-weight-modules-subcategory-mfg. -/
def centrallyFinite : ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) := fun M =>
  ∃ I : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L)),
    FiniteDimensional K (Subalgebra.center K (UniversalEnvelopingAlgebra K L) ⧸ I) ∧
      ∀ z ∈ I, ∀ m : M, (z : UniversalEnvelopingAlgebra K L) • m = 0

variable (𝔭 : LieSubalgebra K L)

/-- The relations `x ⊗ m - 1 ⊗ x m` (`x ∈ 𝔭`) of `U(𝔤) ⊗_{U(𝔭)} M` in `U(𝔤) ⊗_K M`.
See more: milicic-localization-book, §2, unnumbered, p. 120.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
def inductionRel (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭)) :
    Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L ⊗[K] M) :=
  Submodule.span _ (Set.range fun p : 𝔭 × M ↦
    ι K (p.1 : L) ⊗ₜ[K] p.2 - (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] (ι K p.1 • p.2))

/-- The induction functor `V ↦ U(𝔤) ⊗_{U(𝔭)} V` from `𝔭`-modules to `𝔤`-modules.
See more: milicic-localization-book, §2, unnumbered, p. 120.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
noncomputable def inductionFunctor : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭) ⥤
    ModuleCat.{u} (UniversalEnvelopingAlgebra K L) where
  obj M := ModuleCat.of _ (UniversalEnvelopingAlgebra K L ⊗[K] M ⧸ inductionRel 𝔭 M)
  map {M N} g := ModuleCat.ofHom <| Submodule.mapQ _ _ (AlgebraTensorModule.lTensor _ _
    (g.hom.restrictScalars K)) <| Submodule.span_le.2 <| by
      rintro _ ⟨⟨x, m⟩, rfl⟩
      refine Submodule.mem_comap.2 (Submodule.subset_span ⟨⟨x, g.hom m⟩, ?_⟩)
      simp only [map_sub, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
        map_smul]
  map_id M := by ext; rfl
  map_comp f g := by ext; rfl

variable {S : Type u} [LieRing S] [LieAlgebra K S]

/-- The action `x ↦ π(x) + χ(x)` of `𝔭_Θ` on an `𝔰_Θ`-module: through the projection
`π : 𝔭_Θ → 𝔰_Θ` (killing `𝔫_Θ`) plus a character `χ` (a linear form on the centre of `𝔩_Θ`).
See more: milicic-localization-book, §2, unnumbered, p. 120.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
noncomputable def twistedEnvelopingHom (π : 𝔭 →ₗ⁅K⁆ S) (χ : LieCharacter K 𝔭) :
    𝔭 →ₗ⁅K⁆ UniversalEnvelopingAlgebra K S where
  toFun x := ι K (π x) + algebraMap K _ (χ x)
  map_add' x y := by simp only [map_add]; abel
  map_smul' c x := by
    simp only [map_smul, Algebra.smul_def, mul_add, map_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
  map_lie' {x y} := by
    have hc (c : K) (a : UniversalEnvelopingAlgebra K S) :
        ⁅a, algebraMap K (UniversalEnvelopingAlgebra K S) c⁆ = 0 := by
      rw [Ring.lie_def, Algebra.commutes, sub_self]
    have hc' (c : K) (a : UniversalEnvelopingAlgebra K S) :
        ⁅algebraMap K (UniversalEnvelopingAlgebra K S) c, a⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
    show ι K (π ⁅x, y⁆) + algebraMap K _ (χ ⁅x, y⁆) =
      ⁅ι K (π x) + algebraMap K _ (χ x), ι K (π y) + algebraMap K _ (χ y)⁆
    simp only [add_lie, lie_add, hc, hc', add_zero]
    rw [LieAlgebra.lieCharacter_apply_lie, map_zero, add_zero, LieHom.map_lie, LieHom.map_lie]

/-- The exact functor from `𝔰_Θ`-modules to `𝔤`-modules: extend the action to `𝔭_Θ` by
`twistedEnvelopingHom π χ`, then induce; it carries highest weight `𝔰_Θ`-modules (for
`𝔟₀ ∩ 𝔰_Θ`) to highest weight `𝔤`-modules.
See more: milicic-localization-book, §2, unnumbered, p. 120.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
noncomputable def parabolicInductionFunctor (π : 𝔭 →ₗ⁅K⁆ S) (χ : LieCharacter K 𝔭) :
    ModuleCat.{u} (UniversalEnvelopingAlgebra K S) ⥤
      ModuleCat.{u} (UniversalEnvelopingAlgebra K L) :=
  ModuleCat.restrictScalars (lift K (twistedEnvelopingHom 𝔭 π χ)).toRingHom ⋙ inductionFunctor 𝔭

end UniversalEnvelopingAlgebra

namespace ModuleCat

variable {A A' : Type u} [Ring A] [Ring A']

/-- `H^{n - dim X}` of the duality `𝔻(V) = RHom_A(V, 𝔻(A))[dim X]`: `Ext^n_A(V, A)`, an `A'`-module
through `τ : Aᵐᵒᵖ ≃ A'` (`A = Γ(U, D_λ)`, `A' = Γ(U, D_{-λ})`, `U` affine trivialising `ω_X`).
See more: milicic-localization-book, §4, unnumbered (p. 59, prose before Lemma 4.1).
Catalogue: rt-con-verdier-type-duality-d-modules. -/
noncomputable def twistedDualityCohomology (τ : Aᵐᵒᵖ ≃+* A') (n : ℕ) :
    (ModuleCat.{u} A)ᵒᵖ ⥤ ModuleCat.{u} A' :=
  (preadditiveYonedaObj (ModuleCat.of A A)).rightDerived n ⋙
    ModuleCat.restrictScalars ((ModuleCat.endRingEquiv _).symm.toRingHom.comp
      ((RingEquiv.moduleEndSelf A).toRingHom.comp τ.symm.toRingHom))

end ModuleCat

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The generalized Verma module `M_Θ(μ) = U(𝔤) ⊗_{U(𝔭_Θ)} V^{μ-ρ}` (`μ - ρ ∈ P⁺⁺(Σ_Θ)`); for
`Θ = ∅` it is Miličić's `M(μ) = verma H b (μ - ρ)`. The `Q_Θ`-action is not recorded.
See more: milicic-localization-book, §2, unnumbered, p. 119-120.
Catalogue: rt-def-generalized-verma-module. -/
abbrev generalizedVerma {Θ : Set H.root} {μ : Dual K H}
    (E : ParabolicHighestWeightRep H b Θ (μ - b.rho)) : Type u :=
  inducedModule (standardParabolic H b Θ) E.ρ

/-- The `sl(2)`-reduction datum of a root `α`: an `sl₂`-triple `(α̌, e, f)`, `e ∈ 𝔤_α`,
`f ∈ 𝔤_{-α}`, spanning `𝔪 = [𝔩, 𝔩] ≅ sl(2)` (`𝔩` the Levi of `α`), `Σ_𝔪 = {α, -α}`.
See more: milicic-localization-book, §3, unnumbered (p. 52-53, prose around Lemma 3.10).
Catalogue: rt-con-reduction-simple-reflection-intertwining-geometry-sl. -/
structure SlTwoReduction (α : Weight K H L) where
  /-- The raising and lowering operators. -/
  (e f : L)
  mem_rootSpace_e : e ∈ rootSpace H α
  mem_rootSpace_f : f ∈ rootSpace H (-α)
  isSl2Triple : IsSl2Triple (coroot α : L) e f

/-- The identification `𝔥_𝔪* ≅ K`, `μ ↦ β̌(μ) = μ(α̌)`, through which `D_λ` restricts to the
homogeneous twisted sheaf `D_{β̌(λ)}` on `X_𝔪 = ℙ¹`.
See more: milicic-localization-book, §3, unnumbered (p. 52-53, prose around Lemma 3.10).
Catalogue: rt-con-reduction-simple-reflection-intertwining-geometry-sl. -/
noncomputable def slTwoParameter (α : Weight K H L) : Dual K (Dual K H) :=
  Module.Dual.eval K H (coroot α)

end LieAlgebra.IsKilling

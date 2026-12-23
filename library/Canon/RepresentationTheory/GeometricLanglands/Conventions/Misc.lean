import Canon.RepresentationTheory.GeometricLanglands.Oper.MonodromyFree
import Canon.AlgebraicGeometry.Perverse.HardLefschetz
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Adjunction
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.LinearAlgebra.Dual.Defs

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial

namespace CategoryTheory

/-- A `G'`-local system with values in `H`, i.e. an `e`-point of `Maps(Rep(G'), H)`: an
`e`-linear symmetric monoidal functor `Rep(G') ⥤ H`, `R = Rep(G')`, that is right exact
(preserves finite colimits). Functors of DG categories are `e`-linear (§0.9.4).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation*, §3.6.1, unnumbered.
Catalogue: rt-not-terminology-g-local-system-induced-local-system-reduction. -/
structure TannakianLocalSystem (e : Type*) [Field e] (R : Type*) [Category* R] [Preadditive R]
    [Linear e R] [MonoidalCategory R] [SymmetricCategory R]
    (H : Type*) [Category* H] [Preadditive H] [Linear e H] [MonoidalCategory H]
    [SymmetricCategory H] where
  /-- The functor `Rep(G') ⥤ H`. -/
  toFunctor : R ⥤ H
  [braided : toFunctor.Braided]
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear e]
  [rightExact : PreservesFiniteColimits toFunctor]

attribute [instance] TannakianLocalSystem.braided TannakianLocalSystem.additive
  TannakianLocalSystem.linear TannakianLocalSystem.rightExact

namespace TannakianLocalSystem
variable {e : Type*} [Field e] {R₁ R₂ H : Type*}
  [Category* R₁] [Preadditive R₁] [Linear e R₁] [MonoidalCategory R₁] [SymmetricCategory R₁]
  [Category* R₂] [Preadditive R₂] [Linear e R₂] [MonoidalCategory R₂] [SymmetricCategory R₂]
  [Category* H] [Preadditive H] [Linear e H] [MonoidalCategory H] [SymmetricCategory H]
  (res : R₂ ⥤ R₁) [res.Braided] [res.Additive] [res.Linear e] [PreservesFiniteColimits res]

/-- The `G'₂`-local system induced from `σ` by means of `φ : G'₁ → G'₂`: `σ ∘ Res_φ`, for an
`e`-linear restriction `Res_φ`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation*, §3.6.1, unnumbered.
Catalogue: rt-not-terminology-g-local-system-induced-local-system-reduction. -/
def induce (σ : TannakianLocalSystem e R₁ H) : TannakianLocalSystem e R₂ H where
  toFunctor := res ⋙ σ.toFunctor

/-- `σ₁` is a reduction of `σ₂` to `G'₁` (along an `e`-linear `Res_φ`): the induced local system
is monoidally isomorphic to `σ₂`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation*, §3.6.1, unnumbered.
Catalogue: rt-not-terminology-g-local-system-induced-local-system-reduction. -/
def IsReduction (σ₁ : TannakianLocalSystem e R₁ H) (σ₂ : TannakianLocalSystem e R₂ H) : Prop :=
  ∃ e : (σ₁.induce res).toFunctor ≅ σ₂.toFunctor, NatTrans.IsMonoidal e.hom

end TannakianLocalSystem

namespace SimplicialCategory
variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The 1-morphisms of `T` admitting a right adjoint, i.e. left adjoints in `T^{ordn}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.5 (p. 501).
Catalogue: rt-not-spc-r-spc-l. -/
def admitsRightAdjoint (C : Type u) [Category.{v} C] [SimplicialCategory C] : MorphismProperty C :=
  fun s t α => Bicategory.IsLeftAdjoint (B := HomotopyBicategory.{v} C) (a := s) (b := t) α

/-- `((Seq₁ T)_Spc)^R` over `(s, t)`: the core of `Maps_T(s, t)` on right-adjointable vertices.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.5 (p. 501).
Catalogue: rt-not-spc-r-spc-l. -/
def seqOneSpcR (s t : C) : (sHom s t).Subcomplex :=
  (sHom s t).isoSubcomplex fun a => admitsRightAdjoint C ((homEquiv' s t).symm a)

/-- `((Seq₁ T)_Spc)^L` over `(s, t)`: the core of `Maps_T(s, t)` on left-adjointable vertices.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.5 (p. 501).
Catalogue: rt-not-spc-r-spc-l. -/
def seqOneSpcL (s t : C) : (sHom s t).Subcomplex :=
  (sHom s t).isoSubcomplex fun a => admitsLeftAdjoint C ((homEquiv' s t).symm a)

end SimplicialCategory

end CategoryTheory

namespace AlgebraicGeometry.Scheme
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

open scoped Classical in
/-- The Hecke operator `T_x`, translation by a point `x` of codimension one: pullback along
`L ↦ L(x)` on `Pic X = Div X / Prin X`: `(T_x F)(L) = F(L + [x])`, so `Pic^d` goes to `Pic^{d-1}`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.1.8, unnumbered.
Catalogue: rt-con-hecke-operator-t-x-bun-gm-spectral-action. -/
noncomputable def heckeOperatorAt (x : X) (hx : Order.coheight x = 1) {α : Type*}
    (F : X.divisors ⧸ (principalDivisors X).addSubgroupOf X.divisors → α) :
    X.divisors ⧸ (principalDivisors X).addSubgroupOf X.divisors → α :=
  fun L => F (L + QuotientAddGroup.mk ⟨Function.locallyFinsuppWithin.single x 1, fun y hy => by
    rw [Function.locallyFinsuppWithin.single_apply] at hy
    split_ifs at hy with h <;> [exact h ▸ hx; exact absurd rfl hy]⟩)

end AlgebraicGeometry.Scheme

namespace GaugeTheory
variable (Γ G : Type u) [Group Γ] [Group G]

/-- `Hom(Γ, G)`, `Γ = π₁(Σ, x)`, on which `G` acts by conjugation `g • ρ = g ρ g⁻¹`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §D.2, unnumbered, p. 421.
Catalogue: rt-con-hecke-operators-g-gauge-theory-tft-multiplication-operators. -/
structure RepresentationVariety : Type u where
  /-- The homomorphism `ρ : Γ → G`. -/
  toHom : Γ →* G

/-- The conjugation action of `G` on `Hom(Γ, G)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §D.2, unnumbered, p. 421.
Catalogue: rt-con-hecke-operators-g-gauge-theory-tft-multiplication-operators. -/
instance : MulAction G (RepresentationVariety Γ G) where
  smul g ρ := ⟨(MulAut.conj g).toMonoidHom.comp ρ.toHom⟩
  one_smul := fun ⟨_⟩ => congrArg _ (MonoidHom.ext fun _ => by simp)
  mul_smul g h := fun ⟨ρ⟩ => congrArg _ (MonoidHom.ext fun γ =>
    show g * h * ρ γ * (g * h)⁻¹ = g * (h * ρ γ * h⁻¹) * g⁻¹ by simp only [mul_inv_rev, mul_assoc])

/-- `Loc_G(Σ) = [Hom(π₁(Σ, x), G)/G]`, the action groupoid of conjugation.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §D.2, unnumbered, p. 421.
Catalogue: rt-con-hecke-operators-g-gauge-theory-tft-multiplication-operators. -/
abbrev LocalSystems : Type u := ActionCategory G (RepresentationVariety Γ G)

variable {Γ G} {𝒱 : Type*} [Category* 𝒱]

/-- The tautological bundle `V_x = ev_x^* V`, `V ∈ Rep(G)`, `ev_x : Loc_G(Σ) → pt/G`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §D.2, unnumbered, p. 421.
Catalogue: rt-con-hecke-operators-g-gauge-theory-tft-multiplication-operators. -/
def tautologicalBundle (V : Action 𝒱 G) : LocalSystems Γ G ⥤ 𝒱 :=
  ActionCategory.π G (RepresentationVariety Γ G) ⋙
    (Action.functorCategoryEquivalence 𝒱 G).functor.obj V

/-- The Hecke operator of `V ∈ Rep(G)` on `Z(Σ)`: multiplication `F ↦ F ⊗ V_x`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §D.2, unnumbered, p. 421.
Catalogue: rt-con-hecke-operators-g-gauge-theory-tft-multiplication-operators. -/
def heckeOperator [MonoidalCategory 𝒱] (V : Action 𝒱 G) :
    (LocalSystems Γ G ⥤ 𝒱) ⥤ (LocalSystems Γ G ⥤ 𝒱) :=
  tensorRight (tautologicalBundle V)

end GaugeTheory

namespace Subgroup
variable {G : Type*} [Group G] {k : Type*} [Ring k] {M : Type*} [AddGroup M]

/-- `n_α(1) = x_α(1) x_{-α}(-1) x_α(1)`, from the root subgroups `x_α : (k, +) → G`.
See more: Cabanes–Späth, *The McKay conjecture on character degrees*, §4.A, unnumbered (p. 27).
Catalogue: rt-con-tits-subgroup. -/
def titsElement (x : M → Multiplicative k →* G) (α : M) : G :=
  x α (.ofAdd 1) * x (-α) (.ofAdd (-1)) * x α (.ofAdd 1)

/-- The Tits subgroup (extended Weyl group) `V = ⟨n_α(1) : α ∈ Φ⟩`.
See more: Cabanes–Späth, *The McKay conjecture on character degrees*, §4.A, unnumbered (p. 27).
Catalogue: rt-con-tits-subgroup. -/
def titsSubgroup (Φ : Set M) (x : M → Multiplicative k →* G) : Subgroup G :=
  closure (titsElement x '' Φ)

/-- `H = V ∩ T`, the toral part of the Tits subgroup.
See more: Cabanes–Späth, *The McKay conjecture on character degrees*, §4.A, unnumbered (p. 27).
Catalogue: rt-con-tits-subgroup. -/
def titsTorusPart (T : Subgroup G) (Φ : Set M) (x : M → Multiplicative k →* G) : Subgroup G :=
  titsSubgroup Φ x ⊓ T

end Subgroup

namespace LinearMap
variable {R : Type*} [CommSemiring R] {A B A' B' : Type*} [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B] [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']

/-- The Gysin map `H^i(D) → H^{i+2}(X)`, Poincaré dual to restriction `r : H^m(X) → H^m(D)`,
`m = 2n-2-i`: `eX⁻¹ ∘ r^∨ ∘ eD` for `eD : H^i(D) ≅ H^m(D)^∨`, `eX : H^{i+2}(X) ≅ H^m(X)^∨`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology
of algebraic maps*, §1.1, unnumbered, p. 5.
Catalogue: rt-con-cup-product-c1-via-gysin-homomorphism. -/
def gysin (r : A →ₗ[R] B) (eD : B' ≃ₗ[R] Module.Dual R B) (eX : A' ≃ₗ[R] Module.Dual R A) :
    B' →ₗ[R] A' :=
  eX.symm.toLinearMap ∘ₗ r.dualMap ∘ₗ eD.toLinearMap

end LinearMap

namespace GradedRing
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [SetLike.GradedMonoid 𝒜]

/-- Cup product `∪c : H^i → H^{i+2}`, `a ↦ a ∪ c`, with a class `c ∈ H^2` (`c = c₁(H)`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology
of algebraic maps*, §1.1, unnumbered, p. 5.
Catalogue: rt-con-cup-product-c1-via-gysin-homomorphism. -/
def cupFirstChern (c : 𝒜 2) (i : ℕ) : 𝒜 i →ₗ[R] 𝒜 (i + 2) where
  toFun a := ⟨a * c, SetLike.GradedMul.mul_mem a.2 c.2⟩
  map_add' a b := Subtype.ext (add_mul (a : A) b c)
  map_smul' r a := Subtype.ext (smul_mul_assoc r (a : A) c)

end GradedRing

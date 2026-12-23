import Canon.RepresentationTheory.GeometricLanglands.KacMoody.CompletedEnveloping
import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson
import Canon.LinearAlgebra.RootSystem.Parity
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.CategoryTheory.Linear.FunctorCategory

universe u v

noncomputable section

open CategoryTheory MonoidalCategory

namespace RootPairing

/-- The value `s^y ∈ Hom(X, kˣ) = T(k)` at `s ∈ kˣ` of the cocharacter `y ∈ Y` of the torus `T`
with character group `X`: `χ ↦ s^{⟨χ, y⟩}`.
See more: beilinson-drinfeld-hitchin, §5.3.23, equation (274).
Catalogue: rt-con-normalization-satake-isomorphism-lg-aut-h. -/
def cocharacterValue {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
    (y : Y) {k : Type*} [CommRing k] (s : kˣ) : Multiplicative X →* kˣ :=
  (zpowersHom kˣ s).comp (AddMonoidHom.toMultiplicative (P.toLinearMap.flip y).toAddMonoidHom)

/-- The restriction of `(Sym²𝔤*)^G` to `𝔥 = k ⊗ X` (Chevalley restriction): the `k`-valued
symmetric biadditive forms `c` on the weight lattice `X` invariant under every reflection,
`c(s_α x, s_α y) = c(x, y)`.
See more: beilinson-drinfeld-hitchin, §5.3.23, equation (274).
Catalogue: rt-con-normalization-satake-isomorphism-lg-aut-h. -/
def reflectionInvariantForms {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) (k : Type*) [Field k] : Submodule k (X →+ X →+ k) where
  carrier := {c | (∀ x y, c x y = c y x) ∧ ∀ i x y, c (P.reflection i x) (P.reflection i y) = c x y}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' {c d} hc hd :=
    ⟨fun x y => by simp only [AddMonoidHom.add_apply, hc.1 x y, hd.1 x y],
      fun i x y => by simp only [AddMonoidHom.add_apply, hc.2 i x y, hd.2 i x y]⟩
  smul_mem' a c hc :=
    ⟨fun x y => by simp only [AddMonoidHom.smul_apply, hc.1 x y, smul_eq_mul],
      fun i x y => by simp only [AddMonoidHom.smul_apply, hc.2 i x y, smul_eq_mul]⟩

end RootPairing

namespace CategoryTheory

variable {k : Type u} [Field k] {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
  (h : 𝒞 ⥤ ModuleCat.{u} k) [h.Monoidal] (grading : ∀ M : 𝒞, ℤ → Submodule k (h.obj M))
  {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (b : P.Base) (IC : X → 𝒞) (ν : P.reflectionInvariantForms k →ₗ[k] (h ⟶ h))
  (LG : Type*) [Group LG] (torus : (Multiplicative X →* kˣ) →* LG)
  (negRoot : ι → Multiplicative k →* LG)

/-- The normalised Satake isomorphism `κ : ^LG ≅ Aut^⊗ h`: a group isomorphism from `^LG(k)` onto
the monoidal automorphisms of the fibre functor `h`, such that (i) the cocharacter `2ρ` of `^LH`
(the sum of the positive coroots of `^LG`, dual to the weight `2ρ` of `G`) acts on `h_a` by
`t^{-a}`; (ii) for `χ` dominant, `^LH` acts on `h_{-⟨χ, 2ρ⟩}(I_χ)` by `χ`; (iii) for every
`c ∈ (Sym²𝔤*)^G`, restricted to a reflection-invariant symmetric form on `X`, `f_c =
½ Σ_α c(α, α) y_α` (simple `α`) acts on each `h(M)` as `ν(c)`, `ν` `k`-linear, where
`y_α = dκ(u_{-α})` is the nilpotent `N_α` with `κ(u_{-α}(s)) = exp(s N_α)`, `u_{-α}` an injective
root subgroup. `k` has characteristic zero.
See more: beilinson-drinfeld-hitchin, §5.3.23, equation (274).
Catalogue: rt-con-normalization-satake-isomorphism-lg-aut-h. -/
structure SatakeNormalization [CharZero k] where
  /-- `κ : ^LG(k) → Aut h`. -/
  κ : LG →* Aut h
  /-- `κ(g)` is a tensor automorphism. -/
  isMonoidal (g : LG) : NatTrans.IsMonoidal (κ g).hom
  /-- `κ` is injective. -/
  injective : Function.Injective κ
  /-- Every tensor automorphism of `h` is some `κ(g)`. -/
  surjective (e : Aut h) : NatTrans.IsMonoidal e.hom → ∃ g, κ g = e
  /-- `h·` is a grading of each `h(M)`. -/
  isInternal (M : 𝒞) : DirectSum.IsInternal (grading M)
  /-- `^LH(k) ↪ ^LG(k)`. -/
  torus_injective : Function.Injective torus
  /-- `u_{-α_i} : 𝔾_a(k) ↪ ^LG(k)` is injective. -/
  negRoot_injective (i : ι) : Function.Injective (negRoot i)
  /-- `u_{-α_i}` is the root subgroup of weight `-α_i`: `t u(s) t⁻¹ = u(t(-α_i) s)`. -/
  negRoot_torus (i : ι) (t : Multiplicative X →* kˣ) (s : Multiplicative k) :
    torus t * negRoot i s * (torus t)⁻¹ =
      negRoot i (.ofAdd ((t (.ofAdd (-P.root i)) : k) * s.toAdd))
  /-- (i) `t^{2ρ}` acts on `h_a` by `t^{-a}`. -/
  twoRho_smul (s : kˣ) (M : 𝒞) (a : ℤ) : ∀ x ∈ grading M a,
    ((κ (torus (P.cocharacterValue b.flip.twoRho s))).hom.app M).hom x = ((s ^ (-a) : kˣ) : k) • x
  /-- (ii) `^LH` acts on the extreme piece `h_{-⟨χ, 2ρ⟩}(I_χ)` by `χ`, `χ` dominant. -/
  highestWeight (χ : X) (hχ : ∀ i ∈ b.support, 0 ≤ P.toLinearMap χ (P.coroot i))
    (t : Multiplicative X →* kˣ) : ∀ x ∈ grading (IC χ) (-P.toLinearMap χ b.flip.twoRho),
    ((κ (torus t)).hom.app (IC χ)).hom x = (t (.ofAdd χ) : k) • x
  /-- `N_α = dκ(y_α)` on `h(M)`. -/
  dRoot (i : ι) (M : 𝒞) : Module.End k (h.obj M)
  /-- `κ(u_{-α}(s)) = exp(s N_α)`, `N_α` nilpotent. -/
  negRoot_exp (i : ι) (M : 𝒞) : ∃ d : ℕ, dRoot i M ^ d = 0 ∧ ∀ s : k,
    ((κ (negRoot i (.ofAdd s))).hom.app M).hom =
      ∑ n ∈ Finset.range d, (s ^ n / n.factorial : k) • dRoot i M ^ n
  /-- (iii) for every invariant form `c`, `f_c = ½ Σ_α c(α, α) y_α` acts on `h(M)` as `ν(c)`. -/
  principalNilpotent (c : P.reflectionInvariantForms k) (M : 𝒞) :
    ∑ i ∈ b.support, ((c : X →+ X →+ k) (P.root i) (P.root i) / 2) • dRoot i M =
      ((ν c).app M).hom

end CategoryTheory

namespace LieAlgebra

open LaurentSeries

/-- The family of the completed enveloping algebras `U′^{c+hb}(𝔤 ⊗ K)` with the parameter `h`, for an
invariant symmetric form `b` and the form `c = -½ Tr(ad · ad)` of (18), and its value at `h = 0`. Both
algebras may be given up to isomorphism: `A` is the completed enveloping algebra of the extension of
`𝔤 ⊗ K` by `k·1 ⊕ k·h`, and `A₀ = A/hA` is then `U′^c`.
See more: beilinson-drinfeld-hitchin, §3.6.12, unnumbered.
Catalogue: rt-con-hayashi-type-poisson-bracket-b-general-invariant-form-b. -/
structure TwistedEnvelopingFamily (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g]
    [LieAlgebra k g] [FiniteDimensional k g] (b : LinearMap.BilinForm k g) (A A₀ : Type*) [Ring A]
    [Algebra k A] [Ring A₀] extends FlatDeformation A A₀ where
  /-- `b` is invariant. -/
  lieInvariant : b.lieInvariant g
  /-- `b` is symmetric. -/
  isSymm : b.IsSymm
  /-- `A` is the completed enveloping algebra. -/
  equiv : ComplementaryLemmas.CompletedKacMoodyFamily k g (kacMoodyForm k g) b
    (ComplementaryLemmas.kacMoodyForm_lieInvariant k g) (ComplementaryLemmas.kacMoodyForm_isSymm k g)
    lieInvariant isSymm ≃ₐ[k] A
  equiv_parameter : equiv (ComplementaryLemmas.CompletedKacMoodyFamily.parameter ..) = h

/-- The Poisson bracket `{,}_b` on the centre `Z` of `A₀ = U′^c`: `{z, z'}_b = [z̃, z̃']/h mod h`
in the family `U′^{c+hb}` (the bracket of §3.6.2 is `b = c`).
See more: beilinson-drinfeld-hitchin, §3.6.12, unnumbered.
Catalogue: rt-con-hayashi-type-poisson-bracket-b-general-invariant-form-b. -/
def TwistedEnvelopingFamily.poissonBracket {k : Type u} [Field k] [CharZero k] {g : Type v}
    [LieRing g] [LieAlgebra k g] [FiniteDimensional k g] {b : LinearMap.BilinForm k g}
    {A A₀ : Type*} [Ring A] [Algebra k A] [Ring A₀] (F : TwistedEnvelopingFamily k g b A A₀)
    (z z' : Subring.center A₀) : A₀ :=
  F.hayashiBracket z z'

end LieAlgebra

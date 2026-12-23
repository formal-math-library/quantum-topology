import Canon.AlgebraicTopology.CharacteristicClass.Chern
import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson
import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Basic

universe w v u

open CategoryTheory Opposite Bundle TopPair Limits

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

namespace CategoryTheory.DGCategory

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- An *isomorphism* `U ≅ V` in a d.g.c.: a degree-zero map `f` with `d(f) = 0` having an inverse
which is also of degree zero and closed.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-def-isomorphism-differential-graded-category. -/
structure DGIso (X Y : C) extends X ≅ Y where
  hom_mem : hom ∈ homDeg X Y 0
  inv_mem : inv ∈ homDeg Y X 0
  d_hom : d X Y hom = 0
  d_inv : d Y X inv = 0

end CategoryTheory.DGCategory

/-- The *groupoid of representations* of `Γ` in `G`: objects the homomorphisms `ρ : Γ → G`, and
`Hom(ρ, ρ') = {g ∈ G | g ρ(γ) = ρ'(γ) g for all γ}`; composition is multiplication in `G`
(`f ≫ g` is `g f`).
See more: Simpson, Higgs bundles and local systems, §6 (Principal Objects), unnumbered.
Catalogue: rt-def-groupoid-representations-algebraic-group-g. -/
structure RepresentationGroupoid (Γ G : Type*) [Group Γ] [Group G] where
  /-- The representation `ρ : Γ → G`. -/
  rep : Γ →* G

/-- The groupoid structure on `RepresentationGroupoid Γ G`: `g : ρ ⟶ ρ'` conjugates `ρ` to `ρ'`.
See more: Simpson, Higgs bundles and local systems, §6 (Principal Objects), unnumbered.
Catalogue: rt-def-groupoid-representations-algebraic-group-g. -/
instance (Γ G : Type*) [Group Γ] [Group G] : Groupoid (RepresentationGroupoid Γ G) where
  Hom ρ ρ' := {g : G // ∀ γ, g * ρ.rep γ = ρ'.rep γ * g}
  id _ := ⟨1, fun γ => by rw [one_mul, mul_one]⟩
  comp f g := ⟨g.1 * f.1, fun γ => by
    simp only [mul_assoc, f.2 γ]; simp only [← mul_assoc, g.2 γ]⟩
  inv f := ⟨f.1⁻¹, fun γ => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, f.2 γ, mul_assoc, mul_inv_cancel, mul_one]⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

section Chern

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {V : Type}
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The *vector bundle over `BH` induced by* a continuous complex representation `ρ` of `H`, for a
universal bundle `EH → BH`: a complex vector bundle `ω` over `BH = EH/H` with fibre `ℂⁿ`, with a
homeomorphism of its total space onto the Borel quotient `EH ×_H V = (EH × V)/(x, v) ∼ (hx, ρ(h)v)`
that, over `[x]`, is `e ↦ [x, L e]` for a `ℂ`-linear `L : ω_[x] ≃ V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §5.1, unnumbered, p. 112.
Catalogue: rt-def-chern-class. -/
structure Representation.BorelVectorBundle (ρ : Representation ℂ H V)
    (P : UniversalPrincipalBundle H) (n : ℕ) where
  continuous_action : Continuous fun p : H × V => ρ p.1 p.2
  /-- The fibres `ω_b`. -/
  fibre : Quotient (MulAction.orbitRel H P.E) → Type
  [addCommGroup : ∀ b, AddCommGroup (fibre b)]
  [module : ∀ b, Module ℂ (fibre b)]
  [totalSpaceTop : TopologicalSpace (TotalSpace ℂ^n fibre)]
  [fibreTop : ∀ b, TopologicalSpace (fibre b)]
  [fiberBundle : FiberBundle ℂ^n fibre]
  [vectorBundle : VectorBundle ℂ ℂ^n fibre]
  /-- `E(ω) ≅ EH ×_H V`. -/
  toBorel : TotalSpace ℂ^n fibre ≃ₜ Quot fun a b : P.E × V => ∃ h : H, b = (h • a.1, ρ h a.2)
  toBorel_mk : ∀ x : P.E, ∃ L : fibre (Quotient.mk _ x) ≃ₗ[ℂ] V,
    ∀ e, toBorel ⟨Quotient.mk _ x, e⟩ = Quot.mk _ (x, L e)

attribute [instance] Representation.BorelVectorBundle.addCommGroup
  Representation.BorelVectorBundle.module Representation.BorelVectorBundle.totalSpaceTop
  Representation.BorelVectorBundle.fibreTop Representation.BorelVectorBundle.fiberBundle
  Representation.BorelVectorBundle.vectorBundle

/-- The *Chern class* `cᵢ(V) ∈ H²ⁱ(BH; ℤ)` of a complex representation `V` of a topological group
`H`: the Chern class `cᵢ` (for the system `c`) of the vector bundle over `BH` induced by `V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §5.1, unnumbered, p. 112.
Catalogue: rt-def-chern-class. -/
noncomputable def Representation.BorelVectorBundle.chernClass {T : OrdinaryCohomologyWithCup.{0} ℤ}
    (c : Bundle.ChernClasses T) {ρ : Representation ℂ H V} {P : UniversalPrincipalBundle H}
    {n : ℕ} (β : ρ.BorelVectorBundle P n) (i : ℕ) :
    (incl.op ⋙ T.A ((2 * i : ℕ) : ℤ)).obj (op (TopCat.of (Quotient (MulAction.orbitRel H P.E)))) :=
  c.chernClass i n β.fibre

end Chern

namespace LieAlgebra

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The *local quantization condition* for Harish-Chandra-pair data `(𝔤, 𝔨, K, Ad)`: a Lie
algebra `𝔤` over a field `k`, a Lie subalgebra `𝔨`, and a group `K` acting on `𝔤` through `Ad`
by Lie algebra automorphisms (`hAd`) that preserve `𝔨` (`_h𝔨`), so that `K` acts on `Sym(𝔤/𝔨)`
and on `U𝔤/(U𝔤)𝔨` (`𝔨` is not required to be `Lie K`). The condition: the symbol map
`σ : gr D_{(𝔤,K)} ↪ P_{(𝔤,K)}`, `D = (U𝔤/(U𝔤)𝔨)^K`, `P = (Sym(𝔤/𝔨))^K`, is an isomorphism,
i.e. onto: every `K`-invariant `p ∈ Symⁿ(𝔤/𝔨)` (the image `s(t)` of some `t ∈ 𝔤^{⊗n}`) is the
symbol of a `u ∈ U𝔤` with `K`-invariant class, that is `u ≡ t mod F_{n-1}U𝔤 + (U𝔤)𝔨`.
`F_{n-1}` is the image of tensors of degree `< n`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin…*, §1.2.2, (12).
Catalogue: rt-def-local-quantization-condition. -/
def LocalQuantizationCondition (𝔨 : LieSubalgebra k g) (Ad : K →* Module.End k g)
    (hAd : ∀ κ x y, Ad κ ⁅x, y⁆ = ⁅Ad κ x, Ad κ y⁆)
    (_h𝔨 : ∀ κ, ∀ x ∈ 𝔨, Ad κ x ∈ 𝔨) : Prop :=
  let T : ℕ → Submodule k (TensorAlgebra k g) := fun n => LinearMap.range (TensorAlgebra.ι k) ^ n
  let mk := (UniversalEnvelopingAlgebra.mkAlgHom k g).toLinearMap
  let I : Submodule k (UniversalEnvelopingAlgebra k g) :=
    (Submodule.span (UniversalEnvelopingAlgebra k g)
      ((UniversalEnvelopingAlgebra.ι k (L := g)) '' (𝔨 : Set g))).restrictScalars k
  let s := TensorAlgebra.lift k ((SymmetricAlgebra.ι k (g ⧸ 𝔨.toSubmodule)).comp 𝔨.toSubmodule.mkQ)
  let adT := fun κ => TensorAlgebra.lift k ((TensorAlgebra.ι k (M := g)).comp (Ad κ))
  let adU := fun κ => UniversalEnvelopingAlgebra.lift k
    ((UniversalEnvelopingAlgebra.ι k (L := g)).comp
      ({ Ad κ with map_lie' := hAd κ _ _ } : g →ₗ⁅k⁆ g))
  ∀ (n : ℕ) (t : TensorAlgebra k g), t ∈ T n → (∀ κ, s (adT κ t) = s t) →
    ∃ u, (∀ κ, adU κ u - u ∈ I) ∧ u - mk t ∈ (⨆ (m : ℕ) (_ : m < n), (T m).map mk) ⊔ I

end LieAlgebra

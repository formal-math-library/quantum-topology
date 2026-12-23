import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe v₁ u₁

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj

namespace CategoryTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] [MonoidalCategory 𝒟]

/-- The balanced tensor product `N ⊗_A M` of a right `A`-module `N` (`actN : N ⊗ A → N`) and a
left `A`-module `M` (`actM : A ⊗ M → M`) over a monoid object `A`: the coequalizer of
`actN ⊗ M` and `(N ⊗ actM) ∘ α` from `(N ⊗ A) ⊗ M` to `N ⊗ M`. It is the bare-action form of
Mathlib's `Bimod.TensorBimod.X`: `balancedTensor P.actRight Q.actLeft = Bimod.TensorBimod.X P Q`
for bimodules `P`, `Q`, by `rfl`. Neither the monoid structure of `A` nor the module laws enter.
See more: glc-ii-kac-moody-fle, §3.5.4, eq. (3.15).
Catalogue: rt-con-relative-tensor-product-functor-comparing-indcoh-monodromy-f. -/
abbrev balancedTensor [HasCoequalizers 𝒟] {N A M : 𝒟} (actN : N ⊗ A ⟶ N)
    (actM : A ⊗ M ⟶ M) : 𝒟 :=
  coequalizer (actN ▷ M) ((α_ N A M).hom ≫ N ◁ actM)

/-- The map `N ⊗_A M → T` induced by an `A`-balanced map `h : N ⊗ M → T`.
See more: glc-ii-kac-moody-fle, §3.5.4, eq. (3.15).
Catalogue: rt-con-relative-tensor-product-functor-comparing-indcoh-monodromy-f. -/
def balancedTensorDesc [HasCoequalizers 𝒟] {N A M T : 𝒟} {actN : N ⊗ A ⟶ N}
    {actM : A ⊗ M ⟶ M} (h : N ⊗ M ⟶ T) (w : actN ▷ M ≫ h = ((α_ N A M).hom ≫ N ◁ actM) ≫ h) :
    balancedTensor actN actM ⟶ T :=
  coequalizer.desc h w

/-- The map of eq. (3.15) out of the relative tensor product `B ⊗_A M → P`, induced by
`B ⊗ M → B ⊗ P → P` (`φ`, then the action `actP`). Here `B` (`IndCoh^!(Op^{mon-free})`) is a right
`A`-module through `j = ι^! : A → B`, `P` a left `B`-module (`actP`, associative), and
`φ = ι^! : M → P` is `A`-linear. Only the monoid structure of `B` enters, not that of `A`.
See more: glc-ii-kac-moody-fle, §3.5.4, eq. (3.15).
Catalogue: rt-con-relative-tensor-product-functor-comparing-indcoh-monodromy-f. -/
def balancedTensorLift [HasCoequalizers 𝒟] {A B M P : 𝒟} [MonObj B] (j : A ⟶ B)
    (actM : A ⊗ M ⟶ M) (actP : B ⊗ P ⟶ P)
    (act_assoc : μ[B] ▷ P ≫ actP = (α_ B B P).hom ≫ B ◁ actP ≫ actP) (φ : M ⟶ P)
    (linear : actM ≫ φ = j ▷ M ≫ B ◁ φ ≫ actP) : balancedTensor (B ◁ j ≫ μ[B]) actM ⟶ P :=
  balancedTensorDesc (B ◁ φ ≫ actP) (by
    have e := congrArg (fun t => (α_ B A M).hom ≫ B ◁ t ≫ actP) linear
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e
    rw [Category.assoc, e, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, act_assoc,
      associator_naturality_right_assoc, associator_naturality_middle_assoc])

/-- The comparison functor of eq. (3.17), out of the relative tensor product `Q ⊗_{Sph^spec} O`
into `T`, induced by `Q ⊗ O → O → T` (the `Q`-action `a`, then
`push = (ι^{mon-free})_*^{IndCoh}`), `Sph^spec`-balanced for the actions `actQ`, `actO`. The
monoid structure of `Sph^spec` does not enter.
See more: glc-ii-kac-moody-fle, §3.6.4, eq. (3.17).
Catalogue: rt-con-spherical-quotient-comparison-functor-between-qcoh-regular-l. -/
def sphericalQuotientComparison [HasCoequalizers 𝒟] {S Q O T : 𝒟}
    (actQ : Q ⊗ S ⟶ Q) (actO : S ⊗ O ⟶ O) (a : Q ⊗ O ⟶ O) (push : O ⟶ T)
    (balanced : actQ ▷ O ≫ a ≫ push = ((α_ Q S O).hom ≫ Q ◁ actO) ≫ a ≫ push) :
    balancedTensor actQ actO ⟶ T :=
  balancedTensorDesc (a ≫ push) balanced

end CategoryTheory

namespace AlgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [Algebra R A]
  [Algebra R B] [Algebra R C]

/-- The extensions of an `A`-action `ρ : A → C` (`A = O_{Op^reg}`, `C = End(W_{g,crit})`) along
`φ : A → B` (`B = O_{MOp^reg_{Ǧ,P̌^-}}`): the algebra maps `ρ' : B → C` with `ρ' ∘ φ = ρ`.
See more: glc-iii-parabolic-induction, §F.4.5, unnumbered.
Catalogue: rt-con-extension-o-opreg-action-wg-crit-o-mopreg-induced-vector-bun. -/
def extensionsAlong (φ : A →ₐ[R] B) (ρ : A →ₐ[R] C) : Set (B →ₐ[R] C) :=
  {ρ' | ρ'.comp φ = ρ}

end AlgHom

namespace Representation

variable {k G W : Type*} (O : Type*) [CommRing k] [Group G] [CommRing O] [Algebra k O]
  [MulSemiringAction G O] [SMulCommClass G k O] [AddCommGroup W] [Module k W]

/-- The induced vector bundle `W_{MOp^reg}` of `W ∈ Rep(P̌^-)^♥`, as its module of sections
`(O(P) ⊗ W)^{P̌^-}` over `MOp^reg = P/P̌^-`: `O = O(P)` with `G = P̌^-` acting by algebra
automorphisms (right translation), `G` acting diagonally on `O ⊗ W`, and the sections a module
over `O^G = O(MOp^reg)` (Mathlib's `FixedPoints.subalgebra`) by multiplication on `O`.
See more: glc-iii-parabolic-induction, §F.4.5, unnumbered.
Catalogue: rt-con-extension-o-opreg-action-wg-crit-o-mopreg-induced-vector-bun. -/
def inducedSections (ρW : Representation k G W) :
    Submodule (FixedPoints.subalgebra k O G) (TensorProduct k O W) where
  carrier := ((ofDistribMulAction k G O).tprod ρW).invariants
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' c x hx g := by
    have key : ∀ (a : O) (y : TensorProduct k O W),
        (ofDistribMulAction k G O).tprod ρW g (a • y) =
          (g • a) • (ofDistribMulAction k G O).tprod ρW g y := fun a y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul b w =>
        simp only [TensorProduct.smul_tmul', tprod_apply, TensorProduct.map_tmul,
          ofDistribMulAction_apply_apply, smul_eq_mul, smul_mul']
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    change (ofDistribMulAction k G O).tprod ρW g ((c : O) • x) = (c : O) • x
    rw [key, c.2 g, (mem_invariants _ _).1 hx g]

end Representation

namespace AlgHom

variable {k A U : Type*} [CommRing k] [Ring A] [Ring U] [Algebra k A] [Algebra k U]

/-- The surjection `f : U^0/I·U^0 = A/J → U_0^♮ = ψ(A)` induced by `ψ : A → U^♮`, for
`J = hA + I·A` contained in `ker ψ`.
See more: beilinson-drinfeld-hitchin, 5.6.3.
Catalogue: rt-con-u-0-identification-z-image-u. -/
def imageFactorization (ψ : A →ₐ[k] U) (J : Ideal A) [J.IsTwoSided] (hJ : ∀ a ∈ J, ψ a = 0) :
    A ⧸ J →ₐ[k] ψ.range :=
  (Ideal.Quotient.liftₐ J ψ hJ).codRestrict ψ.range fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ψ.mem_range_self a

end AlgHom

namespace Submodule

variable {k U M : Type*} [CommRing k] [Ring U] [Algebra k U] [AddCommGroup M] [Module U M]

/-- `U_i^♭`: the elements of the submodule `U_i` that annihilate the vector `v` (a vector of
`Vac0` in the source), i.e. `U_i` intersected with the kernel of `u ↦ u • v`.
See more: beilinson-drinfeld-hitchin, 5.6.7.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
def vacuumAnnihilator (Ui : Submodule k U) (v : M) : Submodule k U :=
  Ui ⊓ (LinearMap.toSpanSingleton U M v).ker.restrictScalars k

/-- The natural map `U_1^♭/U_0^♭ → U_1^♮/U_0^♮`.
See more: beilinson-drinfeld-hitchin, 5.6.7.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
def vacuumAnnihilatorQuotientMap (U₀ U₁ : Submodule k U) (v : M) :
    U₁.vacuumAnnihilator v ⧸ (U₀.vacuumAnnihilator v).comap (U₁.vacuumAnnihilator v).subtype
      →ₗ[k] U₁ ⧸ U₀.comap U₁.subtype :=
  mapQ _ _ (inclusion inf_le_left) fun _ hx => hx.1

/-- The morphism (292) `I/I² → U_1^♭/U_0^♭`: the morphism (291) `m : I/I² → U_1^♮/U_0^♮`
followed by the inverse of the natural map, bijective by hypothesis.
See more: beilinson-drinfeld-hitchin, 5.6.7.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
def vacuumAnnihilatorCotangentMap {Z : Type*} [CommRing Z] [Algebra k Z] {I : Ideal Z}
    (U₀ U₁ : Submodule k U) (v : M) (m : I.Cotangent →ₗ[k] U₁ ⧸ U₀.comap U₁.subtype)
    (hbij : Function.Bijective (vacuumAnnihilatorQuotientMap U₀ U₁ v)) :
    I.Cotangent →ₗ[k]
      U₁.vacuumAnnihilator v ⧸ (U₀.vacuumAnnihilator v).comap (U₁.vacuumAnnihilator v).subtype :=
  (LinearEquiv.ofBijective _ hbij).symm.toLinearMap ∘ₗ m

end Submodule

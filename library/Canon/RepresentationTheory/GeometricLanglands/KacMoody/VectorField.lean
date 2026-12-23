import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Topology.Algebra.Group.Basic

universe u v w

namespace Derivation

variable (R : Type u) [CommRing R] (A : Type v) [CommRing A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- The Lie algebra `Vect` of vector fields on a topological commutative `R`-algebra `A` (for
`A = Fun LU`, vector fields on `LU`): the continuous `R`-linear endomorphisms of `A` satisfying the
Leibniz rule, with the commutator bracket.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.1, unnumbered, prose.
Catalogue: rt-def-vector-field-lu-topological-lie-algebra-vect-lu. -/
def vectorFields : LieSubalgebra R (Derivation R A A) where
  carrier := {D | Continuous D}
  add_mem' {D₁ D₂} h₁ h₂ := by
    change Continuous ⇑(D₁ + D₂); rw [coe_add]; exact h₁.add h₂
  zero_mem' := by change Continuous ⇑(0 : Derivation R A A); rw [coe_zero]; exact continuous_zero
  smul_mem' r D h := by change Continuous ⇑(r • D); rw [coe_smul]; exact h.const_smul r
  lie_mem' {D₁ D₂} h₁ h₂ := by
    change Continuous fun a ↦ D₁ (D₂ a) - D₂ (D₁ a)
    exact (h₁.comp h₂).sub (h₂.comp h₁)

end Derivation

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

open SemiDirectSum UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {g : Type w} [LieRing g] [LieAlgebra k g] (τ : g →ₗ⁅k⁆ Derivation k A A)

/-- The action `τ` of `𝔤` on `O(U)` by derivations, as derivations of the abelian Lie
algebra `O(U)`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 13, prose.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
def actionLieDerivation : g →ₗ⁅k⁆ LieDerivation k A A where
  toFun ξ := ⟨(τ ξ).toLinearMap, fun a b ↦ by
    change τ ξ (a * b - b * a) = (a * τ ξ b - τ ξ b * a) - (b * τ ξ a - τ ξ a * b)
    simp only [mul_comm, sub_self, map_zero]⟩
  map_add' ξ η := LieDerivation.ext fun a ↦ by
    simp only [map_add, Derivation.coe_add_linearMap, LieDerivation.mk_coe, LinearMap.add_apply,
      Derivation.coeFn_coe, LieDerivation.coe_add, Pi.add_apply]
  map_smul' c ξ := LieDerivation.ext fun a ↦ by
    simp only [map_smul, Derivation.coe_smul_linearMap, LieDerivation.mk_coe, LinearMap.smul_apply,
      Derivation.coeFn_coe, RingHom.id_apply, LieDerivation.coe_smul, Pi.smul_apply]
  map_lie' {ξ η} := LieDerivation.ext fun a ↦ by
    change τ ⁅ξ, η⁆ a = τ ξ (τ η a) - τ η (τ ξ a)
    rw [LieHom.map_lie]; rfl

/-- The linear maps `ω : 𝔤 → O(U)` satisfying relation (1),
`ω([ξ, η]) = τ(ξ) ω(η) - τ(η) ω(ξ)` (the `1`-cocycles of `𝔤` with values in `O(U)`); they form a
vector space.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 13, prose.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
def oneCocycles : Submodule k (g →ₗ[k] A) where
  carrier := {ω | ∀ ξ η, ω ⁅ξ, η⁆ = τ ξ (ω η) - τ η (ω ξ)}
  add_mem' {ω₁ ω₂} h₁ h₂ ξ η := by
    simp only [LinearMap.add_apply, h₁ ξ η, h₂ ξ η, map_add]; abel
  zero_mem' ξ η := by simp only [LinearMap.zero_apply, map_zero, sub_self]
  smul_mem' c ω h ξ η := by
    simp only [LinearMap.smul_apply, h ξ η, smul_sub, Derivation.map_smul]

/-- The relations `ι(a) ι(b) = ι(ab)` and `1 = ι(1)` on `U(O(U) ⋊ 𝔤)` whose quotient is `U°(U)`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 13, prose.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
inductive SmashRel :
    UniversalEnvelopingAlgebra k (A ⋊⁅actionLieDerivation τ⁆ g) →
      UniversalEnvelopingAlgebra k (A ⋊⁅actionLieDerivation τ⁆ g) → Prop
  /-- The product of `O(U)` is the product of `U°(U)`. -/
  | mul (a b : A) : SmashRel (ι k (inl _ a) * ι k (inl _ b)) (ι k (inl _ (a * b)))
  /-- The unit of `O(U)` is the unit of `U°(U)`. -/
  | one : SmashRel 1 (ι k (inl _ 1))

/-- The algebra `U°(U) = O(U) ⊗ U(𝔤)` of sections of `U°` over `U`, with `O(U)` a subalgebra and
`[ξ, f] = τ(ξ) f`: the quotient of `U(O(U) ⋊ 𝔤)` by `SmashRel`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 13, prose.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
abbrev SmashEnvelopingAlgebra : Type _ := RingQuot (SmashRel τ)

/-- The Lie endomorphism `(a, ξ) ↦ (a - ω(ξ), ξ)` of `O(U) ⋊ 𝔤` for a cocycle `ω`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 13, prose.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
def cocycleShear (ω : oneCocycles τ) :
    (A ⋊⁅actionLieDerivation τ⁆ g) →ₗ⁅k⁆ (A ⋊⁅actionLieDerivation τ⁆ g) where
  toFun x := ⟨x.left - (ω : g →ₗ[k] A) x.right, x.right⟩
  map_add' x y := by ext <;> simp only [add_eq_mk, map_add]; abel
  map_smul' c x := by ext <;> simp only [smul_eq_mk, map_smul, RingHom.id_apply, smul_sub]
  map_lie' {x y} := by
    ext
    · let w : g →ₗ[k] A := ω
      show ⁅x.left, y.left⁆ + τ x.right y.left - τ y.right x.left - w ⁅x.right, y.right⁆ =
        ⁅x.left - w x.right, y.left - w y.right⁆ + τ x.right (y.left - w y.right) -
          τ y.right (x.left - w x.right)
      rw [ω.2 x.right y.right, map_sub, map_sub]
      simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      abel
    · rfl

/-- The algebra endomorphism of `U°(U)` induced by `cocycleShear τ ω`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 13, prose.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
noncomputable def cocycleEndo (ω : oneCocycles τ) :
    SmashEnvelopingAlgebra τ →ₐ[k] SmashEnvelopingAlgebra τ :=
  RingQuot.liftAlgHom k ⟨(RingQuot.mkAlgHom k (SmashRel τ)).comp (lift k ((ι k).comp
    (cocycleShear τ ω))), by
    rintro _ _ (⟨a, b⟩ | _)
    · simpa only [cocycleShear, inl_eq_mk, ι_apply, AlgHom.coe_comp, Function.comp_apply, map_mul,
        lift_ι_apply', LieHom.coe_comp, LieHom.coe_mk, map_zero, sub_zero] using
        RingQuot.mkAlgHom_rel k (SmashRel.mul (τ := τ) a b)
    · simpa only [cocycleShear, AlgHom.coe_comp, Function.comp_apply, map_one, inl_eq_mk, ι_apply,
        lift_ι_apply', LieHom.coe_comp, LieHom.coe_mk, map_zero, sub_zero] using
        RingQuot.mkAlgHom_rel k (SmashRel.one (τ := τ))⟩

/-- The automorphism `ρ_ω` of `U°|U` attached to a cocycle `ω`: it fixes `O(U)` and sends
`1 ⊗ ξ` to `1 ⊗ ξ - ω(ξ) ⊗ 1`, hence `f ⊗ ξ` to `f ⊗ ξ - f ω(ξ) ⊗ 1`; its inverse is `ρ_{-ω}`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 13, prose.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
noncomputable def cocycleAut (ω : oneCocycles τ) :
    SmashEnvelopingAlgebra τ ≃ₐ[k] SmashEnvelopingAlgebra τ :=
  AlgEquiv.ofAlgHom (cocycleEndo τ ω) (cocycleEndo τ (-ω))
    (by
      ext x
      simp only [cocycleEndo, cocycleShear, NegMemClass.coe_neg, LinearMap.neg_apply,
        sub_neg_eq_add, AlgHom.toLieHom_comp, LieHom.coe_comp, AlgHom.coe_toLieHom,
        Function.comp_apply, ι_apply, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.coe_comp,
        lift_ι_apply', LieHom.coe_mk, add_sub_cancel_right, AlgHom.id_comp])
    (by
      ext x
      simp only [cocycleEndo, cocycleShear, NegMemClass.coe_neg, LinearMap.neg_apply,
        sub_neg_eq_add, AlgHom.toLieHom_comp, LieHom.coe_comp, AlgHom.coe_toLieHom,
        Function.comp_apply, ι_apply, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.coe_comp,
        lift_ι_apply', LieHom.coe_mk, sub_add_cancel, AlgHom.id_comp])

end LieAlgebra

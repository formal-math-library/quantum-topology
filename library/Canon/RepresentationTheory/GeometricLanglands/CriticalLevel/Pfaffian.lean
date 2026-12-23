import Canon.AlgebraicGeometry.AffineGrassmannian.LineBundle
import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian
import Canon.AlgebraicGeometry.Curve.Pfaffian
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.TensorProduct.Associator

universe u

open TensorProduct

namespace LieAlgebra

variable (k 𝔤 : Type u) [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- The space `β` of symmetric invariant bilinear forms on the Lie algebra `𝔤`: the forms `Φ`
with `Φ(x, y) = Φ(y, x)` and `Φ([x, y], z) = -Φ(y, [x, z])`. For `𝔤` simple and
finite-dimensional this space is a line (§4.4.5); `λ^can_L` depends on a square root of this
line instead of on a chosen form in it.
See more: beilinson-drinfeld-hitchin, §4.6.20.
Catalogue: rt-con-toward-more-canonical-local-pfaffian-bundle-can-l. -/
def invariantSymmForms : Submodule k (LinearMap.BilinForm k 𝔤) where
  carrier := {Φ | Φ.IsSymm ∧ Φ.lieInvariant 𝔤}
  zero_mem' := ⟨LinearMap.BilinForm.isSymm_zero, fun x y z => by
    simp only [LinearMap.zero_apply, neg_zero]⟩
  add_mem' {Φ Ψ} (hΦ : Φ.IsSymm ∧ Φ.lieInvariant 𝔤) (hΨ : Ψ.IsSymm ∧ Ψ.lieInvariant 𝔤) :=
    ⟨hΦ.1.add hΨ.1, fun x y z => by
      simp only [LinearMap.add_apply, hΦ.2 x y z, hΨ.2 x y z, neg_add]⟩
  smul_mem' c Φ (hΦ : Φ.IsSymm ∧ Φ.lieInvariant 𝔤) := ⟨hΦ.1.smul c, fun x y z => by
    simp only [LinearMap.smul_apply, hΦ.2 x y z, smul_neg]⟩

/-- The additive group of `β = invariantSymmForms k 𝔤`: `Submodule.addCommGroup` along the
`AddCommGroup` of bilinear forms, given explicitly (instance search meets `LinearMap.addCommMonoid`
first and does not find it).
See more: beilinson-drinfeld-hitchin, §4.6.20.
Catalogue: rt-con-toward-more-canonical-local-pfaffian-bundle-can-l. -/
instance : AddCommGroup (invariantSymmForms k 𝔤) :=
  @Submodule.addCommGroup k (LinearMap.BilinForm k 𝔤) _ LinearMap.addCommGroup _
    (invariantSymmForms k 𝔤)

/-- The canonical bilinear form on `𝔤 ⊗ β^{1/2}` (symmetric when `β^{1/2}` is a line), for a square
root `σ : β^{1/2} ⊗ β^{1/2} ≅ β` of the line `β = invariantSymmForms k 𝔤`:
`(x ⊗ a, y ⊗ b) ↦ σ(a ⊗ b)(x, y)`. It depends on `β^{1/2}` and on no chosen form: the orthogonal
space on which §4.6.20 forms `SO(𝔤 ⊗ β^{1/2})` in place of `SO(𝔤)`, the first step of `λ^can_L`.
A basis vector `a` of `β^{1/2}` identifies it with `(𝔤, σ(a ⊗ a))`, the non-canonical choice.
See more: beilinson-drinfeld-hitchin, §4.6.20.
Catalogue: rt-con-toward-more-canonical-local-pfaffian-bundle-can-l. -/
noncomputable def canonicalForm
    (s : CategoryTheory.MonoidalCategory.SquareRoot (ModuleCat.of k (invariantSymmForms k 𝔤))) :
    LinearMap.BilinForm k (𝔤 ⊗[k] s.root) :=
  TensorProduct.curry <|
    TensorProduct.lift (TensorProduct.uncurry (RingHom.id k) 𝔤 𝔤 k).flip ∘ₗ
      TensorProduct.map LinearMap.id ((invariantSymmForms k 𝔤).subtype ∘ₗ s.iso.hom.hom) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k 𝔤 s.root 𝔤 s.root).toLinearMap

end LieAlgebra

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {Z : Type u} [CommGroup Z]

/-- The composite of BD's (215) `ψ : Z → Hom(G(K), G_m)` (the action of `Z` on the central
extension (217)) with the natural embedding `Hom(G(K), G_m) ↪ H⁰(GR, O^*)`, at `R`-points:
a character `ψ(z) : G(R((t))) → Rˣ` trivial on `G(R[[t]])` (hypothesis `hψ`, the domain of the
embedding; the characters coming from `Z` factor through `π₀(G(K))`) is constant on the cosets
`g G(R[[t]])`, hence the function `g G(R[[t]]) ↦ ψ(z)(g)` on `Gr(R)`.
See more: beilinson-drinfeld-hitchin, §4.6.8, equation (235).
Catalogue: rt-con-z-action-local-pfaffian-bundle-via-characters-0. -/
noncomputable def zCharacterFunctions (ψ : Z →* (LoopGroup k H R →* Rˣ))
    (hψ : ∀ z, (ArcGroup.toLoopGroup k H R).range ≤ (ψ z).ker) :
    Z →* (AffineGrassmannian k H R → Rˣ) where
  toFun z := Quotient.lift (fun g => ψ z g) fun a b hab => by
    have h : ψ z (a⁻¹ * b) = 1 := hψ z (QuotientGroup.leftRel_apply.mp hab)
    rw [map_mul, map_inv, inv_mul_eq_one] at h
    exact h
  map_one' := funext fun x => QuotientGroup.induction_on x fun g => by
    change ψ 1 g = 1
    rw [map_one, MonoidHom.one_apply]
  map_mul' z w := funext fun x => QuotientGroup.induction_on x fun g => by
    change ψ (z * w) g = ψ z g * ψ w g
    rw [map_mul, MonoidHom.mul_apply]

/-- BD's morphism (235) `Z → H⁰(GR, O^*)` through which `Z = Aut L` acts on `λ_L`: the inverse of
`zCharacterFunctions`, the composite of (215) with `Hom(G(K), G_m) ↪ H⁰(GR, O^*)`; so
`z ↦ (g G(O) ↦ ψ(z)(g)⁻¹)`. For `ψ(z)(g) = χ_{[g]}(z)` (`π₀(GR) ≅ Z^∨`) it is `zAction`,
`z ↦ f_z⁻¹`; `zStructure k H (zActionOfCharacters k H ψ hψ)` is the resulting action on line
bundles on `GR`.
See more: beilinson-drinfeld-hitchin, §4.6.8, equation (235).
Catalogue: rt-con-z-action-local-pfaffian-bundle-via-characters-0. -/
noncomputable def zActionOfCharacters (ψ : Z →* (LoopGroup k H R →* Rˣ))
    (hψ : ∀ z, (ArcGroup.toLoopGroup k H R).range ≤ (ψ z).ker) :
    Z →* (AffineGrassmannian k H R → Rˣ) :=
  (zCharacterFunctions k H ψ hψ)⁻¹

end AlgebraicGeometry.AffineGrassmannian

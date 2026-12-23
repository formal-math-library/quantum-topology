import Canon.AlgebraicGeometry.GIT.Stability
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup
import Canon.RepresentationTheory.Springer.Exotic.TiltingGenerator

/-!
# Weights of morphisms between equivariant sheaves

Let the multiplicative group `𝔾ₘ` over a ring `k` act on a scheme `X` over `k`. It acts on the
morphisms between two `𝔾ₘ`-equivariant `𝒪_X`-modules, and so on the endomorphisms of a sum of
equivariant modules.

## Main definitions

* `ComplementaryLemmas.SheafEquivariance G X E`: the equivariant structures on an `𝒪_X`-module `E`.
* `ComplementaryLemmas.SheafEquivariance.weight`: the morphisms of a given weight.
* `ComplementaryLemmas.SheafEquivariance.endWeight`: the endomorphisms of a sum of a given weight.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme.Modules
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace ComplementaryLemmas

/-- An equivariant structure on an `𝒪_X`-module `E`, for a group scheme `G` over `S` that acts on
`X` by `σ : G × X → X`: an isomorphism `σ^* E ≅ pr₂^* E` on `G × X`, which on the fibres at `(g, x)`
is the inverse `E_{g x} → E_x` of the action of `g`. It is the identity at the unit of `G`, and on
`G × G × X` the one for a product `g h` is the one for `g` followed by the one for `h`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.3.1, unnumbered. -/
structure SheafEquivariance {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]
    (E : X.left.Modules) where
  /-- The isomorphism `σ^* E ≅ pr₂^* E`. -/
  iso : (Scheme.Modules.pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ≅
    (Scheme.Modules.pullback (snd G X).left).obj E
  /-- The unit law: along `(e, id) : X ⟶ G × X` the isomorphism is the identity of `E`. -/
  iso_unit : pullbackIsoComp ((λ_ X).inv ≫ η[G] ▷ X).left iso =
    (pullbackCongr (unitSection_smul_left G X)).app E
  /-- The cocycle law `(m × id)^* φ = pr₂₃^* φ ∘ (id × σ)^* φ` on `G × G × X`. -/
  iso_cocycle : pullbackIsoComp ((α_ G G X).inv ≫ μ[G] ▷ X).left iso =
    (pullbackCongr (mul_smul_left G X)).app E ≪≫
      pullbackIsoComp (G ◁ γ[G, X]).left iso ≪≫
      (pullbackCongr (whiskerLeft_smul_snd_left G X)).app E ≪≫
      pullbackIsoComp (snd G (G ⊗ X)).left iso ≪≫
      (pullbackCongr (snd_snd_left G X)).app E

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The character `t ↦ t ^ n` of the multiplicative group `𝔾ₘ`, as a function on `𝔾ₘ × X`. -/
noncomputable def gmCharacter (n : ℤ) : Γ((multiplicativeGroup k ⊗ X).left, ⊤) :=
  (fst (multiplicativeGroup k) X).left.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv (LaurentPolynomial.T n))

variable {X} [ModObj (multiplicativeGroup k) X]

/-- The morphisms `f : E ⟶ F` of weight `n` between two `𝔾ₘ`-equivariant modules on `X`: those
with `t f t⁻¹ = t ^ n f` for `t` in `𝔾ₘ`, as an equation of morphisms `σ^* E ⟶ pr₂^* F` on
`𝔾ₘ × X`. So `t` acts on a function `f` on `X` by `(t f)(x) = f(t⁻¹ x)`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.3.2, unnumbered. -/
noncomputable def SheafEquivariance.weight {E F : X.left.Modules}
    (φ : SheafEquivariance (multiplicativeGroup k) X E)
    (ψ : SheafEquivariance (multiplicativeGroup k) X F) (n : ℤ) : AddSubgroup (E ⟶ F) where
  carrier := {f |
    φ.iso.hom ≫ (Scheme.Modules.pullback (snd (multiplicativeGroup k) X).left).map f =
      (Scheme.Modules.pullback
        (γ[multiplicativeGroup k, X] : multiplicativeGroup k ⊗ X ⟶ X).left).map f ≫
        ψ.iso.hom ≫ globalSMul _ (gmCharacter X n)}
  zero_mem' := by
    change _ ≫ (Scheme.Modules.pullback _).map (0 : E ⟶ F) =
      (Scheme.Modules.pullback _).map (0 : E ⟶ F) ≫ _
    rw [Functor.map_zero, Functor.map_zero, comp_zero, zero_comp]
  add_mem' {f g} hf hg := by
    change _ ≫ (Scheme.Modules.pullback _).map (f + g) =
      (Scheme.Modules.pullback _).map (f + g) ≫ _
    rw [Functor.map_add, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp, hf, hg]
  neg_mem' {f} hf := by
    change _ ≫ (Scheme.Modules.pullback _).map (-f) = (Scheme.Modules.pullback _).map (-f) ≫ _
    rw [Functor.map_neg, Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, hf]

variable {I : Type u} [DecidableEq I] {E : I → X.left.Modules}

/-- The endomorphisms of weight `n` of the sum `∐ E` of `𝔾ₘ`-equivariant modules, with the sum of
their equivariant structures: all the blocks `E i ⟶ ∐ E ⟶ ∐ E ⟶ E j` have weight `n`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.5, unnumbered. -/
noncomputable def SheafEquivariance.endWeight
    (φ : ∀ i, SheafEquivariance (multiplicativeGroup k) X (E i)) (n : ℤ) :
    AddSubgroup (End (∐ E)) where
  carrier := {f | ∀ i j, Sigma.ι E i ≫ f ≫ Sigma.desc (Pi.single j (𝟙 (E j))) ∈
    (φ i).weight (φ j) n}
  zero_mem' i j := by
    change _ ≫ (0 : ∐ E ⟶ ∐ E) ≫ _ ∈ _
    rw [zero_comp, comp_zero]
    exact zero_mem _
  add_mem' {f g} hf hg i j := by
    change _ ≫ (f + g : ∐ E ⟶ ∐ E) ≫ _ ∈ _
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem (hf i j) (hg i j)
  neg_mem' {f} hf i j := by
    change _ ≫ (-f : ∐ E ⟶ ∐ E) ≫ _ ∈ _
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact neg_mem (hf i j)

end ComplementaryLemmas

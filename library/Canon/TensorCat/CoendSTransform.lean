import Canon.TensorCat.ThreeModular
import Canon.TensorCat.CoendAntipode

/-!
# The S-transformations of the coend

For the coend `F = ∫ X ⊗ X∨` with its counit `ε` and its monodromy `Ω` and a morphism
`β : 𝟙 ⟶ F`, the endomorphism `S_-(β)` of `F` is
`F ≅ F ⊗ 𝟙 ⟶ F ⊗ F ⟶ F ⊗ F ⟶ 𝟙 ⊗ F ≅ F` through `F ⊗ β`, `Ω` and `ε ⊗ F`, and `S_+(β)` is
the same composite through `Ω⁻¹`.  In a 2-modular category with the pair `(μ, λ)` and a fixed
`α` with `γ α = α` and `π α = μ` one puts `S_+ = λ S_+(α)` and `S_- = λ⁻¹ S_-(α)`.

## Main definitions

* `TensorCat.sTransformMinus`, `TensorCat.sTransformPlus`: `S_-(β)` and `S_+(β)`.
* `TensorCat.sTransformStar`: `S_*(β)`, either of the two.
* `TensorCat.scalarTimes`: the multiple of a morphism of `Ĉ` by a scalar of `C`.
* `TensorCat.IsFixedIntegralLift`: the fixed morphism `α`.
* `TensorCat.normalizedSTransformMinus`, `TensorCat.normalizedSTransformPlus`: `S_-` and `S_+`.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal]
  {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ε : F ⟶ 𝟙_ D} {Ω : F ⊗ F ≅ F ⊗ F}

/-- For the counit `ε` and the monodromy `Ω` of the coend `F` and a morphism `β : 𝟙 ⟶ F`, the
endomorphism `S_-(β)` of `F`: the unit isomorphism `F ≅ F ⊗ 𝟙`, then `F ⊗ β`, then `Ω`, then
`ε ⊗ F`, then the unit isomorphism `𝟙 ⊗ F ≅ F`.

Convention: `Ω` is given as an automorphism of `F ⊗ F` whose morphism is the monodromy; `Ĉ` is any monoidal category with a monoidal functor from `C`.

See more: lyubashenko-invariants-mcg p.9
See more: lyubashenko-invariants-mcg p.9 -/
def sTransformMinus (_hε : IsCoendCounit ι F i ε) (_hΩ : IsCoendMonodromy ι F i Ω.hom)
    (β : 𝟙_ D ⟶ F) : F ⟶ F :=
  (ρ_ F).inv ≫ F ◁ β ≫ Ω.hom ≫ ε ▷ F ≫ (λ_ F).hom

/-- For the counit `ε` and the monodromy `Ω` of the coend `F` and a morphism `β : 𝟙 ⟶ F`, the
endomorphism `S_+(β)` of `F`: the unit isomorphism `F ≅ F ⊗ 𝟙`, then `F ⊗ β`, then `Ω⁻¹`, then
`ε ⊗ F`, then the unit isomorphism `𝟙 ⊗ F ≅ F`.

Convention: `Ω` is given as an automorphism of `F ⊗ F` whose morphism is the monodromy; `Ĉ` is any monoidal category with a monoidal functor from `C`.

See more: lyubashenko-invariants-mcg p.9
See more: lyubashenko-invariants-mcg p.9 -/
def sTransformPlus (_hε : IsCoendCounit ι F i ε) (_hΩ : IsCoendMonodromy ι F i Ω.hom)
    (β : 𝟙_ D ⟶ F) : F ⟶ F :=
  (ρ_ F).inv ≫ F ◁ β ≫ Ω.inv ≫ ε ▷ F ≫ (λ_ F).hom

/-- The shorthand `S_*(β)` for one of the two endomorphisms `S_±(β)` of `F`, with the sign fixed
once by the argument `plus`.

Convention: the arbitrary choice of sign is an argument, `true` for `S_+`.

See more: lyubashenko-invariants-mcg p.9
See more: lyubashenko-invariants-mcg p.9 -/
def sTransformStar (plus : Bool) (hε : IsCoendCounit ι F i ε)
    (hΩ : IsCoendMonodromy ι F i Ω.hom) (β : 𝟙_ D ⟶ F) : F ⟶ F :=
  bif plus then sTransformPlus ι hε hΩ β else sTransformMinus ι hε hΩ β

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- The multiple of a morphism `g` of `Ĉ` by the scalar `a` of `C`: `g` followed by
`a • 𝟙` of the unit object, read in `Ĉ` and tensored with the target. -/
def scalarTimes (a : k) {A B : D} (g : A ⟶ B) : A ⟶ B :=
  g ≫ (λ_ B).inv ≫ (Functor.LaxMonoidal.ε ι ≫ ι.map (a • 𝟙 (𝟙_ C)) ≫
    Functor.OplaxMonoidal.η ι) ▷ B ≫ (λ_ B).hom

variable [Abelian D]

/-- The morphism `α : 𝟙 ⟶ F` is a fixed lift of the integral: the category is 2-modular with
the pair `(μ, l)`, `π ∘ α = μ`, and `γ α = α` for the antipode `γ` of `F`. -/
def IsFixedIntegralLift (θ : 𝟭 C ≅ 𝟭 C) (ω : F ⊗ F ⟶ 𝟙_ D) {f : D} (π : F ⟶ f)
    (μ : 𝟙_ D ⟶ f) (l : kˣ) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (α : 𝟙_ D ⟶ F) : Prop :=
  IsModularIntegral k ι θ F i ω π μ l ∧ α ≫ π = μ ∧
    ∃ (hF : IsDualCoend ι F i) (m : F ⊗ F ⟶ F) (hm : IsDualCoendMul ι hF m) (γ : F ⟶ F),
      IsCoendAntipode ι hm γ ∧ α ≫ γ = α

variable {θ : 𝟭 C ≅ 𝟭 C} {ω : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f} {μ : 𝟙_ D ⟶ f} {l : kˣ}
  {α : 𝟙_ D ⟶ F}

/-- The endomorphism `S_+ = λ S_+(α)` of the coend of a 2-modular category, for the constant
`λ = l` that accompanies the integral `μ` and the fixed morphism `α` with `γ α = α` and
`π ∘ α = μ`.

Convention: `α` and the pair `(μ, λ)` are given with their defining properties, and the existence of `α` is not asserted; the multiple by a scalar in `Ĉ` is taken through the unit object.

See more: lyubashenko-invariants-mcg p.9
See more: lyubashenko-invariants-mcg p.9 -/
def normalizedSTransformPlus (_hα : IsFixedIntegralLift ι θ ω π μ l i α)
    (hε : IsCoendCounit ι F i ε) (hΩ : IsCoendMonodromy ι F i Ω.hom) : F ⟶ F :=
  scalarTimes ι (l : k) (sTransformPlus ι hε hΩ α)

/-- The endomorphism `S_- = λ⁻¹ S_-(α)` of the coend of a 2-modular category, for the constant
`λ = l` that accompanies the integral `μ` and the fixed morphism `α` with `γ α = α` and
`π ∘ α = μ`.

Convention: `α` and the pair `(μ, λ)` are given with their defining properties, and the existence of `α` is not asserted; the multiple by a scalar in `Ĉ` is taken through the unit object.

See more: lyubashenko-invariants-mcg p.9
See more: lyubashenko-invariants-mcg p.9 -/
def normalizedSTransformMinus (_hα : IsFixedIntegralLift ι θ ω π μ l i α)
    (hε : IsCoendCounit ι F i ε) (hΩ : IsCoendMonodromy ι F i Ω.hom) : F ⟶ F :=
  scalarTimes ι ((l⁻¹ : kˣ) : k) (sTransformMinus ι hε hΩ α)

end TensorCat

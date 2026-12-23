import Canon.TensorCat.TwoModular
import Canon.TensorCat.DualCoendMul
import Canon.TensorCat.CoendMonodromy

/-!
# 3-modular categories

Let `C` be a 2-modular category, with the coend `F = ∫ X ⊗ X∨` in the cocompletion `Ĉ` and the
projection `π : F ⟶ f` to the quotient by the annihilator of its pairing.  The multiplication
and the counit of `F` descend to `f`, and so do `ν ⊗ 1` and, for each object `X` of `C`, the
composite of the right monodromy with the counit, an action `f ⊗ X ⟶ X` that encircles `X` by a
loop coloured by `f`.  The integral `μ : 𝟙 ⟶ f` and the constant `λ` are determined up to a
common sign by the requirement that the loop `μ` of framing `±1` around `X` be
`λ^(±1) ν_X^(∓1)`.  The category is 3-modular when `F` lies in `C` and has a two-sided integral
`σ` with `π ∘ σ = μ`.

## Main definitions

* `TensorCat.IsCoendCounit ι F i ε`: `ε` is the counit of the coend.
* `TensorCat.IsTwoSidedIntegral m ε σ`: `σ` is a two-sided integral of `(H, m, ε)`.
* `TensorCat.IsModularIntegral k ι θ F i ω π μ l`: `(μ, l)` is the pair `(μ, λ)` of a 2-modular
  category.
* `TensorCat.IsThreeModular k ι θ F i ω π μ l`: the category is 3-modular.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The morphism `ε : F ⟶ 𝟙` is the counit of the coend `F = ∫^{X ∈ C} X ⊗ X∨`: the object `F`
of `Ĉ` with the morphisms `i_X : X ⊗ X∨ ⟶ F` is the coend and `ε ∘ i_X = ev_X` for every
object `X` of `C`.

Convention: `X∨` is Mathlib's left dual `ᘁX`; `Ĉ` is any monoidal category with a monoidal functor `ι` from `C`, through which `ev_X` is read.

See more: lyubashenko-invariants-mcg p.9 -/
def IsCoendCounit [LeftRigidCategory C] (ι : C ⥤ D) [ι.Monoidal] (F : D)
    (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (ε : F ⟶ 𝟙_ D) : Prop :=
  IsDualCoend ι F i ∧
    ∀ X : C, i X ≫ ε = ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι

/-- The morphism `σ : 𝟙 ⟶ H` is a two-sided integral of the object `H` of a monoidal category
with the multiplication `m : H ⊗ H ⟶ H` and the counit `ε : H ⟶ 𝟙`:
`m ∘ (σ ⊗ H) = σ ∘ ε = m ∘ (H ⊗ σ)` as morphisms `H ⟶ H`, with the unit isomorphisms
`H ≅ 𝟙 ⊗ H` and `H ≅ H ⊗ 𝟙`.

Convention: the algebra and coalgebra laws of `H` are not asked, and the zero morphism, where there is one, is an integral.

See more: lyubashenko-invariants-mcg p.11 -/
def IsTwoSidedIntegral {H : D} (m : H ⊗ H ⟶ H) (ε : H ⟶ 𝟙_ D) (σ : 𝟙_ D ⟶ H) : Prop :=
  (λ_ H).inv ≫ σ ▷ H ≫ m = ε ≫ σ ∧ (ρ_ H).inv ≫ H ◁ σ ≫ m = ε ≫ σ

variable [BraidedCategory C] [RigidCategory C]

/-- For a 2-modular category `C` with the coend `F`, its pairing `ω` and the projection
`π : F ⟶ f` to `f = F / Ann ω`, the morphism `μ : 𝟙 ⟶ f` and the scalar `l ∈ kˣ` are the
integral `μ` and the constant `λ` of the category:

* `μ` is a two-sided integral of `f`, for the multiplication and the counit of `f` that make
  `π` compatible with those of `F`;
* for every object `X` of `C`, writing `e_X : f ⊗ X ⟶ X` for the morphism induced through `π`
  by `(ε ⊗ X) ∘ Ω^r_{F,X}` and `T` for the automorphism of `f` induced by `ν ⊗ 1`, the loop
  coloured by `μ` satisfies `e_X ∘ (T μ ⊗ X) = λ ν_X⁻¹` and `e_X ∘ (T⁻¹ μ ⊗ X) = λ⁻¹ ν_X`.

Such a pair is unique up to a common sign.

Convention: the twist `ν` of the source is `θ`, as in `TensorCat.IsTwoModular`; the power `±1` of the twist beside the loop in the source's diagrams is read on the strand of the loop, that is as `T^(±1)` applied to `μ`; the existence of the pair is not asserted.

See more: lyubashenko-invariants-mcg p.8 -/
def IsModularIntegral (k : Type w) [Field k] [Preadditive C] [Linear k C] [Abelian D]
    (ι : C ⥤ D) [ι.Monoidal] (θ : 𝟭 C ≅ 𝟭 C) (F : D)
    (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ D) {f : D} (π : F ⟶ f)
    (μ : 𝟙_ D ⟶ f) (l : kˣ) : Prop :=
  IsTwoModular k ι θ F i ω π ∧
    ∃ (hF : IsDualCoend ι F i) (m : F ⊗ F ⟶ F) (mf : f ⊗ f ⟶ f) (ε : F ⟶ 𝟙_ D)
      (εf : f ⟶ 𝟙_ D) (N : F ⟶ F) (T : f ≅ f),
      IsDualCoendMul ι hF m ∧ (π ⊗ₘ π) ≫ mf = m ≫ π ∧
      IsCoendCounit ι F i ε ∧ π ≫ εf = ε ∧
      IsTwoSidedIntegral mf εf μ ∧
      (∀ L : C, i L ≫ N = ι.map (θ.hom.app L ▷ (ᘁL : C)) ≫ i L) ∧ N ≫ π = π ≫ T.hom ∧
      ∀ X : C, ∃ (Ω : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X) (e : f ⊗ ι.obj X ⟶ ι.obj X),
        IsRightMonodromy ι F i X Ω ∧
        π ▷ ι.obj X ≫ e = Ω ≫ ε ▷ ι.obj X ≫ (λ_ (ι.obj X)).hom ∧
        (λ_ (ι.obj X)).inv ≫ (μ ≫ T.hom) ▷ ι.obj X ≫ e =
          ι.map ((l : k) • θ.inv.app X) ∧
        (λ_ (ι.obj X)).inv ≫ (μ ≫ T.inv) ▷ ι.obj X ≫ e =
          ι.map (((l⁻¹ : kˣ) : k) • θ.hom.app X)

/-- The category `C` with the twist `θ` is 3-modular: it is 2-modular, with the coend `F` in
`Ĉ`, the projection `π : F ⟶ f` to the quotient by the annihilator of the pairing and the
two-sided integral `μ : 𝟙 ⟶ f` that the constant `λ = l` accompanies, and

* the object `F` comes from an object of `C` and has a two-sided integral `σ : 𝟙 ⟶ F`,
  for its multiplication and counit, with `π ∘ σ = μ`.

Convention: `μ` and `λ` are arguments, pinned up to a common sign by `TensorCat.IsModularIntegral`; `F` is asked to be isomorphic to the image of an object of `C`.

See more: lyubashenko-invariants-mcg p.11
See more: lyubashenko-invariants-mcg p.11 -/
def IsThreeModular (k : Type w) [Field k] [Preadditive C] [Linear k C] [Abelian D]
    (ι : C ⥤ D) [ι.Monoidal] (θ : 𝟭 C ≅ 𝟭 C) (F : D)
    (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ D) {f : D} (π : F ⟶ f)
    (μ : 𝟙_ D ⟶ f) (l : kˣ) : Prop :=
  IsModularIntegral k ι θ F i ω π μ l ∧ ι.essImage F ∧
    ∃ (hF : IsDualCoend ι F i) (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ D) (σ : 𝟙_ D ⟶ F),
      IsDualCoendMul ι hF m ∧ IsCoendCounit ι F i ε ∧ IsTwoSidedIntegral m ε σ ∧ σ ≫ π = μ

end TensorCat

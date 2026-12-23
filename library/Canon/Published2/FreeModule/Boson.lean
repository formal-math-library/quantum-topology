import Canon.Published2.FreeModule.Functor

/-!
# The free module on a boson

Let `A` be an algebra of a monoidal category with a subobject `X` on which the multiplication of
`A` is an isomorphism `X ⊗ X ≅ 𝟙`, as in the algebra `𝟙 ⊕ X` of a boson `X`.  The free module on
`X` is then isomorphic to the free module on the unit object: the condensed boson is the vacuum.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Published2.FreeModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A X : C} [MonObj A] {r : X ⟶ A}
  {ε : X ⊗ X ≅ 𝟙_ C}

private theorem mul_linear (r : X ⟶ A) :
    (α_ X A A).hom ≫ X ◁ μ[A] ≫ r ▷ A ≫ μ[A] = (r ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
  rw [whisker_exchange_assoc, comp_whiskerRight, Category.assoc, MonObj.mul_assoc,
    associator_naturality_left_assoc]

private theorem hom_linear (r : X ⟶ A) :
    ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ r ▷ A ≫ μ[A] ≫ (λ_ A).inv =
      (r ▷ A ≫ μ[A] ≫ (λ_ A).inv) ▷ A ≫ (α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A] := by
  rw [Category.assoc, reassoc_of% mul_linear r]
  monoidal

private theorem inv_linear (r : X ⟶ A) (ε : X ⊗ X ≅ 𝟙_ C) :
    ((α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A]) ≫ ε.inv ▷ A ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A]) =
      (ε.inv ▷ A ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A])) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
  have h : (ε.inv ▷ A ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A])) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (ε.inv ▷ A) ▷ A ≫ (α_ X X A).hom ▷ A ≫ (α_ X (X ⊗ A) A).hom ≫
        X ◁ ((r ▷ A ≫ μ[A]) ▷ A ≫ μ[A]) := by
    monoidal
  rw [h, ← mul_linear r, Category.assoc, whisker_exchange_assoc]
  monoidal

private theorem mul_mul (h : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) :
    X ◁ (r ▷ A ≫ μ[A]) ≫ r ▷ A ≫ μ[A] = (α_ X X A).inv ≫ ε.hom ▷ A ≫ (λ_ A).hom := by
  have h1 : X ◁ (r ▷ A ≫ μ[A]) ≫ r ▷ A ≫ μ[A] =
      (α_ X X A).inv ≫ ((r ⊗ₘ r) ≫ μ[A]) ▷ A ≫ μ[A] := by
    rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, whisker_exchange_assoc,
      tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    monoidal
  rw [h1, h, comp_whiskerRight, Category.assoc, MonObj.one_mul]

private theorem snake [Mono r] (h : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) :
    (α_ X X X).hom ≫ X ◁ ε.hom ≫ (ρ_ X).hom = ε.hom ▷ X ≫ (λ_ X).hom := by
  have hl : (ε.hom ▷ X ≫ (λ_ X).hom) ≫ r =
      (α_ X X X).hom ≫ X ◁ X ◁ r ≫ X ◁ (r ▷ A ≫ μ[A]) ≫ r ▷ A ≫ μ[A] := by
    rw [mul_mul h, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]
    monoidal
  have hr : ((α_ X X X).hom ≫ X ◁ ε.hom ≫ (ρ_ X).hom) ≫ r =
      (α_ X X X).hom ≫ X ◁ (ε.hom ≫ η[A]) ≫ r ▷ A ≫ μ[A] := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
      whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality]
  rw [← cancel_mono r, hl, hr, ← h, tensorHom_def']
  monoidal

private theorem hom_inv [Mono r] (h : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) :
    (r ▷ A ≫ μ[A] ≫ (λ_ A).inv) ≫ ε.inv ▷ A ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A]) =
      𝟙 (X ⊗ A) := by
  have h1 : (r ▷ A ≫ μ[A] ≫ (λ_ A).inv) ≫ ε.inv ▷ A ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A]) =
      (λ_ (X ⊗ A)).inv ≫ (𝟙_ C ◁ (r ▷ A ≫ μ[A]) ≫ ε.inv ▷ A) ≫ (α_ X X A).hom ≫
        X ◁ (r ▷ A ≫ μ[A]) := by
    monoidal
  have h2 : (X ⊗ X) ◁ (r ▷ A ≫ μ[A]) ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A]) =
      (α_ X X (X ⊗ A)).hom ≫ X ◁ (X ◁ (r ▷ A ≫ μ[A]) ≫ r ▷ A ≫ μ[A]) := by
    monoidal
  have h3 : (λ_ (X ⊗ A)).inv ≫ ε.inv ▷ (X ⊗ A) ≫ (α_ X X (X ⊗ A)).hom ≫
      X ◁ ((α_ X X A).inv ≫ ε.hom ▷ A ≫ (λ_ A).hom) =
      ((λ_ X).inv ≫ ε.inv ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε.hom ≫ (ρ_ X).hom) ▷ A := by
    monoidal
  rw [h1, whisker_exchange, Category.assoc, h2, mul_mul h, h3, snake h, ← comp_whiskerRight_assoc]
  simp

private theorem inv_hom (h : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) :
    (ε.inv ▷ A ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A])) ≫ r ▷ A ≫ μ[A] ≫ (λ_ A).inv =
      𝟙 (𝟙_ C ⊗ A) := by
  rw [Category.assoc, Category.assoc, reassoc_of% mul_mul h]
  simp

/-- A **condensed boson becomes the vacuum**.  Let `r : X ⟶ A` be a subobject of an algebra `A` of a
monoidal category on which the multiplication of `A` is an isomorphism `ε : X ⊗ X ≅ 𝟙`, as the boson
`X` is one of the algebra `𝟙 ⊕ X` that condenses it.  Then the free right module on `X` is isomorphic
to `A`, the free right module on the unit object: `x ⊗ a` goes to `1 ⊗ r(x) a`.

Convention: `A` need not be the direct sum `𝟙 ⊕ X`, only contain `X`.

See more: kong-anyon-condensation-tensor p.31
See more: rowell-wang-math-tqc p.44
See more: standard textbooks -/
def bosonIso (r : X ⟶ A) [Mono r] (ε : X ⊗ X ≅ 𝟙_ C) (h : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) :
    (free A).obj X ≅ (free A).obj (𝟙_ C) where
  hom := ⟨r ▷ A ≫ μ[A] ≫ (λ_ A).inv, hom_linear r⟩
  inv := ⟨ε.inv ▷ A ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A]), inv_linear r ε⟩
  hom_inv_id := Subtype.ext (hom_inv h)
  inv_hom_id := Subtype.ext (inv_hom h)

end Published2.FreeModule

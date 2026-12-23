import Canon.CategoryTheory.Monoidal.Ribbon.Modular

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Fourier

variable {F : C}

/-- The projection `P = S_+(α) ∘ S_-(α) : F → F`: first `S_-(α)`, then `S_+(α)`. Here
`ε : F → 𝟙` is the counit, `Ω` the monodromy of `F` and `α : 𝟙 → F` the fixed lift of the integral.
That `P` equals the other composite `S_-(α) ∘ S_+(α)` is not proved here.
See more: lyubashenko-invariants-mcg, p. 11, notation before Theorem 2.1.9.
Catalogue: qt-not-the-projection-p. -/
def fourierProjection (ε : F ⟶ 𝟙_ C) (Ω : F ⊗ F ≅ F ⊗ F) (α : 𝟙_ C ⟶ F) : F ⟶ F :=
  sTransformMinus ε Ω α ≫ sTransformPlus ε Ω α

/-- The quantum Fourier transform `S : Im P → Im P`: the compression `Im P ↪ F → F ↠ Im P` of
`S_-(α)` to the image of the projection `P`. When `P` is idempotent and commutes with `S_-(α)`, as
Theorem 2.1.9 asserts for a 2-modular category, this is the restriction `S_-(α)|_{Im P}`, and its
inverse is `S_+(α)|_{Im P}`.
See more: lyubashenko-invariants-mcg, p. 11, prose (after Theorem 2.1.9).
Catalogue: qt-def-quantum-fourier-transform. -/
noncomputable def quantumFourierTransform (ε : F ⟶ 𝟙_ C) (Ω : F ⊗ F ≅ F ⊗ F) (α : 𝟙_ C ⟶ F)
    [HasImage (fourierProjection ε Ω α)] :
    image (fourierProjection ε Ω α) ⟶ image (fourierProjection ε Ω α) :=
  image.ι _ ≫ sTransformMinus ε Ω α ≫ factorThruImage _

end Fourier

section LeftIntegrals

/-- `x : X → F` is a left integral of `F` with multiplication `m` and counit `ε`:
`m (F ⊗ x) = ε ⊗ x`, that is `h x = ε(h) x`.
See more: lyubashenko-invariants-mcg, §2.2, prose.
Catalogue: qt-def-object-of-left-integrals-intl. -/
def IsLeftIntegral {F X : C} (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (x : X ⟶ F) : Prop :=
  F ◁ x ≫ m = ε ▷ X ≫ (λ_ X).hom ≫ x

variable [Preadditive C] {F : C} [HasLeftDual F]

/-- The transpose `F → ᘁF ⊗ F` of the defect `m - ε ⊗ F : F ⊗ F → F`. A morphism `x : X → F` is a
left integral exactly when `x` followed by this transpose is zero.
See more: lyubashenko-invariants-mcg, §2.2, prose.
Catalogue: qt-def-object-of-left-integrals-intl. -/
def leftIntegralDefect (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) : F ⟶ (ᘁF) ⊗ F :=
  tensorLeftHomEquiv F (ᘁF) F F (m - ε ▷ F ≫ (λ_ F).hom)

variable [HasKernels C]

/-- The object of left integrals `Int_l` of `F` with multiplication `m` and counit `ε`: the kernel
of `leftIntegralDefect m ε`. It is the largest subobject of `F` on which `m (F ⊗ -) = ε ⊗ -`.
See more: lyubashenko-invariants-mcg, §2.2, prose.
Catalogue: qt-def-object-of-left-integrals-intl. -/
noncomputable def leftIntegralObject (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) : C :=
  kernel (leftIntegralDefect m ε)

/-- The universal left integral `Int_l ↪ F`, the kernel inclusion. Every left integral factors
through it, uniquely.
See more: lyubashenko-invariants-mcg, §2.2, prose.
Catalogue: qt-def-object-of-left-integrals-intl. -/
noncomputable def leftIntegralObject.ι (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) :
    leftIntegralObject m ε ⟶ F :=
  kernel.ι (leftIntegralDefect m ε)

/-- `Int_l ↪ F` followed by the defect is zero.
See more: lyubashenko-invariants-mcg, §2.2, prose.
Catalogue: qt-def-object-of-left-integrals-intl. -/
@[simp] theorem leftIntegralObject.ι_comp_leftIntegralDefect (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) :
    leftIntegralObject.ι m ε ≫ leftIntegralDefect m ε = 0 :=
  kernel.condition _

end LeftIntegrals

end CategoryTheory

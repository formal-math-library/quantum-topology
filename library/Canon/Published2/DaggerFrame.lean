/-
Frames of the objects of a dagger category.
-/
import Canon.TensorCat.Unitary

/-!
# Frames in dagger categories

In a dagger category over `ℂ` an object `X` can be described by finitely many morphisms from a fixed
object `P`, as a finitely generated Hilbert module is described by a frame.

## Main definition

* `Published2.DaggerFrame.IsFrame f`: the finite family `f` of morphisms from `P` to `X` is a frame.
-/

universe v u

namespace Published2.DaggerFrame

open CategoryTheory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A finite family of morphisms `f i : P ⟶ X` is a **frame** of the object `X` over the object `P`,
that is a normalised tight frame or Pimsner–Popa basis, when `∑ i, f i ∘ (f i)†` is the identity of
`X`.

The morphisms from `P` to `X` are a right module over the algebra of endomorphisms of `P`, with the
inner product `⟨g, h⟩ = g† ∘ h`, and for a frame every `h` is the sum of the `f i ∘ ⟨f i, h⟩`.

See more: standard notion (Frank and Larson, Frames in Hilbert C*-modules and C*-algebras)
See more: jones-penneys-embedding-theorem-finite p.3
Convention: frames are finite and normalised, so that no constants appear in the expansion. -/
def IsFrame {P X : C} {ι : Type*} [Fintype ι] (f : ι → (P ⟶ X)) : Prop :=
  ∑ i, DaggerCategory.dagger (f i) ≫ f i = 𝟙 X

end Published2.DaggerFrame

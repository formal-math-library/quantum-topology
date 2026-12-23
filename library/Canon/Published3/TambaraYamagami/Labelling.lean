import Canon.TensorCat.Graded
import Canon.TensorCat.SimpleGroup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Labelled extensions of Tambara–Yamagami type

Tambara and Yamagami classify the fusion categories with a grading by the group of order two whose
trivial component is pointed and whose other component has a single simple object. In such a
category the simple objects of the trivial component form a group `A` under the tensor product.

## Main definitions

* `Published3.TambaraYamagami.IsLabelling γ I M`: the grading `γ` is of this kind, the objects
  `I a`, `a ∈ A`, are the simple objects of the trivial component and `M` is the simple object of
  the other component.
-/

universe w uA v u

namespace Published3.TambaraYamagami

open CategoryTheory MonoidalCategory TensorCat

/-- The objects `I a`, for `a` in a group `A`, and the object `M` label the simple objects of a
category `C` with a grading `γ` of Tambara–Yamagami type: the grading is by a group of order two,
the trivial component is pointed with the objects `I a` as its simple objects, once each up to
isomorphism and with `I a ⊗ I b ≅ I (ab)`, and `M` is the only simple object of the other component,
up to isomorphism.

Convention: `C` is any graded monoidal preadditive category, the source's case being that of a fusion category; the group of order two is written multiplicatively.

See more: crs-orbifolds-reshetikhin-turaev p.93 -/
structure IsLabelling {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] (γ : Grading G C) {A : Type uA} [Group A] (I : A → C) (M : C) : Prop where
  /-- The group of the grading has order two. -/
  card_eq_two : Nat.card G = 2
  /-- The simple objects of the other component are those isomorphic to `M`. -/
  component_iff : ∀ g : G, g ≠ 1 → ∀ X : C, Simple X →
    (γ.component g X ↔ Nonempty (X ≅ M))
  /-- The object `M` is simple. -/
  simple : Simple M
  /-- The objects `I a` form the group of simple objects of the trivial component. -/
  isGroupOfSimples : ∃ x : A → (γ.component 1).FullSubcategory,
    IsGroupOfSimples x ∧ ∀ a, (x a).obj = I a

end Published3.TambaraYamagami

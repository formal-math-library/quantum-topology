import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Copowers by finite-dimensional vector spaces

A linear category with finite direct sums can be tensored by finite-dimensional vector spaces:
`V · X` is the sum of `dim V` copies of `X`. This file says when a functor of two variables is
such a tensoring. In a graded category the copies may be shifted: a vector of degree `a` then gives
a map of degree `a` from `X` to `V · X`.

## Main definitions

* `TensorCat.IsFiniteCopower k act`: `act` tensors a `k`-linear category by finite-dimensional
  `k`-vector spaces.
-/

namespace TensorCat

open CategoryTheory Limits GradedPreadditive

universe w v u

/-- A functor of two variables `act : Vect × C → C` is a **copower** of the `k`-linear category
`C` by finite-dimensional vector spaces, or a tensoring of `C` by them, when it is `k`-linear in
each variable, sends `V` and `X` to an object naturally isomorphic to the direct sum of `dim V`
copies of `X`, sends `k` and `X` naturally to `X`, and has `Hom (V · X, Y)` naturally isomorphic,
in `V`, `X` and `Y`, to the space of linear maps from `V` to `Hom (X, Y)`.

In a graded category the last isomorphism respects degrees; this follows from the other conditions.
Let `C` be graded by the integers and let `V` be a graded space such that a vector `v` of degree `a`
gives a map of degree `a` from `X` to `V · X`, the one that corresponds to the identity of `V · X`.
Then the maps of degree `b` from `V · X` to `Y` are the linear maps of degree `b` from `V` to the
graded space `Hom (X, Y)`. For a line `V` of degree `a` this makes `V · X` the shift of `X` by `a`.

See more: hrw-kirby-color-khovanov p.11; teleman-five-lectures-tft p.14
Convention: spaces are finite-dimensional and degrees integers; the condition on degrees follows from the others; the copowers by all spaces form one functor, which is curried; naturality in `X` is an isomorphism of endofunctors with a biproduct of copies of the identity, naturality in `V` is that of the functor itself; the isomorphisms are asked to exist and are not part of the data. -/
structure IsFiniteCopower (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (act : FGModuleCat.{w} k ⥤ C ⥤ C) : Prop where
  /-- The functor is additive and `k`-linear in the object. -/
  linear_right : ∀ V, (act.obj V).Additive ∧ (act.obj V).Linear k
  /-- The functor is additive and `k`-linear in the space. -/
  linear_left : ∀ X, (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k
  /-- Acting with `V` is a direct sum of `dim V` copies of the identity. -/
  exists_bicone : ∀ V : FGModuleCat.{w} k, ∃ b : Bicone fun _ : Fin (Module.finrank k V) => 𝟭 C,
    Nonempty b.IsBilimit ∧ Nonempty (act.obj V ≅ b.pt)
  /-- Acting with the line is the identity. -/
  nonempty_unitIso : Nonempty (act.obj (FGModuleCat.of k k) ≅ 𝟭 C)
  /-- The maps out of `V · X` are the linear maps from `V` to the maps out of `X`, naturally in the
  target, the object and the space, and with the same degree in every grading in which the vectors
  of `V` have the degrees of the maps from `X` to `V · X` that they give. -/
  exists_homEquiv : ∃ e : ∀ (V : FGModuleCat.{w} k) (X Y : C),
      ((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)),
    (∀ V X {Y Y'} (f : (act.obj V).obj X ⟶ Y) (g : Y ⟶ Y') v,
      e V X Y' (f ≫ g) v = e V X Y f v ≫ g) ∧
    (∀ V {X X'} Y (g : X ⟶ X') (f : (act.obj V).obj X' ⟶ Y) v,
      e V X Y ((act.obj V).map g ≫ f) v = g ≫ e V X' Y f v) ∧
    (∀ {V V'} X Y (a : V ⟶ V') (f : (act.obj V').obj X ⟶ Y) v,
      e V X Y ((act.map a).app X ≫ f) v = e V' X Y f (a.hom.hom v)) ∧
    ∀ [GradedPreadditive C] (V : FGModuleCat.{w} k) (deg : ℤ → Submodule k V) (X : C),
      DirectSum.IsInternal deg → (∀ a, ∀ v ∈ deg a, e V X _ (𝟙 _) v ∈ homDeg X _ a) →
      ∀ Y b (f : (act.obj V).obj X ⟶ Y),
        f ∈ homDeg _ Y b ↔ ∀ a, ∀ v ∈ deg a, e V X Y f v ∈ homDeg X Y (a + b)

end TensorCat

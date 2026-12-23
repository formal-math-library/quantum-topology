/-
The Kelly–Deligne tensor product of locally finitely presentable linear categories.
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Whiskering

/-!
# The Kelly–Deligne tensor product of locally finitely presentable categories

Let `k` be a commutative ring. Cooke works in `LFP_k`: the locally finitely presentable
`k`-linear categories, with the compact cocontinuous linear functors as 1-morphisms. The
Kelly–Deligne tensor product of two such categories `A` and `B` is a locally finitely
presentable linear category `P` with a functor of two variables `S : A × B → P`, linear and
cocontinuous in each variable, such that for every locally finitely presentable linear
category `L` composition with `S` is an equivalence from the category of cocontinuous linear
functors `P ⥤ L` to the category of functors `A × B → L` that are linear and cocontinuous in
each variable.

* `PrTensor.cocontFunctors k P L`, `PrTensor.cocontBifunctors k A B L`: the cocontinuous
  linear functors `P ⥤ L` and the functors `A ⥤ B ⥤ L` that are cocontinuous and linear in
  each variable, as properties of functors; with all natural transformations they are full
  subcategories of the functor categories.
* `PrTensor.restrictCocont`: composition with a functor of two variables.
* `PrTensor.IsKellyDeligneProduct k S`: the universal property; no construction of `P` is
  chosen.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

/-- The cocontinuous linear functors between two `k`-linear categories, as a property of
functors `P ⥤ L`: the functors that are additive and `k`-linear on morphisms and preserve all
small colimits. -/
def cocontFunctors (k : Type u) [CommRing k] (P : Type (u + 1)) [Category.{u} P]
    [Preadditive P] [Linear k P] (L : Type (u + 1)) [Category.{u} L] [Preadditive L]
    [Linear k L] : ObjectProperty (P ⥤ L) :=
  fun G => G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{u, u} G

/-- The functors of two variables `A × B → L`, in curried form `A ⥤ B ⥤ L`, that are
cocontinuous and linear in each variable: in the second variable for each fixed object of `A`,
and in the first variable for each fixed object of `B`. -/
def cocontBifunctors (k : Type u) [CommRing k] (A : Type (u + 1)) [Category.{u} A]
    [Preadditive A] [Linear k A] (B : Type (u + 1)) [Category.{u} B] [Preadditive B]
    [Linear k B] (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] :
    ObjectProperty (A ⥤ B ⥤ L) :=
  fun F => (∀ a : A, cocontFunctors k B L (F.obj a)) ∧
    ∀ b : B, cocontFunctors k A L (F.flip.obj b)

/-- A cocontinuous linear functor followed by a cocontinuous linear functor is cocontinuous
linear. -/
theorem cocontFunctors_comp (k : Type u) [CommRing k] {A : Type (u + 1)} [Category.{u} A]
    [Preadditive A] [Linear k A] {P : Type (u + 1)} [Category.{u} P] [Preadditive P]
    [Linear k P] (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] {F : A ⥤ P}
    {G : P ⥤ L} (hF : cocontFunctors k A P F) (hG : cocontFunctors k P L G) :
    cocontFunctors k A L (F ⋙ G) := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Composition with a functor of two variables `S : A × B → P` that is cocontinuous and
linear in each variable, as a functor from the category of cocontinuous linear functors
`P ⥤ L` to the category of functors `A × B → L` that are cocontinuous and linear in each
variable: it sends `G` to `(a, b) ↦ G (S (a, b))` and a natural transformation to its
whiskering with `S`. -/
def restrictCocont (k : Type u) [CommRing k] {A : Type (u + 1)} [Category.{u} A]
    [Preadditive A] [Linear k A] {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
    [Linear k B] {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
    (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] (S : A ⥤ B ⥤ P)
    (hS : cocontBifunctors k A B P S) :
    (cocontFunctors k P L).FullSubcategory ⥤ (cocontBifunctors k A B L).FullSubcategory :=
  (cocontBifunctors k A B L).lift
    ((cocontFunctors k P L).ι ⋙ Functor.whiskeringRight B P L ⋙
      (Functor.whiskeringLeft A (B ⥤ P) (B ⥤ L)).obj S)
    fun G => ⟨fun a => cocontFunctors_comp k L (hS.1 a) G.property,
      fun b => cocontFunctors_comp k L (hS.2 b) G.property⟩

/-- A functor of two variables `S : A × B → P` exhibits `P` as a Kelly–Deligne tensor product
`A ⊠ B` of the `k`-linear categories `A` and `B` in `LFP_k`: the category `P` is locally
finitely presentable, `S` is cocontinuous and `k`-linear in each variable and, for every
locally finitely presentable `k`-linear category `L`, composition with `S` is an equivalence
from the category `Cocont(P, L)` of cocontinuous linear functors `P ⥤ L` to the category
`Cocont(A, B; L)` of functors `A × B → L` that are cocontinuous and linear in each variable,
both with all natural transformations as morphisms.

Convention: `S` is curried, `A ⥤ B ⥤ P`, which is the identification of `Cocont(A, B; L)` with `Cocont(A, Cocont(B, L))`; `k` is a commutative ring; `A` and `B` may be any `k`-linear categories (the source: locally finitely presentable); `L` lies in the universes of `P`.

See more: cooke-excision-skein-categories p.33 -/
structure IsKellyDeligneProduct (k : Type u) [CommRing k] {A : Type (u + 1)} [Category.{u} A]
    [Preadditive A] [Linear k A] {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
    [Linear k B] {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
    (S : A ⥤ B ⥤ P) : Prop where
  /-- The target is locally finitely presentable. -/
  isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} P
  /-- The functor is cocontinuous and `k`-linear in each variable. -/
  cocontBifunctor : cocontBifunctors k A B P S
  /-- Composition with `S` is an equivalence onto bilinear functors, for each target. -/
  isEquivalence (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyFinitelyPresentable.{u} L] :
    (restrictCocont k L S cocontBifunctor).IsEquivalence

end PrTensor

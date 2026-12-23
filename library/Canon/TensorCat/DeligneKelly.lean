/-
The Deligne–Kelly tensor product of finitely cocomplete linear categories.
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering

/-!
# The Deligne–Kelly tensor product

Let `k` be a commutative ring. The finitely cocomplete `k`-linear categories, their right exact
functors (the `k`-linear functors that preserve finite colimits) and the natural isomorphisms
between these form the 2-category `Rex`. The Deligne–Kelly tensor product of two such
categories `C` and `D` is a finitely cocomplete `k`-linear category `P` with a functor of two
variables `C × D → P`, `k`-linear and right exact in each variable, such that for every
finitely cocomplete `k`-linear category `E` composition with it is an equivalence from the
groupoid of right exact functors `P ⥤ E` to the groupoid of functors `C × D → E` that are
`k`-linear and right exact in each variable. This property determines `P` up to equivalence;
`TensorCat.IsDeligneKellyProduct` states it, and no construction of `P` is chosen.

* `TensorCat.rexFunctors k P E`, `TensorCat.rexBifunctors k C D E`: the right exact functors
  `P ⥤ E` and the bilinear functors `C ⥤ D ⥤ E`, as properties of functors; with all natural
  transformations they are full subcategories of the functor categories, and the cores of
  these are the groupoids `Rex[P, E]` and `Bilin(C × D, E)`.
* `TensorCat.restrictRex`: composition with a bilinear functor.
* `TensorCat.IsDeligneKellyProduct k T`: the universal property.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The right exact functors between two `k`-linear categories, as a property of functors
`P ⥤ E`: the functors that are additive and `k`-linear on morphisms and preserve finite
colimits. -/
def rexFunctors (k : Type w) [CommRing k] (P : Type u) [Category.{v} P] [Preadditive P]
    [Linear k P] (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] :
    ObjectProperty (P ⥤ E) :=
  fun G => G.Additive ∧ G.Linear k ∧ PreservesFiniteColimits G

/-- The bilinear functors from `C × D` to `E`, as a property of functors of two variables in
curried form `C ⥤ D ⥤ E`: the functors that are right exact (additive, `k`-linear and
preserving finite colimits) in the second variable for each fixed object of `C`, and in the
first variable for each fixed object of `D`. -/
def rexBifunctors (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D] (E : Type u)
    [Category.{v} E] [Preadditive E] [Linear k E] : ObjectProperty (C ⥤ D ⥤ E) :=
  fun F => (∀ c : C, rexFunctors k D E (F.obj c)) ∧ ∀ d : D, rexFunctors k C E (F.flip.obj d)

/-- A right exact functor followed by a right exact functor is right exact. -/
theorem rexFunctors_comp (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] {F : C ⥤ P} {G : P ⥤ E}
    (hF : rexFunctors k C P F) (hG : rexFunctors k P E G) : rexFunctors k C E (F ⋙ G) := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- Composition with a bilinear functor `T : C × D → P`, as a functor from the category of
right exact functors `P ⥤ E` to the category of bilinear functors `C × D → E`: it sends `G`
to `(c, d) ↦ G (T (c, d))` and a natural transformation to its whiskering with `T`. -/
def restrictRex (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] {P : Type u}
    [Category.{v} P] [Preadditive P] [Linear k P] (E : Type u) [Category.{v} E]
    [Preadditive E] [Linear k E] (T : C ⥤ D ⥤ P) (hT : rexBifunctors k C D P T) :
    (rexFunctors k P E).FullSubcategory ⥤ (rexBifunctors k C D E).FullSubcategory :=
  (rexBifunctors k C D E).lift
    ((rexFunctors k P E).ι ⋙ Functor.whiskeringRight D P E ⋙
      (Functor.whiskeringLeft C (D ⥤ P) (D ⥤ E)).obj T)
    fun G => ⟨fun c => rexFunctors_comp k E (hT.1 c) G.property,
      fun d => rexFunctors_comp k E (hT.2 d) G.property⟩

/-- A functor of two variables `T : C × D → P` exhibits `P` as a Deligne–Kelly tensor product
`C ⊠ D` of the `k`-linear categories `C` and `D`: the category `P` has finite colimits, `T` is
`k`-linear and preserves finite colimits in each variable separately, and for every `k`-linear
category `E` with finite colimits composition with `T` is an equivalence from the groupoid
`Rex[P, E]` of right exact functors `P ⥤ E` and their natural isomorphisms to the groupoid
`Bilin(C × D, E)` of functors `C × D → E` that are `k`-linear and preserve finite colimits in
each variable separately, and their natural isomorphisms.

Convention: `T` is curried, `C ⥤ D ⥤ P`, and the equivalences natural in `E` are composition with it; `C` and `D` may be any `k`-linear categories (the source: finitely cocomplete, essentially small); `C`, `D`, `P` and the test categories `E` lie in the same universes.

See more: bzbj-integrating-quantum-groups p.22
See more: brochier-jordan-snyder-dualizability p.22
See more: cooke-excision-skein-categories p.33 -/
structure IsDeligneKellyProduct (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] (T : C ⥤ D ⥤ P) : Prop where
  /-- The category `P` is finitely cocomplete. -/
  hasFiniteColimits : HasFiniteColimits P
  /-- The functor is `k`-linear and right exact in each variable. -/
  rexBifunctor : rexBifunctors k C D P T
  /-- Composition with `T` is an equivalence of groupoids, for each finitely cocomplete
  target. -/
  isEquivalence (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E]
    [HasFiniteColimits E] : (restrictRex k E T rexBifunctor).core.IsEquivalence

end TensorCat

/-
The relative Deligne tensor product of a right and a left module category, as a universal
balanced functor.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.DeligneTensor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering

/-!
# The relative Deligne tensor product

For a monoidal category `C` acting on `M` from the right and on `N` from the left, the
relative Deligne tensor product of `M` and `N` over `C` is a linear category `P` with a
`C`-balanced functor `M × N → P` through which every `C`-balanced functor out of `M × N`
factors, uniquely up to unique isomorphism. It is determined up to equivalence by this
property, which is what `TensorCat.IsRelativeDeligneProduct` states; no construction of
`P` is chosen.

* `TensorCat.BalancedFunctor.postcomp`, `TensorCat.BalancedFunctor.postcompFunctor`: a
  balanced functor into `P` followed by a right exact linear functor `P ⥤ L`.
* `TensorCat.IsRelativeDeligneProduct k B`: the universal property.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

namespace BalancedFunctor

/-- A balanced functor `M × N → P` followed by a right exact linear functor `G : P ⥤ L` is a
balanced functor `M × N → L`, with balancing the image under `G` of the given one. -/
def postcomp {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (B : BalancedFunctor k C M N P) (G : P ⥤ L) (hG : IsRightExactLinear k G) :
    BalancedFunctor k C M N L where
  functor := B.functor ⋙ (Functor.whiskeringRight N P L).obj G
  isRightExactBilinear :=
    ⟨fun m => (B.isRightExactBilinear.1 m).comp hG,
      fun n => (B.isRightExactBilinear.2 n).comp hG⟩
  balancing m c n := G.mapIso (B.balancing m c n)
  balancing_naturality f g h := by
    have := congrArg G.map (B.balancing_naturality f g h)
    simp only [Functor.map_comp] at this
    simpa using this
  pentagon m c c' n := by
    have := congrArg G.map (B.pentagon m c c' n)
    simp only [Functor.map_comp] at this
    simpa using this
  triangle m n := by
    have := congrArg G.map (B.triangle m n)
    simp only [Functor.map_comp] at this
    simpa using this

/-- Postcomposition with a balanced functor `B : M × N → P`, as a functor from the category
of right exact linear functors `P ⥤ L` (a full subcategory of all functors) to the category
of balanced functors `M × N → L`: `G ↦ G ∘ B` on objects, whiskering on morphisms. -/
def postcompFunctor (B : BalancedFunctor k C M N P) (L : Type u) [Category.{v} L]
    [Preadditive L] [Linear k L] :
    (rightExactLinear k P L).FullSubcategory ⥤ BalancedFunctor k C M N L where
  obj G := B.postcomp G.obj G.property
  map {G G'} θ :=
    { natTrans := Functor.whiskerLeft B.functor ((Functor.whiskeringRight N P L).map θ.hom)
      comm := fun m c n => by simp [postcomp] }
  map_id G := by
    apply Hom.ext
    ext m n
    simp [postcomp]
    rfl
  map_comp θ θ' := by
    apply Hom.ext
    ext m n
    simp [postcomp]
    rfl

end BalancedFunctor

end

section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A `C`-balanced functor `B : M × N → P` exhibits `P` as a relative Deligne tensor product
of the right `C`-module category `M` and the left `C`-module category `N` when `P` is
abelian and, for every `k`-linear abelian category `L`, composition with `B` is an
equivalence from the category of right exact linear functors `P ⥤ L` to the category of
`C`-balanced functors `M × N → L`.

Convention: the test categories `L` range over the `k`-linear abelian categories in the universes of `P`.

See more: dsps-dualizable-tensor-categories p.41 -/
structure IsRelativeDeligneProduct (B : BalancedFunctor k C M N P) : Prop where
  /-- The given additive structure of `P` is that of an abelian category. -/
  abelian : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›
  /-- Composition with `B` is an equivalence onto balanced functors, for each target. -/
  isEquivalence (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] :
    (B.postcompFunctor L).IsEquivalence

end

end TensorCat

/-
The composition of a balanced functor with a right exact linear functor on its target.
-/
import Canon.TensorCat.RelativeDeligne

/-!
# Composition of balanced functors with right exact linear functors

Let a monoidal category `C` act on `M` from the right and on `N` from the left.  A `C`-balanced
functor `M × N → P` followed by a right exact linear functor `P ⥤ L` is a `C`-balanced functor
`M × N → L`.  A balanced functor is universal, and `P` the relative Deligne tensor product of `M`
and `N`, when every balanced functor arises from it in this way, in an essentially unique manner.

## Main definition

* `Published3.balancedComposition k C M N P L`: this composition, as a functor of two variables.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P]
  (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The **composition** of a `C`-balanced functor `B : M × N → P` with a right exact `k`-linear
functor `G : P ⥤ L`: the `C`-balanced functor `(m, n) ↦ G (B (m, n))`, whose balancing is the image
under `G` of that of `B`.  It is a functor in `B` and in `G`.  For fixed `B` it is the functor from
right exact linear functors `P ⥤ L` to balanced functors `M × N → L` that `B` induces, and `B` is a
relative Deligne tensor product when this is an equivalence for every linear category `L`.

See more: dsps-dualizable-tensor-categories p.41 -/
def balancedComposition : BalancedFunctor k C M N P ⥤
    (rightExactLinear k P L).FullSubcategory ⥤ BalancedFunctor k C M N L where
  obj B := B.postcompFunctor L
  map β :=
    { app := fun G =>
        { natTrans :=
            Functor.whiskerRight β.natTrans ((Functor.whiskeringRight N P L).obj G.obj)
          comm := fun m c n => by
            have := congrArg G.obj.map (β.comm m c n)
            rwa [Functor.map_comp, Functor.map_comp] at this }
      naturality := fun G G' θ => by
        apply BalancedFunctor.Hom.ext
        ext m n
        exact (θ.hom.naturality _).symm }
  map_id B := by
    ext G
    apply BalancedFunctor.Hom.ext
    ext m n
    exact G.obj.map_id _
  map_comp β β' := by
    ext G
    apply BalancedFunctor.Hom.ext
    ext m n
    exact G.obj.map_comp _ _

end Published3

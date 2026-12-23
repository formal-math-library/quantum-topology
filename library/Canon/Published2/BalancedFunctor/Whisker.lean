import Canon.TensorCat.RelativeDeligne

/-!
# Composition of balanced functors with a functor on the target

Let a monoidal category `C` act on `M` from the right and on `N` from the left. A right exact linear
functor `G : P ⥤ L` turns the `C`-balanced functors from `M × N` to `P`, and the balanced
transformations between them, into those from `M × N` to `L`.

## Main definitions

* `Published2.BalancedFunctor.whiskerRight`: the functor `B ↦ G ∘ B`, `η ↦ G η`.
-/

namespace Published2.BalancedFunctor

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Whiskering with a right exact linear functor `G : P ⥤ L`, as a functor from the category of
`C`-balanced functors `M × N → P` to that of `C`-balanced functors `M × N → L`. It sends a balanced
functor `B` to `G ∘ B` and a balanced transformation `η : B ⟶ B'` to the transformation with the
components `G (η (m, n))`; so it sends an isomorphism `B ≅ B'` to an isomorphism `G ∘ B ≅ G ∘ B'`.

See more: standard textbooks -/
def whiskerRight (G : P ⥤ L) (hG : IsRightExactLinear k G) :
    BalancedFunctor k C M N P ⥤ BalancedFunctor k C M N L where
  obj B := B.postcomp G hG
  map η :=
    { natTrans := Functor.whiskerRight η.natTrans ((Functor.whiskeringRight N P L).obj G)
      comm := fun m c n => by
        have := congrArg G.map (η.comm m c n)
        simpa [TensorCat.BalancedFunctor.postcomp] using this }
  map_id B := by
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    exact G.map_id _
  map_comp η θ := by
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    exact G.map_comp _ _

end Published2.BalancedFunctor

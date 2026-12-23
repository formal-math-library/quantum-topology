import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.HigherCat.NFold

/-!
# Segal spaces that are complete in the later directions

An n-fold Segal space can be asked to be complete in some of its directions only. Completeness in
all directions after the first `m` makes it an m-fold Segal object in complete (n-m)-fold Segal
spaces.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.PartialCompleteness

/-- The n-uple simplicial space `X` is a fibrant n-fold Segal space **complete after the first `m`
directions**. It is fibrant in the injective model structure; it satisfies the Segal condition in
all `n` directions, and it is essentially constant in the directions after an index `0`; and it is
complete in each direction after the first `m`. In the first `m` directions completeness is not
asked. Then `X` is an m-fold Segal object in complete (n-m)-fold Segal spaces. So for `m = 0` it is
a complete n-fold Segal space, and for `n = 2` and `m = 1` it is a 2-fold Segal space that is
complete in the second direction.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: directions are numbered from 0, so that those after the first `m` are the `i` with `m ≤ i`. These are not the `m`-hybrid spaces of the source (`HigherCat.IsHybrid`), which are also discrete in the first `m` directions: only its condition of completeness for the directions after the first `m` is asked. For `m = 0` they are its complete n-fold Segal spaces. -/
structure IsCompleteAfter {n : ℕ} (m : ℕ) (X : NUpleSimplicialSpace.{u} n) : Prop where
  /-- `X` is fibrant in the injective model structure. -/
  isFibrant : SimplicialPresheaf.injectiveFibrations _ (Limits.terminal.from X)
  /-- `X` is an n-fold Segal space. -/
  isNFoldSegal : IsNFoldSegal X
  /-- `X` is complete in the directions after the first `m`. -/
  satisfiesCSS : ∀ i : Fin n, m ≤ (i : ℕ) → SatisfiesCSS X i

end Published2.PartialCompleteness

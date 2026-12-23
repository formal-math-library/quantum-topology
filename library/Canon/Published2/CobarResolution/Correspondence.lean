import Canon.Published3.HomotopyCoherent.CobarDiagram
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Maps into the cobar resolution

Homotopy coherent natural transformations from `F` to `G` are the same as ordinary natural
transformations from `F` to the cobar resolution of `G`. The same holds for families of them with
parameters in a simplicial set `K`, which correspond to natural transformations from `F × K`.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite
open Published3 (cobarDiagram)

universe u

namespace Published2.CobarResolution

/-- The homotopy coherent family `φ` of maps from `F` to `G`, with parameters in `K`, and the
natural transformation `α` from `F × K` to the cobar resolution of `G` **correspond** to each other.
Here `α` sends a simplex `x` of `F(d)` and a simplex `k` of `K` to a coherent family of maps from
`D(d, -)` to `G`. On every chain that begins with `d`, the value of this family at the identity of
`d` has to be the value of `φ` at `x` and `k`.

Original citation: Riehl (2014), Categorical homotopy theory, p.109.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 10.2, Lemma 19.7; Loregian, Coend calculus, arXiv:1501.02503, Definition 7.2.17
Original citation: Riehl (2014), Categorical homotopy theory, p.72.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, Lemma
19.7; Shulman, All (∞,1)-toposes have strict univalent universes, arXiv:1904.07004
Convention: the cobar resolution of the target takes the place of the bar resolution of the source. -/
def Corresponds {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (φ : HigherCat.CoherentFamily F G K)
    (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) : Prop :=
  ∀ (n : ℕ) (σ : ComposableArrows D n) (m : ℕ) (x : F.obj σ.left _⦋m⦌) (s : Δ[n] _⦋m⦌) (k : K _⦋m⦌),
    (φ n σ).app (op ⦋m⦌) (x, s, k) =
      (((α.app σ.left).app (op ⦋m⦌) (x, k)).1 n σ).app (op ⦋m⦌)
        (ULift.up (𝟙 σ.left), s, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))

end Published2.CobarResolution

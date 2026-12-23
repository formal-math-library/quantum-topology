/-
Higher categories of dimension n as higher categories of dimension n + k.
-/
import Canon.HigherCat.NUple

/-!
# The extension to a higher dimension

An `(∞, n)`-category is an `(∞, n + k)`-category whose morphisms of dimension above `n` are all
invertible.  An n-uple simplicial space becomes an (n+k)-uple one that is constant in the new
indices.

## Main definition

* `Published2.NUple.extension n k`: the extension functor.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.NUple

/-- The functor that keeps the first `n` entries of a multi-index of length `n + k`. -/
private def initial (n k : ℕ) : (Fin (n + k) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (j.castAdd k)

/-- The **extension** functor from n-uple to (n+k)-uple simplicial spaces.  The extension of `X` is
constant in its last `k` indices: its level at `(m_1, …, m_{n+k})` is the level of `X` at
`(m_1, …, m_n)`, and its maps in the last `k` directions are identities.  It regards an
`(∞, n)`-category as an `(∞, n + k)`-category.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: all `k` new indices are put last; the sources add one index. -/
def extension (n k : ℕ) : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} (n + k) :=
  (Functor.whiskeringLeft _ _ _).obj (initial n k).op

end Published2.NUple

import Canon.Published3.Surface.BoundaryAut

/-!
# Dehn twists as automorphisms of a free group

A mapping class of a surface of genus `g` with one boundary circle is an automorphism of the free
group on `a_0, b_0, …, a_{g-1}, b_{g-1}` that fixes the boundary word. Up to these automorphisms
there is one simple closed curve that does not separate the surface, and one separating curve for
each genus of the part that it cuts off, so that two formulas describe all Dehn twists.

## Main definition

* `Published3.BoundaryAut.IsDehnTwist c t`: the mapping class `t` is the Dehn twist about `c`.
-/

open FreeGroup (of)

namespace Published3

/-- The mapping class `t` is the **Dehn twist** about the simple closed curve `c` on a surface of
genus `g` with one boundary circle. A mapping class `f`, a change of coordinates, carries a curve
`d` of one of the following two kinds to `c`, and `t` is given on the generators `f a_i`, `f b_i`.

* The curve `d = b_k` does not separate the surface: `t` sends `f a_k` to `f a_k · f b_k` and fixes
  the other generators.
* The curve `d = [a_0, b_0] ⋯ [a_{h-1}, b_{h-1}]` bounds the first `h` handles: `t` conjugates the
  generators of these handles by `f d` and fixes the other generators.

See more: korkmaz-low-dimensional-homology p.2
See more: goldman-invariant-functions p.25
Convention: a curve is an element of the fundamental group, up to conjugation and inversion; the twist about a curve that bounds a disc (`h = 0`) is the identity; these are the left twists if the boundary word runs with the surface on its left, and the right twists for the other orientation. -/
def BoundaryAut.IsDehnTwist {g : ℕ} (c : FreeGroup (Fin g × Fin 2))
    (t : MulAut (FreeGroup (Fin g × Fin 2))) : Prop :=
  ∃ f ∈ BoundaryAut g, ∃ d, (IsConj c (f d) ∨ IsConj c⁻¹ (f d)) ∧
    ((∃ k, d = of (k, 1) ∧
        ∀ x, t (f (of x)) = f (if x = (k, 0) then of (k, 0) * d else of x)) ∨
      ∃ h, d = FreeGroup.mk ((FlatConnection.surfaceWord g).take (4 * h)) ∧
        ∀ x, t (f (of x)) = f (if x.1 < h then d * of x * d⁻¹ else of x))

end Published3

import Mathlib.Order.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

/-!
# Cube functors with values in finite spans

The objects of the `n`-dimensional cube category are Boolean vectors of length `n`, and it has
one morphism from `u` to `v` whenever `v ≤ u`. `BurnsideCubeFunctor` bundles the data of a lax
functor on it with values in finite sets, spans and bijections of spans, strict on identities.
-/

namespace Canon

namespace LinkHomology

/-- Vertices of the `n`-cube. The morphisms of the cube category go downwards: there is one
from `u` to `v` exactly when `v ≤ u` for the coordinatewise order with `false < true`. -/
abbrev CubeVertex (n : ℕ) : Type := Fin n → Bool

/-- A lax 2-functor, strict on identities, that maps the cube `2^n` into the Burnside
2-category, given by its data on non-identity morphisms: a finite set at each vertex, a finite
span `hom u v h` from `obj u` to `obj v` for each `h : v < u`, and for `w < v < u` a bijection of
spans from the fibre product of the two short spans onto the long one, associative for four
vertices. Identities go to identity spans with canonical comparison cells, so these are not
recorded.

-/
structure BurnsideCubeFunctor (n : ℕ) where
  /-- The finite set at a vertex. -/
  obj : CubeVertex n → Type
  /-- The underlying finite set of the span attached to a non-identity morphism. -/
  hom : ∀ u v : CubeVertex n, v < u → Type
  finite_obj : ∀ v, Finite (obj v)
  finite_hom : ∀ u v (h : v < u), Finite (hom u v h)
  /-- The source leg of a span. -/
  src : ∀ {u v} {h : v < u}, hom u v h → obj u
  /-- The target leg of a span. -/
  tgt : ∀ {u v} {h : v < u}, hom u v h → obj v
  /-- The comparison bijection from a composite of spans to the span of the composite. -/
  comp : ∀ {u v w} (huv : v < u) (hvw : w < v),
    {p : hom _ _ hvw × hom _ _ huv // src p.1 = tgt p.2} ≃ hom _ _ (hvw.trans huv)
  src_comp : ∀ {u v w} (huv : v < u) (hvw : w < v) (p), src (comp huv hvw p) = src p.1.2
  tgt_comp : ∀ {u v w} (huv : v < u) (hvw : w < v) (p), tgt (comp huv hvw p) = tgt p.1.1
  comp_assoc : ∀ {u v w x} (huv : v < u) (hvw : w < v) (hwx : x < w)
      (a : hom _ _ huv) (b : hom _ _ hvw) (c : hom _ _ hwx) (hab : src b = tgt a) (hbc : src c =
          tgt b),
    comp huv (hwx.trans hvw)
        ⟨(comp hvw hwx ⟨(c, b), hbc⟩, a), (src_comp hvw hwx ⟨(c, b), hbc⟩).trans hab⟩ =
      comp (hvw.trans huv) hwx
        ⟨(c, comp huv hvw ⟨(b, a), hab⟩),
          hbc.trans (tgt_comp huv hvw ⟨(b, a), hab⟩).symm⟩

instance {n : ℕ} (F : BurnsideCubeFunctor n) (v : CubeVertex n) : Finite (F.obj v) :=
  F.finite_obj v

instance {n : ℕ} (F : BurnsideCubeFunctor n) {u v : CubeVertex n} (h : v < u) :
    Finite (F.hom u v h) :=
  F.finite_hom u v h

end LinkHomology

end Canon

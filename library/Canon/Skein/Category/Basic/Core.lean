/-
Ribbon graphs, and the space obtained by gluing the pieces of one together. The source is
Definition 1.1 of Cooke, Excision of skein categories and factorisation homology.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Ribbon graphs

Finitely many bands and squares, glued to one another along bases, make a ribbon graph. What we
store is just the pattern of attachments. The space is recovered from it by taking a band for every
ribbon and a square for every coupon, and gluing.

A second record, `RibbonGraphB`, gives for each coupon the list of bases attached to it, rather than
assigning bases to places; `RibbonGraphB.equivRibbonGraph` is the correspondence between the two.
For ribbon graphs that are embedded in a thickened surface and coloured by a ribbon category, see
`RibbonGraphB.SurfaceDiagram`.

## Main definitions

* `RibbonGraph`: the combinatorial record of a ribbon graph.
* `RibbonGraph.space`: the space its pieces are glued into.
* `RibbonGraph.pt`: the point of that space coming from a point of a piece.
* `RibbonGraph.base`: the base of a ribbon, as a path in that space.
* `RibbonGraph.IsFree`: the condition that a base is not glued to anything.
-/

open Set Topology
open scoped unitInterval

noncomputable section

/-- A ribbon graph, made of a finite number of ribbons and a finite number of coupons. A ribbon is a
band `[0, 1] × [0, 1]` whose strand runs in the first coordinate; its bases are `(r, false)`, over
`0`, and `(r, true)`, over `1`. A coupon is a square, and each place on either of its bases is taken
by a base of some ribbon that is not an annulus, no base being used twice.

See more: cooke-excision-skein-categories p.4
See more: cooke-excision-skein-categories p.4
Convention: only the attachments are recorded, the bases on each base of a coupon in order; the framing of a strand is the transverse coordinate of its band. -/
structure RibbonGraph where
  /-- The number of ribbons. -/
  ribbons : ℕ
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The direction of each ribbon: `true` stands for `+`, pointing to the base over `1`. -/
  up : Fin ribbons → Bool
  /-- Whether a ribbon is an annulus, that is, has its two bases glued together. -/
  closed : Fin ribbons → Bool
  /-- How many places a coupon has on its bottom base (`false`) and on its top base (`true`). -/
  arity : Fin coupons → Bool → ℕ
  /-- Which base of which ribbon occupies a given place. -/
  slot : (Σ i e, Fin (arity i e)) ↪ Fin ribbons × Bool
  not_closed : ∀ p, closed (slot p).1 = false

namespace RibbonGraph

variable (G : RibbonGraph)

/-- The point with parameter `t` in the `k`-th of the `n` places on a base of a coupon. That place
occupies the interval with endpoints `(2k+1)/(2n+1)` and `(2k+2)/(2n+1)`. -/
def slotPos (n : ℕ) (k : Fin n) (t : I) : I :=
  projIcc 0 1 zero_le_one ((2 * (k : ℝ) + 1 + t) / (2 * n + 1))

/-- The relation by which the pieces are glued. It joins the two bases of each annulus, and it joins
each place on a coupon to the base of the ribbon that fills it, with the parameter reversed when
that ribbon points downwards.

See more: cooke-excision-skein-categories p.4 -/
inductive Glue : (x y : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) → Prop
  | annulus (r : Fin G.ribbons) (t : I) :
      G.closed r → Glue (.inl (r, 0, t)) (.inl (r, 1, t))
  | coupon (i : Fin G.coupons) (e : Bool) (k : Fin (G.arity i e)) (t : I) :
      Glue
        (.inl ((G.slot ⟨i, e, k⟩).1, if (G.slot ⟨i, e, k⟩).2 then 1 else 0, t))
        (.inr (i,
          slotPos _ k (if (G.up (G.slot ⟨i, e, k⟩).1 == (G.slot ⟨i, e, k⟩).2) ^^ e
            then t else unitInterval.symm t),
          if e then 1 else 0))

/-- The quotient of the disjoint union of all ribbons and coupons by the gluing: the space of the
ribbon graph.

See more: cooke-excision-skein-categories p.4 -/
def space : Type := Quot G.Glue

instance : TopologicalSpace (space G) :=
  inferInstanceAs (TopologicalSpace (Quot G.Glue))

/-- The image in the space of the graph of a point lying on a ribbon or a coupon.

See more: cooke-excision-skein-categories p.4 -/
def pt (x : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I)) : G.space := Quot.mk _ x

/-- The free bases of ribbons are those with nothing glued to them: the ribbon is not an annulus and
the base fills no place on a coupon.

See more: cooke-excision-skein-categories p.4 -/
def IsFree (e : Fin G.ribbons × Bool) : Prop := G.closed e.1 = false ∧ e ∉ range G.slot

/-- The path in the space of the graph that crosses a ribbon along one of its bases.

See more: cooke-excision-skein-categories p.4 -/
def base (e : Fin G.ribbons × Bool) : C(I, G.space) where
  toFun t := G.pt (.inl (e.1, if e.2 then 1 else 0, t))
  continuous_toFun := by
    have across : Continuous fun t : I =>
        ((e.1, if e.2 then 1 else 0, t) : Fin G.ribbons × I × I) := by
      fun_prop
    exact continuous_quot_mk.comp (continuous_inl.comp across)

end RibbonGraph

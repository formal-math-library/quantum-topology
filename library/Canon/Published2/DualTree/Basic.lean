/-
The dual graph of a two-sided subset of a space, and the dual tree in the universal cover.
-/
import Canon.Lemmas.Links2.DualTree.Lift
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The dual graph of a two-sided surface and its dual tree

A two-sided surface `S` in a 3-manifold `M` has a dual graph, with a vertex for each component of
`M \ S` and an edge for each component of `S`, which joins the components on the two sides.  The
preimage of `S` in the universal cover of `M` is again two-sided; its dual graph is the dual tree
of `S`, on which the fundamental group of `M` acts.

Here `S` is any subset of a topological space `X` with a bicollar `c`, an open embedding of `S × ℝ`
into `X` that is the identity on the level zero (`ContinuousMap.Bicollar` of the inclusion).

## Main definitions

* `Published2.DualTree.side c t`: the component of the complement on one side of a component of `S`.
* `Published2.DualTree.dualGraph c`: the dual graph.
* `Published2.DualTree.liftBicollar`: the bicollar of the preimage of `S` in a covering space.
* `Published2.DualTree.dualTree`: the dual graph of this preimage.
-/

open Set

namespace Published2.DualTree

variable {X : Type*} [TopologicalSpace X] {S : Set X}
  (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)))

/-- The component of the complement of `S` on one side of a component `e` of `S`: the one that
contains `c (x, t)` for the points `x` of `e`, where `c` is the bicollar of `S` and `t ≠ 0` a level.
For `t > 0` this is the positive side of `e`, and for `t < 0` its negative side.

Original citation: Shalen, Representations of 3-manifold groups.
See more: Culler and Shalen, Volumes of hyperbolic Haken manifolds, I, Sections 3.1 and 3.2 (after
Shalen, 2002)
See more: cfw-positivity-universal-pairing p.13
See more: hara-kitayama-character-varieties-splittings p.10
Convention: `S` has no branches; the tribranched surfaces of the last source also have 2-cells in their dual complex. -/
def side (t : ℝ) (ht : t ≠ 0) :
    ConnectedComponents S → ConnectedComponents (Sᶜ : Set X) :=
  Continuous.connectedComponentsMap
    (f := fun x : S => (⟨c.toFun (x, t), fun hx => ht (congrArg Prod.snd
      (c.isOpenEmbedding.injective (c.zero ⟨_, hx⟩).symm))⟩ : (Sᶜ : Set X)))
    (by fun_prop)

/-- The *dual graph* of the subset `S` with the bicollar `c`: a graph, with loops and multiple
edges allowed, whose vertices are the components of the complement of `S` and whose edges are the
components of `S`.  The ends of an edge are the components of the complement on its two sides.

Original citation: Shalen, Representations of 3-manifold groups.
See more: Culler and Shalen, Volumes of hyperbolic Haken manifolds, I, Sections 3.1 and 3.2 (after
Shalen, 2002)
See more: cfw-positivity-universal-pairing p.13
See more: hara-kitayama-character-varieties-splittings p.10
Convention: `S` has no branches; the tribranched surfaces of the last source also have 2-cells in their dual complex. -/
def dualGraph : Graph (ConnectedComponents (Sᶜ : Set X)) (ConnectedComponents S) where
  vertexSet := univ
  IsLink e v w := s(side c (-1) (by norm_num) e, side c 1 one_ne_zero e) = s(v, w)
  edgeSet := univ
  isLink_symm e _ := ⟨fun v w h => h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    have := h.symm.trans h'
    rw [Sym2.eq_iff] at this
    exact this.imp And.left And.left
  edge_mem_iff_exists_isLink e := ⟨fun _ => ⟨_, _, rfl⟩, fun _ => mem_univ e⟩
  left_mem_of_isLink e v w _ := mem_univ v

variable {E : Type*} [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p)

/-- The bicollar of the preimage of `S` under a covering map `p`, lifted from the bicollar `c` of
`S`: the only bicollar `h` of the preimage with `p (h (y, t)) = c (p y, t)`.

Original citation: Shalen, Representations of 3-manifold groups.
See more: Culler and Shalen, Volumes of hyperbolic Haken manifolds, I, Sections 3.1 and 3.2 (after
Shalen, 2002)
See more: hara-kitayama-character-varieties-splittings p.14
Convention: `S` has no branches; the tribranched surfaces of the last source also have 2-cells in their dual complex. -/
noncomputable def liftBicollar :
    ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C((p ⁻¹' S : Set E), E)) :=
  ⟨liftMap hp c, isOpenEmbedding_liftMap hp c, liftMap_zero hp c⟩

/-- The *dual tree* of the subset `S` of `X` with the bicollar `c`, for a covering map `p : E → X`,
in the main case the universal cover: the dual graph of the preimage of `S` in `E`.  Its vertices
are the components of the preimage of the complement of `S`, its edges the components of the
preimage of `S`.

Original citation: Shalen, Representations of 3-manifold groups.
See more: Culler and Shalen, Volumes of hyperbolic Haken manifolds, I, Sections 3.1 and 3.2 (after
Shalen, 2002)
See more: hara-kitayama-character-varieties-splittings p.14
Convention: `S` has no branches; the tribranched surfaces of the last source also have 2-cells in their dual complex. -/
noncomputable def dualTree :
    Graph (ConnectedComponents ((p ⁻¹' S)ᶜ : Set E)) (ConnectedComponents (p ⁻¹' S : Set E)) :=
  dualGraph (liftBicollar c hp)

end Published2.DualTree

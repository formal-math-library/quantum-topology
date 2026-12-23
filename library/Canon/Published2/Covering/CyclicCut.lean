import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Int

/-!
# Infinite cyclic covers by cutting and pasting

Let `X` be a space with a two-sided hypersurface `S`, such as the complement of a link with a
Seifert surface.  Cut `X` open along `S`, take one copy of the result for every integer, and glue
the lower side of `S` in each copy to the upper side of `S` in the next one.  The space that
arises covers `X`, and moving every copy up by one is a covering transformation.

To glue along open sets, the hypersurface is replaced by an open collar, of which there is also
one copy for every integer.

## Main definitions

* `Published2.Covering.CyclicCut X`: what is needed to cut `X` open: the complement of the
  hypersurface, the collar, and the two sides of the hypersurface in the collar.
* `Published2.Covering.CyclicCut.Cover`: the infinite cyclic cover that is glued together from
  the copies.
* `Published2.Covering.CyclicCut.proj`: the projection of the cover to `X`.
* `Published2.Covering.CyclicCut.shift`: the covering transformation that moves every copy up by
  one.
-/

namespace Published2.Covering

/-- The data for *cutting a space `X` open* along a two-sided hypersurface: an open set `piece`,
the complement of the hypersurface, and an open set `collar` around the hypersurface, which
together cover `X`, such that the part of the collar outside the hypersurface is the union of two
disjoint open sets `above` and `below`, the two sides of the hypersurface.

See more: cimasoni-studying-multivariable-alexander p.6
Convention: the hypersurface is the complement of `piece`; the source's bicollar `F × (-1, 1)`, with the sides `F × (0, 1)` and `F × (-1, 0)`, is one example of a collar, and here the collar is any open set with these properties, of which no product structure is asked. -/
structure CyclicCut (X : Type*) [TopologicalSpace X] where
  /-- The space cut open: the complement of the hypersurface. -/
  piece : Set X
  /-- The collar of the hypersurface. -/
  collar : Set X
  /-- The upper side of the hypersurface in the collar. -/
  above : Set X
  /-- The lower side of the hypersurface in the collar. -/
  below : Set X
  isOpen_piece : IsOpen piece
  isOpen_collar : IsOpen collar
  isOpen_above : IsOpen above
  isOpen_below : IsOpen below
  piece_union_collar : piece ∪ collar = Set.univ
  piece_inter_collar : piece ∩ collar = above ∪ below
  disjoint_above_below : Disjoint above below

namespace CyclicCut

variable {X : Type*} [TopologicalSpace X] (c : CyclicCut X)

/-- The identifications from which the infinite cyclic cover arises: a point above the
hypersurface is the same in the copy `i` of the piece and in the copy `i` of the collar, and a
point below it is the same in the copy `i` of the piece and in the copy `i + 1` of the collar. -/
def Glue (p q : (c.piece × ℤ) ⊕ (c.collar × ℤ)) : Prop :=
  ∃ (x : c.piece) (y : c.collar) (i : ℤ), (x : X) = y ∧ p = Sum.inl (x, i) ∧
    ((x : X) ∈ c.above ∧ q = Sum.inr (y, i) ∨ (x : X) ∈ c.below ∧ q = Sum.inr (y, i + 1))

/-- The *infinite cyclic cover* of `X` that is built by cutting and pasting: the disjoint union of
one copy of the piece and one copy of the collar for every integer, in which the copy `i` of the
piece is glued to the copy `i` of the collar along the upper side of the hypersurface, and to the
copy `i + 1` of the collar along the lower side.  So a path that crosses the hypersurface from
below to above leads from each copy of the piece to the next one.

See more: cimasoni-studying-multivariable-alexander p.6
Convention: the copies are numbered as in the source, so that a path crossing the hypersurface from below to above raises the number by one; the cover need not be connected. -/
def Cover : Type _ :=
  Quot c.Glue

instance : TopologicalSpace c.Cover :=
  inferInstanceAs (TopologicalSpace (Quot c.Glue))

/-- The projection of the infinite cyclic cover to `X`: each point of a copy of the piece or of
the collar goes to the point of `X` of which it is a copy.

See more: cimasoni-studying-multivariable-alexander p.6 -/
def proj : c.Cover → X :=
  Quot.lift (Sum.elim (fun p => (p.1 : X)) fun p => (p.1 : X)) fun _ _ h => by
    obtain ⟨x, y, i, hxy, rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h <;> exact hxy

/-- Moving all copies up by `n` respects the identifications. -/
private theorem glue_add (n : ℤ) (p q : (c.piece × ℤ) ⊕ (c.collar × ℤ)) (h : c.Glue p q) :
    c.Glue (p.map (Prod.map id (· + n)) (Prod.map id (· + n)))
      (q.map (Prod.map id (· + n)) (Prod.map id (· + n))) := by
  obtain ⟨x, y, i, hxy, rfl, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ := h
  · exact ⟨x, y, i + n, hxy, rfl, Or.inl ⟨hx, rfl⟩⟩
  · exact ⟨x, y, i + n, hxy, rfl, Or.inr ⟨hx, congrArg (fun j => Sum.inr (y, j))
      (add_right_comm i 1 n)⟩⟩

/-- The covering transformation of the infinite cyclic cover that moves every copy of the piece
and of the collar up by one.  It generates a free action of the integers whose orbits are the
fibres of the projection.

Original citation: Rolfsen, Knots and Links.
See more: Jiang, Ni, Wang and Zhou, Embedding infinite cyclic covers of knot spaces into 3-space,
arXiv:math/0505206, Section 1 (construction) and Section 3 (deck translation) ;
cimasoni-studying-multivariable-alexander p.6; Lyubich, Conformal Geometry and Dynamics of Quadratic
Polynomials, vol I-II; Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 2
Convention: of the two generators of the group of covering transformations, the one that raises the number of each copy by one. -/
def shift : c.Cover ≃ₜ c.Cover where
  toFun := Quot.map _ (c.glue_add 1)
  invFun := Quot.map _ (c.glue_add (-1))
  left_inv := by
    rintro ⟨⟨x, i⟩ | ⟨x, i⟩⟩
    exacts [congrArg (fun j => Quot.mk _ (Sum.inl (x, j))) (add_neg_cancel_right i 1),
      congrArg (fun j => Quot.mk _ (Sum.inr (x, j))) (add_neg_cancel_right i 1)]
  right_inv := by
    rintro ⟨⟨x, i⟩ | ⟨x, i⟩⟩
    exacts [congrArg (fun j => Quot.mk _ (Sum.inl (x, j))) (neg_add_cancel_right i 1),
      congrArg (fun j => Quot.mk _ (Sum.inr (x, j))) (neg_add_cancel_right i 1)]
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    Continuous.sumMap (by fun_prop) (by fun_prop)
  continuous_invFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    Continuous.sumMap (by fun_prop) (by fun_prop)

end CyclicCut

end Published2.Covering

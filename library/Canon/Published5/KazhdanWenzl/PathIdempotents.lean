/-
Path idempotents in the tensor powers of an object of a linear monoidal category.
-/
import Canon.FrobeniusSchur.Indicator
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Combinatorics.Quiver.Covering

/-!
# Path idempotents

Let `X` be an object of a `k`-linear monoidal category whose tensor powers are direct sums of
simple objects. The decompositions of the powers `X^{⊗m}` are recorded by a graph, the Bratteli
diagram: the simple summands of `X^{⊗m}` are the ends of the paths of length `m` that begin at the
vertex of the unit object, and the arrows out of a vertex `x` are the summands of `S ⊗ X` for the
simple object `S` of `x`. Following a path step by step one cuts out one simple summand. The
projections onto these summands are the path idempotents.

## Main definitions

* `Published5.KazhdanWenzl.PathIdempotents k X o`: systems of path idempotents, for the paths that
  begin at the vertex `o`.
-/

namespace Published5.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur Quiver

universe w v u v₁ u₁

/-- The endomorphism `f ⊗ X` of the tensor power with one more factor, on the right. -/
def addStrand {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {m : ℕ}
    (f : tensorPow X m ⟶ tensorPow X m) : tensorPow X (m + 1) ⟶ tensorPow X (m + 1) :=
  (tensorPowShift X m).inv ≫ f ▷ X ≫ (tensorPowShift X m).hom

/-- A **system of path idempotents** in the tensor powers of an object `X` of a `k`-linear monoidal
category, for the paths in a graph that begin at the vertex `o`. Each path `t` with `m` arrows has
an idempotent `p_t ≠ 0` among the endomorphisms of `X^{⊗m}`, such that

* the empty path has the idempotent `1`, and `p_t ⊗ X` is the sum of the idempotents of the paths
  that prolong `t` by one arrow;
* the idempotents of two different paths of the same length are orthogonal;
* each idempotent is minimal, `p_t f p_t` being a scalar multiple of `p_t` for every `f`;
* for two paths `s` and `t` of the same length, `p_s` and `p_t` are equivalent if the paths have the
  same end, and `p_t f p_s = 0` for every `f` if they have different ends.

So the idempotents of all paths of length `m` add up to `1`, and the endomorphisms of `X^{⊗m}` form
a sum of matrix algebras, one for each end, in which the `p_t` are the diagonal matrix units.

See more: andersen-ueno-rt-from-cft p.20
See more: blanchet-hecke-algebras-modular p.8
See more: tuba-wenzl-braided p.24
Convention: given by their laws, not by the construction `α_t β_t`: for the Hecke category and the Young diagrams with at most `n` rows the laws leave only the source's `p_t`; the object is any whose tensor powers decompose along a graph, and the graph is any quiver with finitely many arrows out of each vertex, and so any Bratteli diagram; tensor powers are bracketed to the right and end in the unit object. -/
structure PathIdempotents (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] (X : C) {V : Type u₁}
    [Quiver.{v₁} V] [∀ x : V, Fintype (Star x)] (o : V) where
  /-- The idempotent of a path `t` with `m` arrows. -/
  idem {x : V} (t : Path o x) {m : ℕ} (ht : t.length = m) : tensorPow X m ⟶ tensorPow X m
  /-- The idempotent of the empty path. -/
  idem_nil : idem Path.nil rfl = 𝟙 (tensorPow X 0)
  /-- An idempotent, with one more factor on the right, is the sum over all ways to go on. -/
  addStrand_idem {x : V} (t : Path o x) {m : ℕ} (ht : t.length = m) :
    addStrand (idem t ht) = ∑ e : Star x, idem (t.cons e.2) (by rw [Path.length_cons, ht])
  /-- The endomorphism of a path is idempotent. -/
  idem_comp_self {x : V} (t : Path o x) {m : ℕ} (ht : t.length = m) :
    idem t ht ≫ idem t ht = idem t ht
  /-- The idempotent of a path is not zero. -/
  idem_ne_zero {x : V} (t : Path o x) {m : ℕ} (ht : t.length = m) : idem t ht ≠ 0
  /-- The idempotents of different paths with the same end are orthogonal. -/
  idem_comp_of_ne {x : V} {s t : Path o x} (h : s ≠ t) {m : ℕ} (hs : s.length = m)
    (ht : t.length = m) : idem s hs ≫ idem t ht = 0
  /-- The idempotents are minimal. -/
  exists_eq_smul {x : V} (t : Path o x) {m : ℕ} (ht : t.length = m)
    (f : tensorPow X m ⟶ tensorPow X m) : ∃ c : k, idem t ht ≫ f ≫ idem t ht = c • idem t ht
  /-- The idempotents of two paths with the same end are equivalent. -/
  equivalent {x : V} (s t : Path o x) {m : ℕ} (hs : s.length = m) (ht : t.length = m) :
    ∃ a b : tensorPow X m ⟶ tensorPow X m, a ≫ b = idem s hs ∧ b ≫ a = idem t ht
  /-- There is nothing between the idempotents of two paths with different ends. -/
  idem_comp_comp_of_ne {x y : V} (h : x ≠ y) (s : Path o x) (t : Path o y) {m : ℕ}
    (hs : s.length = m) (ht : t.length = m) (f : tensorPow X m ⟶ tensorPow X m) :
    idem s hs ≫ f ≫ idem t ht = 0

end Published5.KazhdanWenzl

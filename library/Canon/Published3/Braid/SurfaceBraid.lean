/-
Braids on a surface.
-/
import Mathlib.Topology.Path

/-!
# Braids on a surface

A braid of a surface based at some of its points is a motion of these points in the surface, during
which they never meet and after which they occupy the same places, possibly permuted.  Braids are
multiplied by running one after the other, and a braid run backwards is its inverse up to homotopy.

## Main definitions

* `Published3.SurfaceBraid P`: the braids based at the points `P i`.
* `Published3.SurfaceBraid.trans`, `Published3.SurfaceBraid.reverse`: the product of two braids and
  the braid run backwards.
* `Published3.SurfaceBraid.Homotopic`: homotopy of braids.
-/

namespace Published3

open unitInterval

universe u v

/-- A braid of the space `X` based at the distinct points `P i`: for each `i` a path in `X`, the
strand `i`, that starts at `P i`.  The ends of the strands are the points `P i` again, permuted by
`perm`, and at every time the strands are at distinct points.

See more: paris-braid-groups-artin p.9
Convention: `X` is any topological space, the source taking a compact oriented surface; the points are indexed by any type `ι`, in the source by `1, …, n`. -/
structure SurfaceBraid {X : Type u} [TopologicalSpace X] {ι : Type v} (P : ι ↪ X) where
  /-- The strand `i` ends at the point with the number `perm i`. -/
  perm : Equiv.Perm ι
  /-- The strands. -/
  strand : (i : ι) → Path (P i) (P (perm i))
  /-- The strands never meet. -/
  injective : ∀ t : I, Function.Injective fun i => strand i t

namespace SurfaceBraid

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {P : ι ↪ X}

/-- A braid is determined by the positions of its strands. -/
theorem ext {α β : SurfaceBraid P} (h : ∀ i t, α.strand i t = β.strand i t) : α = β := by
  have hp : α.perm = β.perm := Equiv.ext fun i => P.injective <| by
    rw [← (α.strand i).target, ← (β.strand i).target, h]
  obtain ⟨p, a, ha⟩ := α
  obtain ⟨q, b, hb⟩ := β
  obtain rfl : p = q := hp
  obtain rfl : a = b := funext fun i => Path.ext (funext (h i))
  rfl

/-- Points that do not move never meet. -/
theorem injective_refl (P : ι ↪ X) (t : I) : Function.Injective fun i => Path.refl (P i) t :=
  P.injective

/-- The braid in which no point moves. -/
def refl (P : ι ↪ X) : SurfaceBraid P where
  perm := 1
  strand i := Path.refl (P i)
  injective := injective_refl P

/-- The strands of two braids that follow each other never meet. -/
theorem injective_trans (α β : SurfaceBraid P) (t : I) :
    Function.Injective fun i => (α.strand i).trans (β.strand (α.perm i)) t := fun i j h => by
  have e := (Path.trans_apply (α.strand i) (β.strand (α.perm i)) t).symm.trans
    (Eq.trans h (Path.trans_apply (α.strand j) (β.strand (α.perm j)) t))
  split_ifs at e
  · exact α.injective _ e
  · exact α.perm.injective (β.injective _ e)

/-- The product of two braids: the braid `α`, at double speed, followed by the braid `β`, so that
the strand `i` of `α` is continued by the strand of `β` that starts where it ends.

See more: paris-braid-groups-artin p.4
Convention: for braids of any space, the source writing the product for braids of the plane. -/
noncomputable def trans (α β : SurfaceBraid P) : SurfaceBraid P where
  perm := α.perm.trans β.perm
  strand i := (α.strand i).trans (β.strand (α.perm i))
  injective := injective_trans α β

/-- The strands of a braid run backwards never meet. -/
theorem injective_reverse (β : SurfaceBraid P) (t : I) :
    Function.Injective fun i => (β.strand (β.perm.symm i)).symm t :=
  (β.injective (σ t)).comp β.perm.symm.injective

/-- The inverse of a braid `β`: the same motion run backwards in time.  Its strand `i` is the strand
of `β` that ends at `P i`, traversed from its end to its beginning.

See more: rolfsen-tutorial-braid-groups p.3
Convention: for braids of any space, the source running backwards the braids of the plane; it is an inverse up to homotopy. -/
def reverse (β : SurfaceBraid P) : SurfaceBraid P where
  perm := β.perm.symm
  strand i := (β.strand (β.perm.symm i)).symm.cast
    (congrArg P (β.perm.apply_symm_apply i).symm) rfl
  injective := injective_reverse β

/-- Two braids are homotopic if a continuous family of braids joins them.

See more: paris-braid-groups-artin p.4
Convention: for braids of any space, the source defining homotopy for braids of the plane. -/
def Homotopic (α β : SurfaceBraid P) : Prop :=
  ∃ γ : I → SurfaceBraid P,
    (∀ i, Continuous fun p : I × I => (γ p.1).strand i p.2) ∧ γ 0 = α ∧ γ 1 = β

end SurfaceBraid

end Published3

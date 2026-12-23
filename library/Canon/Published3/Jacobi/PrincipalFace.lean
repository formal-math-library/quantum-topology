/-
The principal faces, where two vertices of a diagram on a knot run together.
-/
import Canon.Published3.Jacobi.KnotFace

/-!
# Principal faces with a vertex on the knot

On a principal face of the compactified configuration space exactly two vertices run together.  The
faces where two neighbouring points on the knot meet, and those where a free point meets the knot,
cancel in the proof that the configuration space integrals are invariant, by the relation STU.

## Main definitions

* `Published3.KnotFace.legPair t h l`: the points `l` and `l + 1` on the knot collide.
* `Published3.KnotFace.legVertex v l`: the free point `v` collides with the point `l` on the knot.
-/

namespace Published3

variable {t s : ℕ}

/-- The face on which two **neighbouring points on the knot** run together, the point `l` and the
one that follows it.  The first of them is the anchor.

See more: thurston-integral-expressions-vassiliev p.26; poirier-configuration-space-integral p.12
Convention: the points on the knot are numbered cyclically, so the last one is followed by the first. -/
def KnotFace.legPair (t : ℕ) [NeZero s] (h : 2 ≤ s) (l : Fin s) : KnotFace t s where
  colliding := {Sum.inr l, Sum.inr (l + 1)}
  nontrivial := ⟨Sum.inr l, by simp, Sum.inr (l + 1), by simp, by simpa using (show s ≠ 1 by omega)⟩
  anchor := Sum.inr l
  anchor_mem := Finset.mem_insert_self _ _
  isRight_anchor := fun _ _ => rfl

/-- The face on which the **free point `v` meets the point `l` on the knot**, which is the anchor.

See more: thurston-integral-expressions-vassiliev p.26; poirier-configuration-space-integral p.12 -/
def KnotFace.legVertex (v : Fin t) (l : Fin s) : KnotFace t s where
  colliding := {Sum.inr l, Sum.inl v}
  nontrivial := ⟨Sum.inr l, by simp, Sum.inl v, by simp, by simp⟩
  anchor := Sum.inr l
  anchor_mem := Finset.mem_insert_self _ _
  isRight_anchor := fun _ _ => rfl

end Published3

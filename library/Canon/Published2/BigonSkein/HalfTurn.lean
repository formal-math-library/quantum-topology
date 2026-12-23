/-
The involution of the stated skein algebra of the bigon induced by the half turn.
-/
import Canon.Published2.StatedSkein.Functoriality

/-!
# The half turn of the bigon

The rotation of the bigon by half a turn exchanges its two edges.  It is a diffeomorphism that
preserves the orientation, so it induces an involution of the stated skein algebra of the bigon.

## Main definitions

* `Published2.BigonSkein.halfTurn R r`: this involution.
-/

noncomputable section

namespace Published2.BigonSkein

open Skein Skein.Bigon

/-- The half turn of the bigon is an embedding that keeps the two edges apart. -/
theorem isEdgeEmbedding_rotate :
    StatedSkein.IsEdgeEmbedding Bigon.orientation Bigon.orientation rotate := by
  have h := isMarkedEmbedding_rotate
  refine ⟨h.contMDiff, ?_, h.preserves, h.boundary, h.component⟩
  exact (Homeomorph.mk ⟨rotate, rotate, rotate_rotate, rotate_rotate⟩
    h.contMDiff.continuous h.contMDiff.continuous).isEmbedding

/-- **The half turn involution of the stated skein algebra of the bigon.**  It is the homomorphism
of algebras induced by the rotation of the bigon by half a turn about its centre: the class of a
stated tangle goes to the class of the tangle turned around, each end keeping its state.

See more: costantino-le-stated-skein p.20
Convention: the bigon is the strip `[0, 1] × ℝ`, and the rotation is `(x, y) ↦ (1 - x, -y)`; `r` is the source's `q^(1/2)`; `R` is any commutative ring. -/
def halfTurn (R : Type*) [CommRing R] (r : Rˣ) :
    Skein.StatedSkein Bigon.orientation R r →ₐ[R] Skein.StatedSkein Bigon.orientation R r :=
  StatedSkein.map isEdgeEmbedding_rotate R r

end Published2.BigonSkein

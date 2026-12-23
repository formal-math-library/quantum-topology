import Canon.Lemmas.Braid.Basic

/-!
# Turning a braid about a vertical axis

A braid that hangs down in space can be turned by half a turn about the vertical axis through the
middle of its strands.  The turned braid is again a braid, and turning is an automorphism of the
braid group.

## Main definition

* `Published2.Braid.rotation n`: the rotation of the braids on `n` strands.
-/

namespace Published2.Braid

open _root_.Braid

/-- Rotation of braids about the vertical axis: the homomorphism from the braid group on `n`
strands to itself that sends the generator `σ i` to `σ (n - 2 - i)`, for `i = 0, …, n - 2`.

The half turn about the vertical axis through the middle of the strands exchanges left and right
and exchanges front and back, so a crossing keeps its sign and its height and moves to the place
opposite.

See more: elias-hogancamp-torus-link-homology p.14
Convention: generators are numbered from 0: `σ i` is the source's `σ_{i+1}`, and `i.rev` is `n - 2 - i`. -/
def rotation (n : ℕ) : BraidGroup n →* BraidGroup n :=
  BraidGroup.lift (fun i => BraidGroup.σ i.rev)
    (fun _ _ _ => BraidGroup.σ_comm' (by rw [Fin.val_rev, Fin.val_rev]; omega))
    (fun _ _ _ => (BraidGroup.σ_braid (by rw [Fin.val_rev, Fin.val_rev]; omega)).symm)

end Published2.Braid

/-
The mirror automorphism of the braid group.
-/
import Canon.Lemmas.Braid.Basic

/-!
# The mirror image of a braid

Changing every crossing of a braid diagram gives the diagram of another braid, its mirror image.
Crossings of a product lie one above the other, so that this is an automorphism of the braid group,
and it is given by its values on the Artin generators.

## Main definition

* `Published3.Braid.mirror n`: the automorphism of the braid group on `n` strands that inverts
  every generator.
-/

namespace Published3.Braid

open _root_.Braid _root_.Braid.BraidGroup

/-- The inverses of the Artin generators satisfy the relations of the generators. -/
private def invertGenerators (n : ℕ) : BraidGroup n →* BraidGroup n :=
  BraidGroup.lift (fun i => (σ i)⁻¹)
    (fun i j h => by simp only [← mul_inv_rev, σ_comm h])
    (fun i j h => by simp only [← mul_inv_rev, ← mul_assoc, σ_braid h])

private theorem invertGenerators_comp (n : ℕ) :
    (invertGenerators n).comp (invertGenerators n) = MonoidHom.id _ :=
  hom_ext fun i => by simp [invertGenerators]

/-- The *mirror image* of braids: the automorphism of the braid group on `n` strands that sends
every Artin generator `σ i` to its inverse.

See more: ng-knot-braid-invariants p.23 -/
def mirror (n : ℕ) : BraidGroup n ≃* BraidGroup n :=
  (invertGenerators n).toMulEquiv (invertGenerators n) (invertGenerators_comp n)
    (invertGenerators_comp n)

/-- The mirror image of a generator is its inverse. -/
@[simp]
theorem mirror_σ {n : ℕ} (i : Fin (n - 1)) : mirror n (σ i) = (σ i)⁻¹ :=
  (lift_σ _ _ _ i : invertGenerators n (σ i) = (σ i)⁻¹)

end Published3.Braid

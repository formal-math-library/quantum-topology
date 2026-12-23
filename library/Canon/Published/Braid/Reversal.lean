import Canon.Lemmas.Braid.Positive
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Reversal of braids

Artin's relations read the same from right to left. So there is an anti-automorphism of the braid
group `B_n`, and one of the positive braid monoid `B_n⁺`, that fixes every Artin generator. It
writes a word backwards, without changing its letters. As a picture, it turns a braid half around
a horizontal axis.

## Main definitions

* `Published.Braid.reversal n`: the reversal of the braid group on `n` strands.
* `Published.Braid.positiveReversal n`: the reversal of the positive braid monoid on `n` strands.

Both are given as isomorphisms to the opposite monoid.
-/

namespace Published.Braid

open _root_.Braid MulOpposite

/-- The square of an anti-endomorphism of a monoid, as an endomorphism. -/
def antiSquare {M : Type*} [Monoid M] (f : M →* Mᵐᵒᵖ) : M →* M where
  toFun x := unop (f (unop (f x)))
  map_one' := by simp
  map_mul' x y := by simp

/-- The isomorphism from a monoid to its opposite that is given by an anti-endomorphism with
trivial square. -/
def ofAntiInvolution {M : Type*} [Monoid M] (f : M →* Mᵐᵒᵖ) (hf : antiSquare f = MonoidHom.id M) :
    M ≃* Mᵐᵒᵖ where
  toFun := f
  invFun y := unop (f (unop y))
  left_inv := DFunLike.congr_fun hf
  right_inv y := unop_injective (DFunLike.congr_fun hf (unop y))
  map_mul' := map_mul f

@[simp]
theorem ofAntiInvolution_apply {M : Type*} [Monoid M] (f : M →* Mᵐᵒᵖ)
    (hf : antiSquare f = MonoidHom.id M) (x : M) : ofAntiInvolution f hf x = f x :=
  rfl

/-- The *reversal* `ω` of the braid group on `n` strands: the anti-automorphism that fixes every
Artin generator, so that `ω (σ i) = σ i` and `ω (a * b) = ω b * ω a`.

See more: elias-hogancamp-torus-link-homology p.14
Convention: the anti-automorphism is given as an isomorphism to the opposite group. -/
def reversal (n : ℕ) : BraidGroup n ≃* (BraidGroup n)ᵐᵒᵖ :=
  ofAntiInvolution
    (BraidGroup.lift (fun i => op (BraidGroup.σ i))
      (fun _ _ h => congrArg op (BraidGroup.σ_comm h).symm)
      (fun _ _ h => by simpa only [← op_mul, mul_assoc] using congrArg op (BraidGroup.σ_braid h)))
    (BraidGroup.hom_ext fun i => by simp [antiSquare])

/-- The *reversal* of the positive braid monoid on `n` strands: the anti-automorphism that fixes
every generator, so that the class of a positive word goes to the class of the same word written
backwards.

See more: standard textbooks
Convention: the anti-automorphism is given as an isomorphism to the opposite monoid. -/
def positiveReversal (n : ℕ) : PositiveBraidMonoid n ≃* (PositiveBraidMonoid n)ᵐᵒᵖ :=
  ofAntiInvolution
    (PositiveBraidMonoid.lift (fun i => op (PositiveBraidMonoid.σ i))
      (fun _ _ h => congrArg op (PositiveBraidMonoid.σ_comm h).symm)
      (fun _ _ h => by
        simpa only [← op_mul, mul_assoc] using congrArg op (PositiveBraidMonoid.σ_braid h)))
    (PositiveBraidMonoid.hom_ext fun i => by simp [antiSquare])

end Published.Braid

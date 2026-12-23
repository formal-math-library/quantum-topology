/-
Twisted centralisers.
-/
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Twisted centralisers

An endomorphism `σ` of a group `G` twists the conjugation: an element `x` sends `δ` to `x δ σ(x)⁻¹`.
The elements that fix `δ` form a subgroup, the twisted centraliser of `δ`.

## Main definition

* `Published3.twistedCentralizer σ δ`: the twisted centraliser of `δ`.
-/

namespace Published3

/-- The **twisted centraliser** of the element `δ` of the group `G`, for an endomorphism `σ` of `G`:
the subgroup of the elements `x` with `x⁻¹ δ σ(x) = δ`.  It is the stabiliser of `δ` under twisted
conjugation, where `x` sends `δ` to `x δ σ(x)⁻¹`.

See more: clay-harmonic-analysis-trace-formula p.384
See more: kottwitz-1992-jams p.60
Convention: in the sources `G` is the group of points of an algebraic group over a field, and `σ` comes from the Frobenius automorphism of the field; here `G` is any group and `σ` any endomorphism. -/
def twistedCentralizer {G : Type*} [Group G] (σ : G →* G) (δ : G) : Subgroup G where
  carrier := {x | x⁻¹ * δ * σ x = δ}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at *
    rw [map_mul, mul_inv_rev]
    calc y⁻¹ * x⁻¹ * δ * (σ x * σ y) = y⁻¹ * (x⁻¹ * δ * σ x) * σ y := by simp only [mul_assoc]
      _ = δ := by rw [hx, hy]
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq] at *
    nth_rw 1 [← hx]
    simp [mul_assoc]

end Published3

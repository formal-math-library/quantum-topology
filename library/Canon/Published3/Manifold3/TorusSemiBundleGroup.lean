/-
The fundamental groups of torus semi-bundles.
-/
import Canon.Published3.GroupTheory.NonorientableSurfaceGroup
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Torus semi-bundles

Two copies of the orientable interval bundle `N` over the Klein bottle, glued along their boundary
tori, form a torus semi-bundle.  The torus `∂N` has two distinguished slopes `φ₀` and `φ₁`, the
fibres of the two Seifert fibrations of `N`, and they decide which geometry the semi-bundle has.

## Main definitions

* `Published3.KleinBottleGroup.boundaryHom`: the homomorphism from `π₁(∂N)` to `π₁(N)`.
* `Published3.semiBundleGluing`, `Published3.TorusSemiBundleGroup`: the fundamental group of a torus
  semi-bundle.
* `Published3.IsSolGluing`: the gluings that match no distinguished slopes.
-/

namespace Published3

open Matrix

namespace KleinBottleGroup

/-- The generator `y` commutes with the square of the generator `x`. -/
theorem commute_generator : Commute (generator 1) (generator 0 ^ 2) := by
  have h : generator 1 * generator 0 * generator 1 = generator 0 :=
    mul_inv_eq_one.1 (PresentedGroup.one_of_mem (rels := {kleinBottleRelator}) rfl)
  rw [Commute, SemiconjBy, pow_two]
  nth_rw 2 [← h]
  simp only [← mul_assoc]
  rw [h]

/-- The homomorphism from the fundamental group `ℤ²` of the boundary torus of the orientable
interval bundle `N` over the Klein bottle to the fundamental group of `N`, which is that `⟨x, y⟩` of
the Klein bottle.  The basis of `ℤ²` consists of the two distinguished slopes: `φ₀` goes to `y`, the
regular fibre of the Seifert fibration of `N` over a Möbius band, and `φ₁` to `x²`, the regular
fibre of that over a disc with two cone points of order two.

See more: bgw-l-spaces-left p.8 -/
def boundaryHom : Multiplicative (Fin 2 → ℤ) →* KleinBottleGroup where
  toFun v := generator 1 ^ v.toAdd 0 * (generator 0 ^ 2) ^ v.toAdd 1
  map_one' := by simp
  map_mul' v w := by
    rw [toAdd_mul, Pi.add_apply, Pi.add_apply, zpow_add, zpow_add,
      (commute_generator.zpow_zpow _ _).symm.mul_mul_mul_comm]

end KleinBottleGroup

/-- The homomorphisms from the fundamental group `ℤ²` of the torus along which two copies of the
orientable interval bundle `N` over the Klein bottle are glued to the fundamental groups of the two
copies.  Every point `z` on the boundary of the second copy is glued to the point `f z` on that of
the first, so the homomorphism of the second copy is that of the boundary, and in the first copy it
is composed with `f`.  The homeomorphism `f` of the torus `∂N` is given by its matrix in the basis
of the distinguished slopes `φ₀` and `φ₁`.

See more: bgw-l-spaces-left p.8
See more: bgw-l-spaces-left p.9
Convention: the gluing runs from the boundary of the second copy to that of the first; the source leaves the direction open. -/
def semiBundleGluing (f : GL (Fin 2) ℤ) : Fin 2 → Multiplicative (Fin 2 → ℤ) →* KleinBottleGroup
  | 0 => KleinBottleGroup.boundaryHom.comp
      (AddMonoidHom.toMultiplicative (f.1.mulVecLin : (Fin 2 → ℤ) →+ (Fin 2 → ℤ)))
  | 1 => KleinBottleGroup.boundaryHom

/-- The **fundamental group of the torus semi-bundle** `W(f) = N ∪_f N` that arises from two copies
of the orientable interval bundle `N` over the Klein bottle when their boundary tori are glued by
`f`.  It is the amalgam of the fundamental groups of the two copies over that of the torus.

See more: bgw-l-spaces-left p.8
See more: bgw-l-spaces-left p.9
Convention: the gluing runs from the boundary of the second copy to that of the first; the source leaves the direction open. -/
def TorusSemiBundleGroup (f : GL (Fin 2) ℤ) : Type := Monoid.PushoutI (semiBundleGluing f)
deriving Group

/-- The gluing `f` of a torus semi-bundle is of **Sol type**: it identifies none of the
distinguished slopes `φ₀` and `φ₁` with one of them.

See more: bgw-l-spaces-left p.3 -/
def IsSolGluing (f : GL (Fin 2) ℤ) : Prop :=
  ∀ i j, f.1 *ᵥ Pi.single i 1 ≠ Pi.single j 1 ∧ f.1 *ᵥ Pi.single i 1 ≠ -Pi.single j 1

end Published3

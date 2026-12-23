/-
The distributions on an affine group, and the map from the enveloping algebra of its Lie algebra.
-/
import Canon.Lemmas.Hopf.AugmentationPower
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# Enveloping algebra and distributions

The linear forms on the functions on an affine group `G` form an algebra under convolution. The
distributions on `G` with support at the unit are a subalgebra of it. It contains the Lie algebra of
`G`, the tangent vectors at the unit, so it receives a map from the enveloping algebra.

## Main definitions

* `Published3.distributionAlgebra k H`: the distributions, for the algebra `H` of functions on `G`.
* `Published3.envelopingToDual k H`: the map from the enveloping algebra to them.
-/

noncomputable section

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3

variable (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The **algebra of distributions** `Dist(G)` of an affine group `G` with the algebra `H` of
functions: the linear forms on `H` that vanish on a power of the ideal of the unit. The product is
the convolution, `(f g) a = (f ⊗ g) (Δ a)`.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: standard notion (Westaway, Higher deformations of Lie algebra representations II, arXiv:1904.10860,
Section 3) -/
def distributionAlgebra : Subalgebra k (Hopf.Dual k H) where
  carrier := {f | ∃ n : ℕ, ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ n, f a = 0}
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, Hopf.Dual.mul_apply_eq_zero_of_mem_pow hm hn⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, fun a ha =>
    (congrArg₂ (· + ·) (hm a (Ideal.pow_le_pow_right (Nat.le_add_right m n) ha))
      (hn a (Ideal.pow_le_pow_right (Nat.le_add_left n m) ha))).trans (add_zero 0)⟩
  algebraMap_mem' := fun c => ⟨1, fun a ha => by
    have ha : Coalgebra.counit (R := k) a = 0 := by rwa [pow_one] at ha
    exact (congrArg (algebraMap k k c * ·) ha).trans (mul_zero _)⟩

/-- The **canonical map from the enveloping algebra to the distributions** of an affine group `G`
with the algebra `H` of functions: the homomorphism of algebras `U(Lie G) → Dist(G)` that is the
inclusion on the Lie algebra of `G`. The Lie algebra consists of the tangent vectors at the unit,
and these are linear forms on `H` that vanish on the square of the ideal of the unit.

See more: standard notion (Ciappara, Williamson, Lectures on the geometry and modular representation theory of
algebraic groups, arXiv:2004.14791, Section 9) -/
def envelopingToDual :
    UniversalEnvelopingAlgebra k (PointDerivation k H) →ₐ[k] distributionAlgebra k H :=
  UniversalEnvelopingAlgebra.lift k
    { toFun ξ := ⟨(Hopf.Dual.linearEquiv k H).symm (PointDerivation.toForm k H ξ),
        2, fun _ => ξ.toForm_eq_zero_of_mem_sq⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }

end Published3

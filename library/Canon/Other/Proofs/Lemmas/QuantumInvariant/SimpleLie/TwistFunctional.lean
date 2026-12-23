import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Functionals of weight functions

A function of weights in the Cartan Laurent ring of the root lattice is an element of the group
ring `R[Y]`, with value `∑ c_y q ^ (x | y)` at the weight `x`; for a central element this is its
scalar on the Weyl module of highest weight `x - ρ`. The twist forms become the Gauss functional
`e^y ↦ q ^ (-ε (y | y) / 2)` after the square of the Weyl denominator, and the quantum traces of
Kirby colours become combinations of values at weights. The value at a weight kills the products
`∏_{j < M} (q_i ^ j e^α_i - 1)` of the simple roots, `q_i = q ^ d_i`, once `M` reaches the order
of `q`.

## Main definitions

* `Canon.CartanDatum.weightValue`: the value at a weight.
* `Canon.CartanDatum.gaussValue`: the Gauss functional.
* `Canon.CartanDatum.denominatorSquare`, `Canon.CartanDatum.twistDenominator`.
* `Canon.CartanDatum.rootPochhammerIdeal`: the ideal of the products over the simple roots.

## Main statements

* `Canon.CartanDatum.weightValue_eq_zero_of_mem_rootPochhammerIdeal`
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {R : Type*} [CommRing R] (q : Rˣ)

/-- Half the squared length of an element of the root lattice, an integer. -/
def halfNorm (y : I →₀ ℤ) : ℤ := D.form y y / 2

/-- The value at a weight `x`: `e^y ↦ q ^ (x | y)`. -/
def weightValue (x : I → ℤ) : AddMonoidAlgebra R (I →₀ ℤ) →ₐ[R] R :=
  AddMonoidAlgebra.lift R R (I →₀ ℤ) ((Units.coeHom R).comp
    ((zpowersHom Rˣ q).comp (D.weightPairing x).toAddMonoidHom.toMultiplicative))

/-- The Gauss functional `e^y ↦ q ^ (-ε (y | y) / 2)`. -/
def gaussValue (ε : ℤˣ) : AddMonoidAlgebra R (I →₀ ℤ) →ₗ[R] R :=
  Finsupp.linearCombination R (fun y ↦ ((q ^ (-(ε : ℤ) * D.halfNorm y) : Rˣ) : R)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The square `∏ (e^β - 2 + e^(-β))` of the Weyl denominator, over the positive roots. -/
def denominatorSquare : AddMonoidAlgebra R (I →₀ ℤ) :=
  ∏ᶠ β ∈ D.positiveRoots, (single β 1 - 2 + single (-β) 1)

/-- The number `∏ (q ^ (-ε (ρ | β)) - 1)`, over the positive roots. -/
def twistDenominator (ε : ℤˣ) : R :=
  ∏ᶠ β ∈ D.positiveRoots, (((q ^ (-(ε : ℤ) * D.weightPairing D.weylVector β) : Rˣ) : R) - 1)

/-- The product `∏_{j < M} (q ^ j e^β - 1)`. -/
def rootPochhammer (β : I →₀ ℤ) (M : ℕ) : AddMonoidAlgebra R (I →₀ ℤ) :=
  ∏ j ∈ Finset.range M, (single β ((q : R) ^ j) - 1)

/-- The ideal of the products of length `M` over the simple roots, each in steps of its `q_i`.
The weights pair with the simple root `α_i` in multiples of `d_i`, so the steps are those in which
the completed Cartan part of the integral core grows. -/
def rootPochhammerIdeal (M : ℕ) : Ideal (AddMonoidAlgebra R (I →₀ ℤ)) :=
  Ideal.span (Set.range fun i ↦ rootPochhammer (q ^ D.d i) (Finsupp.single i 1) M)

variable {D q}

@[simp] lemma weightValue_single (x : I → ℤ) (y : I →₀ ℤ) (c : R) :
    D.weightValue q x (single y c) = c * ((q ^ D.weightPairing x y : Rˣ) : R) := by
  simp [weightValue, zpowersHom_apply]

@[simp] lemma gaussValue_single (ε : ℤˣ) (y : I →₀ ℤ) (c : R) :
    D.gaussValue q ε (single y c) = c * ((q ^ (-(ε : ℤ) * D.halfNorm y) : Rˣ) : R) := by
  simp [gaussValue, AddMonoidAlgebra.coeffLinearEquiv]

/-- The squared length is twice the half norm. -/
lemma two_mul_halfNorm (y : I →₀ ℤ) : 2 * D.halfNorm y = D.form y y := by
  refine Int.mul_ediv_cancel' ?_
  simpa using D.two_mul_dvd_form_self 1 y fun k ↦ one_dvd _

/-- The value of a product in steps of `q_i` at a weight. -/
lemma weightValue_rootPochhammer (x : I → ℤ) (i : I) (M : ℕ) :
    D.weightValue q x (rootPochhammer (q ^ D.d i) (Finsupp.single i 1) M) =
      ∏ j ∈ Finset.range M, ((((q ^ D.d i) ^ ((j : ℤ) + x i) : Rˣ) : R) - 1) := by
  simp only [rootPochhammer, map_prod, map_sub, map_one, weightValue_single]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [D.weightPairing_single, one_mul, zpow_mul, zpow_natCast, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast (q ^ D.d i) j, ← Units.val_mul, ← zpow_add]

/-- At a parameter of finite order the value at a weight kills the products that reach the
order. -/
theorem weightValue_eq_zero_of_mem_rootPochhammerIdeal {r M : ℕ} (hr : 0 < r) (hq : q ^ r = 1)
    (hM : r ≤ M) (x : I → ℤ) {f : AddMonoidAlgebra R (I →₀ ℤ)}
    (hf : f ∈ D.rootPochhammerIdeal q M) : D.weightValue q x f = 0 := by
  suffices D.rootPochhammerIdeal q M ≤ RingHom.ker (D.weightValue q x).toRingHom from this hf
  rw [rootPochhammerIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    weightValue_rootPochhammer]
  have hr' : (0 : ℤ) < r := Int.natCast_pos.2 hr
  have h0 := Int.emod_nonneg (-x i) hr'.ne'
  have h1 := Int.emod_lt_of_pos (-x i) hr'
  refine Finset.prod_eq_zero (i := (-x i % r).toNat)
    (Finset.mem_range.2 (by omega)) (sub_eq_zero.2 ?_)
  rw [Int.toNat_of_nonneg h0]
  have e : -x i % r + x i = (r : ℤ) * (-(-x i / r)) := by
    linear_combination Int.emod_add_mul_ediv (-x i) r
  rw [e, zpow_mul, zpow_natCast, ← pow_mul, mul_comm (D.d i) r, pow_mul, hq, one_pow, one_zpow,
    Units.val_one]

end Canon.CartanDatum

end

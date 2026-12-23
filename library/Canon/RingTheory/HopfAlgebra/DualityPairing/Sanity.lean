/-
Tests for Hopf pairings.
-/
import Canon.Lemmas.Hopf.SweedlerPairing
import Canon.RingTheory.HopfAlgebra.DualityPairing
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for Hopf pairings

* Examples: `ε ⊗ ε` for any two Hopf algebras; Sweedler's algebra paired with itself without
  kernel, with its values; bimultiplicative maps on a commutative group.
* Non-example: the zero form.
* Values: a group-like element acts as an algebra map; on group algebras inverses move across.
-/

namespace HopfPairingSanity

noncomputable section

open TensorProduct Coalgebra HopfAlgebra MonoidAlgebra

universe u v w

section General

variable {k : Type u} [CommRing k] {U : Type v} [Ring U] [HopfAlgebra k U] {H : Type w} [Ring H]
  [HopfAlgebra k H]

/-- The convolution square of the counit is the counit. -/
theorem mul'_map_counit_comul {A : Type v} [Ring A] [HopfAlgebra k A] (c d : k) (a : A) :
    LinearMap.mul' k k (map (c • counit (R := k) (A := A)) (d • counit (R := k) (A := A))
      (comul (R := k) a)) = c * (d * counit a) := by
  have key : ∀ (f g : A →ₗ[k] k) (z : A ⊗[k] A),
      LinearMap.mul' k k (map f g z) = f (TensorProduct.rid k A (g.lTensor A z)) := by
    intro f g z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp [mul_comm]
  simp [map_smul_left, map_smul_right, key, lTensor_counit_comul, mul_left_comm]

/-- Example. The product of the counits is a Hopf pairing. -/
theorem isHopfPairing_counit :
    IsHopfPairing ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := U))
      (counit (R := k) (A := H))) where
  mul_left x y a := by
    have hx : ∀ z : U, ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := U))
        (counit (R := k) (A := H))) z = counit (R := k) z • counit (R := k) (A := H) := fun z =>
      LinearMap.ext fun b => (rfl : counit (R := k) z * counit b = counit (R := k) z • counit b)
    rw [hx, hx x, hx y, mul'_map_counit_comul]
    simp [mul_assoc]
  mul_right x a b := by
    have hx : ∀ z : H, ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := U))
        (counit (R := k) (A := H))).flip z = counit (R := k) z • counit (R := k) (A := U) :=
        fun z =>
      LinearMap.ext fun b => mul_comm (counit (R := k) b) (counit z)
    rw [hx, hx, mul'_map_counit_comul]
    change counit (R := k) x * counit (a * b) = _
    rw [Bialgebra.counit_mul]
    ring
  one_left a := by simp
  one_right x := by simp
  antipode_left x a := by simp

/-- Non-example. The zero form is no Hopf pairing over a nontrivial ring. -/
theorem not_isHopfPairing_zero [Nontrivial k] :
    ¬ IsHopfPairing (0 : U →ₗ[k] H →ₗ[k] k) := fun h => by
  simpa using h.one_left (1 : H)

/-- Value. A group-like element of the second algebra gives an algebra map on the first. -/
theorem apply_mul_of_isGroupLikeElem {P : U →ₗ[k] H →ₗ[k] k} (h : IsHopfPairing P) {g : H}
    (hg : IsGroupLikeElem k g) (x y : U) : P (x * y) g = P x g * P y g ∧ P 1 g = 1 := by
  rw [h.mul_left, h.one_left, hg.comul_eq_tmul_self]
  exact ⟨by simp, hg.counit_eq_one⟩

/-- Value. A group-like element of the first algebra gives an algebra map on the second. -/
theorem apply_mul_right_of_isGroupLikeElem {P : U →ₗ[k] H →ₗ[k] k} (h : IsHopfPairing P) {g : U}
    (hg : IsGroupLikeElem k g) (a b : H) : P g (a * b) = P g a * P g b ∧ P g 1 = 1 := by
  rw [h.mul_right, h.one_right, hg.comul_eq_tmul_self]
  exact ⟨by simp, hg.counit_eq_one⟩

end General

section Sweedler

/-- Example. Sweedler's algebra is paired with itself, with no kernel on either side over a
field of characteristic other than two. -/
theorem isHopfPairing_sweedler {R : Type u} [CommRing R] :
    IsHopfPairing (Hopf.Sweedler.selfPairing R) where
  mul_left := Hopf.Sweedler.selfPairing_mul_left
  mul_right := Hopf.Sweedler.selfPairing_mul_right
  one_left a := by simp
  one_right x := by simp
  antipode_left := Hopf.Sweedler.selfPairing_antipode

/-- Value. The product `g x` has the value `1` at `x` and `-1` at `g x`. -/
theorem selfPairing_values {R : Type u} [CommRing R] :
    Hopf.Sweedler.selfPairing R (Hopf.Sweedler.g * Hopf.Sweedler.x) Hopf.Sweedler.x = 1 ∧
      Hopf.Sweedler.selfPairing R (Hopf.Sweedler.g * Hopf.Sweedler.x) Hopf.Sweedler.gx = -1 := by
  simp

/-- Property. Over a field in which `2 ≠ 0` that pairing has no kernel. -/
theorem selfPairing_eq_zero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (a : Hopf.Sweedler K)
    (h : ∀ b, Hopf.Sweedler.selfPairing K a b = 0) : a = 0 := by
  have e1 := h 1
  have eg := h Hopf.Sweedler.g
  have ex := h Hopf.Sweedler.x
  have egx := h Hopf.Sweedler.gx
  simp at e1 eg ex egx
  refine Hopf.Sweedler.ext ?_ ?_ ?_ ?_
  · exact (mul_eq_zero.1 (show (2 : K) * a.coeffOne = 0 by linear_combination e1 + eg)).resolve_left
      h2
  · exact (mul_eq_zero.1 (show (2 : K) * a.coeffG = 0 by linear_combination e1 - eg)).resolve_left
      h2
  · exact (mul_eq_zero.1 (show (2 : K) * a.coeffX = 0 by linear_combination ex + egx)).resolve_left
      h2
  · exact (mul_eq_zero.1
      (show (2 : K) * a.coeffGX = 0 by linear_combination ex - egx)).resolve_left h2

end Sweedler

section GroupAlgebra

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]

/-- Value. Between group algebras a pairing is multiplicative on group elements and moves
inverses across. -/
theorem apply_single {P : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k}
    (h : IsHopfPairing P) (a b c : G) :
    P (single (a * b) 1) (single c 1) =
        P (single a 1) (single c 1) * P (single b 1) (single c 1) ∧
      P (single a⁻¹ 1) (single c 1) = P (single a 1) (single c⁻¹ 1) := by
  constructor
  · simpa [single_mul_single] using h.mul_left (single a 1) (single b 1) (single c 1)
  · simpa using h.antipode_left (single a 1) (single c 1)

end GroupAlgebra

end

end HopfPairingSanity

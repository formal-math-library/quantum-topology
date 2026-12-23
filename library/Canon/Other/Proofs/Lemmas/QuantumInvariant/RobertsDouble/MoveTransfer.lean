import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarShapes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Transfer

/-!
# The move identities at every root

An automorphism of `ℂ` takes a parameter whose square is a primitive `r`-th root of unity to any
other one up to sign, and the change of sign multiplies both sides of each move identity by the
same sign.

## Main result

* `Canon.RobertsDouble.hasMoveIdentities_of_root`
-/

noncomputable section

open Finset

namespace Canon.RobertsDouble

variable {r : ℕ} {q : ℂˣ}

/-- The sign exponent of a triangle under `q ↦ -q`: half the sum of its colours. -/
private def triangleExponent (a b c : Colour r) : ℕ := a.1 / 2 + b.1 / 2 + c.1 / 2

/-- The sign exponent of a tetrahedron under `q ↦ -q`. -/
private def tetrahedronExponent (a b c d e f : Colour r) : ℕ :=
  a.1 / 2 + b.1 / 2 + c.1 / 2 + d.1 / 2 + e.1 / 2 + f.1 / 2 +
    (colourPairSum (a.1 / 2) (b.1 / 2) (c.1 / 2) + colourPairSum (a.1 / 2) (e.1 / 2) (f.1 / 2) +
      colourPairSum (b.1 / 2) (d.1 / 2) (f.1 / 2) + colourPairSum (c.1 / 2) (d.1 / 2) (e.1 / 2))

private theorem even_colour (a : Colour r) : 2 ∣ a.1 := even_iff_two_dvd.1 (mem_filter.1 a.2).2

private theorem colorWeight_neg_unit (q : ℂˣ) (a : Colour r) :
    colorWeight (-q) a.1 = colorWeight q a.1 := by
  rw [colorWeight, colorWeight, qInt_neg_unit, Nat.add_sub_cancel,
    (even_iff_two_dvd.2 (even_colour a)).neg_one_pow, one_mul]

open Classical in
private theorem triangleInv_neg_unit (q : ℂˣ) (a b c : Colour r) :
    triangleInv r (-q) a.1 b.1 c.1 =
      (-1) ^ triangleExponent a b c * triangleInv r q a.1 b.1 c.1 := by
  unfold triangleInv
  split_ifs with h
  swap
  · rw [mul_zero]
  obtain ⟨x, hx⟩ := even_colour a
  obtain ⟨y, hy⟩ := even_colour b
  obtain ⟨z, hz⟩ := even_colour c
  simp only [IsAdmissibleTriple] at h
  have key := thetaCoefficient_neg_unit q (y + z - x) (x + z - y) (x + y - z)
  rw [show x + z - y + (x + y - z) = a.1 by omega, show y + z - x + (x + y - z) = b.1 by omega,
    show y + z - x + (x + z - y) = c.1 by omega,
    show c.1 + (x + y - z) = triangleExponent a b c by
      unfold triangleExponent; omega] at key
  rw [key, mul_inv, ← inv_pow, inv_neg_one]

open Classical in
private theorem tetrahedronTerm_neg_unit (q : ℂˣ) (a b c d e f : Colour r) :
    tetrahedronTerm r (-q) a.1 b.1 c.1 d.1 e.1 f.1 =
      (-1) ^ tetrahedronExponent a b c d e f *
        tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1 := by
  unfold tetrahedronTerm
  split_ifs with h
  swap
  · rw [mul_zero]
  obtain ⟨u, hu⟩ := even_colour a
  obtain ⟨v, hv⟩ := even_colour b
  obtain ⟨w, hw⟩ := even_colour c
  obtain ⟨x, hx⟩ := even_colour d
  obtain ⟨y, hy⟩ := even_colour e
  obtain ⟨z, hz⟩ := even_colour f
  simp only [IsAdmissibleSextuple, IsAdmissibleTriple, hu, hv, hw, hx, hy, hz] at h
  simp only [tetrahedronExponent, hu, hv, hw, hx, hy, hz, Nat.mul_div_cancel_left _ two_pos]
  exact tetrahedralCoefficient_neg_unit q (by omega) (by omega) (by omega) (by omega)

/-- Two powers of `-1` with exponents of even sum agree. -/
private theorem neg_one_pow_eq {A B : ℕ} (h : (A + B) % 2 = 0) : (-1 : ℂ) ^ A = (-1) ^ B :=
  neg_one_pow_congr (Nat.even_add.1 (Nat.even_iff.2 h))

/-- The move identities do not see the sign of the parameter. -/
theorem HasMoveIdentities.neg_unit {K : ℂ} (H : HasMoveIdentities r q K) :
    HasMoveIdentities r (-q) K where
  h_rotate a b c := by
    rw [triangleInv_neg_unit, triangleInv_neg_unit, H.h_rotate a b c,
      neg_one_pow_eq (A := triangleExponent a b c) (B := triangleExponent b c a)
        (by simp only [triangleExponent]; omega)]
  h_swap a b c := by
    rw [triangleInv_neg_unit, triangleInv_neg_unit, H.h_swap a b c,
      neg_one_pow_eq (A := triangleExponent a b c) (B := triangleExponent b a c)
        (by simp only [triangleExponent]; omega)]
  t_swap01 a b c d e f := by
    rw [tetrahedronTerm_neg_unit, tetrahedronTerm_neg_unit, H.t_swap01 a b c d e f,
      neg_one_pow_eq (A := tetrahedronExponent a b c d e f) (B := tetrahedronExponent a c b d f e)
        (by simp only [tetrahedronExponent, colourPairSum]; ring_nf; omega)]
  t_swap12 a b c d e f := by
    rw [tetrahedronTerm_neg_unit, tetrahedronTerm_neg_unit, H.t_swap12 a b c d e f,
      neg_one_pow_eq (A := tetrahedronExponent a b c d e f) (B := tetrahedronExponent b a c e d f)
        (by simp only [tetrahedronExponent, colourPairSum]; ring_nf; omega)]
  t_swap23 a b c d e f := by
    rw [tetrahedronTerm_neg_unit, tetrahedronTerm_neg_unit, H.t_swap23 a b c d e f,
      neg_one_pow_eq (A := tetrahedronExponent a b c d e f) (B := tetrahedronExponent a f e d c b)
        (by simp only [tetrahedronExponent, colourPairSum]; ring_nf; omega)]
  pentagon e01 e02 e03 e04 e12 e13 e14 e23 e24 := by
    set S : ℕ := tetrahedronExponent e01 e02 e12 e23 e13 e03 +
      tetrahedronExponent e01 e02 e12 e24 e14 e04 + triangleExponent e01 e02 e12 with hS
    simp only [colorWeight_neg_unit, triangleInv_neg_unit, tetrahedronTerm_neg_unit]
    refine Eq.trans (sum_congr rfl fun x _ => ?_)
      (((mul_sum _ _ ((-1 : ℂ) ^ S)).symm.trans
        (congrArg ((-1 : ℂ) ^ S * ·) (H.pentagon e01 e02 e03 e04 e12 e13 e14 e23 e24))).trans ?_)
    · rw [neg_one_pow_eq (A := S) (B := tetrahedronExponent e01 e03 e13 x e14 e04 +
          tetrahedronExponent e02 e03 e23 x e24 e04 + tetrahedronExponent e12 e13 e23 x e24 e14 +
          (triangleExponent e03 e04 x + triangleExponent e13 e14 x + triangleExponent e23 e24 x))
          (by simp only [S, tetrahedronExponent, triangleExponent, colourPairSum]; ring_nf; omega)]
      simp only [pow_add]
      ring
    · simp only [S, pow_add]
      ring
  tetrahedronVertex e01 e02 e03 e12 e13 e23 := by
    set S : ℕ := tetrahedronExponent e01 e02 e12 e23 e13 e03
    simp only [colorWeight_neg_unit, triangleInv_neg_unit, tetrahedronTerm_neg_unit]
    rw [mul_left_comm, ← H.tetrahedronVertex e01 e02 e03 e12 e13 e23]
    simp only [mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
      sum_congr rfl fun s _ => ?_
    rw [neg_one_pow_eq (A := S) (B := tetrahedronExponent e01 e02 e12 v u p +
        tetrahedronExponent e01 e03 e13 s u p + tetrahedronExponent e02 e03 e23 s v p +
        tetrahedronExponent e12 e13 e23 s v u +
        (triangleExponent e01 p u + triangleExponent e02 p v + triangleExponent e03 p s +
          triangleExponent e12 u v + triangleExponent e13 u s + triangleExponent e23 v s))
        (by simp only [S, tetrahedronExponent, triangleExponent, colourPairSum]; ring_nf; omega)]
    simp only [pow_add]
    ring

open Classical in
/-- The move identities are carried by an automorphism of `ℂ`. -/
theorem HasMoveIdentities.map {K : ℂ} (H : HasMoveIdentities r q K) (σ : ℂ →+* ℂ) :
    HasMoveIdentities r (Units.map (σ : ℂ →* ℂ) q) (σ K) := by
  have hw : ∀ a, σ (colorWeight q a) = colorWeight (Units.map (σ : ℂ →* ℂ) q) a :=
    map_colorWeight σ q
  have hh : ∀ a b c, σ (triangleInv r q a b c) =
      triangleInv r (Units.map (σ : ℂ →* ℂ) q) a b c := fun a b c => by
    simp [triangleInv, apply_ite σ, map_thetaCoefficient]
  have ht : ∀ a b c d e f, σ (tetrahedronTerm r q a b c d e f) =
      tetrahedronTerm r (Units.map (σ : ℂ →* ℂ) q) a b c d e f := fun a b c d e f => by
    simp [tetrahedronTerm, apply_ite σ, map_tetrahedralCoefficient]
  constructor
  · exact fun a b c => by simpa [hh] using congrArg σ (H.h_rotate a b c)
  · exact fun a b c => by simpa [hh] using congrArg σ (H.h_swap a b c)
  · exact fun a b c d e f => by simpa [ht] using congrArg σ (H.t_swap01 a b c d e f)
  · exact fun a b c d e f => by simpa [ht] using congrArg σ (H.t_swap12 a b c d e f)
  · exact fun a b c d e f => by simpa [ht] using congrArg σ (H.t_swap23 a b c d e f)
  · exact fun a b c d e f g h i => by
      simpa [hh, ht, hw, map_sum] using congrArg σ (H.pentagon a b c d e f g h i)
  · exact fun a b c d e f => by
      simpa [hh, ht, hw, map_sum] using congrArg σ (H.tetrahedronVertex a b c d e f)

/-- The move identities with the factor `η'⁻²` of a new vertex, at one parameter whose square is
a primitive `r`-th root of unity, hold at every such parameter. -/
theorem hasMoveIdentities_of_root (hr : 0 < r) {q₀ q : ℂˣ}
    (hq₀ : IsPrimitiveRoot ((q₀ : ℂ) ^ 2) r) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r)
    (H : HasMoveIdentities r q₀ (so3TuraevViroEta r q₀ ^ 2)⁻¹) :
    HasMoveIdentities r q (so3TuraevViroEta r q ^ 2)⁻¹ := by
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_apply_eq_of_isPrimitiveRoot hr hq₀ hq
  set q₁ : ℂˣ := Units.map ((σ : ℂ →+* ℂ) : ℂ →* ℂ) q₀
  have h₁ : (q₁ : ℂ) ^ 2 = (q : ℂ) ^ 2 := by
    rw [← hσ, map_pow]
    rfl
  have hK : (σ : ℂ →+* ℂ) (so3TuraevViroEta r q₀ ^ 2)⁻¹ = (so3TuraevViroEta r q₁ ^ 2)⁻¹ := by
    rw [map_inv₀, so3TuraevViroEta_sq_eq, so3TuraevViroEta_sq_eq]
    simp [q₁]
  have H₁ : HasMoveIdentities r q₁ (so3TuraevViroEta r q₁ ^ 2)⁻¹ := hK ▸ H.map σ
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h₁ with h | h
  · rwa [← show q₁ = q from Units.ext h]
  · have e : q = -q₁ := Units.ext (by simp [h])
    have hη : so3TuraevViroEta r q ^ 2 = so3TuraevViroEta r q₁ ^ 2 := by
      rw [so3TuraevViroEta_sq_eq, so3TuraevViroEta_sq_eq, e]
      simp
      ring
    rw [hη, e]
    exact H₁.neg_unit

end Canon.RobertsDouble

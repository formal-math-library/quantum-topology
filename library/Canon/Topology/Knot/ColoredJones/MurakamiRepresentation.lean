import Canon.Topology.Knot.ColoredJones.RootOfUnity

noncomputable section

namespace ColoredJones

open AkutsuDeguchiOhtsuki

/-- The action of `X` on `E = ℂ^N`: `X(e_i) = [i + 1] e_{i+1}` (and `X(e_{N-1}) = 0`); in
coordinates, `(Xv)_j = [j] v_{j-1}` for `j > 0` and `(Xv)_0 = 0`.
See more: murakami-murakami-colored-jones-volume, §2, unnumbered.
Catalogue: qt-con-murakami-murakami-representation-e. -/
def jonesRaising (N : ℕ) : Module.End ℂ (Fin N → ℂ) :=
  LinearMap.pi fun j => if h : 0 < (j : ℕ) then
    qBracket N ((j : ℕ) : ℂ) • LinearMap.proj ⟨(j : ℕ) - 1, by omega⟩ else 0

/-- The action of `Y` on `E = ℂ^N`: `Y(e_i) = [i] e_{i-1}` (and `Y(e_0) = 0`); in coordinates,
`(Yv)_j = [j + 1] v_{j+1}` for `j + 1 < N` and `(Yv)_{N-1} = 0`.
See more: murakami-murakami-colored-jones-volume, §2, unnumbered.
Catalogue: qt-con-murakami-murakami-representation-e. -/
def jonesLowering (N : ℕ) : Module.End ℂ (Fin N → ℂ) :=
  LinearMap.pi fun j => if h : (j : ℕ) + 1 < N then
    qBracket N (((j : ℕ) + 1 : ℕ) : ℂ) • LinearMap.proj ⟨(j : ℕ) + 1, h⟩ else 0

/-- The action of `K` on `E = ℂ^N`: `K(e_i) = s^{i-(N-1)/2} e_i`, `s = exp(π√-1/N)`, the power
taken at a complex exponent (`sPow`), a half-integer for even `N`.
See more: murakami-murakami-colored-jones-volume, §2, unnumbered.
Catalogue: qt-con-murakami-murakami-representation-e. -/
def jonesCartan (N : ℕ) : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
  LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfUnit
      (Units.mk0 (sPow N (((i : ℕ) : ℂ) - ((N : ℂ) - 1) / 2)) (Complex.exp_ne_zero _))

/-- Murakami–Murakami's `N`-dimensional representation `E` of `U_q(sl(2, ℂ))` at
`s = exp(π√-1/N)`, `N ≥ 2`: the algebra map from `QuantumSl2.UqAtRoot N` (generators
`k^{±1/2}, E, F`) sending `E ↦ X = jonesRaising`, `F ↦ Y = jonesLowering`, `k^{1/2} ↦ K =
jonesCartan`, `k^{-1/2} ↦ K⁻¹`. The relation `(s - s⁻¹)(XY - YX) = K² - K⁻²` uses `s^N = -1`.
See more: murakami-murakami-colored-jones-volume, §2, unnumbered.
Catalogue: qt-con-murakami-murakami-representation-e. -/
def jonesRepresentation (N : ℕ) (hN : 2 ≤ N) :
    QuantumSl2.UqAtRoot N →ₐ[ℂ] Module.End ℂ (Fin N → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun
    | .E => jonesRaising N
    | .F => jonesLowering N
    | .kHalf => (jonesCartan N).toLinearMap
    | .kHalfInv => (jonesCartan N).symm.toLinearMap, by
  have hadd (a b : ℂ) : sPow N (a + b) = sPow N a * sPow N b := by
    simp only [sPow, ← Complex.exp_add]; congr 1; ring
  have hneg (a : ℂ) : sPow N (-a) = (sPow N a)⁻¹ := by
    simp only [sPow, ← Complex.exp_neg]; congr 1; ring
  have hs0 (a : ℂ) : sPow N a ≠ 0 := Complex.exp_ne_zero _
  have hD : sPow N 1 - (sPow N 1)⁻¹ ≠ 0 := by
    intro h
    have h2 : sPow N 1 ^ 2 = 1 := by
      have := congrArg (· * sPow N 1) h
      simp only [sub_mul, inv_mul_cancel₀ (hs0 1), zero_mul, sub_eq_zero] at this
      rw [sq, this]
    rw [sPow, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h2
    obtain ⟨n, hn⟩ := h2
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have key : (1 : ℂ) = n * N := by
      have : ((2 : ℕ) : ℂ) * (1 * Real.pi * Complex.I / N) * N =
          n * (2 * Real.pi * Complex.I) * N := by rw [hn]
      field_simp at this
      linear_combination this / 2
    have key' : (1 : ℤ) = n * N := by exact_mod_cast key
    have := Int.eq_one_of_dvd_one (by positivity) (⟨n, by rw [key']; ring⟩ : (N : ℤ) ∣ 1)
    omega
  have hN' : sPow N N = -1 := by
    rw [sPow, show (N : ℂ) * Real.pi * Complex.I / N = Real.pi * Complex.I by
      field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)]]
    exact Complex.exp_pi_mul_I
  have hb (a : ℂ) : qBracket N a * (sPow N 1 - (sPow N 1)⁻¹) = sPow N a - (sPow N a)⁻¹ := by
    rw [qBracket, hneg, hneg, div_mul_cancel₀ _ hD]
  have hNb : qBracket N N = 0 := by
    rw [← mul_div_cancel_right₀ (qBracket N N) hD, hb, hN']; norm_num
  have h0 : qBracket N 0 = 0 := by simp only [qBracket, neg_zero, sub_self, zero_div]
  have hK (v : Fin N → ℂ) (j : Fin N) :
      jonesCartan N v j = sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2) * v j := rfl
  have hKi (v : Fin N → ℂ) (j : Fin N) :
      (jonesCartan N).symm v j = (sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2))⁻¹ * v j := rfl
  have hX (v : Fin N → ℂ) (j : Fin N) : jonesRaising N v j = if h : 0 < (j : ℕ) then
      qBracket N ((j : ℕ) : ℂ) * v ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
    unfold jonesRaising; rw [LinearMap.pi_apply]; split_ifs <;> rfl
  have hY (v : Fin N → ℂ) (j : Fin N) : jonesLowering N v j = if h : (j : ℕ) + 1 < N then
      qBracket N (((j : ℕ) + 1 : ℕ) : ℂ) * v ⟨(j : ℕ) + 1, h⟩ else 0 := by
    unfold jonesLowering; rw [LinearMap.pi_apply]; split_ifs <;> rfl
  have hq : ((halfRoot N : ℂˣ) : ℂ) = sPow N 1 := rfl
  have hXY (v : Fin N → ℂ) (j : Fin N) : jonesRaising N (jonesLowering N v) j =
      qBracket N ((j : ℕ) : ℂ) * qBracket N ((j : ℕ) : ℂ) * v j := by
    rw [hX]
    split_ifs with h
    · rw [hY, dif_pos (show (j : ℕ) - 1 + 1 < N by omega)]
      simp only [Nat.sub_add_cancel (show 1 ≤ (j : ℕ) by omega), Fin.eta]
      ring
    · rw [show (j : ℕ) = 0 by omega]; simp only [Nat.cast_zero, h0, zero_mul]
  have hYX (v : Fin N → ℂ) (j : Fin N) : jonesLowering N (jonesRaising N v) j =
      qBracket N (((j : ℕ) + 1 : ℕ) : ℂ) * qBracket N (((j : ℕ) + 1 : ℕ) : ℂ) * v j := by
    rw [hY]
    split_ifs with h
    · rw [hX, dif_pos (show 0 < (j : ℕ) + 1 by omega)]
      simp only [Nat.add_sub_cancel, Fin.eta]
      ring
    · rw [show (j : ℕ) + 1 = N by omega, hNb]; ring
  have key (j : Fin N) : (qBracket N ((j : ℕ) : ℂ) * qBracket N ((j : ℕ) : ℂ) -
      qBracket N (((j : ℕ) + 1 : ℕ) : ℂ) * qBracket N (((j : ℕ) + 1 : ℕ) : ℂ)) *
        (sPow N 1 - (sPow N 1)⁻¹) =
      sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2) * sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2) -
        (sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2))⁻¹ *
          (sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2))⁻¹ := by
    set t := sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2) with ht
    set x := sPow N ((j : ℕ) : ℂ)
    set s := sPow N 1
    have hx : x ≠ 0 := hs0 _
    have hs : s ≠ 0 := hs0 _
    have htt : t * t = -(x * x * s) := by
      rw [ht, ← hadd, show ((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2 + (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2)
        = (j : ℕ) + (j : ℕ) + 1 + -(N : ℂ) by ring, hadd, hadd, hadd, hneg, hN', inv_neg, inv_one]
      ring
    have htti : t⁻¹ * t⁻¹ = (-(x * x * s))⁻¹ := by rw [← mul_inv, htt]
    have hj := hb ((j : ℕ) : ℂ)
    have hj1 := hb (((j : ℕ) + 1 : ℕ) : ℂ)
    rw [show sPow N (((j : ℕ) + 1 : ℕ) : ℂ) = x * s by push_cast; exact hadd _ _] at hj1
    have hpoly : (x - x⁻¹) * (x - x⁻¹) - (x * s - (x * s)⁻¹) * (x * s - (x * s)⁻¹) =
        (s - s⁻¹) * (-(x * x * s) - (-(x * x * s))⁻¹) := by
      field_simp; ring
    apply mul_right_cancel₀ hD
    linear_combination (qBracket N ((j : ℕ) : ℂ) * (s - s⁻¹) + (x - x⁻¹)) * hj -
      (qBracket N (((j : ℕ) + 1 : ℕ) : ℂ) * (s - s⁻¹) + (x * s - (x * s)⁻¹)) * hj1 + hpoly -
      (s - s⁻¹) * htt + (s - s⁻¹) * htti
  intro x y r
  cases r <;> simp only [map_mul, map_one, map_sub, map_smul, map_pow, FreeAlgebra.lift_ι_apply]
  · exact LinearMap.ext fun v => by
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        Module.End.one_apply]
  · exact LinearMap.ext fun v => by
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Module.End.one_apply]
  · refine LinearMap.ext fun v => funext fun j => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Pi.smul_apply,
      smul_eq_mul, hX, hK, Units.val_inv_eq_inv_val, hq]
    split_ifs with h
    · rw [show (((j : ℕ) - 1 : ℕ) : ℂ) - ((N : ℂ) - 1) / 2 =
          ((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2 + -1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, hadd, hneg]
      ring
    · simp only [mul_zero]
  · refine LinearMap.ext fun v => funext fun j => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Pi.smul_apply,
      smul_eq_mul, hY, hK, hq]
    split_ifs with h
    · rw [show (((j : ℕ) + 1 : ℕ) : ℂ) - ((N : ℂ) - 1) / 2 =
          ((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2 + 1 by push_cast; ring, hadd]
      ring
    · simp only [mul_zero]
  · refine LinearMap.ext fun v => funext fun j => ?_
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, sq,
      LinearEquiv.coe_coe, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hXY, hYX, hK, hKi,
      Units.val_inv_eq_inv_val, hq]
    linear_combination v j * key j⟩

end ColoredJones

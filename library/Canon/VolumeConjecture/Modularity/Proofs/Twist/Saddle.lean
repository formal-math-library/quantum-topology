/-
The twist sum of a cusp at the saddle.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Galois
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The twist sum at the saddle

At a zero of the gradient of the potential the exponentials of the coordinates satisfy the
equations of criticality.  If they are rational functions of a root of a monic irreducible integral
polynomial with a simple root modulo every prime, the twist sum at the cusp `a / c` vanishes only if
it does at the cusp `-1 / c`.

## Main results

* `VolumeConjecture.ModularityAux.isCriticalPower_exp`: criticality from the gradient.
* `VolumeConjecture.ModularityAux.exists_simpleRoot_of_gcd`: simple roots modulo a prime.
* `VolumeConjecture.ModularityAux.exists_simpleRoot_of_bezout`: simple roots modulo almost all
  primes.
* `VolumeConjecture.ModularityAux.cuspTwist_saddle_ne_zero`: from one point of level `c` to all
  cusps of level `c`.
-/

noncomputable section

open Complex Finset Polynomial VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {f : ℤ[X]} {P Q : Fin n → ℤ[X]}

theorem exp_two_pi_I_arg (T : DilogTerm n) (z : Fin n → ℂ) :
    exp (2 * π * I * T.arg z) = ∏ i, exp (2 * π * I * z i) ^ T.coeff i := by
  rw [DilogTerm.arg, mul_add, exp_add, mul_comm _ (T.atN : ℂ), exp_int_mul_two_pi_mul_I, mul_one,
    mul_sum, exp_sum]
  exact prod_congr rfl fun i _ => by rw [← exp_int_mul]; congr 1; ring

/-- At a zero of the gradient the exponentials of the coordinates are critical. -/
theorem isCriticalPower_exp (hD : HasRootPhase D) {z : Fin n → ℂ}
    (hcrit : ∀ i, D.gradient z i = 0)
    (hsym : ∀ j, exp (2 * π * I * (D.term j).arg z) ≠ 1) :
    IsCriticalPower D fun i => exp (2 * π * I * z i) := by
  refine ⟨fun i => exp_ne_zero _, fun j => ?_, fun i => ?_⟩
  · rw [← exp_two_pi_I_arg]
    exact hsym j
  have hone : ∀ j, exp (Canon.FiveTwo.logTerm ((D.term j).arg z)) =
      1 - ∏ l, exp (2 * π * I * z l) ^ (D.term j).coeff l := fun j => by
    rw [Canon.FiveTwo.logTerm, exp_log (sub_ne_zero.2 (hsym j).symm), exp_two_pi_I_arg]
  have hslope : ∀ l, (slopeExponent D (Pi.single i 1) l : ℂ) = D.quad i l + D.quad l i := fun l => by
    have h := congrArg (fun r : ℚ => (r : ℂ)) (slopeExponent_cast hD (Pi.single i 1) l)
    simp [Pi.single_apply] at h
    rw [h]; ring
  have hsign : (signExponent D (Pi.single i 1) : ℂ) = 2 * D.linN i := by
    have h := congrArg (fun r : ℚ => (r : ℂ)) (hD (Pi.single i 1)).2
    simp [Pi.single_apply] at h
    exact h
  rw [show ((-1 : ℂ) ^ signExponent D (Pi.single i 1)) = (-1) ^ (-signExponent D (Pi.single i 1)) by
      rw [zpow_neg, ← inv_zpow, inv_neg_one],
    show (-1 : ℂ) = exp (π * I) from exp_pi_mul_I.symm]
  simp only [← hone]
  simp only [← exp_int_mul, ← exp_sum, ← exp_add, Int.cast_neg, hslope, hsign]
  congr 1
  rw [← sub_eq_zero, ← hcrit i, DilogData.gradient, mul_add, mul_sum]
  rw [show ∑ j, (((D.term j).sign * (D.term j).coeff i : ℤ) : ℂ) *
      Canon.FiveTwo.logTerm ((D.term j).arg z) = ∑ j, ((D.term j).sign : ℂ) *
      ((D.term j).coeff i : ℂ) * Canon.FiveTwo.logTerm ((D.term j).arg z) by push_cast; rfl]
  have e : ∑ l, ((D.quad i l : ℂ) + D.quad l i) * (2 * π * I * z l) =
      ∑ l, 2 * π * I * (((D.quad i l : ℂ) + D.quad l i) * z l) :=
    sum_congr rfl fun l _ => by ring
  rw [e]
  ring

/-- A point of `ℂ` over the saddle. -/
theorem isSaddleTuple_exp {α : ℂ} (hα : aeval α f = 0) (hQ : ∀ i, aeval α (Q i) ≠ 0)
    {z : Fin n → ℂ} (hu : ∀ i, exp (2 * π * I * z i) = aeval α (P i) / aeval α (Q i))
    {c : ℕ} (hc : 0 < c) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ c) :
    IsSaddleTuple f P Q c α ζ fun i => exp (2 * π * I * z i / c) := by
  refine ⟨hα, hc, hζ, hQ, fun i => ?_⟩
  rw [← hu, ← exp_nat_mul]
  congr 1
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc.ne')]

theorem critical_exp_pow (hD : HasRootPhase D) {z : Fin n → ℂ}
    (hcrit : ∀ i, D.gradient z i = 0)
    (hsym : ∀ j, exp (2 * π * I * (D.term j).arg z) ≠ 1) {c : ℕ} (hc : 0 < c) :
    IsCriticalPower D fun i => exp (2 * π * I * z i / c) ^ c := by
  have e : (fun i => exp (2 * π * I * z i / c) ^ c) = fun i => exp (2 * π * I * z i) := by
    funext i
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc.ne')]
  rw [e]
  exact isCriticalPower_exp hD hcrit hsym

/-- A factor of the reduction of `f` prime to its derivative gives a simple root modulo `p`. -/
theorem exists_simpleRoot_of_gcd {p : ℕ} [Fact p.Prime] (f : ℤ[X]) {g h a b : (ZMod p)[X]}
    (hfg : f.map (Int.castRingHom (ZMod p)) = g * h) (hdeg : 0 < g.degree)
    (hab : a * g + b * (derivative f).map (Int.castRingHom (ZMod p)) = 1) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r f = 0 ∧ aeval r (derivative f) ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) g hdeg.ne'
  have hmap : ∀ q : ℤ[X], aeval r (q.map (Int.castRingHom (ZMod p))) = aeval r q := fun q => by
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
  refine ⟨r, ?_, fun h0 => ?_⟩
  · rw [← hmap, hfg, map_mul, hr, zero_mul]
  · have h1 := congrArg (aeval r) hab
    rw [map_add, map_mul, map_mul, hr, hmap, h0, mul_zero, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1

/-- If `u f + v f' = d` the reduction of `f` is separable at every prime not dividing `d`. -/
theorem exists_simpleRoot_of_bezout {f u v : ℤ[X]} {d : ℤ} (hf : f.Monic) (hdeg : 0 < f.degree)
    (huv : u * f + v * derivative f = C d) {p : ℕ} [Fact p.Prime] (hd : ¬(p : ℤ) ∣ d) :
    ∃ r : AlgebraicClosure (ZMod p), aeval r f = 0 ∧ aeval r (derivative f) ≠ 0 := by
  have hd' : (d : ZMod p) ≠ 0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).1 h)
  refine exists_simpleRoot_of_gcd f (g := f.map (Int.castRingHom (ZMod p))) (h := 1)
    (a := C (d : ZMod p)⁻¹ * u.map (Int.castRingHom (ZMod p)))
    (b := C (d : ZMod p)⁻¹ * v.map (Int.castRingHom (ZMod p))) (mul_one _).symm
    (by rwa [hf.degree_map]) ?_
  rw [mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul,
    ← Polynomial.map_add, huv, map_C, ← C_mul, eq_intCast, inv_mul_cancel₀ hd', C_1]

/-- The hypotheses on the saddle shared by the criteria. -/
structure IsAlgebraicSaddle (D : DilogData n) (f : ℤ[X]) (P Q : Fin n → ℤ[X]) (z : Fin n → ℂ) :
    Prop where
  rootPhase : HasRootPhase D
  lin_eq : ∀ i, D.lin i = -D.linN i
  critical : ∀ i, D.gradient z i = 0
  symbol_ne_one : ∀ j, exp (2 * π * I * (D.term j).arg z) ≠ 1
  monic : f.Monic
  irreducible : Irreducible f
  simpleRoot : ∀ p : ℕ, ∀ _ : Fact p.Prime, ∃ r : AlgebraicClosure (ZMod p),
    aeval r f = 0 ∧ aeval r (derivative f) ≠ 0
  exists_root : ∃ α : ℂ, aeval α f = 0 ∧ (∀ i, aeval α (Q i) ≠ 0) ∧
    ∀ i, exp (2 * π * I * z i) = aeval α (P i) / aeval α (Q i)

theorem isPrimitiveRoot_exp_neg {a : ℤ} {c : ℕ} (hc : 0 < c) (hac : IsCoprime a c) :
    IsPrimitiveRoot (exp (-(2 * π * I * a / c))) c := by
  have h := (isPrimitiveRoot_exp c hc.ne').zpow_of_gcd_eq_one (-a) (by
    rw [Int.neg_gcd]
    exact Int.isCoprime_iff_gcd_eq_one.1 hac)
  rwa [← exp_int_mul, show ((-a : ℤ) : ℂ) * (2 * π * I / c) = -(2 * π * I * a / c) by
    push_cast; ring] at h

/-- The twist sum at every cusp `a / c` is non-zero if it is at one primitive root and one choice
of `c`-th roots of the exponentials of the saddle. -/
theorem cuspTwist_saddle_ne_zero {z : Fin n → ℂ} (hz : IsAlgebraicSaddle D f P Q z) {a : ℤ}
    {c : ℕ} (hc : 0 < c) (hac : IsCoprime a c) {ζ : ℂ} {θ : Fin n → ℂ}
    (hζ : IsPrimitiveRoot ζ c) (hθ : ∀ i, θ i ^ c = exp (2 * π * I * z i))
    (h : cuspTwist D c ζ θ ≠ 0) :
    cuspTwist D c (exp (-(2 * π * I * a / c))) (fun i => exp (2 * π * I * z i / c)) ≠ 0 := by
  obtain ⟨α, hα, hQ, hu⟩ := hz.exists_root
  exact cuspTwist_ne_zero_transfer hz.rootPhase hz.lin_eq hz.monic hz.irreducible hz.simpleRoot
    (isSaddleTuple_exp hα hQ hu hc (isPrimitiveRoot_exp_neg hc hac))
    (critical_exp_pow hz.rootPhase hz.critical hz.symbol_ne_one hc)
    ⟨hα, hc, hζ, hQ, fun i => (hθ i).trans (hu i)⟩ h

end VolumeConjecture.ModularityAux

end

/-
The Alexander polynomial of a knot whose cable has the reducible surgery of a torus knot.
-/
import Canon.Lemmas.Knot.Cable.AlexanderPolynomial
import Canon.Lemmas.Knot.Cable.Group
import Canon.Lemmas.LaurentPolynomial.CableShape
import Canon.Surgery.UnknotCharacterisation.Proofs.LSpaceGenus
import Canon.Surgery.UnknotCharacterisation.Proofs.TorusGamma

/-!
# Torus curves with L-space surgeries

The curve `C` of type `(p, q)` on the boundary torus of a zero-framed tube of `K` has the group of
`K` with a root adjoined, so its Alexander polynomial is `Δ_K(T ^ q) Δ_{T(p,q)}(T)`, and
`Γ(C) = q ^ 2 Γ(K) + Γ(T(p, q))`.  If `C` has a positive L-space surgery and the same `Γ` as the
torus knot `T(p, q)`, then `Δ_K = 1`.

## Main results

* `FurtherProofs.UnknotSurgery.gamma_eq_zero_of_cable`: `Γ` of the companion.
* `FurtherProofs.UnknotSurgery.alexander_eq_one_of_isTorusCurve`: its Alexander polynomial.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.UnknotSurgery

open Casson.IsWalkerInvariant Knot

/-- The moment of order zero is the value at one. -/
theorem moment_zero_eq_eval₂ (f : ℤ[T;T⁻¹]) :
    moment 0 f = ((eval₂ (RingHom.id ℤ) 1 f : ℤ) : ℚ) := by
  rw [eval₂_one_eq_sum]
  change (f.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ 0) = _
  simp [Finsupp.sum]

/-- The moments of `f(T ^ q)`. -/
theorem moment_mapDomain_mul (d : ℕ) (q : ℤ) (f : ℤ[T;T⁻¹]) :
    moment d (AddMonoidAlgebra.mapDomain (fun i => q * i) f) = (q : ℚ) ^ d * moment d f := by
  change ((AddMonoidAlgebra.mapDomain (fun i => q * i) f).coeff.sum fun a c =>
      (c : ℚ) * (a : ℚ) ^ d) = _ * f.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ d
  rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun a _ => by push_cast; ring

/-- **`Γ` of the companion of a cable.**  If the polynomials `P = D(T ^ q) R(T)` of a cable and `R`
of the torus knot have the same `Γ`, that of the companion vanishes. -/
theorem gamma_eq_zero_of_cable {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) {D P R : ℤ[T;T⁻¹]}
    (hD : eval₂ (RingHom.id ℤ) 1 D = 1) (hR : eval₂ (RingHom.id ℤ) 1 R = 1)
    (hP : Associated (P * ((T p - 1) * (T q - 1)))
      (AddMonoidAlgebra.mapDomain (fun i => q * i) D * ((T (p * q) - 1) * (T 1 - 1))))
    (hR' : Associated (R * ((T p - 1) * (T q - 1))) ((T (p * q) - 1) * (T 1 - 1)))
    (h : gamma P = gamma R) : gamma D = 0 := by
  have hne : ((T p - 1) * (T q - 1) : ℤ[T;T⁻¹]) ≠ 0 :=
    mul_ne_zero (Alexander.T_sub_one_ne_zero hp) (Alexander.T_sub_one_ne_zero hq)
  have hPR : Associated P (AddMonoidAlgebra.mapDomain (fun i => q * i) D * R) := by
    refine Associated.of_mul_right (hP.trans ?_) (Associated.refl _) hne
    rw [mul_assoc]
    exact (hR'.symm.mul_left _)
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hD0 : moment 0 D = 1 := by rw [moment_zero_eq_eval₂, hD, Int.cast_one]
  have hDq : moment 0 (AddMonoidAlgebra.mapDomain (fun i => q * i) D) = 1 := by
    rw [moment_mapDomain_mul, hD0, pow_zero, one_mul]
  have h0 : gamma (AddMonoidAlgebra.mapDomain (fun i => q * i) D) = 0 := by
    have h1 := gamma_congr hPR
    rw [gamma_mul (by rw [hDq]; exact one_ne_zero) (by
      rw [moment_zero_eq_eval₂, hR, Int.cast_one]; exact one_ne_zero), h] at h1
    linarith
  rw [gamma_eq_moment, hDq, moment_mapDomain_mul, moment_mapDomain_mul] at h0
  rw [gamma_eq_moment, hD0]
  refine mul_left_cancel₀ (pow_ne_zero 2 hq') ?_
  rw [mul_zero, ← h0]
  ring

/-- **A torus curve with a positive L-space surgery and the `Γ` of the torus knot** lies around a
knot with Alexander polynomial one. -/
theorem alexander_eq_one_of_isTorusCurve
    {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : Int.gcd (p : ℤ) (q : ℤ) = 1)
    (hC : T.IsTorusCurve p q C) {TC : Tube C} {n : ℤ} (hn : 1 ≤ n) {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (hY : DehnSurgery.IsKnotFilling TC n 1 Y)
    (hL : HeegaardFloer.IsLSpace Y) {Δ P R : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (hP : Alexander.IsNormalizedAlexanderPolynomial C.complement P)
    (hR : Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot (p : ℤ) q h).complement R)
    (hgamma : gamma P = gamma R) : Δ = 1 := by
  have hpq : p.Coprime q := Nat.isCoprime_iff_coprime.1 (Int.isCoprime_iff_gcd_eq_one.2 h)
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hq0 : (q : ℤ) ≠ 0 := by omega
  obtain ⟨φ, hφ, hker, hμ, hl⟩ := hT.exists_monoidHom_meridianClass
  obtain ⟨c, hrel, hex, huniq⟩ := hC.exists_pushout (by omega)
  have hl' : φ (T.parallelClass 0) = 1 := MonoidHom.mem_ker.1 (hker ▸ hl)
  have hass := associated_normalizedAlexander_of_isCablePushout hφ hker hμ hl'
    (T.torus_commute 0 (T.torusLoop 0) (fun _ _ _ => rfl) 1 0 0 1) (p := p) (q := q)
    (by omega) (by omega) hpq ⟨hrel, hex, huniq⟩ hΔ hP
  obtain ⟨g, hg⟩ : Even ((p - 1) * (q - 1)) := by
    rw [Nat.even_mul]
    by_contra hne
    rw [not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hne
    obtain ⟨a, ha⟩ := hne.1
    obtain ⟨b, hb⟩ := hne.2
    have h2 : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨a + 1, by omega⟩ ⟨b + 1, by omega⟩
    rw [hpq] at h2
    omega
  have hgZ : 2 * (g : ℤ) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have h2 := congrArg (fun n : ℕ => (n : ℤ)) hg
    push_cast [Nat.cast_sub hp, Nat.cast_sub hq] at h2
    linarith
  obtain ⟨hmem, halt, d, hd, hd1, -⟩ := alexander_shape_of_isLSpace hn hY hL hP
  obtain ⟨hmemD, haltD, htopD⟩ := shape_of_cable hp hq hpq hgZ hΔ.2.1 hΔ.2.2 hP.2.1 hP.2.2 hass hmem
    halt ⟨d, hd, hd1⟩
  exact eq_one_of_alternating_of_gamma_eq_zero hΔ.2.1 hΔ.2.2 hmemD haltD htopD
    (gamma_eq_zero_of_cable hp0 hq0 hΔ.2.2 hR.2.2 hass
      ((Alexander.isAlexanderPolynomial_torusKnot_complement_iff _ _ h hp0 hq0 R).1 hR.1) hgamma)

end FurtherProofs.UnknotSurgery

end

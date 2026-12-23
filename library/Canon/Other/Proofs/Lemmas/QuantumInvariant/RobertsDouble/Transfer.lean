import Canon.Other.Proofs.Lemmas.Algebra.ComplexAutomorphism
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BracketEvalMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.EvenBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.NegatedRoot
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# From one root of unity to all

An identity between an even Kirby bracket and a sum of spin network terms at `s = exp (π i / 2r)`,
with `q = s²`, holds at every primitive `2r`-th root `a`, with `q = a²`: an automorphism of `ℂ`
takes `s` to `i a`, and neither side changes from `i a` to `a`.

## Main results

* `Canon.GluedTriangulation.map_spinNetworkTerm`
* `Canon.RobertsDouble.bracket_eq_sum_spinNetworkTerm_of_root`
-/

noncomputable section

open Finset

namespace Canon

section Map

variable {K L : Type*} [Field K] [Field L] (σ : K →+* L) (q : Kˣ)

theorem map_colorWeight (i : ℕ) :
    σ (colorWeight q i) = colorWeight (Units.map (σ : K →* L) q) i := by
  simp [colorWeight, map_qInt]

theorem map_thetaCoefficient (i j k : ℕ) :
    σ (thetaCoefficient q i j k) = thetaCoefficient (Units.map (σ : K →* L) q) i j k := by
  simp [thetaCoefficient, map_qFactorial]

theorem map_tetrahedralCoefficient (i j k l m n : ℕ) :
    σ (tetrahedralCoefficient q i j k l m n) =
      tetrahedralCoefficient (Units.map (σ : K →* L) q) i j k l m n := by
  simp [tetrahedralCoefficient, quantumSixJ, map_qFactorial, map_sum]

/-- Maps of fields carry spin network terms to spin network terms. -/
theorem GluedTriangulation.map_spinNetworkTerm {M : Type*} [TopologicalSpace M]
    (T : GluedTriangulation M) (c : T.Edge → ℕ) :
    σ (T.spinNetworkTerm q c) = T.spinNetworkTerm (Units.map (σ : K →* L) q) c := by
  simp only [spinNetworkTerm, map_div₀, map_mul, map_prod]
  congr 1
  · congr 1
    · exact prod_congr rfl fun e _ => map_colorWeight σ q _
    · exact prod_congr rfl fun t _ => map_tetrahedralCoefficient σ q _ _ _ _ _ _
  · refine prod_congr rfl fun f _ => ?_
    induction f using Quot.ind
    exact map_thetaCoefficient σ q _ _ _

end Map

/-- The square of `η'` is `-(q - q⁻¹)² / r`. -/
theorem so3TuraevViroEta_sq_eq (r : ℕ) (q : ℂˣ) :
    so3TuraevViroEta r q ^ 2 = -(((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2) / r := by
  rw [so3TuraevViroEta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt r.cast_nonneg, Complex.ofReal_natCast, neg_one_mul, div_neg, neg_div]

/-- `η'` of the state sum at `q = a²` is `η'` of the surgery invariant at `a`. -/
theorem so3TuraevViroEta_sq_unit (r : ℕ) (a : ℂˣ) :
    so3TuraevViroEta r (a ^ 2) = LinkDiagram.so3Eta r a := by
  simp [so3TuraevViroEta, LinkDiagram.so3Eta]

namespace RobertsDouble

/-- An identity between an even Kirby bracket and a sum of spin network terms at one primitive
`4r`-th root `s`, with `q = s²`, holds at every primitive `2r`-th root `a`, with `q = a²`. -/
theorem bracket_eq_sum_spinNetworkTerm_of_root {r : ℕ} (hr : Odd r) {s a : ℂˣ}
    (hs : IsPrimitiveRoot (s : ℂ) (4 * r)) (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (D : LinkDiagram) {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M) (f : ℕ)
    (h : bracketEval s (D.evenKirbyBracket r) * (so3TuraevViroEta r (s ^ 2) ^ 2) ^ f =
      ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm (s ^ 2) c) :
    bracketEval a (D.evenKirbyBracket r) * (LinkDiagram.so3Eta r a ^ 2) ^ f =
      ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm (a ^ 2) c := by
  set b : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero * a with hb
  have hr0 : 0 < 4 * r := by have := hr.pos; omega
  have hroot : IsPrimitiveRoot (b : ℂ) (4 * r) := by
    have hI : IsPrimitiveRoot (-Complex.I) 4 := by
      refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by norm_num [Complex.I_pow_four]) fun l
          hl0 hl h1 => ?_
      interval_cases l <;> norm_num [Complex.ext_iff, pow_succ] at h1
    have har : (a : ℂ) ^ r = -1 :=
      (ha.pow (by omega) (mul_comm 2 r)).eq_neg_one_of_two_right
    have hneg : IsPrimitiveRoot (-(a : ℂ)) r :=
      ⟨by rw [neg_pow, hr.neg_one_pow, har]; norm_num, fun l hl => by
        have h2 : (a : ℂ) ^ (2 * l) = 1 := by
          have := congrArg (· ^ 2) hl
          simpa [← pow_mul, mul_comm l 2, neg_pow (a : ℂ) (2 * l)] using this
        exact Nat.dvd_of_mul_dvd_mul_left two_pos ((ha.pow_eq_one_iff_dvd _).1 h2)⟩
    have hcop : Nat.Coprime 4 r := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hr)
    rw [hb, Units.val_mul, Units.val_mk0,
      show Complex.I * (a : ℂ) = -Complex.I * -(a : ℂ) by ring]
    rw [hI.eq_orderOf, hneg.eq_orderOf] at hcop ⊢
    rw [← (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_apply_eq_of_isPrimitiveRoot hr0 hs hroot
  have hσs : Units.map ((σ : ℂ →+* ℂ) : ℂ →* ℂ) s = b := Units.ext hσ
  have hb2 : b ^ 2 = -(a ^ 2) := Units.ext (by simp [hb, mul_pow])
  have hb4 : b ^ 4 = a ^ 4 := Units.ext (by simp [hb, mul_pow])
  have hη : (σ : ℂ →+* ℂ) (so3TuraevViroEta r (s ^ 2) ^ 2) = LinkDiagram.so3Eta r a ^ 2 := by
    rw [← so3TuraevViroEta_sq_unit, so3TuraevViroEta_sq_eq, so3TuraevViroEta_sq_eq, map_div₀,
      map_natCast, map_neg, map_pow, map_sub]
    simp [hσ, hb, mul_pow]
    ring
  have h' := congrArg (σ : ℂ →+* ℂ) h
  rw [map_mul, map_pow (σ : ℂ →+* ℂ) _ f, hη, map_bracketEval, hσs, map_sum,
    D.bracketEval_evenKirbyBracket_congr r hb4] at h'
  refine h'.trans (sum_congr rfl fun c hc => ?_)
  rw [T.map_spinNetworkTerm, map_pow, hσs, hb2, T.spinNetworkTerm_neg_unit _ hc]

end RobertsDouble

end Canon

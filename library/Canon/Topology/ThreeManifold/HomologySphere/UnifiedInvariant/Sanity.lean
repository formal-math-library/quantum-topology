import Canon.Topology.ThreeManifold.HomologySphere.UnifiedInvariant
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

open scoped Manifold ContDiff

noncomputable section

open Set

namespace UnifiedInvariantSanity

variable (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible}) (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
  (Λ : {Λ // (L.1.sublink univ).IsLinkingMatrix Λ})

/-- Convention: `τ(M)(1) = τ_1(M) = 1`. -/
theorem wrtFunction_one : FramedLink.wrtFunction L o Λ 1 = 1 := by
  rw [FramedLink.wrtFunction, FramedLink.sl2WRT, if_pos (by simp)]

/-- Agreement: `τ(M)(ζ)` is `sl2WRT` at `ζ` itself (not at `ζ⁻¹` or `ζ̄`), for an admissible
choice of `ζ^{1/4}`. -/
theorem wrtFunction_eq_sl2WRT (ζ : CommGroup.torsion ℂˣ) :
    ∃ A : {A : ℂˣ // A ^ 4 = (ζ : ℂˣ) ∧ IsPrimitiveRoot (A : ℂ) (4 * orderOf (ζ : ℂˣ))},
      FramedLink.wrtFunction L o Λ ζ = L.1.sl2WRT o Λ ζ A :=
  ⟨_, rfl⟩

/-- Characterisation: for every unified invariant `J`, `ev_ζ(J_M) = τ(M)(ζ)`. The WRT function is
the evaluation of Habiro's `J_M` on the roots of unity. -/
theorem evalRootOfUnity_eq_wrtFunction (J : UnifiedWRTInvariant o) (ζ : CommGroup.torsion ℂˣ) :
    (HabiroRing.evalRootOfUnity ζ (J.toFun L) : ℂ) = FramedLink.wrtFunction L o Λ ζ :=
  J.eval_eq L Λ ζ _

/-- `τ_r(M)` is the WRT function at the root of unity `exp(2πi/r)`. -/
theorem wrtInvariant_eq_wrtFunction (r : ℕ+) (ζ : CommGroup.torsion ℂˣ)
    (h : ((ζ : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (r : ℕ))) :
    FramedLink.wrtInvariant L o Λ r = FramedLink.wrtFunction L o Λ ζ := by
  rw [FramedLink.wrtInvariant]
  congr 1
  apply Subtype.ext
  apply Units.ext
  rw [IsUnit.unit_spec, h]

/-- Habiro's convention `τ_1(M) = 1`. -/
theorem wrtInvariant_one : FramedLink.wrtInvariant L o Λ 1 = 1 := by
  rw [FramedLink.wrtInvariant, FramedLink.wrtFunction, FramedLink.sl2WRT, if_pos]
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_units_iff, IsUnit.unit_spec]
  simp

/-- No prime divides `1` in `ℤ`. -/
theorem not_natCast_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := fun h =>
  hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

/-- The constant function `1` (the WRT function of `S³`) has Ohtsuki series `1`. -/
theorem one_isOhtsukiSeries : (1 : PowerSeries ℚ).IsOhtsukiSeries fun _ => 1 := by
  intro n
  refine ⟨0, fun p hp _ _ ζ _ => ⟨1, not_natCast_dvd_one hp, 0, zero_mem _, ?_⟩⟩
  simp [Finset.sum_range_succ', PowerSeries.coeff_one]

/-- The function `q : ζ ↦ ζ` has Ohtsuki series `1 + (q - 1)`: the variable is `q - 1`. -/
theorem one_add_X_isOhtsukiSeries :
    (1 + PowerSeries.X : PowerSeries ℚ).IsOhtsukiSeries fun ζ => ((ζ : ℂˣ) : ℂ) := by
  intro n
  refine ⟨0, fun p hp _ _ ζ _ => ⟨1, not_natCast_dvd_one hp, ?_⟩⟩
  rcases n with _ | k
  · exact ⟨1, one_mem _, by simp⟩
  · refine ⟨0, zero_mem _, ?_⟩
    simp [Finset.sum_range_succ', PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- Non-instance: `2` is not the Ohtsuki series of the constant `1`. Indeed `1 - 2 = -1` is not in
`(ζ - 1) ℤ_(p)[ζ]`, as `Φ_p(1) = p`. -/
theorem not_two_isOhtsukiSeries : ¬ (2 : PowerSeries ℚ).IsOhtsukiSeries fun _ => 1 := by
  intro h
  obtain ⟨p₀, hp₀⟩ := h 0
  obtain ⟨p, hpp, hp⟩ := Nat.exists_infinite_primes (p₀ + 3)
  have hμ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hμu := IsPrimitiveRoot.isUnit_unit hp.ne_zero hμ
  obtain ⟨m, hm, x, hx, hxe⟩ :=
    hp₀ p hp (by omega) (by omega) ⟨_, hμu.isOfFinOrder hp.ne_zero⟩ hμu.eq_orderOf.symm
  simp only [IsUnit.unit_spec, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    mul_one, pow_one] at hxe hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨P, rfl⟩ := hx
  have hQ : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / p))
      (Polynomial.C m + (Polynomial.X - 1) * P) = 0 := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hxe
    have h2 : ((PowerSeries.coeff 0 (2 : PowerSeries ℚ) : ℚ) : ℂ) = 2 := by
      rw [← map_ofNat (PowerSeries.C (R := ℚ)) 2, PowerSeries.coeff_zero_C]
      norm_num
    rw [h2] at hxe
    rw [map_add, Polynomial.aeval_C, map_mul, map_sub, Polynomial.aeval_X, map_one, eq_intCast]
    linear_combination -hxe
  obtain ⟨R, hR⟩ := (Polynomial.cyclotomic_eq_minpoly hμ hp.pos).symm ▸
    minpoly.isIntegrallyClosed_dvd (hμ.isIntegral hp.pos) hQ
  have : Fact p.Prime := ⟨hp⟩
  have he := congrArg (Polynomial.eval 1) hR
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, add_zero,
    Polynomial.eval_one_cyclotomic_prime] at he
  exact hm ⟨_, he⟩

/-- Agreement with Habiro §1.1: `τ_ζ(M) = FramedLink.sl2WRT` on `M = S³_L`. It is `1` at `ζ = 1`
(Habiro's convention `τ_1 = 1`). At `ζ ≠ 1` it is the Reshetikhin–Turaev quantum-group invariant
`⟨M⟩_r` at `-A`, `r = ord ζ`, normalised by `η_r^{1+ν}`, `ν` the nullity of `Λ`. For an integral
homology sphere (`L` admissible) no fourth root `A = ζ^{1/4}` need be specified once Habiro's
unified invariant `J_M` exists: the value is then the WRT function `τ(M)(ζ)` for every `A`.
Catalogue: qt-def-witten-reshetikhin-turaev-invariant. -/
theorem sl2WRT_agreement (ζ : CommGroup.torsion ℂˣ)
    (A : {A : ℂˣ // A ^ 4 = (ζ : ℂˣ) ∧ IsPrimitiveRoot (A : ℂ) (4 * orderOf (ζ : ℂˣ))}) :
    (orderOf (ζ : ℂˣ) = 1 → L.1.sl2WRT o Λ ζ A = 1) ∧
    (orderOf (ζ : ℂˣ) ≠ 1 → L.1.sl2WRT o Λ ζ A =
      L.1.reshetikhinTuraev o univ Λ (orderOf (ζ : ℂˣ)) (-(A : ℂˣ)) /
        TuraevViro.eta (orderOf (ζ : ℂˣ)) ((A : ℂˣ) ^ 2) ^
          (1 + (Nat.card L.1.ι - Matrix.rank (Λ.1.map (Int.cast : ℤ → ℚ))))) ∧
    (Nonempty (UnifiedWRTInvariant o) → L.1.sl2WRT o Λ ζ A = FramedLink.wrtFunction L o Λ ζ) := by
  refine ⟨fun h => by rw [FramedLink.sl2WRT, if_pos h], fun h => by
    rw [FramedLink.sl2WRT, if_neg h], ?_⟩
  rintro ⟨J⟩
  rw [← J.eval_eq L Λ ζ A, evalRootOfUnity_eq_wrtFunction L o Λ J ζ]

/-- Agreement with Habiro §1.4 (through his Theorem 3.1): for `M = S³_L`, `L` admissible
(algebraically split, framings `±1`), `J_M ∈ Ẑ[q]` is carried by `UnifiedWRTInvariant` with
`ev_ζ(J_M) = τ(M)(ζ)` at every root of unity `ζ`. So any two unified invariants have the same
evaluations, and `ev_1(J_M) = 1`. The source's formula `J_M = J_{L⁰}(ω^{-f_1}, …, ω^{-f_m})` cannot
be written here, as the twist element `ω` is not in the library.
Catalogue: qt-con-construction-of-j-m-by-a-surgery-presentation. -/
theorem unifiedWRTInvariant_agreement (J J' : UnifiedWRTInvariant o) (ζ : CommGroup.torsion ℂˣ) :
    (HabiroRing.evalRootOfUnity ζ (J.toFun L) : ℂ) = FramedLink.wrtFunction L o Λ ζ ∧
    HabiroRing.evalRootOfUnity ζ (J.toFun L) = HabiroRing.evalRootOfUnity ζ (J'.toFun L) ∧
    (HabiroRing.evalRootOfUnity 1 (J.toFun L) : ℂ) = 1 := by
  refine ⟨evalRootOfUnity_eq_wrtFunction L o Λ J ζ, Subtype.ext ?_, ?_⟩
  · exact (evalRootOfUnity_eq_wrtFunction L o Λ J ζ).trans
      (evalRootOfUnity_eq_wrtFunction L o Λ J' ζ).symm
  · rw [evalRootOfUnity_eq_wrtFunction L o Λ J 1, wrtFunction_one]

/-- On an arbitrary function `τ` the Ohtsuki predicate is weaker than an identity
of functions. `τ(ζ) = 1 + (ζ - 1)^{ord ζ}` has Ohtsuki series `1`, as `(ζ - 1)^p` lies in
`(ζ - 1)^{n+1} ℤ[ζ]` once `p ≥ n + 1`; yet `τ(ζ) ≠ 1` at every root of unity `ζ ≠ 1`, so `τ` is not
the WRT function `1` of `S³`. The predicate fixes `τ^O(M)` only when `τ` is the WRT function. -/
theorem isOhtsukiSeries_one_add_sub_one_pow_orderOf :
    (1 : PowerSeries ℚ).IsOhtsukiSeries
      (fun ζ => 1 + (((ζ : ℂˣ) : ℂ) - 1) ^ orderOf (ζ : ℂˣ)) ∧
    ∀ ζ : CommGroup.torsion ℂˣ, ζ ≠ 1 → 1 + (((ζ : ℂˣ) : ℂ) - 1) ^ orderOf (ζ : ℂˣ) ≠ 1 := by
  refine ⟨fun n => ⟨n + 1, fun p hp _ hn ζ hζ => ⟨1, not_natCast_dvd_one hp,
    (((ζ : ℂˣ) : ℂ) - 1) ^ (p - (n + 1)), Subalgebra.pow_mem _ (Subalgebra.sub_mem _
      (Algebra.self_mem_adjoin_singleton ℤ _) (Subalgebra.one_mem _)) _, ?_⟩⟩, ?_⟩
  · beta_reduce
    rw [hζ, ← pow_add, Nat.add_sub_cancel' hn]
    simp [Finset.sum_range_succ', PowerSeries.coeff_one]
  · intro ζ hζ h
    apply hζ
    have h0 : (((ζ : ℂˣ) : ℂ) - 1) ^ orderOf (ζ : ℂˣ) = 0 := by linear_combination h
    exact Subtype.ext (Units.ext (by simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero h0))

end UnifiedInvariantSanity

/-
Skein dimension and character count for the fillings of `T(2,2n+1)`, every integer `n`.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.TorusKnotReflect
import Canon.Lemmas.Manifold3.OrientedSurgeryMirror
import Canon.Lemmas.Skein.DehnFillingCount.Mirror
import Canon.Lemmas.Skein.DehnFillingCount.UpperRoots
import Canon.Skein.DehnFillingCount
import Canon.Skein.DehnFillingCount.Proofs.UnknotFilling
import Canon.Skein.TorusKnotFilling.Proofs

/-!
# Skein dimension and character count for the fillings of `T(2,2n+1)`

For `n ≥ 1` this is Theorem 8.5 of Detcherry, Kalfagianni and Sikora, for `n = 0` the theorem of
Hoste and Przytycki on lens spaces, and the mirror image carries `n ≥ 0` to `-1 - n`.

## Main results

* `Skein.Filling.finrank_skeinModule_torusKnot_surgery_int`: the count at every integer `n`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Filling

/-- For `n ≥ 0` the number `d(p/q)` of `T(2,2n+1)` is `τ_{n,p,q} · n`. -/
theorem torusKnotFillingCount_natCast (n : ℕ) (p q : ℤ) :
    torusKnotFillingCount n p q = torusKnotFillingTau n p q * n := by
  rw [torusKnotFillingCount, show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring]
  simp only [zpow_natCast, Complex.ncard_pow_eq_neg_one_im_pos]

/-- The numbers `d(p/q)` of `T(2,2n+1)` and `d(-p/q)` of its mirror image agree. -/
theorem torusKnotFillingCount_neg_one_sub (n : ℕ) (p q : ℤ) :
    torusKnotFillingCount (-1 - n) p q = torusKnotFillingCount n (-p) q := by
  have hz : {ζ : ℂ | ζ ^ (2 * (-1 - (n : ℤ)) + 1) = -1 ∧ ζ ≠ -1 ∧ 0 < ζ.im} =
      {ζ : ℂ | ζ ^ (2 * n + 1) = -1 ∧ ζ ≠ -1 ∧ 0 < ζ.im} := by
    rw [show 2 * (-1 - (n : ℤ)) + 1 = -((2 * n + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, inv_neg, inv_one]
  rw [torusKnotFillingCount_natCast, torusKnotFillingCount, hz,
    Complex.ncard_pow_eq_neg_one_im_pos]
  congr 1
  have e : (p : ℚ) / 2 - (2 * ((-1 - n : ℤ) : ℚ) + 1) * q =
      -(((-p : ℤ) : ℚ) / 2 - (2 * ((n : ℤ) : ℚ) + 1) * q) := by
    push_cast
    ring
  simp only [torusKnotFillingTau, e, abs_neg, odd_neg]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- The count for a natural number `n`, the unknot included. -/
theorem finrank_skeinModule_torusKnot_surgery_nat (n : ℕ) {p q : ℤ} (hpq : IsCoprime p q)
    (h4 : (4 : ℤ) ∣ p → Int.gcd p (2 * n + 1) = 1) (hp : p ≠ 0)
    (hslope : p ≠ (4 * n + 2) * q) (h : Int.gcd 2 (2 * n + 1) = 1)
    {T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)} (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
      ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
        torusKnotFillingCount n p q + 1 + ⌊(|p| : ℚ) / 2⌋ := by
  rw [torusKnotFillingCount_natCast]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨h1, h2, h3, h5⟩ :=
      finrank_skeinModule_unknot_surgery (T := T) hpq hp hT hM x
    refine ⟨h1, h2, h3, ?_⟩
    have hfloor : ⌊(|p| : ℚ) / 2⌋ = ((p.natAbs / 2 : ℕ) : ℤ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.cast_two (R := ℚ),
        Rat.floor_natCast_div_natCast]
      norm_cast
    rw [h5, hfloor, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  · exact finrank_skeinModule_torusKnot_surgery_proved n hn p q hpq h4 hp hslope h T hT oM hM x

/-- **Skein dimension and character count for fillings of `T(2,2n+1)`** (Detcherry, Kalfagianni
and Sikora, Theorem 1.5), every integer `n`.

Route: `Skein.finrank_skeinModule_torusKnot_surgery_proved` for `n ≥ 1`,
`Skein.Filling.finrank_skeinModule_unknot_surgery` for `n = 0`, and for `n ≤ -1` the mirror image,
`Manifold3.IsOrientedDehnSurgery.mapDiffeo_conj` with
`Skein.SkeinModule.finiteDimensional_finrank_neg`. -/
theorem finrank_skeinModule_torusKnot_surgery_int (n : ℤ) {p q : ℤ} (hpq : IsCoprime p q)
    (hp : p ≠ 0) (hslope : p ≠ (4 * n + 2) * q)
    (h4 : ¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1) (h : Int.gcd 2 (2 * n + 1) = 1)
    (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)) (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
      ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
        torusKnotFillingCount n p q + 1 + ⌊(|p| : ℚ) / 2⌋ := by
  have h4' : (4 : ℤ) ∣ p → Int.gcd p (2 * n + 1) = 1 := fun hd => h4.resolve_left (not_not.2 hd)
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, n = m ∨ n = -1 - (m : ℤ) := by
    rcases le_or_gt 0 n with hn | hn
    · exact ⟨n.toNat, Or.inl (by omega)⟩
    · exact ⟨(-1 - n).toNat, Or.inr (by omega)⟩
  · exact finrank_skeinModule_torusKnot_surgery_nat m hpq h4' hp hslope h hT hM x
  · have hodd : 2 * (-1 - (m : ℤ)) + 1 = -(2 * (m : ℤ) + 1) := by ring
    revert T h
    rw [hodd]
    intro h T hT hM
    have hm : Int.gcd 2 (2 * (m : ℤ) + 1) = 1 := by rwa [Int.gcd_neg] at h
    obtain ⟨D, hDo, hD⟩ := Knot.exists_reversing_diffeomorph_torusKnot_neg 2 _ hm h
    have hsymm : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3)
        D.symm := fun y => by
      have h1 := (hDo.diffeomorph_symm y).neg_neg
      rwa [Manifold.Orientation.neg_neg] at h1
    have key : ∀ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (U : Knot.Tube L), L = Knot.torusKnot 2 (2 * (m : ℤ) + 1) hm → U.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![-p] ![q] (-oM) → _ :=
      fun L U hL hU hMU => by
        subst hL
        exact finrank_skeinModule_torusKnot_surgery_nat m hpq.neg_left
          (fun hd => by
            rw [Int.neg_gcd, ← Int.gcd_neg]
            exact hodd ▸ h4' (by simpa using hd))
          (neg_ne_zero.2 hp) (fun e => hslope (by linear_combination -e)) hm hU hMU x
    have hMU := hM.mapDiffeo_conj hsymm
    rw [show (fun i : Fin 1 => -(![p] i)) = ![-p] from funext fun i => by fin_cases i; rfl] at hMU
    obtain ⟨h1, h2, h3, h5⟩ := key _ (T.mapDiffeo D.symm).conj
      (Knot.Link.ext fun i t => (congrArg D.symm (hD i t)).trans (D.symm_apply_apply _))
      (((T.mapDiffeo D.symm).isZeroFramed_conj_iff).2
        ((T.isZeroFramed_mapDiffeo_iff D.symm).2 hT)) hMU
    obtain ⟨h6, h7⟩ := SkeinModule.finiteDimensional_finrank_neg (-oM) h2
    rw [Manifold.Orientation.neg_neg] at h6 h7
    refine ⟨h1, h6, h7.trans h3, ?_⟩
    rw [torusKnotFillingCount_neg_one_sub, h5, Int.cast_neg, abs_neg]

end Skein.Filling

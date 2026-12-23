/-
Bands with an even number of half twists around the core of the Möbius strip are Möbius bands.
-/
import Canon.Skein.Framing.Witnesses.MoebiusHalfTwist
import Canon.Skein.TwistedBand

/-!
# Bands with an even number of half twists around the core of the Möbius strip

The band `Manifold.MoebiusStrip.halfTwistBand k` around the core circle of the zero section of
the twisted thickening of the Möbius strip turns by `k` half turns, relative to the zero section,
while the core is run through once.  For even `k` it comes back reversed after one turn: it is a
Möbius band, embedded in the interior of the thickening, like the band `k = 0` which lies in the
zero section.

## Main results

* `Manifold.MoebiusStrip.halfTwistBand_eq_of_even`: the points of the strip `ℝ × [-1, 1]` which
  such a band identifies.
* `Manifold.MoebiusStrip.isTwistedBandFamily_halfTwistBand`: for even `k` the band is a family
  of one Möbius band, its first variable being read modulo `2π`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

namespace MoebiusStrip

/-- Moving the first variable by an integer `n` moves the band with an even number of half
twists in the thickened plane by the `n`-th power of the glide reflection, up to the sign
`(-1) ^ n` in the second variable. -/
theorem halfTwistLift_add_int_of_even {k : ℤ} (hk : Even k) (n : ℤ) (s u : ℝ) :
    halfTwistLift k (s + n, u) = deck n (halfTwistLift k (s, (-1 : ℝ) ^ n * u)) := by
  have hkn : Even (k * n) := hk.mul_right n
  have ha : (k : ℝ) * Real.pi * (s + n) = k * Real.pi * s + ((k * n : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  have hf : bandProfile ((-1 : ℝ) ^ n * u) = (-1 : ℝ) ^ n * bandProfile u := by
    rcases Int.even_or_odd n with hn | hn
    · rw [hn.neg_one_zpow, one_mul, one_mul]
    · rw [hn.neg_one_zpow, neg_one_mul, neg_one_mul, bandProfile_neg]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rcases Int.even_or_odd n with hn | hn
    · rw [hn.neg_one_zpow, one_mul]
    · rw [hn.neg_one_zpow]
      norm_num
  refine Prod.ext (Prod.ext rfl ?_) (Subtype.ext ?_)
  · show bandProfile u * Real.cos (k * Real.pi * (s + n)) =
      (-1 : ℝ) ^ n * (bandProfile ((-1 : ℝ) ^ n * u) * Real.cos (k * Real.pi * s))
    rw [ha, Real.cos_add_int_mul_pi, hkn.neg_one_zpow, hf]
    linear_combination (-(bandProfile u * Real.cos (k * Real.pi * s))) * hsq
  · show 1 / 2 + bandProfile u * Real.sin (k * Real.pi * (s + n)) =
      ((flipPow n (halfTwistLift k (s, (-1 : ℝ) ^ n * u)).2 : unitInterval) : ℝ)
    rw [coe_flipPow, ha, Real.sin_add_int_mul_pi, hkn.neg_one_zpow]
    show _ = 1 / 2 + (-1 : ℝ) ^ n *
      (1 / 2 + bandProfile ((-1 : ℝ) ^ n * u) * Real.sin (k * Real.pi * s) - 1 / 2)
    rw [hf]
    linear_combination (-(bandProfile u * Real.sin (k * Real.pi * s))) * hsq

/-- Two points of the strip `ℝ × [-1, 1]` with the same image under a band with an even number
of half twists have first coordinates differing by an integer `n`, and second coordinates equal
up to the sign `(-1) ^ n`. -/
theorem halfTwistBand_eq_of_even {k : ℤ} (hk : Even k) {s t s' t' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (h : halfTwistBand k (s, t) = halfTwistBand k (s', t')) :
    ∃ n : ℤ, s' = s + n ∧ t' = (-1 : ℝ) ^ n * t := by
  obtain ⟨n, hn⟩ := exists_deck_of_cover_eq h
  have hsq : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * t) = t := by
    rcases Int.even_or_odd n with hn | hn
    · rw [hn.neg_one_zpow, one_mul, one_mul]
    · rw [hn.neg_one_zpow]
      ring
  have habs : |(-1 : ℝ) ^ n * t| ≤ 1 := by
    rcases Int.even_or_odd n with hn | hn
    · rwa [hn.neg_one_zpow, one_mul]
    · rwa [hn.neg_one_zpow, neg_one_mul, abs_neg]
  have h2 := halfTwistLift_add_int_of_even hk n s ((-1 : ℝ) ^ n * t)
  rw [hsq, ← hn] at h2
  obtain ⟨h3, h4⟩ := halfTwistLift_injOn k ht' habs h2.symm
  exact ⟨n, h3, h4⟩

/-- **A band with an even number of half twists is a Möbius band.**  For even `k` the band
around the core circle of the Möbius strip with `k` half twists, with its first variable read
modulo `2π`, is a smoothly embedded closed band in the interior of the twisted thickening which
comes back reversed after one turn. -/
theorem isTwistedBandFamily_halfTwistBand {k : ℤ} (hk : Even k) :
    Skein.IsTwistedBandFamily (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
      (fun (_ : Fin 1) (x : ℝ × ℝ) => halfTwistBand k (x.1 / (2 * Real.pi), x.2)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  let Lι : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLι : (fun x : ℝ × ℝ => ((x.1 / (2 * Real.pi), x.2) : ℝ × ℝ)) = Lι := by
    funext x
    simp [Lι, div_eq_inv_mul]
  have hcomp : (fun x : ℝ × ℝ => halfTwistBand k (x.1 / (2 * Real.pi), x.2)) =
      halfTwistBand k ∘ Lι := by
    funext x
    exact congrArg (halfTwistBand k) (congrFun hLι x)
  have hLinj : Function.Injective Lι := by
    intro x y hxy
    have h1 : ((x.1 / (2 * Real.pi), x.2) : ℝ × ℝ) = (y.1 / (2 * Real.pi), y.2) := by
      have := hxy
      rw [← hLι] at this
      exact this
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [div_left_inj' hpi] at h2
    exact Prod.ext h2 h3
  refine ⟨fun _ => ?_, fun _ => Or.inr fun s u => ?_, fun _ s u hu => ?_, ?_,
    fun _ s u _ => isInteriorPoint_halfTwistBand k _⟩
  · rw [hcomp]
    exact (contMDiff_halfTwistBand k).comp Lι.contMDiff
  · show halfTwistBand k ((s + 2 * Real.pi) / (2 * Real.pi), u) =
      halfTwistBand k (s / (2 * Real.pi), -u)
    rw [add_div, div_self hpi, halfTwistBand_add_one_of_even hk]
  · show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
      (fun x : ℝ × ℝ => halfTwistBand k (x.1 / (2 * Real.pi), x.2)) (s, u))
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Lι (s, u) := Lι.mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistBand k)
        (Lι (s, u)) := (contMDiff_halfTwistBand k _).mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistBand k ∘ Lι) (s, u) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistBand k) (Lι (s, u))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Lι (s, u)) := mfderiv_comp (s, u) h2 h1
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Lι (s, u) = Lι := Lι.mfderiv_eq
    have h5 : |(Lι (s, u)).2| ≤ 1 := by
      have : (Lι (s, u)).2 = u := by simp [Lι]
      rw [this]
      exact abs_le.2 hu
    rw [hcomp, h3, h4]
    exact (injective_mfderiv_halfTwistBand k h5).comp hLinj
  · rintro ⟨i, s, t⟩ ⟨hs, ht⟩ ⟨j, s', t'⟩ ⟨hs', ht'⟩ h
    obtain ⟨n, h1, h2⟩ := halfTwistBand_eq_of_even hk (abs_le.2 ht) (abs_le.2 ht') h
    have hs1 : s / (2 * Real.pi) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hpos.le, (div_lt_one hpos).2 hs.2⟩
    have hs2 : s' / (2 * Real.pi) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hs'.1 hpos.le, (div_lt_one hpos).2 hs'.2⟩
    have hn : n = 0 := by
      have h3 : (n : ℝ) < 1 := by linarith [hs1.1, hs2.2]
      have h4 : (-1 : ℝ) < n := by linarith [hs1.2, hs2.1]
      have h5 : n < 1 := by exact_mod_cast h3
      have h6 : -1 < n := by exact_mod_cast h4
      omega
    subst hn
    simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at h1 h2
    have h7 : s' = s := by
      field_simp at h1
      linarith
    exact Prod.ext (Subsingleton.elim i j) (Prod.ext h7.symm h2.symm)

end MoebiusStrip

end Manifold

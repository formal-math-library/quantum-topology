/-
The expansion of Kashaev invariants as a property of the oriented knot.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Hyperbolic.Volume
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.Knot.SphereReflection
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Reversal
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Values
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Reduction to one chirality and one orientation of each knot

`HasKashaevExpansion K oU` is the expansion of the statements at the oriented complement of `K`.
It passes to isotopic knots, to the knot run backwards and to the mirror image, where the
constants become their conjugates (with signs in the coefficients) and `c` becomes `-c`.

## Main definitions

* `VolumeConjecture.Expansion.kashaevValue`: the value of `J_N` of the statements.
* `VolumeConjecture.Expansion.HasKashaevExpansion`

## Main results

* `VolumeConjecture.Expansion.kashaevValue_of_isotopicB`: isotopic knots have the same values.
* `VolumeConjecture.Expansion.hasKashaevExpansion_of_isotopicB`
* `VolumeConjecture.Expansion.hasKashaevExpansion_reverse`
* `VolumeConjecture.Expansion.hasKashaevExpansion_mirror`
* `VolumeConjecture.Expansion.HasKashaevExpansion.six_form`, `.seven_form`: the statements'
  forms
-/

noncomputable section

open scoped Manifold ContDiff Real
open Filter Asymptotics LaurentPolynomial Metric

namespace VolumeConjecture.Expansion

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The value of the coloured Jones polynomial in colour `N` at `T = exp (-2πi/(4N))`. -/
def kashaevValue (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) : ℂ :=
  eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
    (ColoredJones.ofLink K N)

/-- The values of `kashaevValue K` have an expansion to all orders whose rate is the complex
volume of the oriented complement divided by `2π`. -/
def HasKashaevExpansion (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement) : Prop :=
  ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
    2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
    ∀ d : ℕ, 1 ≤ d →
      (fun N : ℕ =>
          kashaevValue K N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
            (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹

/-- The error in powers of `ħ = 2πi/N` in place of powers of `1/N`. -/
theorem isBigO_inv_pow_iff_isBigO_ħ {f : ℕ → ℂ} (d : ℕ) :
    (f =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) ↔
      f =O[atTop] fun N : ℕ => (2 * π * Complex.I / N) ^ (d + 1) := by
  have h : ∀ N : ℕ, ‖(2 * π * Complex.I / N : ℂ) ^ (d + 1)‖ =
      (2 * π) ^ (d + 1) * ((N : ℝ) ^ (d + 1))⁻¹ := fun N => by
    rw [norm_pow, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_pow, div_eq_mul_inv]
    simp
  rw [← isBigO_norm_right (g' := fun N : ℕ => (2 * π * Complex.I / N : ℂ) ^ (d + 1)),
    funext h, isBigO_const_mul_right_iff (by positivity)]

/-- The error of the statement for seven crossings. -/
theorem isBigO_sevenCrossings_form {v e : ℕ → ℂ} {ς w : ℂ} {d : ℕ} (hw : w ≠ 0)
    (h : (fun N : ℕ => v N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) - e N)
      =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) :
    (fun N : ℕ => v N - Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w * e N) =O[atTop]
      fun N : ℕ => ‖Complex.exp (N * ς)‖ * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (d + 1))⁻¹ := by
  have hp : (fun N : ℕ => Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) =O[atTop]
      fun N : ℕ => ‖Complex.exp (N * ς)‖ * (N : ℝ) ^ (3 / 2 : ℝ) := by
    refine IsBigO.of_bound ‖w‖ (Eventually.of_forall fun N => le_of_eq ?_)
    have hN : 0 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hN, abs_of_nonneg (mul_nonneg (norm_nonneg _) hN)]
    ring
  refine (hp.mul h).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) ≠ 0 := by positivity
  rw [mul_sub, mul_div_cancel₀ _
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 hN')) hw)]

/-- The real part of the rate is the volume over `2π`. -/
theorem re_rate {ς : ℂ} {V c : ℝ} (h : 2 * π * ς = V + Complex.I * c) :
    ς.re = V / (2 * π) := by
  have := congrArg Complex.re h
  simp at this
  field_simp
  linarith

/-- The form of the statement for six crossings. -/
theorem HasKashaevExpansion.six_form {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (h : HasKashaevExpansion K oU) :
    ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
      2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
      ∀ d : ℕ, 1 ≤ d →
        (fun N : ℕ =>
            kashaevValue K N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
              (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
          =O[atTop] fun N : ℕ => (2 * π * Complex.I / N) ^ (d + 1) := by
  obtain ⟨ς, c, w, κ, hw, hc, hς, hd⟩ := h
  exact ⟨ς, c, w, κ, hw, hc, hς, fun d hd' => (isBigO_inv_pow_iff_isBigO_ħ d).1 (hd d hd')⟩

/-- The form of the statement for seven crossings. -/
theorem HasKashaevExpansion.seven_form {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (h : HasKashaevExpansion K oU) :
    ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
      2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
      ς.re = (Hyperbolic.volume ↥K.complement).toReal / (2 * π) ∧
      ∀ d : ℕ, 1 ≤ d →
        (fun N : ℕ => kashaevValue K N - Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w *
            (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
          =O[atTop] fun N : ℕ =>
            ‖Complex.exp (N * ς)‖ * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (d + 1))⁻¹ := by
  obtain ⟨ς, c, w, κ, hw, hc, hς, hd⟩ := h
  exact ⟨ς, c, w, κ, hw, hc, hς, re_rate hς,
    fun d hd' => isBigO_sevenCrossings_form hw (hd d hd')⟩

/-- The expansion passes to the complement of an image under a diffeomorphism of the sphere with
equal values, if it preserves orientation. -/
theorem hasKashaevExpansion_of_diffeomorph
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.carrier)
    (hval : ∀ᶠ N in atTop, kashaevValue K' N = kashaevValue K N)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    {oU' : Manifold.Orientation (𝓡 3) ↥K'.complement}
    (hU' : oU'.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (h : HasKashaevExpansion K oU) : HasKashaevExpansion K' oU' := by
  obtain ⟨φ, hφ⟩ := exists_complement_diffeomorph g hg
  obtain ⟨ς, c, w, κ, hw, hc, hς, hd⟩ := h
  refine ⟨ς, c, w, κ, hw,
    isChernSimonsInvariant_of_preserves φ (preserves_complement hgo hφ hU hU') hc, ?_,
    fun d hd' => (hd d hd').congr' ?_ EventuallyEq.rfl⟩
  · rwa [show Hyperbolic.volume ↥K'.complement = Hyperbolic.volume ↥K.complement from
      (Hyperbolic.CompleteStructure.iInf_volume_congr φ.toHomeomorph).symm]
  · filter_upwards [hval] with N hN
    rw [hN]

/-- An expansion with conjugate values. -/
theorem isBigO_conj_expansion {v v' : ℕ → ℂ} {ς w : ℂ} {κ : ℕ → ℂ} {d : ℕ}
    (hv : ∀ᶠ N in atTop, v' N = starRingEnd ℂ (v N))
    (h : (fun N : ℕ => v N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
      (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) :
    (fun N : ℕ => v' N / (Complex.exp (N * starRingEnd ℂ ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) *
        starRingEnd ℂ w) -
      (1 + ∑ i ∈ Finset.Icc 1 d, (-1) ^ i * starRingEnd ℂ (κ i) * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) h
  filter_upwards [hv] with N hN
  rw [one_mul, ← Complex.norm_conj (_ - (1 + ∑ i ∈ Finset.Icc 1 d, κ i * _)), hN]
  refine le_of_eq (congrArg _ ?_)
  simp only [map_sub, map_div₀, map_mul, map_add, map_one, map_sum, map_pow, ← Complex.exp_conj,
    Complex.conj_ofReal, map_natCast, Complex.conj_I, map_ofNat]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((2 : ℂ) * π * -Complex.I / N) = -1 * (2 * π * Complex.I / N) by ring, mul_pow]
  ring

/-- The expansion of the image under a diffeomorphism that reverses orientation, with conjugate
values. -/
theorem hasKashaevExpansion_of_diffeomorph_reverses
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hgo : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.carrier)
    (hval : ∀ᶠ N in atTop, kashaevValue K' N = starRingEnd ℂ (kashaevValue K N))
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    {oU' : Manifold.Orientation (𝓡 3) ↥K'.complement}
    (hU' : oU'.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (h : HasKashaevExpansion K oU) : HasKashaevExpansion K' oU' := by
  obtain ⟨φ, hφ⟩ := exists_complement_diffeomorph g hg
  obtain ⟨ς, c, w, κ, hw, hc, hς, hd⟩ := h
  have hrev : oU.Reverses oU' φ :=
    preserves_complement hgo hφ hU (Manifold.Orientation.preserves_neg_neg_iff.2 hU')
  refine ⟨starRingEnd ℂ ς, -c, starRingEnd ℂ w, fun i => (-1) ^ i * starRingEnd ℂ (κ i),
    by simpa using hw, isChernSimonsInvariant_neg_of_reverses φ hrev hc, ?_,
    fun d hd' => isBigO_conj_expansion hval (hd d hd')⟩
  rw [show Hyperbolic.volume ↥K'.complement = Hyperbolic.volume ↥K.complement from
    (Hyperbolic.CompleteStructure.iInf_volume_congr φ.toHomeomorph).symm]
  have := congrArg (starRingEnd ℂ) hς
  simpa [map_ofNat] using this

/-- Isotopic knots have the same values. -/
theorem kashaevValue_of_isotopicB (h : K.IsotopicB K') (N : ℕ) :
    kashaevValue K' N = kashaevValue K N := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  rw [kashaevValue, kashaevValue, ColoredJones.ofLink_eq_invert_normalized hw hK₀.symm N,
    ColoredJones.ofLink_eq_invert_normalized hw (hK₀.symm.trans h) N]

/-- An orientation of the complement induced from the sphere exists. -/
theorem exists_preserves_subtype_val :
    ∃ oU : Manifold.Orientation (𝓡 3) ↥K.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val :=
  ⟨_, (Manifold.sphereOrientation 3).restrictOpens_preserves K.complement⟩

/-- **The expansion depends only on the isotopy class.** -/
theorem hasKashaevExpansion_of_isotopicB (h : K.IsotopicB K')
    (hK : ∀ oU : Manifold.Orientation (𝓡 3) ↥K.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val → HasKashaevExpansion K oU)
    {oU' : Manifold.Orientation (𝓡 3) ↥K'.complement}
    (hU' : oU'.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    HasKashaevExpansion K' oU' := by
  obtain ⟨g, hgo, hg⟩ := exists_diffeomorph_of_isotopicB h
  obtain ⟨oU, hU⟩ := exists_preserves_subtype_val (K := K)
  exact hasKashaevExpansion_of_diffeomorph hgo hg
    (Eventually.of_forall (kashaevValue_of_isotopicB h)) hU hU' (hK oU hU)

/-- A knot run backwards has the same values. -/
theorem kashaevValue_reverse (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {N : ℕ}
    (hN : 1 ≤ N) :
    kashaevValue K₀.reverse.toSphere N = kashaevValue K₀.toSphere N := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  have hD := hw.closureDiagram_represents
  rw [kashaevValue, kashaevValue,
    eval₂_ofLink_eq_conj (Knot.Link.IsotopicB.refl _) (Or.inl hD) hN,
    eval₂_ofLink_eq_conj (Knot.Link.IsotopicB.refl _) (Or.inr ?_) hN]
  rwa [Knot.Link.toPeriodOne_reverse, Canon.Link.reverse_reverse]

/-- **The expansion of a knot run backwards.** -/
theorem hasKashaevExpansion_reverse {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ oU : Manifold.Orientation (𝓡 3) ↥K₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion K₀.toSphere oU)
    {oU' : Manifold.Orientation (𝓡 3) ↥K₀.reverse.toSphere.complement}
    (hU' : oU'.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    HasKashaevExpansion K₀.reverse.toSphere oU' := by
  obtain ⟨oU, hU⟩ := exists_preserves_subtype_val (K := K₀.toSphere)
  exact hasKashaevExpansion_of_diffeomorph (g := Diffeomorph.refl _ _ _)
    (fun x => Manifold.Orientation.preserves_diffeomorph_refl _ x)
    (by rw [Knot.Link.toSphere_reverse, Knot.Link.carrier_reverse]; exact Set.image_id _)
    ((eventually_ge_atTop 1).mono fun N hN => kashaevValue_reverse K₀ hN) hU hU' (hK oU hU)

/-- The mirror image has the conjugate values. -/
theorem kashaevValue_mirror (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (N : ℕ) :
    kashaevValue K₀.mirror.toSphere N = starRingEnd ℂ (kashaevValue K₀.toSphere N) := by
  obtain ⟨m, w, w₂, L₂, heq, hL₂, hiso⟩ := ColoredJones.exists_isClosure_mk K₀
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
    have := ColoredJones.one_le_of_isClosure (⟨w₂, L₂, heq, hL₂, hiso⟩ :
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    omega⟩
  have h1 : Braid.IsClosure
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (w₂.map fun x => (x.1, !x.2)))) K₀.mirror :=
    ⟨_, L₂.mirror, rfl, hL₂.mirror, Knot.Link.IsotopicB.mirror hiso⟩
  have h2 : Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w₂)) K₀ :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  have hu : (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))⁻¹ =
      Units.map (starRingEnd ℂ : ℂ →* ℂ)
        (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _)) := by
    refine Units.ext ?_
    simp [← Complex.exp_neg, ← Complex.exp_conj, map_ofNat, neg_div]
  rw [kashaevValue, kashaevValue,
    ColoredJones.ofLink_eq_invert_normalized h1 (Knot.Link.IsotopicB.refl _),
    ColoredJones.ofLink_eq_invert_normalized h2 (Knot.Link.IsotopicB.refl _),
    ColoredJones.normalized_mirror, eval₂_invert, hu, ColoredJones.eval₂_conj]

/-- **The expansion of the mirror image.** -/
theorem hasKashaevExpansion_mirror {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ oU : Manifold.Orientation (𝓡 3) ↥K₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion K₀.toSphere oU)
    {oU' : Manifold.Orientation (𝓡 3) ↥K₀.mirror.toSphere.complement}
    (hU' : oU'.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    HasKashaevExpansion K₀.mirror.toSphere oU' := by
  obtain ⟨oU, hU⟩ := exists_preserves_subtype_val (K := K₀.toSphere)
  exact hasKashaevExpansion_of_diffeomorph_reverses (g := Braid.reflectDiffeomorph)
    Braid.reflectDiffeomorph_reverses
    (by rw [Braid.mirror_toSphere_eq_mapDiffeo, Knot.Link.carrier_mapDiffeo])
    (Eventually.of_forall (kashaevValue_mirror K₀)) hU hU' (hK oU hU)

/-- The hyperbolicity of a mirror image. -/
theorem isHyperbolic_mirror {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K₀.toSphere.IsHyperbolic) : K₀.mirror.toSphere.IsHyperbolic := by
  obtain ⟨φ, -⟩ := exists_complement_diffeomorph (L := K₀.toSphere) (L' := K₀.mirror.toSphere)
    Braid.reflectDiffeomorph
    (by rw [Braid.mirror_toSphere_eq_mapDiffeo, Knot.Link.carrier_mapDiffeo])
  exact isHyperbolic_of_homeomorph φ.toHomeomorph h

end VolumeConjecture.Expansion

end

/-
Tests for the spin parts of the quantum SU(2) invariant.
-/
import Canon.WRT.SpinRefinement
import Canon.Kirby.SurgeryMeridian.Sanity
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Hennings.Bracket
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.LinkPoly.HopfCable
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.FurtherNotions.SpinSurface.Models.Restriction
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.Quaternion.KleinTwist
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.ChebyshevQInt
import Canon.Lemmas.WRT.KirbyMelvinCircle
import Canon.Lemmas.WRT.LevelPhaseValue
import Canon.Lemmas.WRT.LinkSumUnique
import Canon.Lemmas.WRT.ParityKink
import Canon.Lemmas.WRT.SpinPartSum
import Canon.Lemmas.WRT.WittenRootValues
import Canon.Lemmas.WRT.WittenValue
import Canon.ReshetikhinTuraev.Refined.Sanity
import Canon.Skein.PeripheralAction.Witnesses.TrefoilValue
import Canon.WRT.KirbyMelvin.Sanity

/-!
# Tests for the spin parts of the quantum `SU(2)` invariant

* On circles the two colours give the sums over the even and over the odd `i`; their sum is the
  Kirby colour.
* Level four: `D = 2` and `ζ = exp(3πi/8)`; on the circle with framing `n` the part without
  characteristic sublink is `1 + (-1)ⁿ` and the other `2 exp(3πi/8)ⁿ`.  So for framing `1` the
  non-characteristic sublink gives `0` and the characteristic one, normalised, the value `1` of
  the 3-sphere.
* The phase has modulus one at every level, `D` is the inverse of Kirby and Melvin's
  `√(2/r) sin(π/r)`, `ζ = exp(3πi(r-2)/(4r))` for every `r ≥ 2`, and
  `ζ = exp(πi/4)` at level three.
* A framed link has one parity-coloured value.  The unknot with framing `n` has at level four
  `1 + (-1)ⁿ` and `2 exp(3πi/8)ⁿ`, and so `0` exactly when the characteristic equation fails.
* The Hopf link with one component in the even colours and one in the odd ones has at level four the
  value `0` exactly when the second component is not a characteristic sublink.
* In the odd colour of level four the left trefoil has its own Jones polynomial and not that of its
  mirror image.
* The spin structure of the 3-sphere has the value `1`; Euclidean space has none.
* A spin structure has the characteristic sublink `C` if it is restricted from the complement of the
  closed surface `F_C` in the 2-handlebody and extends over no component of this surface.  Its spin
  parts are then the brackets with `C` in the odd colours.
* The characteristic sublink of the 3-sphere in the unknot with framing `1` is the whole unknot.  At
  every level divisible by four the even part vanishes there, and the odd part gives the value `1`
  of the empty link.
* Each spin structure of `S¹ × S²` has half of the value of `S¹ × S²`, at every level divisible by
  four.
* The lens space `L(4, 1)` has two spin structures, with the values `exp(3πi/8)` and
  `exp(3πi · 13/8)` at level four, and their sum is the value of the lens space.
* On surgery on an unknot the spin parts add up to the invariant of Blanchet, Habegger, Masbaum and
  Vogel divided by its value `η` at the 3-sphere, at every level divisible by four.
* At Witten's root `η = 1 / D` and `κ = ζ`, so the two definitions agree there.
* The values are the quotients by the brackets of the two unknots, times a power of `D` or of `η`
  whose exponent is the number of zero eigenvalues of the linking matrix.
* In the normalised Kirby colours `ω / D` and `η ω` the values are `δ ^ (-σ)` times the bracket of
  the link, with `δ` the unknot with framing `1` and `σ` the signature.
-/

namespace WRT.SpinRefinementSanity

open scoped Manifold ContDiff Real
open Metric Complex Polynomial

/-- On a diagram without crossings the bracket is a product over the circles. -/
theorem parityColouredSum_of_numCrossings_eq_zero (r : ℕ) (A : ℂˣ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (p : D.Component → ℤˣ) (h : D.numCrossings = 0) :
    parityColouredSum r A D o f p =
      ∏ c, colouredStabilizer A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = p c)
        (f c) := by
  unfold parityColouredSum LinkPoly.multiBracketAt
  rw [LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero A D h]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [D.linking_of_numCrossings_eq_zero o h, sub_zero]
  unfold colouredStabilizer
  congr 1

/-- On one circle the two parts add up to the Kirby colour. -/
theorem parityColouredSum_circle_add (r : ℕ) (A : ℂˣ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) :
    parityColouredSum r A D o f (fun _ => 1) + parityColouredSum r A D o f (fun _ => -1) =
      colouredSum A (Finset.range (r - 1)) D o f := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl, Fintype.card_eq_one_iff] at hc
  obtain ⟨c, hc⟩ := hc
  have : Unique D.Component := ⟨⟨c⟩, hc⟩
  rw [parityColouredSum_of_numCrossings_eq_zero _ _ _ _ _ _ h,
    parityColouredSum_of_numCrossings_eq_zero _ _ _ _ _ _ h,
    colouredSum_of_numCrossings_eq_zero _ _ _ _ _ h, Fintype.prod_unique, Fintype.prod_unique,
    Fintype.prod_unique]
  unfold colouredStabilizer twistedColor
  rw [← eval_add, ← Finset.sum_filter_add_sum_filter_not (Finset.range (r - 1))
    (fun i : ℕ => (-1 : ℤˣ) ^ i = 1)]
  congr 2
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  rcases neg_one_pow_eq_or ℤˣ i with h | h <;> simp [h]

section Four

/-- The part of one parity at the level four on the circle with framing `n`, for a primitive
sixteenth root of unity `A`: `1 + (-1)ⁿ` and `2 (-A³)ⁿ`. -/
theorem colouredStabilizer_parity_four (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) 16) (n : ℤ) :
    colouredStabilizer A ((Finset.range (4 - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = 1) n =
        1 + (-1) ^ n ∧
      colouredStabilizer A ((Finset.range (4 - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = -1) n =
        2 * (-(A : ℂ) ^ 3) ^ n := by
  have h0 : colouredStabilizer A ((Finset.range (4 - 1)).filter
      fun i : ℕ => (-1 : ℤˣ) ^ i = 1) n + colouredStabilizer A ((Finset.range (4 - 1)).filter
      fun i : ℕ => (-1 : ℤˣ) ^ i = -1) n = 1 + 2 * (-(A : ℂ) ^ 3) ^ n + (-1) ^ n := by
    rw [← colouredStabilizer_four A hA n, colouredStabilizer_eq_sum, colouredStabilizer_eq_sum,
      colouredStabilizer_eq_sum, (by decide : (Finset.range (4 - 1)).filter
        (fun i : ℕ => (-1 : ℤˣ) ^ i = 1) = {0, 2}), (by decide : (Finset.range (4 - 1)).filter
        (fun i : ℕ => (-1 : ℤˣ) ^ i = -1) = {1}), (by decide : Finset.range (4 - 1) = {0, 1, 2})]
    simp
    ring
  have h1 : colouredStabilizer A ((Finset.range (4 - 1)).filter
      fun i : ℕ => (-1 : ℤˣ) ^ i = -1) n = 2 * (-(A : ℂ) ^ 3) ^ n := by
    rw [colouredStabilizer_eq_sum, (by decide : (Finset.range (4 - 1)).filter
        (fun i : ℕ => (-1 : ℤˣ) ^ i = -1) = {1}), Finset.sum_singleton]
    have h8 : (A : ℂ) ^ 8 = -1 :=
      pow_two_mul_eq_neg_one (show IsPrimitiveRoot (A : ℂ) (4 * 4) from hA) (by norm_num)
    have hd : (-((A ^ 2 : ℂˣ) : ℂ) - (((A ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ 2 = 2 := by
      have hne : (A : ℂ) ≠ 0 := A.ne_zero
      rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp
      linear_combination h8
    rw [Units.val_zpow_eq_zpow_val]
    simp [twistFactor]
    left
    simpa using hd
  exact ⟨by rw [h1] at h0; linear_combination h0, h1⟩

/-- At level four the circle with framing `n` gives `1 + (-1)ⁿ` in the even colour and
`2 exp(3πi/8)ⁿ` in the odd one. -/
theorem parityColouredSum_four_circle (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (n : ℤ)
    (hf : ∀ c, f c = n) :
    parityColouredSum 4 (wittenRoot 4) D o f (fun _ => 1) = 1 + (-1) ^ n ∧
      parityColouredSum 4 (wittenRoot 4) D o f (fun _ => -1) =
        2 * cexp (3 * π * I / 8) ^ n := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  have h16 : IsPrimitiveRoot (wittenRoot 4 : ℂ) 16 := isPrimitiveRoot_neg_exp (by norm_num)
  have h3 := coe_wittenRoot_four_pow_three
  constructor <;>
    rw [parityColouredSum_of_numCrossings_eq_zero _ _ _ _ _ _ h] <;>
    simp only [hf, Finset.prod_const, Finset.card_univ, hc, pow_one,
      (colouredStabilizer_parity_four _ h16 n).1, (colouredStabilizer_parity_four _ h16 n).2, h3,
      neg_neg]

/-- Value.  At level four `D = 2`. -/
theorem levelNorm_four : levelNorm 4 = 2 := by
  have h : ∑ n ∈ Finset.Icc 1 (4 - 1), levelInteger 4 n ^ 2 = 4 := by
    have hs : Real.sin (π / 4) = √2 / 2 := Real.sin_pi_div_four
    have h3 : Real.sin (π * 3 / 4) = √2 / 2 := by
      rw [show π * 3 / 4 = π - π / 4 by ring, Real.sin_pi_sub, hs]
    have h2 : Real.sin (π * 2 / 4) = 1 := by
      rw [show π * 2 / 4 = π / 2 by ring, Real.sin_pi_div_two]
    rw [(by decide : Finset.Icc 1 (4 - 1) = {1, 2, 3})]
    simp [levelInteger, hs, h2, h3]
    norm_num
  rw [levelNorm, h, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Value.  At level four `ζ = exp(3πi/8)`. -/
theorem levelPhase_four : levelPhase 4 = cexp (3 * π * I / 8) := by
  have hs : Real.sin (π / 4) = √2 / 2 := Real.sin_pi_div_four
  have h3 : Real.sin (π * 3 / 4) = √2 / 2 := by
    rw [show π * 3 / 4 = π - π / 4 by ring, Real.sin_pi_sub, hs]
  have h2 : Real.sin (π * 2 / 4) = 1 := by
    rw [show π * 2 / 4 = π / 2 by ring, Real.sin_pi_div_two]
  have i1 : levelInteger 4 1 ^ 2 = 1 := by simp [levelInteger, hs]
  have i2 : levelInteger 4 2 ^ 2 = 2 := by
    simp [levelInteger, hs, h2]
  have i3 : levelInteger 4 3 ^ 2 = 1 := by simp [levelInteger, hs, h3]
  rw [levelPhase, levelNorm_four, (by decide : Finset.Icc 1 (4 - 1) = {1, 2, 3}),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, i1, i2, i3]
  have e1 : cexp ((((1 : ℕ) : ℂ) ^ 2 - 1) * π * I / (2 * ((4 : ℕ) : ℂ))) = 1 := by simp
  have e2 : ((((2 : ℕ) : ℂ) ^ 2 - 1) * π * I / (2 * ((4 : ℕ) : ℂ))) = 3 * π * I / 8 := by
    push_cast; ring
  have e3 : ((((3 : ℕ) : ℂ) ^ 2 - 1) * π * I / (2 * ((4 : ℕ) : ℂ))) = π * I := by
    push_cast; ring
  rw [e1, e2, e3, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- Value.  The characteristic sublink of the circle with framing `1` gives the value `1` of the
3-sphere in the normalisation of Kirby and Melvin, and the empty sublink gives `0`. -/
theorem normalised_four_circle_one (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 1) :
    ((levelNorm 4 : ℝ) : ℂ) ^ (-(1 : ℤ)) * levelPhase 4 ^ (-(1 : ℤ)) *
        parityColouredSum 4 (wittenRoot 4) D o f (fun _ => -1) = 1 ∧
      parityColouredSum 4 (wittenRoot 4) D o f (fun _ => 1) = 0 := by
  obtain ⟨h0, h1⟩ := parityColouredSum_four_circle D o f h hl 1 hf
  rw [h0, h1, levelNorm_four, levelPhase_four]
  constructor
  · rw [zpow_neg_one, zpow_neg_one, zpow_one]
    have := Complex.exp_ne_zero (3 * π * I / 8)
    push_cast
    field_simp
  · norm_num

end Four

/-- A link with no components has the value `1`. -/
theorem isParityColouredValue_empty (r : ℕ) (A : ℂˣ) (d : Fin 0 → ℤˣ) :
    IsParityColouredValue r A
      (⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) d 1 := by
  obtain ⟨o⟩ := (Diagram.FramedDiagramSanity.circles 0).nonempty_orientation
  obtain ⟨e', hd⟩ := Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unlink 0
    (fun i => i.elim0) o
  obtain ⟨K, D, comp, par, e, hiso, hproj, hmark, hcomp, hfr⟩ := hd
  refine ⟨_, o, _, e, ⟨e.bijective, K, D, comp, par, hiso, hproj, hmark, hcomp, hfr⟩, ?_⟩
  rw [parityColouredSum_of_numCrossings_eq_zero r A _ o _ _ rfl]
  have := e.isEmpty
  exact (Fintype.prod_empty _).symm

/-- A link with no components has no value other than `1`. -/
theorem eq_one_of_isParityColouredValue_empty (r : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (d : Fin 0 → ℤˣ)
    (F : ℂ) (h : IsParityColouredValue r A L d F) : F = 1 := by
  obtain ⟨D, o, f, e, hd, rfl⟩ := h
  have : IsEmpty D.Component := (Equiv.ofBijective e hd.1).isEmpty
  have h0 : D.numCrossings = 0 := by
    by_contra h
    exact isEmptyElim (D.componentOf ((⟨0, by omega⟩ : Fin D.numCrossings), 0))
  rw [parityColouredSum_of_numCrossings_eq_zero r A D o f _ h0, Fintype.prod_empty]

/-- So a link with no components does not have the value `0`. -/
theorem not_isParityColouredValue_empty_zero (r : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (d : Fin 0 → ℤˣ) : ¬ IsParityColouredValue r A L d 0 := fun h =>
  zero_ne_one (eq_one_of_isParityColouredValue_empty r A L d 0 h)

/-- Example.  The spin structure of the 3-sphere has the value `1`, at every level and every
unit. -/
theorem values_sphere [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)] (r : ℕ)
    (A : ℂˣ) {p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀) :
    IsKirbyMelvinSpinValue r σ 1 ∧ IsSpinPartValue r A σ 1 := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_sphere L
  have hs : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature = 0 :=
    Matrix.signature_of_isEmpty _
  exact ⟨⟨0, L, T, g, fun i => i.elim0, 1, hT, fun i => i.elim0,
      isParityColouredValue_empty r _ _, by simp [hs]⟩,
    ⟨0, L, T, g, fun i => i.elim0, 1, hT, fun i => i.elim0,
      isParityColouredValue_empty r A _, by simp [hs]⟩⟩

/-- Example.  The 3-sphere has a spin structure, with the value `1`. -/
theorem exists_spinPartValue_sphere :
    ∀ [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)] (r : ℕ) (A : ℂˣ),
    ∃ (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀),
      IsSpinPartValue r A σ 1 := by
  intro _ r A
  have h1 : (1 : Quaternion ℝ) ∈ sphere (0 : Quaternion ℝ) 1 := by simp
  obtain ⟨y⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  let p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3) :=
    (Manifold.ClosedBall.sphereFrameHomeomorph 3).symm
      (Manifold.ClosedBall.SphereFrames.ofPair (Quaternion.adPairCover ⟨1, h1⟩, y))
  obtain ⟨-, ⟨σ⟩⟩ :=
    Nat.card_eq_one_iff_unique.1 (Manifold.SpinStructureB.natCard_sphere_three p₀)
  exact ⟨p₀, σ, (values_sphere r A σ).2⟩

/-- Example.  The 3-sphere has a spin structure, with the value `1` at every level in the
normalisation of Kirby and Melvin. -/
theorem exists_kirbyMelvinSpinValue_sphere :
    ∀ [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)] (r : ℕ),
      ∃ (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
        (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀),
        IsKirbyMelvinSpinValue r σ 1 := by
  intro _ r
  obtain ⟨p₀, σ, -⟩ := exists_spinPartValue_sphere r 1
  exact ⟨p₀, σ, (values_sphere r 1 σ).1⟩

/-- Euclidean space has no spin part, in either normalisation. -/
theorem not_values_euclideanSpace (r : ℕ) (A : ℂˣ) (z : ℂ)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀) :
    ¬ IsKirbyMelvinSpinValue r σ z ∧ ¬ IsSpinPartValue r A σ z := by
  constructor <;> rintro ⟨m, L, T, g, d, F, hT, -⟩ <;>
    exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace L T o g hT

section Phase

/-- At Witten's root the squares of the loop values of the colours are those of the quantum
integers. -/
theorem eval_S_wittenRoot (r i : ℕ) (hs : Real.sin (π / r) ≠ 0) :
    (Chebyshev.S ℂ i).eval (-((wittenRoot r ^ 2 : ℂˣ) : ℂ) - ((wittenRoot r ^ 2)⁻¹ : ℂˣ)) ^ 2 =
      ((levelInteger r (i + 1) ^ 2 : ℝ) : ℂ) := by
  have hx : -((wittenRoot r ^ 2 : ℂˣ) : ℂ) - ((wittenRoot r ^ 2)⁻¹ : ℂˣ) =
      -(2 * Complex.cos ((π / r : ℝ) : ℂ)) := by
    have h := wittenRoot_mul_self_add_inv r
    rw [sq, mul_inv, Units.val_mul, Units.val_mul, ← Complex.ofReal_cos]
    push_cast at h ⊢
    linear_combination -h
  have hc : Complex.sin ((π / r : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.2 hs
  have h := Polynomial.Chebyshev.S_two_mul_complex_cos ((π : ℂ) - ((π / r : ℝ) : ℂ)) i
  rw [Complex.cos_pi_sub, Complex.sin_pi_sub, mul_neg] at h
  rw [hx, eq_div_of_mul_eq hc h, levelInteger, div_pow]
  have hsq : Complex.sin (((i : ℤ) + 1) * ((π : ℂ) - ((π / r : ℝ) : ℂ))) ^ 2 =
      ((Real.sin (π * (i + 1 : ℕ) / r) : ℝ) : ℂ) ^ 2 := by
    rw [mul_sub, Complex.sin_sub, show (((i : ℤ) : ℂ) + 1) * π = ((i + 1 : ℕ) : ℤ) * π by simp,
      Complex.sin_int_mul_pi, zero_mul, zero_sub, neg_sq, mul_pow, Complex.ofReal_sin]
    have : Complex.cos ((((i + 1 : ℕ) : ℤ) : ℂ) * π) ^ 2 = 1 := by
      rw [Complex.cos_sq', Complex.sin_int_mul_pi]; simp
    rw [this, one_mul]
    congr 2
    push_cast
    ring
  rw [hsq]
  push_cast
  rw [div_pow]

/-- The unknot with framing `ε` coloured by the whole Kirby colour. -/
theorem colouredStabilizer_wittenRoot (r : ℕ) (hr : 2 ≤ r) (ε : ℤ) :
    colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) ε =
      ∑ n ∈ Finset.Icc 1 (r - 1), ((levelInteger r n ^ 2 : ℝ) : ℂ) *
        cexp (((n : ℂ) ^ 2 - 1) * π * I / (2 * r)) ^ ε := by
  have hs : Real.sin (π / r) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [Real.pi_pos]
  rw [colouredStabilizer_eq_sum, Finset.range_eq_Ico,
    show Finset.Icc 1 (r - 1) = Finset.Ico (0 + 1) (r - 1 + 1) by rfl,
    ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_S_wittenRoot r i hs, Units.val_zpow_eq_zpow_val]
  congr 2
  rw [twistFactor, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    coe_wittenRoot,
    neg_pow, Units.val_neg, Units.val_one, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, ?_⟩,
    one_mul, ← Complex.exp_nat_mul]
  · congr 1
    push_cast
    ring
  · exact (i + i * (i + 2)) / 2
  · have : Even (i + i * (i + 2)) := by
      rw [show i + i * (i + 2) = i * (i + 1) + 2 * i by ring]
      exact (Nat.even_mul_succ_self i).add (even_two_mul i)
    obtain ⟨j, hj⟩ := this
    omega

/-- The number `D` is positive at every level `r ≥ 2`. -/
theorem levelNorm_pos {r : ℕ} (hr : 2 ≤ r) : 0 < levelNorm r := by
  rw [levelNorm, Real.sqrt_pos]
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, ?_⟩
  have hs : 0 < Real.sin (π / r) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [Real.pi_pos]
  simp [levelInteger, hs.ne']

/-- The product with the real positive `D` is the unknot with framing `1` in the Kirby colour. -/
theorem levelNorm_mul_levelPhase {r : ℕ} (hr : 2 ≤ r) :
    ((levelNorm r : ℝ) : ℂ) * levelPhase r =
      colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 := by
  rw [levelPhase, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (levelNorm_pos hr).ne'),
    colouredStabilizer_wittenRoot r hr]
  simp only [zpow_one]

/-- The square of `D` is the unknot with framing `0` in the Kirby colour. -/
theorem levelNorm_sq {r : ℕ} (hr : 2 ≤ r) :
    ((levelNorm r : ℝ) : ℂ) ^ 2 =
      colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 0 := by
  rw [colouredStabilizer_wittenRoot r hr, ← Complex.ofReal_pow, levelNorm,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp

/-- At every level `r ≥ 2` the phase has modulus one. -/
theorem norm_levelPhase {r : ℕ} (hr : 2 ≤ r) : ‖levelPhase r‖ = 1 := by
  have hA := isPrimitiveRoot_neg_exp (r := r) (by omega)
  have hm := colouredStabilizer_one_mul_neg_one (wittenRoot r) hr hA
  have hconj : colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) (-1) =
      (starRingEnd ℂ) (colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1) := by
    rw [colouredStabilizer_wittenRoot r hr, colouredStabilizer_wittenRoot r hr, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [zpow_one, zpow_neg_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 2
    simp [map_div₀, Complex.conj_I, neg_div, map_sub, map_ofNat]
  rw [hconj, ← levelNorm_sq hr, ← levelNorm_mul_levelPhase hr, Complex.mul_conj,
    ← Complex.ofReal_pow, Complex.ofReal_inj, Complex.normSq_eq_norm_sq, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (levelNorm_pos hr).le] at hm
  have h := (pow_left_inj₀ (mul_nonneg (levelNorm_pos hr).le (norm_nonneg _))
    (levelNorm_pos hr).le two_ne_zero).1 hm
  exact mul_left_cancel₀ (levelNorm_pos hr).ne' (h.trans (mul_one _).symm)

/-- The number `D` is the inverse of Kirby and Melvin's `b = √(2/r) sin(π/r)`. -/
theorem levelNorm_eq_inv {r : ℕ} (hr : 2 ≤ r) :
    levelNorm r = (√(2 / r) * Real.sin (π / r))⁻¹ := by
  have hb : 0 < √(2 / (r : ℝ)) * Real.sin (π / r) := sqrt_mul_sin_pos hr
  have h := sq_sqrt_mul_sin_mul_colouredStabilizer_zero (wittenRoot r) hr
    (isPrimitiveRoot_neg_exp (r := r) (by omega)) (neg_exp_sq r)
  rw [← levelNorm_sq hr, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_eq_one, ← mul_pow] at h
  exact eq_inv_of_mul_eq_one_left (((sq_eq_one_iff.1 h).resolve_right fun h' => by
    nlinarith [mul_pos hb (levelNorm_pos hr)]).symm ▸ mul_comm _ _)

/-- Value.  At the level three `ζ = exp(πi/4)`, Kirby and Melvin's `exp(3πi(r - 2)/(4r))`. -/
theorem levelPhase_three : levelPhase 3 = cexp (π * I / 4) := by
  have h : levelNorm 3 = √2 := by
    rw [levelNorm_eq_inv (by norm_num), sqrt_mul_sin_three, inv_inv]
  have hs : Real.sin (π / (3 : ℕ)) = √3 / 2 := by norm_num [Real.sin_pi_div_three]
  have hs2 : Real.sin (π * ((2 : ℕ) : ℝ) / (3 : ℕ)) = √3 / 2 := by
    rw [show π * ((2 : ℕ) : ℝ) / (3 : ℕ) = π - π / (3 : ℕ) by push_cast; ring, Real.sin_pi_sub, hs]
  have i1 : levelInteger 3 1 = 1 := by simp [levelInteger]
  have i2 : levelInteger 3 2 = 1 := by rw [levelInteger, hs, hs2]; field_simp
  rw [levelPhase, h, (by decide : Finset.Icc 1 (3 - 1) = {1, 2}),
    Finset.sum_pair (by decide), i1, i2]
  have e1 : cexp ((((1 : ℕ) : ℂ) ^ 2 - 1) * π * I / (2 * ((3 : ℕ) : ℂ))) = 1 := by simp
  have e2 : cexp ((((2 : ℕ) : ℂ) ^ 2 - 1) * π * I / (2 * ((3 : ℕ) : ℂ))) = I := by
    rw [show (((2 : ℕ) : ℂ) ^ 2 - 1) * π * I / (2 * ((3 : ℕ) : ℂ)) = ((π / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [e1, e2, show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun e => by simp [e] at h2
  push_cast
  field_simp
  linear_combination (-(1 + I)) * h2

/-- Value.  At every level `r ≥ 2` the phase is Kirby and Melvin's `exp(3πi(r - 2)/(4r))`. -/
theorem levelPhase_closedForm {r : ℕ} (hr : 2 ≤ r) :
    levelPhase r = cexp (3 * π * I * ((r : ℂ) - 2) / (4 * r)) :=
  levelPhase_eq_exp hr

/-- Non-example.  Below the levels that are meant the phase is `0`, and so not of modulus one. -/
theorem levelPhase_of_le_one {r : ℕ} (hr : r ≤ 1) : levelPhase r = 0 := by
  rw [levelPhase, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]

/-- At Witten's root BHMV's `η` is `1 / D`. -/
theorem eta_wittenRoot {r : ℕ} (hr : 2 ≤ r) :
    eta (2 * r) (wittenRoot r) = ((levelNorm r : ℝ) : ℂ)⁻¹ := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have h2 : ((wittenRoot r : ℂˣ) : ℂ) ^ 2 - (((wittenRoot r)⁻¹ : ℂˣ) : ℂ) ^ 2 =
      2 * I * (Real.sin (π / r) : ℝ) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, coe_wittenRoot, neg_exp_sq, ← Complex.exp_neg,
      show π * I / r = ((π / r : ℝ) : ℂ) * I by push_cast; ring, ← neg_mul, Complex.exp_mul_I,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  have hs : √(2 / (r : ℝ)) * √((2 * r : ℕ) : ℝ) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show (2 / (r : ℝ)) * ((2 * r : ℕ) : ℝ) = 2 ^ 2 by
      push_cast; field_simp, Real.sqrt_sq (by norm_num)]
  have hp : ((√((2 * r : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 fun e => ?_
    rw [e, mul_zero] at hs
    norm_num at hs
  rw [eta, h2, levelNorm_eq_inv hr, Complex.ofReal_inv, inv_inv, Complex.ofReal_mul,
    div_eq_iff (mul_ne_zero Complex.I_ne_zero hp)]
  have hs' := congrArg (fun x : ℝ => (x : ℂ)) hs
  push_cast at hs' ⊢
  linear_combination (-(I * Complex.sin ((π : ℂ) / r))) * hs'

/-- At Witten's root BHMV's `κ` is the phase `ζ`, the unknot with framing `1` in the colour
`ω / D`, which is the number that Blanchet calls `δ`. -/
theorem kappa_wittenRoot {r : ℕ} (hr : 2 ≤ r) :
    kappa (2 * r) (wittenRoot r) = levelPhase r := by
  rw [kappa, eta_wittenRoot hr, levelColours, if_pos (even_two_mul r),
    Nat.mul_div_cancel_left r (by norm_num), ← levelNorm_mul_levelPhase hr,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (levelNorm_pos hr).ne')]

/-- The two definitions agree: at Witten's root the spin part is that of Kirby and Melvin. -/
theorem isSpinPartValue_wittenRoot_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {r : ℕ} (hr : 2 ≤ r) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀) (z : ℂ) :
    IsSpinPartValue r (wittenRoot r) σ z ↔ IsKirbyMelvinSpinValue r σ z := by
  have h : ∀ (m : ℕ) (s : ℤ) (F : ℂ), levelPhase r ^ s * (((levelNorm r : ℝ) : ℂ)⁻¹ ^ m * F) =
      ((levelNorm r : ℝ) : ℂ) ^ (-(m : ℤ)) * levelPhase r ^ s * F := fun m s F => by
    rw [zpow_neg, zpow_natCast, inv_pow]
    ring
  simp only [IsSpinPartValue, IsKirbyMelvinSpinValue, eta_wittenRoot hr, kappa_wittenRoot hr, h]

end Phase

/-- For numbers `x` and `y` standing for the unknots with framings `±1`, the factor
`η ^ m κ ^ (q - p)` turns `F` into `F / (x ^ p * y ^ q)` up to `η ^ (m - p - q)`. -/
theorem phase_eq_quotient {x y η κ : ℂ} (hη : η ≠ 0) (hκ : κ ≠ 0) (hx : η * x = κ)
    (hy : η * y = κ⁻¹) (m p q : ℕ) (F : ℂ) :
    η ^ (m : ℤ) * κ ^ (-((p : ℤ) - q)) * F =
      F / (x ^ p * y ^ q) * η ^ ((m : ℤ) - p - q) := by
  obtain rfl : x = κ / η := by rw [← hx]; field_simp
  obtain rfl : y = κ⁻¹ / η := by rw [← hy]; field_simp
  simp only [neg_sub, zpow_sub₀ hκ, zpow_sub₀ hη, zpow_natCast, div_pow, inv_pow]
  field_simp

/-- BHMV's `η` is an inverse square root of the unknot with framing `0` in the Kirby colour. -/
theorem sq_eta_mul_colouredStabilizer_zero {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    eta (2 * r) A ^ 2 * colouredStabilizer A (Finset.range (r - 1)) 0 = 1 := by
  have h := sq_mul_colouredStabilizer_zero A hr hA
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs : ((√((2 * r : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 2 * r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [eta, div_pow, mul_pow, Complex.I_sq, hs, div_mul_eq_mul_div, h]
  field_simp

section Normalisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {r : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {p₀ : Manifold.OrientedFrameBundle o}

/-- The quotient by the unknots. A value in the normalisation of Kirby and Melvin is `D ^ (-ν)`
times the number of Beliakova, Blanchet and Contreras: the bracket divided by the unknots with
framings `±1`, as many of each as the linking matrix has positive and negative eigenvalues, where
`ν` counts its zero eigenvalues. -/
theorem isKirbyMelvinSpinValue_iff_quotient (hr : 2 ≤ r)
    (σ : Manifold.SpinStructureB o p₀) (z : ℂ) : IsKirbyMelvinSpinValue r σ z ↔
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → ℤˣ) (F : ℂ) (p q : ℕ),
        Kirby.IsSurgeryExterior L T M o g ∧ IsCharacteristicSublink σ g T d ∧
          IsParityColouredValue r (wittenRoot r) L d F ∧
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia = p ∧
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = q ∧
          z = F / (colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 ^ p *
              colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) (-1) ^ q) *
            ((levelNorm r : ℝ) : ℂ)⁻¹ ^ ((m : ℤ) - p - q) := by
  have hD : ((levelNorm r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (levelNorm_pos hr).ne'
  have hζ : levelPhase r ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_levelPhase hr]; norm_num)
  have h1 : ((levelNorm r : ℝ) : ℂ)⁻¹ *
      colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 = levelPhase r := by
    rw [← levelNorm_mul_levelPhase hr, inv_mul_cancel_left₀ hD]
  have h2 : ((levelNorm r : ℝ) : ℂ)⁻¹ *
      colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) (-1) = (levelPhase r)⁻¹ := by
    have h := colouredStabilizer_one_mul_neg_one (wittenRoot r) hr
      (isPrimitiveRoot_neg_exp (by omega))
    rw [← levelNorm_sq hr, ← levelNorm_mul_levelPhase hr] at h
    refine eq_inv_of_mul_eq_one_left (mul_left_cancel₀ (pow_ne_zero 2 hD) ?_)
    rw [mul_one]
    refine Eq.trans ?_ h
    field_simp
  have key : ∀ (m p q : ℕ) (F : ℂ), ((levelNorm r : ℝ) : ℂ) ^ (-(m : ℤ)) *
      levelPhase r ^ (-((p : ℤ) - q)) * F = F /
        (colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 ^ p *
          colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) (-1) ^ q) *
        ((levelNorm r : ℝ) : ℂ)⁻¹ ^ ((m : ℤ) - p - q) := fun m p q F => by
    rw [← phase_eq_quotient (inv_ne_zero hD) hζ h1 h2 m p q F, inv_zpow']
  constructor
  · rintro ⟨m, L, T, g, d, F, hT, hd, hF, rfl⟩
    exact ⟨m, L, T, g, d, F, _, _, hT, hd, hF, rfl, rfl, key _ _ _ _⟩
  · rintro ⟨m, L, T, g, d, F, _, _, hT, hd, hF, rfl, rfl, rfl⟩
    exact ⟨m, L, T, g, d, F, hT, hd, hF, (key _ _ _ _).symm⟩

/-- Blanchet's formula.  A value in the normalisation of Kirby and Melvin is
`δ ^ (-σ) ⟨L(ω̃_(d 1), …, ω̃_(d m))⟩`: the components carry the parts of the normalised Kirby colour
`ω̃ = D⁻¹ ω`, `σ` is the signature of the linking matrix and `δ` is the unknot with framing `1` in
the colour `ω̃`. -/
theorem isKirbyMelvinSpinValue_iff_normalisedColour (hr : 2 ≤ r) (σ : Manifold.SpinStructureB o p₀)
    (z : ℂ) :
    IsKirbyMelvinSpinValue r σ z ↔
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → ℤˣ) (P : Diagram.PD) (q : P.Orientation) (f : P.Component → ℤ)
        (e : P.Component → Fin m),
        Kirby.IsSurgeryExterior L T M o g ∧ IsCharacteristicSublink σ g T d ∧
          IsFramedDiagramVia P q f e L ∧
          z = (((levelNorm r : ℝ) : ℂ)⁻¹ *
                colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1) ^
              (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) *
            LinkPoly.multiBracketAt (wittenRoot r) P fun c => C ((levelNorm r : ℝ) : ℂ)⁻¹ *
              twistedColor (wittenRoot r)
                ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = d (e c))
                (f c - P.linking q c c) := by
  have hD : ((levelNorm r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (levelNorm_pos hr).ne'
  have hδ : ((levelNorm r : ℝ) : ℂ)⁻¹ *
      colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 = levelPhase r := by
    rw [← levelNorm_mul_levelPhase hr, inv_mul_cancel_left₀ hD]
  have hs : ∀ (a : ℂ) (P : Diagram.PD) (p : P.Component → ℂ[X]),
      LinkPoly.multiBracketAt (wittenRoot r) P (fun c => C a * p c) =
        a ^ Fintype.card P.Component * LinkPoly.multiBracketAt (wittenRoot r) P p := fun a P p => by
    rw [← LinkPoly.multiBracketAt_of_subset _ P _ (fun c => (p c).support) fun c => by
      rw [C_mul']; exact support_smul a (p c), LinkPoly.multiBracketAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [coeff_C_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
  have hc : ∀ {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {P : Diagram.PD} {q : P.Orientation} {f : P.Component → ℤ} {e : P.Component → Fin m},
      IsFramedDiagramVia P q f e L → Fintype.card P.Component = m := fun he => by
    rw [Fintype.card_congr (Equiv.ofBijective _ he.1), Fintype.card_fin]
  constructor
  · rintro ⟨m, L, T, g, d, F, hT, hd, ⟨P, q, f, e, he, rfl⟩, rfl⟩
    refine ⟨m, L, T, g, d, P, q, f, e, hT, hd, he, ?_⟩
    rw [hs, hc he, hδ, inv_pow, parityColouredSum, zpow_neg _ (m : ℤ), zpow_natCast]
    ring
  · rintro ⟨m, L, T, g, d, P, q, f, e, hT, hd, he, rfl⟩
    refine ⟨m, L, T, g, d, _, hT, hd, ⟨P, q, f, e, he, rfl⟩, ?_⟩
    rw [hs, hc he, hδ, inv_pow, parityColouredSum, zpow_neg _ (m : ℤ), zpow_natCast]
    ring

/-- The quotient by the unknots, at a primitive `4r`-th root of unity. The values are `η ^ ν` times
that quotient. -/
theorem isSpinPartValue_iff_quotient (hr : 2 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (σ : Manifold.SpinStructureB o p₀) (z : ℂ) :
    IsSpinPartValue r A σ z ↔
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → ℤˣ) (F : ℂ) (p q : ℕ),
        Kirby.IsSurgeryExterior L T M o g ∧ IsCharacteristicSublink σ g T d ∧
          IsParityColouredValue r A L d F ∧
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia = p ∧
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = q ∧
          z = F / (colouredStabilizer A (Finset.range (r - 1)) 1 ^ p *
              colouredStabilizer A (Finset.range (r - 1)) (-1) ^ q) *
            eta (2 * r) A ^ ((m : ℤ) - p - q) := by
  have hl : levelColours (2 * r) = Finset.range (r - 1) := by
    rw [levelColours, if_pos (even_two_mul r), Nat.mul_div_cancel_left r (by norm_num)]
  have h1 : eta (2 * r) A * colouredStabilizer A (Finset.range (r - 1)) 1 = kappa (2 * r) A := by
    rw [kappa, hl]
  have h0 := sq_eta_mul_colouredStabilizer_zero hr hA
  have hη : eta (2 * r) A ≠ 0 := fun h => by simp [h] at h0
  have h2 : eta (2 * r) A * colouredStabilizer A (Finset.range (r - 1)) (-1) =
      (kappa (2 * r) A)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h1, ← h0, ← colouredStabilizer_one_mul_neg_one A hr hA]
    ring
  have hκ : kappa (2 * r) A ≠ 0 := by
    rw [← h1]
    exact mul_ne_zero hη (colouredStabilizer_one_ne_zero A hr hA)
  have key : ∀ (m p q : ℕ) (F : ℂ), kappa (2 * r) A ^ (-((p : ℤ) - q)) * (eta (2 * r) A ^ m * F) =
      F / (colouredStabilizer A (Finset.range (r - 1)) 1 ^ p *
        colouredStabilizer A (Finset.range (r - 1)) (-1) ^ q) *
          eta (2 * r) A ^ ((m : ℤ) - p - q) := fun m p q F => by
    rw [← phase_eq_quotient hη hκ h1 h2 m p q F, zpow_natCast]
    ring
  constructor
  · rintro ⟨m, L, T, g, d, F, hT, hd, hF, rfl⟩
    exact ⟨m, L, T, g, d, F, _, _, hT, hd, hF, rfl, rfl, key _ _ _ _⟩
  · rintro ⟨m, L, T, g, d, F, _, _, hT, hd, hF, rfl, rfl, rfl⟩
    exact ⟨m, L, T, g, d, F, hT, hd, hF, (key _ _ _ _).symm⟩

/-- Blanchet's formula.  Let `ω̃ = η ω` and let `δ` be the unknot with framing `1` in the colour
`ω̃`.  The values are the numbers `δ ^ (-σ) ⟨L(ω̃_(d 1), …, ω̃_(d m))⟩`. -/
theorem exists_isSpinPartValue_iff_normalisedColour (r : ℕ) (A : ℂˣ) :
    ∃ δ : ℂ, δ = eta (2 * r) A * colouredStabilizer A (Finset.range (r - 1)) 1 ∧
      ∀ (σ : Manifold.SpinStructureB o p₀) (z : ℂ), IsSpinPartValue r A σ z ↔
        ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
          (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
          (d : Fin m → ℤˣ) (P : Diagram.PD) (q : P.Orientation) (f : P.Component → ℤ)
          (e : P.Component → Fin m),
          Kirby.IsSurgeryExterior L T M o g ∧ IsCharacteristicSublink σ g T d ∧
            IsFramedDiagramVia P q f e L ∧
            z = δ ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) *
              LinkPoly.multiBracketAt A P fun c => C (eta (2 * r) A) * twistedColor A
                ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = d (e c))
                (f c - P.linking q c c) := by
  have hδ : kappa (2 * r) A = eta (2 * r) A * colouredStabilizer A (Finset.range (r - 1)) 1 := by
    rw [kappa, levelColours, if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos]
  have hc : ∀ {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {P : Diagram.PD} {q : P.Orientation} {f : P.Component → ℤ} {e : P.Component → Fin m},
      IsFramedDiagramVia P q f e L → Fintype.card P.Component = m := fun he => by
    rw [Fintype.card_congr (Equiv.ofBijective _ he.1), Fintype.card_fin]
  refine ⟨_, hδ, fun σ z => ?_⟩
  constructor
  · rintro ⟨m, L, T, g, d, F, hT, hd, ⟨P, q, f, e, he, rfl⟩, rfl⟩
    refine ⟨m, L, T, g, d, P, q, f, e, hT, hd, he, ?_⟩
    rw [LinkPoly.multiBracketAt_C_mul, Finset.prod_const, Finset.card_univ, hc he,
      parityColouredSum]
  · rintro ⟨m, L, T, g, d, P, q, f, e, hT, hd, he, rfl⟩
    refine ⟨m, L, T, g, d, _, hT, hd, ⟨P, q, f, e, he, rfl⟩, ?_⟩
    rw [LinkPoly.multiBracketAt_C_mul, Finset.prod_const, Finset.card_univ, hc he,
      parityColouredSum]

end Normalisation

section Value

/-- The parity colouring as one sum over all colours. -/
theorem twistedColor_parity (r : ℕ) (A : ℂˣ) (ε : ℤˣ) (k : ℤ) :
    twistedColor A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = ε) k =
      ∑ i ∈ Finset.range (r - 1), Polynomial.C (if (-1 : ℤˣ) ^ i = ε then
        (Chebyshev.S ℂ i).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) *
          ((twistFactor A i ^ k : ℂˣ) : ℂ) else 0) * Chebyshev.S ℂ i := by
  rw [twistedColor, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The value does not depend on the diagram. -/
theorem isParityColouredValue_unique (r : ℕ) (A : ℂˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (d : Fin m → ℤˣ) (F F' : ℂ) (h : IsParityColouredValue r A L d F)
    (h' : IsParityColouredValue r A L d F') : F = F' := by
  classical
  obtain ⟨P, o, f, e, ⟨hb, K, D, comp, par, hK, hD, hM, he, hf⟩, rfl⟩ := h
  obtain ⟨P', o', f', e', ⟨hb', K', D', comp', par', hK', hD', hM', he', hf'⟩, rfl⟩ := h'
  have hiso : K.IsotopicB K' := Knot.Link.isotopic_of_isotopic_toSphere (hK.symm.trans hK')
  have key : ∀ {Q : Diagram.PD} (oQ : Q.Orientation) (g : Q.Component → ℤ)
      (ε : Q.Component ≃ Fin m), (∀ c, g c = L.framing (ε c)) →
      parityColouredSum r A Q oQ g (fun c => d (ε c)) =
        ∑ j ∈ Fintype.piFinset fun _ : Fin m => Finset.range (r - 1),
          (∏ i, if (-1 : ℤˣ) ^ j i = d i then
              (Chebyshev.S ℂ (j i)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) else 0) *
            ((∏ i, ((twistFactor A (j i) ^
                (L.framing i - Q.linking oQ (ε.symm i) (ε.symm i)) : ℂˣ) : ℂ)) *
              LinkPoly.multiBracketAt A Q fun c => Chebyshev.S ℂ (j (ε c))) := by
    intro Q oQ g ε hg
    unfold parityColouredSum
    simp only [twistedColor_parity]
    rw [LinkPoly.multiBracketAt_sum_C_mul A Q (Finset.range (r - 1)) (fun c i =>
      if (-1 : ℤˣ) ^ i = d (ε c) then
        (Chebyshev.S ℂ i).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) *
          ((twistFactor A i ^ (g c - Q.linking oQ c c) : ℂˣ) : ℂ) else 0)
      fun i => Chebyshev.S ℂ i]
    refine Finset.sum_equiv (Equiv.arrowCongr ε (Equiv.refl ℕ)) (fun j => ?_) fun j _ => ?_
    · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
      exact ⟨fun hj i => hj _, fun hj c => by simpa using hj (ε c)⟩
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
      Equiv.symm_apply_apply]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Fintype.prod_equiv ε _ _ fun c => ?_
    simp only [hg, Equiv.symm_apply_apply]
    split_ifs <;> simp
  let ε := Equiv.ofBijective e hb
  let ε' := Equiv.ofBijective e' hb'
  rw [show (fun c => d (e c)) = fun c => d (ε c) from rfl,
    show (fun c => d (e' c)) = fun c => d (ε' c) from rfl, key o f ε hf, key o' f' ε' hf']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prod_mul_multiBracketAt_chebyshevS_eq A hM (e := ε) he hD hM' (e' := ε') he' hD' hiso j]

/-- On the unknot the value is the circle coloured by the part of the parity. -/
theorem isParityColouredValue_unknot_iff : ∀ (r : ℕ) (A : ℂˣ) (n : ℤ) (d : Fin 1 → ℤˣ) (F : ℂ),
    IsParityColouredValue r A
      (⟨(Knot.unlink 1).toSphere, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔
      F = colouredStabilizer A
        ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = d 0) n := by
  intro r A n d
  obtain ⟨o⟩ := (Diagram.FramedDiagramSanity.circles 1).nonempty_orientation
  obtain ⟨e₀, hd⟩ := Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unlink 1 (fun _ => n) o
  obtain ⟨K, D, comp, par, e, hiso, hproj, hmark, hcomp, hfr⟩ := hd
  have key : IsParityColouredValue r A
      (⟨(Knot.unlink 1).toSphere, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d
      (colouredStabilizer A
        ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = d 0) n) := by
    refine ⟨_, o, _, e, ⟨e.bijective, K, D, comp, par, hiso, hproj, hmark, hcomp, hfr⟩, ?_⟩
    rw [parityColouredSum_of_numCrossings_eq_zero r A _ o _ _ rfl]
    let u := e.unique
    rw [Fintype.prod_unique, Subsingleton.elim (e default) 0]
  exact fun F => ⟨fun h => isParityColouredValue_unique r A _ d F _ h key, fun h => h ▸ key⟩

/-- Value.  At the level four the unknot with framing `n` gives `1 + (-1)ⁿ` in the even colour and
`2 exp(3πi/8)ⁿ` in the odd one. -/
theorem isParityColouredValue_four_unknot_iff : ∀ (n : ℤ) (d : Fin 1 → ℤˣ) (F : ℂ),
    IsParityColouredValue 4 (wittenRoot 4)
      (⟨(Knot.unlink 1).toSphere, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔
      F = if d 0 = -1 then 2 * cexp (3 * π * I / 8) ^ n else 1 + (-1) ^ n := by
  intro n d F
  have h16 : IsPrimitiveRoot (wittenRoot 4 : ℂ) 16 := isPrimitiveRoot_neg_exp (by norm_num)
  rw [isParityColouredValue_unknot_iff]
  rcases Int.units_eq_one_or (d 0) with h | h <;> rw [h]
  · rw [(colouredStabilizer_parity_four _ h16 n).1, if_neg (by decide)]
  · rw [(colouredStabilizer_parity_four _ h16 n).2, coe_wittenRoot_four_pow_three, neg_neg,
      if_pos rfl]

/-- At the level four a framed unknot gives `0` exactly in the colour that violates the
characteristic equation: the even one, on an odd framing. -/
theorem isParityColouredValue_four_zero_iff : ∀ (n : ℤ) (d : Fin 1 → ℤˣ),
    IsParityColouredValue 4 (wittenRoot 4)
      (⟨(Knot.unlink 1).toSphere, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d 0 ↔
      d 0 ^ n ≠ (-1) ^ n := by
  intro n d
  rw [isParityColouredValue_four_unknot_iff]
  rcases Int.units_eq_one_or (d 0) with h | h <;> rw [h]
  · rw [if_neg (by decide), one_zpow]
    rcases Int.even_or_odd n with hn | hn <;>
      norm_num [hn.neg_one_zpow]
  · rw [if_pos rfl]
    simp [Complex.exp_ne_zero, zpow_ne_zero]

/-- The same on the great circle. -/
theorem isParityColouredValue_greatCircle_four_iff : ∀ (n : ℤ) (d : Fin 1 → ℤˣ) (F : ℂ),
    IsParityColouredValue 4 (wittenRoot 4)
      (⟨Knot.SphereTube.greatCircle, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔
      F = if d 0 = -1 then 2 * cexp (3 * π * I / 8) ^ n else 1 + (-1) ^ n := by
  rw [Kirby.greatCircle_eq_unlink_one_toSphere]
  exact isParityColouredValue_four_unknot_iff

/-- The bracket of the great circle in the part of the parity `d 0`. -/
theorem isParityColouredValue_greatCircle_iff : ∀ (r : ℕ) (A : ℂˣ) (n : ℤ) (d : Fin 1 → ℤˣ) (F : ℂ),
    IsParityColouredValue r A
      (⟨Knot.SphereTube.greatCircle, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔
      F = colouredStabilizer A
        ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = d 0) n := by
  rw [Kirby.greatCircle_eq_unlink_one_toSphere]
  exact isParityColouredValue_unknot_iff

set_option maxRecDepth 100000 in
/-- Value. The Hopf link with even colours on its first component and odd ones on its second, with
the framings `n` and `k`: at the level four the value is `4 exp(3πi/8)ᵏ` for odd `n`, when the
second component is a characteristic sublink, and `0` for even `n`. So the colours go to their own
components. -/
theorem isParityColouredValue_four_hopfLink_iff (n k : ℤ) (F : ℂ) :
    IsParityColouredValue 4 (wittenRoot 4)
      (⟨Knot.hopfLink.toSphere, ![n, k]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) ![1, -1] F ↔
      F = if Odd n then 4 * cexp (3 * π * I / 8) ^ k else 0 := by
  let D := LinkPoly.HomflyExample.hopf
  let x : D.Component := D.componentOf (LinkPoly.HomflyExample.hopfCrossing 0, 0)
  let y : D.Component := D.componentOf (LinkPoly.HomflyExample.hopfCrossing 0, 1)
  have hxy : x ≠ y ∧ ∀ c, c = x ∨ c = y := LinkPoly.HomflyExample.hopf_component
  let e : D.Component → Fin 2 := fun c => if c = x then 0 else 1
  have hex : e x = 0 := if_pos rfl
  have hey : e y = 1 := if_neg hxy.1.symm
  have he : ∀ d : Fin 2 × ZMod 4, e (D.componentOf d) = Diagram.HopfProjection.comp d := by decide
  have hb : Function.Bijective e := by decide
  have hlink : ∀ c, D.linking Diagram.Example.hopfCodeOrientation c c = 0 := by decide
  have key : IsParityColouredValue 4 (wittenRoot 4)
      (⟨Knot.hopfLink.toSphere, ![n, k]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) ![1, -1]
      (if Odd n then 4 * cexp (3 * π * I / 8) ^ k else 0) := by
    refine ⟨D, Diagram.Example.hopfCodeOrientation, fun c => ![n, k] (e c), e,
      ⟨hb, Grid.Diagram.hopfFlat, Diagram.hopfFlatPlane, _, _,
        Grid.Diagram.isotopic_hopfLink_hopfFlat.toSphere, Diagram.hopfFlatPlane_isProjectionOf,
        Diagram.PD.isMarking_hopfCode_hopfFlatPlane, he, fun _ => rfl⟩, ?_⟩
    have hp : ∀ A : ℂˣ, parityColouredSum 4 A D Diagram.Example.hopfCodeOrientation
        (fun c => ![n, k] (e c)) (fun c => ![1, -1] (e c)) =
        (twistedColor A ((Finset.range 3).filter fun i : ℕ => (-1 : ℤˣ) ^ i = 1) n).eval
          (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
        colouredStabilizer A ((Finset.range 3).filter fun i : ℕ => (-1 : ℤˣ) ^ i = -1) k := by
      intro A
      have hy : ∀ c, c = y → twistedColor A ((Finset.range (4 - 1)).filter fun i : ℕ =>
          (-1 : ℤˣ) ^ i = ![1, -1] (e c))
          (![n, k] (e c) - D.linking Diagram.Example.hopfCodeOrientation c c) =
          twistedColor A ((Finset.range 3).filter fun i : ℕ => (-1 : ℤˣ) ^ i = -1) k := by
        rintro c rfl
        rw [hey, hlink, sub_zero]
        rfl
      have hx : twistedColor A ((Finset.range (4 - 1)).filter fun i : ℕ =>
          (-1 : ℤˣ) ^ i = ![1, -1] (e x))
          (![n, k] (e x) - D.linking Diagram.Example.hopfCodeOrientation x x) =
          twistedColor A ((Finset.range 3).filter fun i : ℕ => (-1 : ℤˣ) ^ i = 1) n := by
        rw [hex, hlink, sub_zero]
        rfl
      unfold parityColouredSum
      rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one]
      · rw [hx, hy _ rfl, colouredStabilizer, Units.val_inv_eq_inv_val (A ^ 2),
          Units.val_pow_eq_pow_val, ← inv_pow, ← Units.val_inv_eq_inv_val]
      · rw [hy _ rfl, (by decide : (Finset.range 3).filter (fun i : ℕ => (-1 : ℤˣ) ^ i = -1) = {1}),
          twistedColor, Finset.sum_singleton, Nat.cast_one, Chebyshev.S_one]
        exact support_C_mul_X_subset _
    have h16 : IsPrimitiveRoot (wittenRoot 4 : ℂ) 16 := isPrimitiveRoot_neg_exp (by norm_num)
    have h8 : (wittenRoot 4 : ℂ) ^ 8 = -1 :=
      pow_two_mul_eq_neg_one (show IsPrimitiveRoot (wittenRoot 4 : ℂ) (4 * 4) from h16)
        (by norm_num)
    have hv : -(wittenRoot 4 : ℂ) ^ 4 - (((wittenRoot 4)⁻¹ : ℂˣ) : ℂ) ^ 4 = 0 := by
      have hne : (wittenRoot 4 : ℂ) ≠ 0 := (wittenRoot 4).ne_zero
      rw [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination -h8
    rw [hp, hv, (colouredStabilizer_parity_four _ h16 k).2, coe_wittenRoot_four_pow_three, neg_neg]
    have hd : (-((wittenRoot 4 ^ 2 : ℂˣ) : ℂ) - (((wittenRoot 4 ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ 2 = 2 := by
      have hne : (wittenRoot 4 : ℂ) ≠ 0 := (wittenRoot 4).ne_zero
      rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp
      linear_combination h8
    have ht : twistFactor (wittenRoot 4) 2 = -1 := by
      ext
      simpa [twistFactor] using h8
    have h1 : (twistedColor (wittenRoot 4) ((Finset.range 3).filter fun i : ℕ =>
        (-1 : ℤˣ) ^ i = 1) n).eval 0 = 1 - (-1) ^ n := by
      rw [(by decide : (Finset.range 3).filter (fun i : ℕ => (-1 : ℤˣ) ^ i = 1) = {0, 2}),
        twistedColor, Finset.sum_pair (by decide), ht, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val]
      generalize -((wittenRoot 4 ^ 2 : ℂˣ) : ℂ) - (((wittenRoot 4 ^ 2)⁻¹ : ℂˣ) : ℂ) = δ at hd
      simp [twistFactor, Chebyshev.S_two]
      linear_combination -(-1) ^ n * hd
    rw [h1]
    rcases Int.even_or_odd n with hn | hn
    · rw [if_neg (Int.not_odd_iff_even.2 hn), hn.neg_one_zpow, sub_self, zero_mul]
    · rw [if_pos hn, hn.neg_one_zpow]
      ring
  exact ⟨fun h => isParityColouredValue_unique 4 _ _ _ F _ h key, fun h => h ▸ key⟩

/-- Value. In the odd colour of the level four, which is `e_1` alone, the left trefoil with framing
`n` has `(A² + A⁻²)² (-A³)ⁿ` times its Jones polynomial `A⁴ + A¹² - A¹⁶`. Its mirror image has
another one. -/
theorem isParityColouredValue_four_leftTrefoil_iff (A : ℂˣ) (n : ℤ) (F : ℂ) :
    IsParityColouredValue 4 A
      (⟨Knot.leftTrefoil.toSphere, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (fun _ => -1) F ↔
      F = ((A : ℂ) ^ 2 + ((A : ℂ) ^ 2)⁻¹) ^ 2 * (-(A : ℂ) ^ 3) ^ n *
        ((A : ℂ) ^ 4 + (A : ℂ) ^ 12 - (A : ℂ) ^ 16) := by
  obtain ⟨D, ⟨comp, par, hM⟩, L', hL', hD⟩ := Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil
  let e : (Diagram.Example.trefoilCode true).Component ≃ Fin 1 :=
    Fintype.equivFinOfCardEq (by decide)
  let _ : Unique (Diagram.Example.trefoilCode true).Component := e.unique
  have key : IsParityColouredValue 4 A
      (⟨Knot.leftTrefoil.toSphere, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (fun _ => -1)
      (((A : ℂ) ^ 2 + ((A : ℂ) ^ 2)⁻¹) ^ 2 * (-(A : ℂ) ^ 3) ^ n *
        ((A : ℂ) ^ 4 + (A : ℂ) ^ 12 - (A : ℂ) ^ 16)) := by
    refine ⟨_, Diagram.Example.trefoilCodeOrientation true, fun _ => n, e, ⟨e.bijective, L', D,
      comp, par, hL'.toSphere, hD, hM, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩, ?_⟩
    have hl : ∀ c, (Diagram.Example.trefoilCode true).linking
        (Diagram.Example.trefoilCodeOrientation true) c c = -3 := by decide
    unfold parityColouredSum twistedColor
    simp only [hl]
    rw [LinkPoly.multiBracketAt_sum_of_unique,
      (by decide : (Finset.range (4 - 1)).filter (fun i : ℕ => (-1 : ℤˣ) ^ i = -1) = {1}),
      Finset.sum_singleton, Nat.cast_one, Chebyshev.S_one, Skein.multiBracketAt_trefoilCode_X]
    have hA : (A : ℂ) ≠ 0 := A.ne_zero
    simp only [eval_X, twistFactor, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_inv_eq_inv_val, sub_neg_eq_add, pow_one, neg_one_mul]
    rw [zpow_add₀ (neg_ne_zero.2 (pow_ne_zero _ hA))]
    field_simp
    ring
  exact ⟨fun h => isParityColouredValue_unique 4 A _ _ F _ h key, fun h => h ▸ key⟩

/-- At a level divisible by four an unknot with odd framing has the bracket `0` in the even part of
the Kirby colour: the colours `e_i` and `e_(r-2-i)` cancel. -/
theorem colouredStabilizer_even_eq_zero {r : ℕ} (hr : 0 < r) (h4 : 4 ∣ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {n : ℤ} (hn : Odd n) :
    colouredStabilizer A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = 1) n = 0 := by
  obtain ⟨s, rfl⟩ := h4
  have h2r : A ^ (2 * (4 * s)) = -1 := Units.ext (by
    have := pow_two_mul_eq_neg_one hA (by omega)
    simpa using this)
  have hev : ∀ i : ℕ, (-1 : ℤˣ) ^ i = 1 ↔ Even i := fun i => by
    rcases Nat.even_or_odd i with h | h
    · simp [h]
    · simp [h.neg_one_pow, Nat.not_even_iff_odd.2 h]
  have hmem : ∀ i : ℕ, i ∈ (Finset.range (4 * s - 1)).filter (fun i : ℕ => (-1 : ℤˣ) ^ i = 1) ↔
      Even i ∧ i ≤ 4 * s - 2 := fun i => by
    rw [Finset.mem_filter, Finset.mem_range, hev, and_comm]
    exact and_congr_right fun _ => by omega
  rw [colouredStabilizer_eq_sum]
  refine Finset.sum_involution (fun i _ => 4 * s - 2 - i) (fun i hi => ?_) (fun i hi _ => ?_)
    (fun i hi => ?_) fun i hi => ?_
  · obtain ⟨⟨a, rfl⟩, hi⟩ := (hmem i).1 hi
    obtain ⟨b, hb, hj⟩ : ∃ b, 2 * s = a + b + 1 ∧ 4 * s - 2 - (a + a) = b + b :=
      ⟨2 * s - 1 - a, by omega, by omega⟩
    have hv : ((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2 : ℂˣ) : ℂ)⁻¹ ≠ 0 := fun h => by
      have h4 : (A : ℂ) ^ 4 = 1 := by
        rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ (Units.ne_zero _), Units.val_pow_eq_pow_val] at h
        linear_combination h
      have := (hA.pow_eq_one_iff_dvd 4).1 h4
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hS : (Chebyshev.S ℂ ((b + b : ℕ) : ℤ)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) =
        (Chebyshev.S ℂ ((a + a : ℕ) : ℤ)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) := by
      have hz : (A ^ 2) ^ (((b + b : ℕ) : ℤ) + 1) = -(A ^ 2) ^ (-(((a + a : ℕ) : ℤ) + 1)) := by
        rw [← neg_one_mul, ← h2r, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
          ← zpow_mul, ← zpow_add]
        congr 1
        push_cast
        omega
      have hz' : (A ^ 2) ^ (-(((b + b : ℕ) : ℤ) + 1)) = -(A ^ 2) ^ (((a + a : ℕ) : ℤ) + 1) := by
        rw [zpow_neg, hz, zpow_neg, ← inv_neg, inv_inv]
      rw [eval_S_neg_qInt_two, eval_S_neg_qInt_two, (Even.add_self a).neg_one_pow,
        (Even.add_self b).neg_one_pow, QuantumGroup.qInt_eq_div _ hv, QuantumGroup.qInt_eq_div _ hv,
        ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, hz, hz']
      simp only [Units.val_neg, Units.val_zpow_eq_zpow_val]
      ring
    have ht : twistFactor A (b + b) = -twistFactor A (a + a) := by
      have h1 : A ^ ((b + b) * (b + b + 2)) * (A ^ (2 * (4 * s))) ^ (2 * a + 1) =
          (A ^ (2 * (4 * s))) ^ (2 * s) * A ^ ((a + a) * (a + a + 2)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        rw [show 2 * (4 * s) = 4 * (2 * s) by ring, hb]
        ring
      rw [h2r, (odd_two_mul_add_one a).neg_one_pow, (even_two_mul s).neg_one_pow, one_mul] at h1
      rw [twistFactor, twistFactor, (Even.add_self a).neg_one_pow, (Even.add_self b).neg_one_pow,
        one_mul, one_mul, ← h1]
      simp
    rw [hj, hS, ht, hn.neg_zpow]
    simp
  · obtain ⟨⟨a, rfl⟩, hi⟩ := (hmem i).1 hi
    omega
  · obtain ⟨⟨a, rfl⟩, hi⟩ := (hmem i).1 hi
    exact (hmem _).2 ⟨⟨2 * s - 1 - a, by omega⟩, by omega⟩
  · obtain ⟨⟨a, rfl⟩, hi⟩ := (hmem i).1 hi
    omega

/-- A framed unknot in the two parts: they add up to the Kirby colour. -/
theorem colouredStabilizer_even_add_odd (r : ℕ) (A : ℂˣ) (n : ℤ) :
    colouredStabilizer A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = 1) n +
        colouredStabilizer A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = -1) n =
      colouredStabilizer A (Finset.range (r - 1)) n := by
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum, colouredStabilizer_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (r - 1))
      (fun i : ℕ => (-1 : ℤˣ) ^ i = 1)]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  rcases neg_one_pow_eq_or ℤˣ i with h | h <;> simp [h]

/-- Value. At every level divisible by four the unknot with an odd framing, `±1` for instance, has
the value `0` in the even colour, so in the odd one it has that of the whole Kirby colour. -/
theorem isParityColouredValue_odd_framing_iff {r : ℕ} (hr : 0 < r) (h4 : 4 ∣ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {n : ℤ} (hn : Odd n) (d : Fin 1 → ℤˣ) (F : ℂ) :
    IsParityColouredValue r A
      (⟨Knot.SphereTube.greatCircle, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔
      F = if d 0 = -1 then colouredStabilizer A (Finset.range (r - 1)) n else 0 := by
  have h0 := colouredStabilizer_even_eq_zero hr h4 A hA hn
  rw [isParityColouredValue_greatCircle_iff, ← colouredStabilizer_even_add_odd, h0, zero_add]
  rcases Int.units_eq_one_or (d 0) with h | h <;> rw [h]
  · rw [h0, if_neg (by decide)]
  · rw [if_pos rfl]

/-- A framed unknot with framing `0` has the same bracket in both parts of the Kirby colour, at a
level divisible by four. -/
theorem colouredStabilizer_even_eq_odd {r : ℕ} (hr : 0 < r) (h4 : 4 ∣ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    colouredStabilizer A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = 1) 0 =
      colouredStabilizer A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = -1) 0 := by
  have hr4 : 4 ≤ r := Nat.le_of_dvd hr h4
  have hre : Even r := even_iff_two_dvd.2 (dvd_trans (by norm_num) h4)
  have hpow : ∀ k, 0 < k → k < 4 * r → (A : ℂ) ^ k ≠ 1 := fun k h0 hk h =>
    absurd (Nat.le_of_dvd h0 ((hA.pow_eq_one_iff_dvd k).1 h)) (by omega)
  set v : ℂˣ := A ^ 2 with hv
  have hvA : (v : ℂ) = (A : ℂ) ^ 2 := by rw [hv, Units.val_pow_eq_pow_val]
  have hvr : (v : ℂ) ^ (2 * r) = 1 := by
    rw [hvA, ← pow_mul, show 2 * (2 * r) = 4 * r by ring, hA.pow_eq_one]
  have hv0 : (v : ℂ) ≠ 0 := v.ne_zero
  have hv1 : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0 := fun h => hpow 4 (by norm_num) (by omega) (by
    rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ hv0, hvA] at h
    linear_combination h)
  have hv2 : (v : ℂ) ^ 2 ≠ -1 := fun h => hpow 8 (by norm_num) (by omega) (by
    rw [hvA] at h
    linear_combination ((A : ℂ) ^ 4 - 1) * h)
  -- the geometric sums of `-v²`, `-1` and `-v⁻²` over all residues
  have hgeom : ∀ x : ℂ, x ^ r = 1 → x ≠ 1 → ∑ i ∈ Finset.range r, x ^ i = 0 := fun x hx h1 =>
    (mul_eq_zero.1 ((geom_sum_mul x r).trans (by rw [hx, sub_self]))).resolve_right
      (sub_ne_zero.2 h1)
  have h1 := hgeom (-(v : ℂ) ^ 2) (by rw [hre.neg_pow, ← pow_mul, hvr])
    fun h => hv2 (by linear_combination -h)
  have h2 := hgeom (-1) hre.neg_one_pow (by norm_num)
  have h3 := hgeom (-((v : ℂ)⁻¹) ^ 2) (by rw [hre.neg_pow, ← pow_mul, inv_pow, hvr, inv_one])
    fun h => hv2 (by field_simp at h; linear_combination -h)
  have hsq : ∀ n : ℕ, (-1 : ℂ) ^ n * ((v : ℂ) ^ n - (v : ℂ)⁻¹ ^ n) ^ 2 =
      (-(v : ℂ) ^ 2) ^ n - 2 * (-1) ^ n + (-((v : ℂ)⁻¹) ^ 2) ^ n := fun n => by
    have : (v : ℂ) ^ n * (v : ℂ)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hv0, one_pow]
    rw [neg_pow ((v : ℂ) ^ 2), neg_pow ((v : ℂ)⁻¹ ^ 2), ← pow_mul, ← pow_mul, mul_comm 2 n, pow_mul,
      pow_mul]
    linear_combination (-2 * (-1 : ℂ) ^ n) * this
  have h0 : ∑ n ∈ Finset.range r, (-1 : ℂ) ^ n * ((v : ℂ) ^ n - (v : ℂ)⁻¹ ^ n) ^ 2 = 0 := by
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3,
      mul_zero, sub_zero, add_zero]
  have hS : ∀ i : ℕ, (-1 : ℂ) ^ i * (Chebyshev.S ℂ i).eval (-(v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) ^ 2 =
      -((-1 : ℂ) ^ (i + 1) * ((v : ℂ) ^ (i + 1) - (v : ℂ)⁻¹ ^ (i + 1)) ^ 2) /
        ((v : ℂ) - (v : ℂ)⁻¹) ^ 2 := fun i => by
    rw [eval_S_neg_qInt_two, QuantumGroup.qInt_eq_div _ hv1, mul_pow, ← pow_mul,
      mul_comm i 2, pow_mul,
      neg_one_sq, one_pow, one_mul, div_pow, pow_succ (-1 : ℂ) i, inv_pow,
      ← Int.natCast_succ, zpow_neg, zpow_natCast, Nat.succ_eq_add_one]
    ring
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), Finset.sum_range_succ', pow_zero, pow_zero, pow_zero,
    sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h0
  have hsum : ∑ i ∈ Finset.range (r - 1), (-1 : ℂ) ^ i *
      (Chebyshev.S ℂ i).eval (-(v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) ^ 2 = 0 := by
    simp only [hS, ← Finset.sum_div, Finset.sum_neg_distrib, h0, neg_zero, zero_div]
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum, Finset.sum_filter, Finset.sum_filter,
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
  rcases Nat.even_or_odd i with h | h <;> simp [h.neg_one_pow, hv]

/-- A spin structure has one characteristic sublink in each surgery. -/
theorem isCharacteristicSublink_unique {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
    {σ : Manifold.SpinStructureB o p₀} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {d d' : Fin m → ℤˣ} (h : IsCharacteristicSublink σ g T d)
    (h' : IsCharacteristicSublink σ g T d') : d = d' :=
  funext fun i => ReshetikhinTuraev.RefinedSanity.isMeridianValue_unique (h i) (h' i)

open FurtherNotions.SpinSurface in
/-- The characteristic sublink in the words of Kirby and Melvin: it is `C` if the spin structure is
restricted from the complement of the closed surface `F_C` in the 2-handlebody, and extends over no
component of this surface. -/
theorem isCharacteristicSublink_iff_of_isSublinkSpinStructure {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Kirby.IsSurgeryExterior L T M o g) {C : Finset (Fin m)}
    {p : Manifold.OrientedFrameBundle o} {σ : Manifold.SpinStructureB o p}
    (hσ : IsSublinkSpinStructure L T g C σ) (d : Fin m → ℤˣ) :
    IsCharacteristicSublink σ g T d ↔ ∀ k, d k = -1 ↔ k ∈ C := by
  have h : IsCharacteristicSublink σ g T fun k => if k ∈ C then -1 else 1 := hσ.isMeridianValue hg
  constructor
  · rintro hd k
    rw [isCharacteristicSublink_unique hd h]
    simp
  · intro hd
    convert h with k
    split_ifs with hk
    · exact (hd k).2 hk
    · exact (Int.units_eq_one_or _).resolve_right fun h => hk ((hd k).1 h)

open FurtherNotions.SpinSurface in
/-- The spin parts in the words of Kirby and Melvin: if the spin structure `σ` belongs to the
sublink `C`, they are the normalised brackets of the link with `C` in the odd colours and the other
components in the even ones. -/
theorem spinValues_of_isSublinkSpinStructure {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Kirby.IsSurgeryExterior L T M o g) {C : Finset (Fin m)}
    {p : Manifold.OrientedFrameBundle o} {σ : Manifold.SpinStructureB o p}
    (hσ : IsSublinkSpinStructure L T g C σ) {r : ℕ} {A : ℂˣ} {F : ℂ}
    (hF : IsParityColouredValue r A L (fun k => if k ∈ C then -1 else 1) F) {s : ℤ}
    (hs : s = ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) :
    (A = wittenRoot r → IsKirbyMelvinSpinValue r σ
        (((levelNorm r : ℝ) : ℂ) ^ (-(m : ℤ)) * levelPhase r ^ (-s) * F)) ∧
      IsSpinPartValue r A σ (kappa (2 * r) A ^ (-s) * (eta (2 * r) A ^ m * F)) := by
  subst hs
  exact ⟨fun h => ⟨m, L, T, g, _, F, hg, hσ.isMeridianValue hg, h ▸ hF, rfl⟩,
    ⟨m, L, T, g, _, F, hg, hσ.isMeridianValue hg, hF, rfl⟩⟩

/-- Value.  The 3-sphere is the result of surgery on the unknot with framing `1`, and the
characteristic sublink of its spin structure is the whole unknot, as `1 · s = 1` asks. -/
theorem isCharacteristicSublink_oneFramed_iff : ∀
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀) (d : Fin 1 → ℤˣ),
    Kirby.IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ (Knot.SphereTube.tube 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (Kirby.fullTwistSphere (-1)) ∧
      (IsCharacteristicSublink σ (Kirby.fullTwistSphere (-1)) (Knot.SphereTube.tube 1) d ↔
        d = fun _ => -1) := by
  intro _ p₀ σ d
  obtain ⟨hT, h⟩ := Kirby.SurgeryMeridianSanity.isMeridianValue_oneFramed_iff p₀ σ (d 0)
  exact ⟨hT, by rw [IsCharacteristicSublink, Fin.forall_fin_one, h, funext_iff, Fin.forall_fin_one]⟩

/-- Value. At every level divisible by four the unknot with framing `1`, which has one component and
signature `1`, gives the spin structure of the 3-sphere the value `1` of the empty link. -/
theorem spinValue_oneFramed : ∀ [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (r : ℕ), 0 < r → 4 ∣ r → ∀ (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀) (d : Fin 1 → ℤˣ) (F : ℂ),
    IsCharacteristicSublink σ (Kirby.fullTwistSphere (-1)) (Knot.SphereTube.tube 1) d →
      IsParityColouredValue r (wittenRoot r)
        (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F →
      ((levelNorm r : ℝ) : ℂ) ^ (-(1 : ℤ)) * levelPhase r ^ (-(1 : ℤ)) * F = 1 := by
  intro _ r hr h4 p₀ σ d F hd hF
  have h2 : 2 ≤ r := (by norm_num : 2 ≤ 4).trans (Nat.le_of_dvd hr h4)
  have hD : ((levelNorm r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (levelNorm_pos h2).ne'
  have hζ : levelPhase r ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_levelPhase h2]; norm_num)
  obtain rfl := (isCharacteristicSublink_oneFramed_iff p₀ σ d).2.1 hd
  rw [isParityColouredValue_greatCircle_iff] at hF
  rw [hF, ← zero_add (colouredStabilizer _ _ _),
    ← colouredStabilizer_even_eq_zero hr h4 (wittenRoot r)
    (isPrimitiveRoot_neg_exp hr) odd_one, colouredStabilizer_even_add_odd,
    ← levelNorm_mul_levelPhase h2, zpow_neg_one, zpow_neg_one]
  field_simp

/-- Value. Surgery on the unknot with framing `0` gives `S¹ × S²`, whose linking matrix is zero. At
every level divisible by four each of its spin structures has the value `D / 2`, half of Kirby and
Melvin's `τ_r(S¹ × S²) = D = √(r/2) / sin(π/r)`, and `1 / (2η)` at any primitive `4r`-th root of
unity. -/
theorem spinValues_zeroFramed {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {r : ℕ}
    (hr : 0 < r) (h4 : 4 ∣ r) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀)
    {T : Knot.Tube Knot.SphereTube.greatCircle} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hT : Kirby.IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ T M o g) :
    IsKirbyMelvinSpinValue r σ (((levelNorm r : ℝ) : ℂ) / 2) ∧
      ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
        IsSpinPartValue r A σ (1 / (2 * eta (2 * r) A)) := by
  have h2 : 2 ≤ r := (by norm_num : 2 ≤ 4).trans (Nat.le_of_dvd hr h4)
  have hs : ((Knot.SphereTube.greatCircle.linkingMatrix fun _ => (0 : ℤ)).map
      (Int.cast : ℤ → ℝ)).signature = 0 := by
    rw [Matrix.signature_map_intCast_of_subsingleton _ 0,
      show ∀ i j, Knot.SphereTube.greatCircle.linkingMatrix (fun _ => (0 : ℤ)) i j = 0 from
        fun i j => if_pos (Subsingleton.elim i j)]
    decide
  obtain ⟨a, ha⟩ := Kirby.RefinedWitness.exists_isMeridianValue σ T (hT.2.2.1.of_le (by simp))
    hT.2.2.2 0
  have hd : IsCharacteristicSublink σ g T fun _ => a := fun i => Subsingleton.elim 0 i ▸ ha
  -- both parts of the Kirby colour have half of the bracket
  have hF : ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) → IsParityColouredValue r A
      (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (fun _ => a)
      (colouredStabilizer A (Finset.range (r - 1)) 0 / 2) := fun A hA => by
    have he := colouredStabilizer_even_eq_odd hr h4 A hA
    rw [isParityColouredValue_greatCircle_iff, ← colouredStabilizer_even_add_odd]
    rcases Int.units_eq_one_or a with rfl | rfl
    · rw [← he]; ring
    · rw [he]; ring
  refine ⟨⟨1, ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩, T, g, _, _, hT, hd,
      hF _ (isPrimitiveRoot_neg_exp hr), ?_⟩, fun A hA =>
    ⟨1, ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩, T, g, _, _, hT, hd, hF A hA, ?_⟩⟩
  · have hD : ((levelNorm r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (levelNorm_pos h2).ne'
    rw [hs, ← levelNorm_sq h2, neg_zero, zpow_zero, mul_one, Nat.cast_one, zpow_neg_one]
    field_simp
  · have h0 := sq_eta_mul_colouredStabilizer_zero h2 hA
    have hη : eta (2 * r) A ≠ 0 := fun h => by simp [h] at h0
    rw [hs, neg_zero, zpow_zero, one_mul, pow_one, ← h0]
    field_simp

/-- Value. Surgery on the unknot with framing `n` gives a lens space, the 3-sphere or `S¹ × S²`. At
every level divisible by four the invariant of Blanchet, Habegger, Masbaum and Vogel, divided by its
value `η` at the 3-sphere, is the sum of two numbers: the spin part of the spin structures with the
empty characteristic sublink and that of the spin structures with the whole unknot. If `n` is odd,
where the empty sublink is not characteristic, the first number is `0`. -/
theorem exists_isPairValue_add_greatCircle {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {r : ℕ}
    (hr : 0 < r) (h4 : 4 ∣ r) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    {o : Manifold.Orientation (𝓡 3) M} {n : ℤ} {T : Knot.Tube Knot.SphereTube.greatCircle}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hT : Kirby.IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => n⟩ T M o g) :
    ∃ z₀ z₁ : ℂ, IsPairValue (2 * r) A M o ∅ (eta (2 * r) A * (z₀ + z₁)) ∧ (Odd n → z₀ = 0) ∧
      ∀ {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀),
        (IsCharacteristicSublink σ g T (fun _ => 1) → IsSpinPartValue r A σ z₀) ∧
        (IsCharacteristicSublink σ g T (fun _ => -1) → IsSpinPartValue r A σ z₁) := by
  obtain ⟨z, hz, hF, hσ⟩ := exists_isPairValue_sum r A hT
  refine ⟨z fun _ => 1, z fun _ => -1, ?_, fun hn => ?_, fun σ => ⟨hσ σ _, hσ σ _⟩⟩
  · convert hz using 2
    rw [← (Equiv.funUnique (Fin 1) ℤˣ).symm.sum_comp, UnitsInt.univ, Finset.sum_pair (by decide)]
    rfl
  · obtain ⟨c, F, h, hc⟩ := hF fun _ => 1
    rw [isParityColouredValue_greatCircle_iff] at h
    rw [hc, h, colouredStabilizer_even_eq_zero hr h4 A hA hn, mul_zero]

/-- Example. The lens space `L(4, 1)`, presented by the unknot with framing `-4`, has exactly two
spin structures: one with the empty characteristic sublink and one with the whole unknot. At the
level four they have the values `ζ` and `ζ ^ 13` for `ζ = exp(3πi/8)`, which add up to the value of
the lens space. -/
theorem kirbyMelvinSpinValue_four_lens :
    ∀ [ConnectedSpace (Manifold3.SphereQuotient Quaternion.quarterSubgroup)] (ζ : ℂ),
      ζ = cexp (3 * π * I / 8) → ∃ (T : Knot.Tube Knot.SphereTube.greatCircle)
        (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (p₀ : Manifold.OrientedFrameBundle
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup))
        (σ σ' : Manifold.SpinStructureB
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) p₀),
        Kirby.IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ T
          (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) g ∧
        σ ≠ σ' ∧ (∀ τ, τ = σ ∨ τ = σ') ∧
          (∀ d, IsCharacteristicSublink σ g T d ↔ d = fun _ => 1) ∧
          (∀ d, IsCharacteristicSublink σ' g T d ↔ d = fun _ => -1) ∧
          IsKirbyMelvinSpinValue 4 σ ζ ∧ IsKirbyMelvinSpinValue 4 σ' (ζ ^ 13) ∧
          IsKirbyMelvinValue 4 (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
            (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) (ζ + ζ ^ 13) := by
  rintro _ _ rfl
  obtain ⟨T, g, p₀, σ, σ', hT, hσ, hσ'⟩ := Kirby.RefinedWitness.exists_two_spinStructures_lens
  have hne : σ ≠ σ' := fun h => absurd
    (ReshetikhinTuraev.RefinedSanity.isMeridianValue_unique hσ (h ▸ hσ')) (by decide)
  have hs : ((Knot.SphereTube.greatCircle.linkingMatrix fun _ => (-4 : ℤ)).map
      (Int.cast : ℤ → ℝ)).signature = -1 := by
    rw [Matrix.signature_map_intCast_of_subsingleton _ 0,
      show ∀ i j, Knot.SphereTube.greatCircle.linkingMatrix (fun _ => (-4 : ℤ)) i j = -4 from
        fun i j => if_pos (Subsingleton.elim i j)]
    decide
  have h13 : cexp (3 * π * I / 8) ^ 13 =
      cexp (3 * π * I / 8) * cexp (3 * π * I / 8) ^ (-4 : ℤ) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨3, by push_cast; ring⟩
  have hv : cexp (3 * π * I * 13 / 8) = cexp (3 * π * I / 8) ^ 13 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hd : ∀ (τ : Manifold.SpinStructureB
      (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) p₀) (ε : ℤˣ),
      Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) τ g T 0 ε →
      ∀ d, IsCharacteristicSublink τ g T d ↔ d = fun _ => ε := fun τ ε hε d => by
    have h : IsCharacteristicSublink τ g T fun _ => ε := fun i => Subsingleton.elim 0 i ▸ hε
    exact ⟨fun h' => isCharacteristicSublink_unique h' h, fun h' => h' ▸ h⟩
  have h1 := hd σ 1 hσ
  have h2 := hd σ' (-1) hσ'
  refine ⟨T, g, p₀, σ, σ', hT, hne,
    fun τ => ReshetikhinTuraev.RefinedSanity.spinStructure_lens_eq_or p₀ σ σ' τ hne, h1, h2,
    ⟨1, ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩, T, g, _, _, hT, (h1 _).2 rfl,
      (isParityColouredValue_greatCircle_four_iff _ _ _).2 rfl, ?_⟩,
    ⟨1, ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩, T, g, _, _, hT, (h2 _).2 rfl,
      (isParityColouredValue_greatCircle_four_iff _ _ _).2 rfl, ?_⟩,
    by simpa only [mul_one, hv] using isKirbyMelvinValue_four_lens_and_neg.1⟩
  · rw [hs, levelNorm_four, levelPhase_four, if_neg (by decide)]
    norm_num
    ring
  · rw [hs, levelNorm_four, levelPhase_four, h13, if_pos rfl]
    norm_num
    field_simp

/-- At the level two the only colour is `e_0`: the bracket is `1` if all components have the even
part, and `0` otherwise. -/
theorem parityColouredSum_two (A : ℂˣ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (p : D.Component → ℤˣ) :
    parityColouredSum 2 A D o f p = if ∀ c, p c = 1 then 1 else 0 := by
  have hcol : ∀ c k, twistedColor A ((Finset.range (2 - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = p c)
      k = if p c = 1 then 1 else 0 := fun c k => by
    rcases Int.units_eq_one_or (p c) with h | h
    · rw [if_pos h, h, show ((Finset.range (2 - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = 1) = {0} by
        decide]
      simp [twistedColor, twistFactor]
    · rw [if_neg (by rw [h]; decide), h,
        show ((Finset.range (2 - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = -1) = ∅ by decide]
      simp [twistedColor]
  unfold parityColouredSum
  simp only [hcol]
  split_ifs with h
  · simpa only [h, if_true] using LinkPoly.multiBracketAt_one A D
  · obtain ⟨c, hc⟩ := not_forall.1 h
    rw [LinkPoly.multiBracketAt]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ c) (by rw [if_neg hc, coeff_zero]), zero_mul]

/-- Non-example.  Below the levels that are meant, at the level two with its one colour `e_0`, the
spin structure of the lens space `L(4, 1)` with the empty characteristic sublink has no value other
than `0` and `1`. -/
theorem spinPartValue_two_lens :
    ∀ [ConnectedSpace (Manifold3.SphereQuotient Quaternion.quarterSubgroup)],
      ∃ (T : Knot.Tube Knot.SphereTube.greatCircle)
        (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (p₀ : Manifold.OrientedFrameBundle
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup))
        (σ : Manifold.SpinStructureB
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) p₀),
        Kirby.IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ T
          (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) g ∧
        IsCharacteristicSublink σ g T (fun _ => 1) ∧
        ∀ z, IsSpinPartValue 2 (wittenRoot 2) σ z → z = 0 ∨ z = 1 := by
  intro _
  obtain ⟨T, g, p₀, σ, -, hT, hσ, -⟩ := Kirby.RefinedWitness.exists_two_spinStructures_lens
  refine ⟨T, g, p₀, σ, hT, fun i => Subsingleton.elim 0 i ▸ hσ, ?_⟩
  rintro _ ⟨m, L, T, g, d, F, -, -, ⟨D, o, f, e, -, rfl⟩, rfl⟩
  have hi : levelInteger 2 1 = 1 := by simp [levelInteger]
  have hn : levelNorm 2 = 1 := by simp [levelNorm, hi]
  have hp : levelPhase 2 = 1 := by simp [levelPhase, hi, hn]
  rw [eta_wittenRoot le_rfl, kappa_wittenRoot le_rfl, hn, hp, parityColouredSum_two]
  split_ifs <;> simp

/-- Value.  At level four the positive kink with framing `0` gives `2` in the even colour, as the
circle does: the colours are twisted back by the writhe. -/
theorem parityColouredSum_four_kinkCode (o : (Diagram.Example.kinkCode true).Orientation) :
    parityColouredSum 4 (wittenRoot 4) (Diagram.Example.kinkCode true) o (fun _ => 0)
      (fun _ => 1) = 2 := by
  rw [parityColouredSum_kinkCode_eq, (colouredStabilizer_parity_four _
    (isPrimitiveRoot_neg_exp (by norm_num) : IsPrimitiveRoot (wittenRoot 4 : ℂ) 16) 0).1]
  norm_num

end Value

end WRT.SpinRefinementSanity

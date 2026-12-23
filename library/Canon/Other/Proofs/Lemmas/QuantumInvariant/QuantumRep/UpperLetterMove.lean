import Canon.Other.Proofs.Lemmas.Algebra.CommuteAeval
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.RoundLetter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideLetters
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideCurves
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CircleStrand
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceUpperMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TurnedCircle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TurnedBunch
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TurnedLowerBunch

/-!
# The upper letters carry the handle round a hole

Conjugated by the half turn of the holes, the circle round the first hole adds the longitudes of
the hole of a letter and the curves across the first hole have the sectors of the bundles up to
its left one with and without the handle. So the operator of an upper letter moves the vectors of
combs by the letter, up to the twist of the colour.

## Main results

* `Canon.QuantumRep.pointedRepresentation_flatLift_rangeCurve`: the circle round the first hole
  as a curve of the next genus;
* `Canon.QuantumRep.upperLetterOperator_comb`: the value of the operator of a letter on a comb;
* `Canon.QuantumRep.upperLetterOperator_twistPolynomial_pow`: the same operator from powers of
  the twist polynomial.
-/

noncomputable section

open Set
open Polynomial (aeval)
open scoped Manifold ContDiff

namespace Canon

open Skein (twistPolynomial)

namespace Skein

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ} {B : Type*} [Ring B] [Algebra K B] {x : B}

/-- On what `S_(r-1)` kills, the twist polynomial of the inverse parameter is a power of that of
the parameter. -/
theorem aeval_twistPolynomial_inv_eq_pow (hA : IsPrimitiveRoot A (4 * r)) (hr : 1 ≤ r)
    (hx : aeval x (Polynomial.Chebyshev.S K ((r : ℤ) - 1)) = 0) :
    aeval x (twistPolynomial A⁻¹ r) = aeval x (twistPolynomial A r) ^ (4 * r - 1) :=
  calc aeval x (twistPolynomial A⁻¹ r)
      = aeval x (twistPolynomial A r) ^ (4 * r - 1) * aeval x (twistPolynomial A r) *
          aeval x (twistPolynomial A⁻¹ r) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), aeval_twistPolynomial_pow hA hr hx, one_mul]
    _ = aeval x (twistPolynomial A r) ^ (4 * r - 1) := by
        rw [mul_assoc, (aeval_twistPolynomial_inv_mul hA hr hx).2, mul_one]

end Skein

namespace StandardSurface

open HandlebodyProfile RegularFunction

/-- The curves across a hole on the two sides of the axis are disjoint. -/
theorem disjoint_arcCurve_sides {g k : ℕ} (hk : k < g) :
    Disjoint (arcCurve g true hk).range (arcCurve g false hk).range := by
  rw [disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨t', e⟩
  have h := (arcBand_coord hk true (t, 0)).2
  have h' := (arcBand_coord hk false (t', 0)).2
  change arcBand g k false (t', 0) = arcBand g k true (t, 0) at e
  rw [e] at h'
  simp [sign] at h h'
  linarith

end StandardSurface

namespace QuantumRep

open StandardSurface HandlebodyProfile RegularFunction BHMVPlanar
open StrandShift (bundleEnd petalColours IsInterior HandleLetter)

private theorem mul_mul_eq_one_of_eq {M : Type*} [Monoid M] {a b a' b' : M}
    (hc : b * a' = a' * b) (ha : a * a' = 1) (hb : b * b' = 1) : a * b * (a' * b') = 1 := by
  rw [mul_assoc, ← mul_assoc b, hc, mul_assoc, hb, mul_one, ha]

private theorem conj_mul_mul_mul_eq {M : Type*} [Monoid M] (H : Mˣ) {u : Mˣ} {a b d e : M}
    (hu' : ↑u⁻¹ = a * b) (hu : ↑u = d * e) (c f : M) :
    ↑H * (↑u⁻¹ * c * ↑u * f) * ↑H⁻¹ = ↑H * a * ↑H⁻¹ * (↑H * b * ↑H⁻¹) * (↑H * c * ↑H⁻¹) *
      (↑H * d * ↑H⁻¹ * (↑H * e * ↑H⁻¹)) * (↑H * f * ↑H⁻¹) := by
  simp only [hu', hu, mul_assoc, Units.inv_mul_cancel_left]

private theorem conj_mul_mul_mul_eq' {M : Type*} [Monoid M] (H : Mˣ) {u : Mˣ} {b c e f : M}
    (hu' : ↑u⁻¹ = b * c) (hu : ↑u = e * f) (a d : M) :
    ↑H * (a * ↑u⁻¹ * d * ↑u) * ↑H⁻¹ = ↑H * a * ↑H⁻¹ * (↑H * b * ↑H⁻¹ * (↑H * c * ↑H⁻¹)) *
      (↑H * d * ↑H⁻¹) * (↑H * e * ↑H⁻¹ * (↑H * f * ↑H⁻¹)) := by
  simp only [hu', hu, mul_assoc, Units.inv_mul_cancel_left]

/-- The circle round the first hole of the punctured surface acts as the inner circle round the
second hole of the next genus. -/
theorem pointedRepresentation_flatLift_rangeCurve {R : Type*} [CommRing R] {A : Rˣ} {g : ℕ}
    (hg : 0 < g) {c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range) :
    pointedRepresentation A hg (SkeinAlgebra.mk _ R A c.flatLift) =
      bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1)) (SkeinAlgebra.mk _ R A
        ((isAnnularBand_holeRing (show 1 < g + 1 by omega)).parallel (-(1 / 2))).flatLift) := by
  set κ := (isAnnularBand_holeRing (show 1 < g + 1 by omega)).parallel (-(1 / 2))
  have hκ : ∀ p ∈ κ.range, 9 / 2 < incl p 0 := by
    rintro _ ⟨t, rfl⟩
    show 9 / 2 < incl (holeRing (g + 1) 1 (t, -(1 / 2))) 0
    rw [incl_holeRing (by omega)]
    have hd := sq_ringPlane 1 (t, -(1 / 2))
    simp only [show holeAbscissa 1 = 6 by norm_num [holeAbscissa],
      show ringRadius (-(1 / 2)) = 5 / 4 from ringRadius_half.2] at hd
    simp
    nlinarith [sq_nonneg (ringPlane 1 (t, -(1 / 2))).2]
  obtain ⟨c', hc'⟩ := exists_preimage_sideEmbedding hg κ hκ
  have hmem : ∀ t, holeRing g 0 (t, -(1 / 2)) ∈ puncturedOpens ({base g} : Finset (Surface g)) := by
    intro t
    suffices holeRing g 0 (t, -(1 / 2)) ≠ base g by simpa [puncturedOpens] using this
    intro h
    have h2 := congrArg (fun x => incl x 2) h
    simp [incl_holeRing hg] at h2
    exact (Real.sqrt_pos.2 (profile_ringPlane_pos (k := 0) hg _)).ne' h2
  have hrange : Subtype.val '' c'.range = range fun t => holeRing g 0 (t, -(1 / 2)) := by
    rw [SimpleClosedCurve.range, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    exact congrArg Subtype.val (injective_sideEmbedding hg
      ((hc' t).trans (sideEmbedding_holeRing hg t ⟨_, hmem t⟩ rfl).symm))
  obtain ⟨c₂, hc₂, he⟩ := exists_mk_flatLift_holeCircle (R := R) (A := A) hg c' hrange
  have hmk : SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c.flatLift =
      SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c₂.flatLift :=
    SkeinAlgebra.mk_eq_of_isIsotopic _ R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq
      (Subtype.val_injective.image_injective (hc.trans hc₂.symm)))
  rw [hmk, he]
  show bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
    (SkeinAlgebra.inducedMap R A (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
      (isOrientationPreserving_sideEmbedding hg) (SkeinAlgebra.mk _ R A c'.flatLift)) = _
  rw [SkeinAlgebra.map_mk_flatLift R A (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
    (isOrientationPreserving_sideEmbedding hg) c' κ fun t => (hc' t).symm]

variable {K : Type} [Field K] {A : Kˣ} {δ : K} {g r j : ℕ}

/-- The exponent of the parameter in the value of an upper letter. -/
def upperExponent (j : ℕ) (pos : Bool) : ℤ :=
  if pos then -((j ^ 2 + 2 * j : ℕ) : ℤ) else ((j ^ 2 + 2 * j : ℕ) : ℤ)

/-- The operator of an upper letter on a comb, from the sectors of the turned operators. -/
theorem upperLetterOperator_comb_of_sectors (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (hA4 : orderOf (A ^ 4) = r)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (hj : Even j) (hjr : j < r - 1)
    (hg : 2 ≤ g) (i : Fin g) (pos : Bool) {C Y₁ Y₂ : Module.End K (bhmvStateSpace K A [g + 1])}
    {u : (Module.End K (bhmvStateSpace K A [g + 1]))ˣ}
    (hC : ∀ (a : Fin g → ℕ) (x : TL.StableTangle δ),
      (TL.stableStrands δ).IsHom 0 (j + StrandShift.rowOffset a g) x →
      (↑(holeTurn A i.1.succ_pos i.2) * C * ↑(holeTurn A i.1.succ_pos i.2)⁻¹ :
        Module.End K (bhmvStateSpace K A [g + 1])) (sliceVector A hδ j a x) =
        sliceVector A hδ j (Function.update a i (a i + 1))
          ((TL.stableStrands δ).sh (j + StrandShift.rowOffset a i + a i)
            (TL.stableStrands δ).cup * x))
    (hT₁ : ∀ a : Fin g → ℕ, HasBunchSectors δ
      (↑(holeTurn A i.1.succ_pos i.2) * Y₁ * ↑(holeTurn A i.1.succ_pos i.2)⁻¹ :
        Module.End K (bhmvStateSpace K A [g + 1]))
      (Fin.cons (j / 2) a) 0 (j + bundleEnd a (2 * i + 1)))
    (hT₂ : ∀ a : Fin g → ℕ, HasBunchSectors δ
      (↑(holeTurn A i.1.succ_pos i.2) * Y₂ * ↑(holeTurn A i.1.succ_pos i.2)⁻¹ :
        Module.End K (bhmvStateSpace K A [g + 1]))
      (Fin.cons (j / 2) a) j (bundleEnd a (2 * i + 1)))
    (hC₀ : aeval (↑(holeTurn A i.1.succ_pos i.2) * C * ↑(holeTurn A i.1.succ_pos i.2)⁻¹ :
      Module.End K (bhmvStateSpace K A [g + 1])) (Polynomial.Chebyshev.S K ((r : ℤ) - 1)) = 0)
    (hT₁₀ : aeval (↑(holeTurn A i.1.succ_pos i.2) * Y₁ * ↑(holeTurn A i.1.succ_pos i.2)⁻¹ :
      Module.End K (bhmvStateSpace K A [g + 1])) (Polynomial.Chebyshev.S K ((r : ℤ) - 1)) = 0)
    (hT₂₀ : aeval (↑(holeTurn A i.1.succ_pos i.2) * Y₂ * ↑(holeTurn A i.1.succ_pos i.2)⁻¹ :
      Module.End K (bhmvStateSpace K A [g + 1])) (Polynomial.Chebyshev.S K ((r : ℤ) - 1)) = 0)
    (hcomm : ∀ P Q : Polynomial K, aeval Y₂ P * aeval Y₁ Q = aeval Y₁ Q * aeval Y₂ P)
    (h₁ : aeval Y₁ (twistPolynomial A⁻¹ r) * aeval Y₁ (twistPolynomial A r) = 1 ∧
      aeval Y₁ (twistPolynomial A r) * aeval Y₁ (twistPolynomial A⁻¹ r) = 1)
    (h₂ : aeval Y₂ (twistPolynomial A⁻¹ r) * aeval Y₂ (twistPolynomial A r) = 1 ∧
      aeval Y₂ (twistPolynomial A r) * aeval Y₂ (twistPolynomial A⁻¹ r) = 1)
    (hu : (u : Module.End K (bhmvStateSpace K A [g + 1])) =
      aeval Y₂ (twistPolynomial A⁻¹ r) * aeval Y₁ (twistPolynomial A r))
    {σ : Fin g ⊕ Fin (2 * g - 3) → ℤ} (hσ : IsInterior j r 0 σ) (l : Fin (j + 1)) :
    upperLetterOperator A (twistPolynomial A⁻¹ r) (twistPolynomial A r) C u i pos
        (sliceVector A hδ j (petalColours σ)
          ((TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g))) =
      ((A ^ upperExponent j pos : Kˣ) : K) •
        sliceVector A hδ j ((HandleLetter.upper i pos).colours j (petalColours σ))
          ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i pos) *
            (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g)) := by
  have hu' : (↑u⁻¹ : Module.End K (bhmvStateSpace K A [g + 1])) =
      aeval Y₂ (twistPolynomial A r) * aeval Y₁ (twistPolynomial A⁻¹ r) :=
    Units.inv_eq_of_mul_eq_one_left ((congrArg (_ * ·) hu).trans
      (mul_mul_eq_one_of_eq (hcomm _ _).symm h₂.2 h₁.1))
  replace hu := hu.trans (hcomm (twistPolynomial A⁻¹ r) (twistPolynomial A r))
  have h := twist_upper_comb hA hr hrr hA4 hδA hδ hj hjr i hC hT₁ hT₂ hC₀ hT₁₀ hT₂₀ hg hσ l
  simp only [aeval_units_conj] at h
  cases pos
  · exact (LinearMap.congr_fun (conj_mul_mul_mul_eq' _ hu' hu _ _) _).trans h.2
  · exact (LinearMap.congr_fun (conj_mul_mul_mul_eq _ hu' hu _ _) _).trans h.1

/-- **The upper letters on the combs.** The operator of an upper letter, with the twists along the
curves across the second hole of the next genus for the unit, carries the vector of a comb to that
of the comb moved by the letter, times the twist of the colour. -/
theorem upperLetterOperator_comb (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (hA4 : orderOf (A ^ 4) = r)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (hj : Even j) (hjr : j < r - 1)
    (hg : 2 ≤ g) {c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one (by omega : 0 < g)).range)
    (u : (Module.End K (bhmvStateSpace K A [g + 1]))ˣ)
    (hu : (u : Module.End K (bhmvStateSpace K A [g + 1])) =
      aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A (arcCurve (g + 1) true (show 1 < g + 1 by omega)).flatLift))
          (twistPolynomial A⁻¹ r) *
        aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A (arcCurve (g + 1) false (show 1 < g + 1 by omega)).flatLift))
          (twistPolynomial A r))
    (i : Fin g) (pos : Bool) {σ : Fin g ⊕ Fin (2 * g - 3) → ℤ} (hσ : IsInterior j r 0 σ)
    (l : Fin (j + 1)) :
    upperLetterOperator A (twistPolynomial A⁻¹ r) (twistPolynomial A r)
        (pointedRepresentation A (by omega) (SkeinAlgebra.mk _ K A c.flatLift)) u i pos
        (sliceVector A hδ j (petalColours σ)
          ((TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g))) =
      ((A ^ upperExponent j pos : Kˣ) : K) •
        sliceVector A hδ j ((HandleLetter.upper i pos).colours j (petalColours σ))
          ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i pos) *
            (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g)) := by
  set H := holeTurn A i.1.succ_pos i.2 with hH
  rw [pointedRepresentation_flatLift_rangeCurve (by omega) hc]
  set C₀ := bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
    (SkeinAlgebra.mk _ K A
      ((isAnnularBand_holeRing (show 1 < g + 1 by omega)).parallel (-(1 / 2))).flatLift)
  set Y₁ := bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
    (SkeinAlgebra.mk _ K A (arcCurve (g + 1) false (show 1 < g + 1 by omega)).flatLift) with hY₁
  set Y₂ := bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
    (SkeinAlgebra.mk _ K A (arcCurve (g + 1) true (show 1 < g + 1 by omega)).flatLift) with hY₂
  have hC : ∀ (a : Fin g → ℕ) (x : TL.StableTangle δ),
      (TL.stableStrands δ).IsHom 0 (j + StrandShift.rowOffset a g) x →
      (↑H * C₀ * ↑H⁻¹ :
        Module.End K (bhmvStateSpace K A [g + 1])) (sliceVector A hδ j a x) =
        sliceVector A hδ j (Function.update a i (a i + 1))
          ((TL.stableStrands δ).sh (j + StrandShift.rowOffset a i + a i)
            (TL.stableStrands δ).cup * x) := fun a x _ =>
    apply_sliceVector_of_adds hδA hδ hj
      (adds_turnedCircle (show (i : ℕ) + 2 ≤ g + 1 by omega)) a x
  have hjj : j / 2 + j / 2 = j := by obtain ⟨k, rfl⟩ := hj; omega
  have hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar (g + 1)) L
      (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ K A L)) := fun L => isTQFTOperator_bhmvRepresentation K A _ L
  have hT₁ : ∀ a : Fin g → ℕ, HasBunchSectors δ (↑H * Y₁ * ↑H⁻¹ :
        Module.End K (bhmvStateSpace K A [g + 1]))
      (Fin.cons (j / 2) a) 0 (j + bundleEnd a (2 * i + 1)) := fun a => by
    have h := hasBunchSectors_conj_lowerKind (show (i : ℕ) + 2 ≤ g + 1 by omega) hδA hδ
      (adds_flatLift_arcCurve_neg (show 1 < g + 1 by omega) hΦ) (j / 2) a
    rwa [hjj] at h
  have hT₂ : ∀ a : Fin g → ℕ, HasBunchSectors δ (↑H * Y₂ * ↑H⁻¹ :
        Module.End K (bhmvStateSpace K A [g + 1]))
      (Fin.cons (j / 2) a) j (bundleEnd a (2 * i + 1)) := fun a => by
    have h := hasBunchSectors_conj_meridianKind (show (i : ℕ) + 2 ≤ g + 1 by omega) hδA hδ
      (adds_flatLift_arcCurve (show 1 < g + 1 by omega) hΦ) (j / 2) a
    rwa [hjj] at h
  have hkill : ∀ γ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)),
      aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ K A γ.flatLift)) (Polynomial.Chebyshev.S K ((r : ℤ) - 1)) = 0 :=
    fun γ => aeval_flatLift_colour_eq_zero hA hr hrr γ
  have hkill' : ∀ γ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)),
      aeval (↑H * bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ K A γ.flatLift) * ↑H⁻¹ : Module.End K (bhmvStateSpace K A [g + 1]))
        (Polynomial.Chebyshev.S K ((r : ℤ) - 1)) = 0 :=
    fun γ => by rw [aeval_units_conj, hkill, mul_zero, zero_mul]
  have hYY : Commute Y₂ Y₁ :=
    Commute.map (commute_mk_flatLift (StandardCollar.orientation (g + 1)) K A
      (disjoint_arcCurve_sides (show 1 < g + 1 by omega)))
      (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1)))
  have hcomm : ∀ P Q : Polynomial K, aeval Y₂ P * aeval Y₁ Q = aeval Y₁ Q * aeval Y₂ P :=
    fun P Q => (commute_aeval hYY P Q).eq
  have h₁ := Skein.aeval_twistPolynomial_inv_mul hA (by omega) (hkill _ : aeval Y₁ _ = 0)
  have h₂ := Skein.aeval_twistPolynomial_inv_mul hA (by omega) (hkill _ : aeval Y₂ _ = 0)
  exact upperLetterOperator_comb_of_sectors hA hr hrr hA4 hδA hδ hj hjr hg i pos hC hT₁ hT₂
    (hkill' _) (hkill' _) (hkill' _) hcomm h₁ h₂ hu hσ l

/-- With a power of the twist polynomial for that of the inverse parameter the operator of an
upper letter is the same. -/
theorem upperLetterOperator_twistPolynomial_pow (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (hg : 0 < g)
    {c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range)
    (u : (Module.End K (bhmvStateSpace K A [g + 1]))ˣ) (i : Fin g) (pos : Bool) :
    upperLetterOperator A (twistPolynomial A r ^ (4 * r - 1)) (twistPolynomial A r)
        (pointedRepresentation A hg (SkeinAlgebra.mk _ K A c.flatLift)) u i pos =
      upperLetterOperator A (twistPolynomial A⁻¹ r) (twistPolynomial A r)
        (pointedRepresentation A hg (SkeinAlgebra.mk _ K A c.flatLift)) u i pos := by
  rw [pointedRepresentation_flatLift_rangeCurve hg hc]
  simp only [upperLetterOperator, map_pow,
    ← Skein.aeval_twistPolynomial_inv_eq_pow hA (by omega)
      (aeval_flatLift_colour_eq_zero hA hr hrr _)]

end QuantumRep

end Canon

end

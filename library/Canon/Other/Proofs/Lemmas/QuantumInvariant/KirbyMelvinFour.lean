import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BandSlideInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauFour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauThreeUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnorientedKirbyBracket
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyMelvinNormalisation

/-!
# Kirby invariance of `τ₄` in the normalisation of Kirby and Melvin

At order four the value is `2` to minus the nullity of the linking matrix times `τ_ζ` at the root
`exp (π i / 8)`. Both factors are the same for all presentations of a manifold.

## Main results

* `Canon.SpatialFramedLink.IsKirbyEquivalent.isKirbyMelvinValue_four_iff`
* `Canon.ClosedOrientedManifold.IsPresentedBy.isKirbyMelvinInvariant_four_iff`
-/

noncomputable section

open Complex

namespace Canon

namespace LinkDiagram

/-- The root `exp (π i / 8)` is a primitive sixteenth root of unity. -/
theorem isPrimitiveRoot_exp_pi_eighth :
    IsPrimitiveRoot (Complex.exp (Real.pi * I / 8)) 16 := by
  convert Complex.isPrimitiveRoot_exp 16 (by norm_num) using 2
  push_cast
  ring

/-- At order four the value of Kirby and Melvin is `2` to minus the nullity times `τ_ζ`. -/
theorem kirbyMelvinValue_four_eq (D : LinkDiagram) :
    D.kirbyMelvinValue 4 =
      (2 : ℂ)⁻¹ ^ ((D.numComponents : ℤ) - D.positiveIndex - D.negativeIndex) *
        D.wrtValue 4 (Units.mk0 (Complex.exp (Real.pi * I / 8)) (Complex.exp_ne_zero _)) := by
  set z : ℂˣ := Units.mk0 (Complex.exp (Real.pi * I / 8)) (Complex.exp_ne_zero _) with hzdef
  have hz : IsPrimitiveRoot (z : ℂ) 16 := isPrimitiveRoot_exp_pi_eighth
  have hz' : IsPrimitiveRoot ((-z : ℂˣ) : ℂ) 16 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow (p := 2) (n := 3) ?_ ?_
    · rw [Units.val_neg, show 2 ^ 3 = 8 from rfl, (show Even 8 by decide).neg_pow,
        pow_eight_eq_neg_one hz]
      norm_num
    · rw [Units.val_neg, show 2 ^ (3 + 1) = 16 from rfl, (show Even 16 by decide).neg_pow,
        hz.pow_eq_one]
  have hroot : Units.mk0 (Complex.exp (Real.pi * I / (2 * (4 : ℕ)))) (Complex.exp_ne_zero _) = z :=
    Units.ext (congrArg Complex.exp (by push_cast; ring))
  have hc : Complex.exp (-(3 * Real.pi * I * (((4 : ℕ) : ℂ) - 2) / (4 * (4 : ℕ)))) =
      ((z : ℂ) ^ 3)⁻¹ := by
    rw [hzdef, Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    push_cast; ring
  have hb : ((Real.sqrt (2 / (4 : ℕ)) * Real.sin (Real.pi / (4 : ℕ)) : ℝ) : ℂ) = 2⁻¹ := by
    rw [Nat.cast_ofNat, Real.sin_pi_div_four, ← mul_div_assoc, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hK' := KnotExample.curlMirror_isProjectionOf_curlKnot
  have hK := hK'.mirror
  rw [mirror_mirror] at hK
  obtain ⟨hp, hq⟩ := bracketEval_kirbyBracket_three_curls hz'
  rw [Units.val_neg, (by decide : Odd (3 : ℤ)).neg_zpow] at hp
  rw [Units.val_neg, (by decide : Odd (-3 : ℤ)).neg_zpow] at hq
  rw [kirbyMelvinValue, wrtValue, if_neg (by norm_num), hroot, hc, hb,
    hK.bracketEval_kirbyJones 4 z, hK'.bracketEval_kirbyJones 4 z, hp, hq]
  have hz0 := z.ne_zero
  simp only [zpow_sub₀ (inv_ne_zero (pow_ne_zero 3 hz0)), zpow_sub₀ (inv_ne_zero (two_ne_zero' ℂ)),
    zpow_natCast, zpow_neg, zpow_ofNat, inv_pow, mul_pow, neg_mul_neg]
  field_simp

variable {F G : SpatialFramedLink} {D E : LinkDiagram}

/-- All diagrams of a framed link, in whatever directions, give one value at order four. -/
theorem RepresentsFramed.kirbyMelvinValue_four_eq_of_isIsotopicUnoriented
    (hD : D.RepresentsFramed F) (hE : E.RepresentsFramed G) (h : F.IsIsotopicUnoriented G) :
    D.kirbyMelvinValue 4 = E.kirbyMelvinValue 4 := by
  obtain ⟨hp, hq⟩ := hD.indices_eq hE h
  have hn : D.numComponents = E.numComponents := by
    obtain ⟨_, κ, -⟩ := h
    rw [hD.represents.numComponents_eq, hE.represents.numComponents_eq]
    exact Fin.equiv_iff_eq.1 ⟨κ⟩
  rw [kirbyMelvinValue, kirbyMelvinValue, hD.kirbyJones_eq hE h, hp, hq, hn]

end LinkDiagram

namespace SpatialFramedLink

variable {F G : SpatialFramedLink}

/-- Any one diagram gives the value at order four of a framed link. -/
theorem isKirbyMelvinValue_four_iff_of_representsFramed {D : LinkDiagram}
    (hD : D.RepresentsFramed F) (x : ℂ) :
    F.IsKirbyMelvinValue 4 x ↔ x = D.kirbyMelvinValue 4 := by
  refine ⟨?_, fun h => ⟨by norm_num, D, hD, h⟩⟩
  rintro ⟨-, E, hE, rfl⟩
  exact hE.kirbyMelvinValue_four_eq_of_isIsotopicUnoriented hD F.isIsotopicUnoriented_refl

/-- Kirby equivalent framed links have the same value at order four. -/
theorem IsKirbyEquivalent.isKirbyMelvinValue_four_iff (h : F.IsKirbyEquivalent G) (x : ℂ) :
    F.IsKirbyMelvinValue 4 x ↔ G.IsKirbyMelvinValue 4 x := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨E, hE⟩ := G.exists_representsFramed
  obtain ⟨M, hM⟩ := F.exists_isSurgeryPresentation
  have hF : M.IsPresentedBy F := ⟨M, hM, AreOrientedHomeomorphic.refl _⟩
  rw [isKirbyMelvinValue_four_iff_of_representsFramed hD,
    isKirbyMelvinValue_four_iff_of_representsFramed hE, LinkDiagram.kirbyMelvinValue_four_eq,
    LinkDiagram.kirbyMelvinValue_four_eq, (hE.isWRTValue_iff 4 _ _).1
      ((h.hasSameWRTValues 4 (by norm_num) _ LinkDiagram.isPrimitiveRoot_exp_pi_eighth _).1
        ((hD.isWRTValue_iff 4 _ _).2 rfl))]
  obtain ⟨hp, hq⟩ := hD.indices_eq_inertia
  obtain ⟨hp', hq'⟩ := hE.indices_eq_inertia
  have := hF.nullity_eq (hF.of_isKirbyEquivalent h)
  rw [hD.represents.numComponents_eq, hE.represents.numComponents_eq, hp, hq, hp', hq', this]

end SpatialFramedLink

/-- At order four the invariant of a manifold is the value of any presenting link. -/
theorem ClosedOrientedManifold.IsPresentedBy.isKirbyMelvinInvariant_four_iff
    {M : ClosedOrientedManifold 3} {F : SpatialFramedLink} (hF : M.IsPresentedBy F) (x : ℂ) :
    M.IsKirbyMelvinInvariant 4 x ↔ F.IsKirbyMelvinValue 4 x := by
  refine ⟨?_, fun h => ⟨F, hF, h⟩⟩
  rintro ⟨G, ⟨N, hN, e⟩, hx⟩
  obtain ⟨P, hP, e'⟩ := hF
  exact (((hN.areOrientedHomeomorphic_iff_isKirbyEquivalent hP).1
    (e.trans e'.symm)).isKirbyMelvinValue_four_iff x).1 hx

end Canon

end

import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Transport
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Invariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Structure
import Canon.VolumeConjecture.KashaevExpansion.Statements

/-!
# Ohtsuki's expansion for `5₂`

The complement of a knot `5₂` is diffeomorphic, with orientation, to that of a link with the closed
word or its mirror image as diagram.  For the word a positive structure has the group of the three
glued tetrahedra, whose flattenings give the Chern–Simons invariant `2π Im ς`; for the mirror
image a structure positive for the opposite orientation has it, so the invariant is `-2π Im ς`.
The expansion of Kashaev's sum at the saddle finishes the proof.

## Main results

* `VolumeConjecture.ohtsuki_fiveTwo_proved`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Filter Asymptotics

open Hyperbolic (CompleteStructure IsChernSimonsInvariant)
open Canon.FiveTwo (IsSaddle IsShape potential gluing word)

namespace VolumeConjecture.Expansion.FiveTwo

variable {t₀ u₀ : ℂ}

/-- A positive structure of finite volume with a gauge and the group of the glued tetrahedra has
the invariant `2π Im ς` at every saddle. -/
theorem isChernSimonsInvariant_of_group {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hs : IsSaddle t₀ u₀) {q : ℂ} (hq : IsShape q)
    {S : CompleteStructure M} (hS : S.IsPositive o) (hv : S.volume ≠ ⊤)
    {f : Hyperbolic.UpperHalfSpace → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hf : S.IsGauge f)
    (hgroup : Hyperbolic.otherGroup S.Γ = (gluing q).group) :
    IsChernSimonsInvariant o (2 * π * (potential t₀ u₀ - 3 * π * Complex.I / 8).im) := by
  obtain rfl := eq_of_isShape hs.isShape.1 hq
  obtain ⟨F, hF, -, hsum⟩ := exists_flattening_saddle hs
  rw [← hsum]
  refine isChernSimonsInvariant_of_idealGluing (l := edgeLog _)
    (w := orderedVertices (gluing _) vertexOrder) hS hv ⟨f, hf⟩
    (Canon.FiveTwo.isMatched_gluing hq) (Canon.FiveTwo.isGauge_gluing hq) hgroup
    (isVertexOrder_gluing _) (fun t k => ⟨1, one_ne_zero, (one_smul _ _).symm⟩) (fun a i => ?_)
    (fun t a b hab => exp_two_mul_edgeLog hq t hab.ne) (facePairs_edgeLog _)
    (fun t => (hF t).1) fun t => (hF t).2
  have h := Canon.FiveTwo.pairing_mulVec hq a.1 (vertexOrder a.1 a.2)
    (vertexOrder a.1 (a.2.succAbove i))
    ((vertexOrder a.1).injective.ne (Fin.succAbove_ne a.2 i))
  simp only [orderedVertices, Function.comp_apply]
  rw [← (isVertexOrder_gluing _).perm_ord_succAbove a i]
  exact h

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The invariant passes from a model complement to the complement of the knot. -/
theorem exists_model_complement (hhyp : K.IsHyperbolic) (hiso : K₀.toSphere.IsotopicB K)
    {D : Canon.LinkDiagram}
    (hD : D.Represents K₀.toPeriodOne ∨ D.Represents K₀.toPeriodOne.reverse)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    ∃ (M : Canon.Link) (K₁ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (oU₁ : Manifold.Orientation (𝓡 3) ↥K₁.complement),
      oU₁.Preserves (Manifold.sphereOrientation 3) Subtype.val ∧ K₁.IsHyperbolic ∧ M.IsKnot ∧
        Nonempty (D.Visits M) ∧ K₁.carrier = M.sphereImage ∧
        ∀ c : ℝ, IsChernSimonsInvariant oU₁ c → IsChernSimonsInvariant oU c := by
  obtain ⟨M, K₁, hM, hV, hcar, g, hgo, hg⟩ := exists_model hiso hD
  obtain ⟨φ, hφ⟩ := exists_complement_diffeomorph g hg
  obtain ⟨oU₁, hU₁⟩ := exists_preserves_subtype_val (K := K₁)
  exact ⟨M, K₁, oU₁, hU₁, isHyperbolic_of_homeomorph φ.symm.toHomeomorph hhyp, hM, hV, hcar,
    fun c => isChernSimonsInvariant_of_preserves φ (preserves_complement hgo hφ hU₁ hU)⟩

/-- A knot `5₂` is hyperbolic and its oriented complement has the expansion. -/
theorem isHyperbolic_and_hasKashaevExpansion (hK : Knot.IsFiveTwo K)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    K.IsHyperbolic ∧ HasKashaevExpansion K oU := by
  obtain ⟨t₀, u₀, hs⟩ := Canon.FiveTwo.exists_saddle
  have hhyp := (isHyperbolic_and_volume hK hs).1
  refine ⟨hhyp, ?_⟩
  obtain ⟨K₀, D, hiso, rfl | rfl, hD⟩ := exists_representative hK
  · obtain ⟨M, K₁, oU₁, hU₁, hhyp₁, hM, hV, hcar, htr⟩ := exists_model_complement hhyp hiso hD hU
    obtain ⟨q, S, f, hq, hS, hv, hf, hgroup⟩ := exists_structure_word hhyp₁ hU₁ hM hV hcar
    exact hasKashaevExpansion_word hK hiso hD hs
      (htr _ (isChernSimonsInvariant_of_group hs hq hS hv hf hgroup))
  · obtain ⟨M, K₁, oU₁, hU₁, hhyp₁, hM, hV, hcar, htr⟩ := exists_model_complement hhyp hiso hD hU
    obtain ⟨q, S, f, hq, hS, hv, hf, hgroup⟩ := exists_structure_mirror hhyp₁ hU₁ hM hV hcar
    have h := isChernSimonsInvariant_neg (isChernSimonsInvariant_of_group hs hq hS hv hf hgroup)
    rw [Manifold.Orientation.neg_neg] at h
    exact hasKashaevExpansion_mirror hK hiso hD hs (htr _ h)

end VolumeConjecture.Expansion.FiveTwo

namespace VolumeConjecture

attribute [local instance 0] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1

/-- **Ohtsuki's expansion for the knot `5₂`.**

Route: Ohtsuki's saddle point proof.  The invariant is Kashaev's double sum up to a root of unity
(`Expansion.FiveTwo.eval₂_ofLink_word`, `Expansion.FiveTwo.eval₂_ofLink_mirror`).  The series of
the quantum dilogarithm is `Expansion.exists_norm_qdilog_sub_sum_le`, for the summand
`Expansion.FiveTwo.exists_norm_levelExponent_sub_sum_le`.  The saddle point method is
`Expansion.exists_saddle_expansion` and gives all orders in
`Expansion.FiveTwo.exists_expansion_kashaevSum`.
Departures: the sum becomes the integral through the saddle by moving contours
(`Canon.FiveTwo.eventually_norm_sum_sub_integral_le`), not by Poisson summation; and the complex
volume is not read off the potential: the volume is `Expansion.FiveTwo.isHyperbolic_and_volume`,
a positive structure has the group of three ideal tetrahedra
(`Expansion.FiveTwo.exists_structure_word`, `Expansion.FiveTwo.exists_structure_mirror`), whose
flattened Rogers values give the Chern–Simons invariant
(`Expansion.isChernSimonsInvariant_of_idealGluing`) and sum to `2π i ς`
(`Expansion.FiveTwo.two_pi_I_mul_rate`). -/
theorem ohtsuki_fiveTwo_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFiveTwo K) (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    K.IsHyperbolic ∧
      ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
        2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
        ∀ d : ℕ, 1 ≤ d →
          (fun N : ℕ =>
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
                  (ColoredJones.ofLink K N) /
                (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
              (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
            =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ :=
  Expansion.FiveTwo.isHyperbolic_and_hasKashaevExpansion hK hU

end VolumeConjecture

end

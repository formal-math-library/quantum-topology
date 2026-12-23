/-
The Ohtsuki series of a rational homology sphere: existence.
-/
import Canon.Bridge.Proofs.WRT.OddColourIntegral
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.RationalHomologySphere
import Canon.WRT.PerturbativeInvariant.Statements

/-!
# Existence of the Ohtsuki series

Ohtsuki's theorem: the congruences of a rational homology sphere have a solution with rational
coefficients.

## Main results

* `WRT.exists_isRationalOhtsukiSeries_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT

/-- Existence of the Ohtsuki series: at every odd prime the `SO(3)` invariant of a rational
homology sphere has one value, an element of `ℤ[ζ_p]`, and the congruences of Ohtsuki have a
solution with rational coefficients; proved.

Route: the proof is the one of Ohtsuki (A polynomial invariant of rational homology 3-spheres),
which cites four results.  (1) The `SO(3)` invariant of Kirby and Melvin comes from a surgery
presentation and does not depend on it: `WRT.exists_isPSUValue_two`,
`WRT.IsPSUValue.isSO3RTInvariant` and `Canon.ClosedOrientedManifold.IsSO3RTInvariant.eq` (Kirby's
theorem), gathered in
`Manifold3.IsRationalHomologySphere.exists_isPSUValue_two_iff_oddColourValue`.  (2) The linking
matrix has determinant `± |H₁(M; ℤ)|`:
`Manifold3.IsRationalHomologySphere.natAbs_det_linkingMatrix`.  (3) The theorem of Murakami on
integrality: `Canon.LinkDiagram.RepresentsFramed.oddColourValue_mem_adjoin`; departure: the sum
over the colours is expanded at `A = exp h`, and divisibility by `ζ - 1` is read off the excess
of each term.  (4) A presentation becomes algebraically split after adding split framed unknots,
that is connected sums with lens spaces, and slides:
`Canon.SpatialFramedLink.exists_algebraicallySplit_oddColourValue`; the series of the lens spaces
begin with a unit and are divided out in `Canon.SpatialFramedLink.exists_series_oddColourValue`.
The congruences for an algebraically split link are
`Canon.SpatialFramedLink.exists_series_oddColourValue_of_diagonal`, with the quadratic Gauss sums
of `OhtsukiGauss.two_mul_colourSum` and their congruences `OhtsukiGauss.isCongr_termValue`;
departure: they rest on Habiro's cyclotomic expansion of the coloured Jones function
(`Canon.SpatialFramedLink.exists_evenColour_expansion`) in place of the bound of Melvin and Morton
on its degrees. -/
theorem exists_isRationalOhtsukiSeries_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∀ p : ℕ, p.Prime → Odd p →
      ∃ t ∈ Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / p)},
        ∀ s : ℂ, IsPSUValue 2 p M.carrier M.orientation s ↔ s = t) ∧
      ∃ x : PowerSeries ℚ, IsRationalOhtsukiSeries M.carrier M.orientation x := by
  obtain ⟨F, h0, hdet, hval⟩ :=
    hM.exists_isPSUValue_two_iff_oddColourValue M.orientation
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  refine ⟨fun p hp ho => ?_, ?_⟩
  · have h3 : 3 ≤ p := by obtain ⟨j, rfl⟩ := ho; have := hp.two_le; omega
    obtain ⟨a, ha, ha4⟩ := exists_primitiveRoot_pow_four_eq_exp ho h3
    refine ⟨D.oddColourValue p a, ?_, hval p ho h3 a ha ha4 D hD⟩
    rw [← ha4]
    exact hD.oddColourValue_mem_adjoin h0 hp (by omega)
      (ha4 ▸ Complex.isPrimitiveRoot_exp p hp.ne_zero)
  · obtain ⟨x, P, hx⟩ := F.exists_series_oddColourValue h0
    refine ⟨x, hM, max P 2, fun p hp ho hP => ?_⟩
    have := Fact.mk hp
    obtain ⟨a, ha, ha4⟩ := exists_primitiveRoot_pow_four_eq_exp ho (by omega : 3 ≤ p)
    refine ⟨D.oddColourValue p a, hval p ho (by omega) a ha ha4 D hD, ?_⟩
    have h := (hx p (by omega) a ha D hD).exists_congruence
    rw [ha4, hdet] at h
    simpa [IsCongruentAtPrime.IsExpansion, IsCongruentToPartialSum] using h

end WRT

end

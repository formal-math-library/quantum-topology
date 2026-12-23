/-
The expansion at the closures of the word of the knot 6₁ with all crossings changed.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FlatteningCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Rate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Sum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Value

/-!
# The knot `6₁`

The certified flattenings of the gluing are those of the rate at the saddle, so every closure of
the mirrored word is hyperbolic and its Kashaev invariants have the expansion of the statements.

## Main results

* `VolumeConjecture.Expansion.SixOne.isHyperbolic_and_hasKashaevExpansion`
-/

noncomputable section

open scoped Manifold Real
open Complex Filter Metric
open Canon.SixOne (IsSaddle potential saddleShape ratio)

namespace VolumeConjecture.Expansion.SixOne

/-- The flattenings have the integers of the rate. -/
theorem flatteningTest :
    gluingData.flatteningTest rank ![0, -1, -1, 0] ![0, 0, 0, 1] = true := by
  decide +kernel

/-- The shapes of the ordered tetrahedra as elements. -/
theorem flatShape_table : ∀ i : Fin 4,
    RootData.eqElt
      (rootData.mulElt (![[0, 1, 1, 1], [0, 0, 0, 1], [0, 1, 0, 1], [1, -1, -1, -1]] i)
        (gluingData.flatShape rank i).2)
      (gluingData.flatShape rank i).1 = true := by
  decide +kernel

/-- **The statements at every closure of the mirrored word.** -/
theorem isHyperbolic_and_hasKashaevExpansion
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk mirrorWord)) L₀) :
    L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion L₀.toSphere oU := by
  obtain ⟨u, hu⟩ := exists_isRoot
  obtain ⟨x₀, y₀, hs⟩ := Canon.SixOne.exists_saddle
  obtain ⟨F, hF⟩ :=
    GluingData.exists_flattening_of_flatteningTest gluingData_isValid hu flatteningTest
  have hz : ∀ i, (F i).z.1 = ![1 - ratio (saddleShape x₀ y₀),
      1 - saddleShape x₀ y₀ * ratio (saddleShape x₀ y₀), 1 - (saddleShape x₀ y₀)⁻¹,
      ratio (saddleShape x₀ y₀)] i := fun i => by
    have hv := isIndependent_orderedVertices (gluingData_isValid.isMatched hu)
      (fun i => (GluingData.rankPerm rank i).symm) i
    have hden : coeffValue u (gluingData.flatShape rank i).2 ≠ 0 := by
      simp only [GluingData.flatShape, hu.coeffValue_mulElt, GluingData.coeffValue_positionDet hu]
      exact mul_ne_zero (Canon.IdealTetrahedron.vecDet_ne_zero hv (by decide))
        (Canon.IdealTetrahedron.vecDet_ne_zero hv (by decide))
    have e := RootData.coeffValue_eq_of_eqElt (u := u) (flatShape_table i)
    rw [show rootData = gluingData.root from rfl, hu.coeffValue_mulElt] at e
    have hq : u ^ 4 + u ^ 2 - u + 1 = 0 :=
      saddleShape_eq hs hu ▸ hs.isShape.quartic
    have hu0 : u ≠ 0 := saddleShape_eq hs hu ▸ hs.isShape.ne_zero
    rw [(hF i).2.2.1, fracValue, ← e, mul_div_cancel_right₀ _ hden, saddleShape_eq hs hu]
    fin_cases i <;> simp [ratio, Canon.SixOne.invSq] <;> field_simp <;> grind
  obtain ⟨k, hk⟩ := exists_two_pi_I_mul_rate hs hz (fun i => (hF i).2.2.2.1)
    fun i => (hF i).2.2.2.2
  obtain ⟨a, κ, ha, hexp⟩ := exists_expansion_kashaevSum hs
  obtain ⟨e⟩ := nonempty_homeomorph_gluing hw u
  refine SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates gluingData_isValid hu
    holonomyData_isValid orderTest (fun i => ⟨(hF i).1, (hF i).2.1⟩) hw e (k := k) ?_
    ((eventually_ge_atTop 1).mono fun N hN => kashaevValue_of_isClosure_mirrorWord hw hN) ha hexp
  rw [hk]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  ring

end VolumeConjecture.Expansion.SixOne

end

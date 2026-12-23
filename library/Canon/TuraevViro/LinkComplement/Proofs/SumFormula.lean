/-
Proof of the formula for the Turaev–Viro invariants of link complements.
-/
import Canon.TuraevViro.LinkComplement.Statements
import Canon.Bridge.Proofs.TuraevViro.LinkExteriorValue
import Canon.Bridge.Proofs.TuraevViro.LinkIdealTriangulation
import Canon.Bridge.Proofs.TuraevViro.LinkJonesSum
import Canon.Bridge.Proofs.TuraevViro.LinkLevelThree
import Canon.Bridge.Proofs.TuraevViro.SublinkGrowth

/-!
# Turaev–Viro invariants of link complements as sums of squared coloured Jones values: proof

* `TuraevViro.invariant_linkComplement_eq_sum_sq_coloredJones_proved`
-/

open scoped Manifold Real

namespace TuraevViro

/-- **Turaev–Viro invariants of link complements as sums of squared coloured Jones values.**

Route: the proof of Theorem 1.1 in the source. Over all the colours the invariant is `2^(n-1)`
times the state sum of even colours, Theorem 2.9
(`Knot.Tube.invariant_eq_two_pow_mul_turaevViroSO3`). This state sum is the invariant of the double,
Theorem 3.1 (`Canon.so3TuraevViroSum_eq_rtInvariant_double_proved`), here of the double of the
exterior of tubes about the link, whose Euler characteristic is zero
(`Canon.TubeExterior.exists_tubesDouble`). In the theory of Theorem 2.3
(`Canon.exists_bhmv_tqft_proved`) the double is the squared norm of a vector in the space of the
tori, in the basis of Theorem 2.4 (`Canon.TubeExterior.thetaValue_double_eq_sum`). Its coordinates
are the values of the sphere on the coloured link, `η'` times the coloured brackets of a diagram by
Remark 2.2 (`Canon.SpatialFramedLink.exists_sphereTubes`), so that the state sum is `η'²` times the
sum of their squared norms (`Canon.SpatialFramedLink.exists_tubes_so3TuraevViroSum_eq`). By relation
(2.1) these norms are those of the coloured Jones values (`Knot.FramedLink.sum_sq_norm_eval₂_eq`).
The ideal triangulation is `Knot.Tube.exists_isIdeal_exterior`. -/
theorem invariant_linkComplement_eq_sum_sq_coloredJones_proved {n : ℕ} (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ X, L.IsCompactComplement X ∧ ∃ T : GluedTetrahedra ↥X, T.IsIdeal) ∧
      (∃ (L₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
          (J : (Fin n → ℕ) → LaurentPolynomial ℤ),
        L₀.toLink.toSphere.IsotopicB L ∧ ColoredJones.IsColoredJonesFunction L₀ J) ∧
      ∀ (m r : ℕ), 1 ≤ m → r = 2 * m + 1 →
        ∀ X, L.IsCompactComplement X → ∀ T : GluedTetrahedra ↥X, T.IsIdeal →
          ∀ (L₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
            (J : (Fin n → ℕ) → LaurentPolynomial ℤ),
            L₀.toLink.toSphere.IsotopicB L → ColoredJones.IsColoredJonesFunction L₀ J →
              T.invariant r
                  (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
                ((2 ^ (n - 1) * (2 * Real.sin (2 * π / r) / Real.sqrt r) ^ 2 *
                  ∑ i ∈ Fintype.piFinset fun _ : Fin n => Finset.Icc 1 m,
                    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                      (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))
                      (J i)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨T₀⟩ := Knot.Tube.nonempty_sphere L
  refine ⟨⟨T₀.exterior, ⟨T₀, rfl⟩, T₀.exists_isIdeal_exterior hn⟩,
    L.exists_isColoredJonesFunction_toSphere, ?_⟩
  rintro m r hm rfl X ⟨T', rfl⟩ G - L₀ J hiso hJ
  set A : ℂˣ :=
    Units.mk0 (Complex.exp (π * Complex.I / (2 * m + 1 : ℕ))) (Complex.exp_ne_zero _)
  have hA : (A : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ)) := rfl
  have hprim : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)) := by
    rw [hA, show (π : ℂ) * Complex.I / (2 * m + 1 : ℕ) =
      2 * π * Complex.I / (2 * (2 * m + 1) : ℕ) by push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  have hprim' : IsPrimitiveRoot A (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.1 hprim
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  -- the value of the even colours
  obtain ⟨t, ht, hcore, hval⟩ := L₀.toPeriodOneFramed.exists_tubes_so3TuraevViroSum_eq hn
  obtain ⟨D, hD⟩ := L₀.toPeriodOneFramed.exists_representsFramed
  have hq : ((A ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / (2 * m + 1 : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, hA, ← Complex.exp_nat_mul]
    ring_nf
  have hSO3 := Knot.Tube.invariantSO3_eq_of_circleTubes hiso.symm
    (F := L₀.toPeriodOneFramed) rfl T' ht hcore (by omega)
    (fun G' => hval _ hodd (by omega) _ A hq hA D hD G') G
  rw [T'.invariant_eq_two_pow_mul_turaevViroSO3 hn (Homeomorph.refl _) G hodd (by omega) hprim',
    show G.turaevViroSO3 (2 * m + 1) A = G.invariantSO3 (2 * m + 1) A from rfl, hSO3,
    Canon.LinkDiagram.so3Eta_of_eq_exp hA,
    L₀.sum_sq_norm_eval₂_eq hJ hD A hprim (by omega) m, show (2 * m + 1 - 1) / 2 = m by omega]
  push_cast
  ring

end TuraevViro

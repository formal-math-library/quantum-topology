/-
Homeomorphisms of connected surfaces whose orientation is tested on one planar chart.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation

/-!
# Orientation read in one planar chart

A homeomorphism of a connected surface preserves orientation as soon as it carries one map of the
plane, orientation preserving at a point, to one which is orientation preserving there.

## Main results

* `BordismPresentation.ModularFunctor.preservesOrientationAt_conj_of_neg`.
* `BordismPresentation.ModularFunctor.homeomorphPreserves_of_preservesOrientationAt`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Module Filter

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {φ : ℂ → S} {z : ℂ}

/-- A map preserving the opposite orientation preserves the orientation after conjugation. -/
theorem preservesOrientationAt_conj_of_neg {o : Manifold.Orientation (𝓡 2) S}
    (h : Surface.PreservesOrientationAt (-o) φ z) :
    Surface.PreservesOrientationAt o (φ ∘ conj) (conj z) := by
  obtain ⟨A, hA, hd⟩ := h
  suffices ∀ p, p = φ z → ∃ B : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) p,
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) p)
          ((finCongr Complex.finrank_real_complex.symm).trans (finCongr B.finrank_eq))
          (_root_.Orientation.map (Fin 2) B Complex.orientation) = o.toFun p ∧
        IsOrientationPreservingAt (fun w => B.symm (extChartAt (𝓡 2) p (φ (conj w)))) (conj z) from
    this _ (congrArg φ (Complex.conj_conj z))
  rintro _ rfl
  let K : ℂ ≃ₗ[ℝ] ℂ := Complex.conjAe.toLinearEquiv
  have hK : _root_.Orientation.map (Fin 2) K Complex.orientation = -Complex.orientation :=
    (_root_.Orientation.map_eq_neg_iff_det_neg _ _
      (by rw [Fintype.card_fin, Complex.finrank_real_complex])).2
      (by show LinearMap.det (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0
          rw [Complex.det_conjAe]; norm_num)
  refine ⟨K.trans A, ?_, ?_⟩
  · have e : _root_.Orientation.map (Fin 2) (K.trans A) Complex.orientation =
        -_root_.Orientation.map (Fin 2) A Complex.orientation := by
      rw [← _root_.Orientation.map_neg, ← hK]
      induction Complex.orientation using Module.Ray.ind with | h v hv => rfl
    rw [e, _root_.Orientation.reindex_neg]
    refine (congrArg (fun u => -u) hA).trans ?_
    exact _root_.Orientation.neg_neg_eq (o.toFun (φ z))
  · refine (hd.conj Complex.conjCLE).congr (Eventually.of_forall fun w => ?_)
    have hs : Complex.conjCLE.symm w = conj w :=
      Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm
    show Complex.conjCLE (A.symm _) = K.symm (A.symm _)
    rw [hs]
    rfl

/-- **Orientation read in one chart.** A homeomorphism of a connected surface which carries an
orientation-preserving map of the plane to one preserves orientation. -/
theorem homeomorphPreserves_of_preservesOrientationAt [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {h : S ≃ₜ S'}
    (hc : ContinuousAt φ z) (hφ : Surface.PreservesOrientationAt o φ z)
    (hh : Surface.PreservesOrientationAt o' (h ∘ φ) z) : o.HomeomorphPreserves o' h := by
  refine (o.homeomorphPreserves_or_neg o' h).resolve_right fun hn => ?_
  exact BordismPresentation.not_preservesOrientationAt_conj hh
    (preservesOrientationAt_conj_of_neg (hφ.comp_homeomorph hc hn))

end BordismPresentation.ModularFunctor

end

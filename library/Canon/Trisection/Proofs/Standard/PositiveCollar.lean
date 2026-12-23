/-
Diffeomorphisms that carry a positive collar to a positive collar.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides

/-!
# Diffeomorphisms with positive collars

A diffeomorphism of closed three-manifolds that carries a positive collar of a surface to a positive
collar, by a positive map of the surfaces, preserves the orientation.

## Main results

* `HandleCalculus.Standard.isOrientationPreserving_of_collars`
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Manifold3

/-- A positive diffeomorphism carries one positive collar near its middle to another. -/
theorem isOrientationPreserving_of_collars {Y N : ClosedOrientedManifold 3}
    [ConnectedSpace Y.carrier] [ConnectedSpace N.carrier] {S S' : ClosedOrientedManifold 2}
    {C : S.carrier × ℝ → Y.carrier} {C' : S'.carrier × ℝ → N.carrier}
    (hC : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) Y.orientation C)
    (hCd : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C)
    (hC' : IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real) N.orientation C')
    (hC'd : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C')
    (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hφ : IsOrientationPreserving S.orientation S'.orientation φ)
    (Φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ p t, |t| < δ → Φ (C (p, t)) = C' (φ p, t)) (p : S.carrier) :
    IsOrientationPreserving Y.orientation N.orientation Φ := by
  refine (Bridge.isOrientationPreserving_or_neg Φ).resolve_right fun hneg => ?_
  set a : S.carrier × ℝ := (p, 0)
  have hP : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
      (S'.orientation.prod ManifoldOrientation.real) (Prod.map φ id) :=
    hφ.prodMap (isOrientationPreserving_id _) (φ.mdifferentiable (by simp)) mdifferentiable_id
  have hev : Φ ∘ C =ᶠ[𝓝 a] C' ∘ Prod.map φ id :=
    eventually_of_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show a ∈ univ ×ˢ Ioo (-δ) δ from
      ⟨mem_univ _, neg_lt_zero.2 hδ, hδ⟩)) fun z hz => he z.1 z.2 (abs_lt.2 hz.2)
  have h : PreservesOrientationAt (S.orientation.prod ManifoldOrientation.real) N.orientation
      (Φ ∘ C) a :=
    (PreservesOrientationAt.comp (hC' _) (hP a) (hC'd _)
      (((φ.mdifferentiable (by simp)).prodMap mdifferentiable_id) a)).congr hev
  exact ((PreservesOrientationAt.of_comp_right (hC a) h (Φ.mdifferentiable (by simp) _)
    (hCd a)).not_neg) (hneg (C a))

end HandleCalculus.Standard

end

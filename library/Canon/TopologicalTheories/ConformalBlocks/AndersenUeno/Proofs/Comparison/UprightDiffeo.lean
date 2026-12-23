/-
Diffeomorphisms of the sphere which keep the equator and upward along it.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EquatorChart

/-!
# Upright diffeomorphisms of the sphere

An oriented diffeomorphism of the sphere is upright when, read in the stereographic charts centred
on the equator, it takes real numbers to real numbers and upward there to upward.  Composites of
upright diffeomorphisms are upright, and so are rotations about the polar axis.

## Main definitions and results

* `FarTopology.ConformalBlocks.IsUpright`: the condition.
* `FarTopology.ConformalBlocks.polarTurn a`: the rotation about the polar axis by the angle `a`.
* `FarTopology.ConformalBlocks.IsUpright.trans`,
  `FarTopology.ConformalBlocks.isUpright_polarTurn`.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology
open Filter

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The rotation of the sphere about the polar axis by the angle `a`. -/
def polarTurn (a : ℝ) : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier where
  toEquiv := Manifold.sphereEquiv (Surface.rotAxis a)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) (Surface.rotAxis a)).of_le le_top
  contMDiff_invFun :=
    (Manifold.contMDiff_sphereEquiv (n := 2) (Surface.rotAxis a).symm).of_le le_top

/-- The rotation moves the centres of the charts. -/
theorem polarTurn_equatorChart (a α : ℝ) (z : ℂ) :
    polarTurn a (equatorChart α z) = equatorChart (α + a) z :=
  Subtype.ext (rotAxis_chartVec a α z)

/-- The equator of the sphere is kept, and upward along it. -/
structure IsUpright (Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier) : Prop where
  /-- The orientation is kept. -/
  preserves : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) Ψ
  /-- Near a point of the equator the map is one of the plane which keeps the real axis and upward
  on it. -/
  chart : ∀ α x : ℝ, ∃ (β y c : ℝ) (g : ℂ → ℂ) (D : ℂ →L[ℝ] ℂ), 0 < c ∧
    D Complex.I = c • Complex.I ∧ g (x : ℂ) = (y : ℂ) ∧ HasFDerivAt g D (x : ℂ) ∧
    (∀ᶠ (t : ℝ) in 𝓝 x, (g (t : ℂ)).im = 0) ∧
    (fun z => Ψ (equatorChart α z)) =ᶠ[𝓝 (x : ℂ)] fun z => equatorChart β (g z)

/-- The identity is upright. -/
theorem isUpright_refl : IsUpright (Diffeomorph.refl (𝓡 2)
    (ClosedOrientedManifold.sphere 2).carrier ∞) where
  preserves x := Manifold.Orientation.preservesAt_id _ x
  chart α x := ⟨α, x, 1, id, ContinuousLinearMap.id ℝ ℂ, one_pos, by simp, rfl, hasFDerivAt_id _,
    Eventually.of_forall fun t => Complex.ofReal_im t, Eventually.of_forall fun _ => rfl⟩

/-- A rotation about the polar axis is upright. -/
theorem isUpright_polarTurn (a : ℝ) : IsUpright (polarTurn a) where
  preserves := (Manifold.preserves_sphereEquiv_iff 2 _).2 (Surface.det_rotAxis_pos _)
  chart α x := ⟨α + a, x, 1, id, ContinuousLinearMap.id ℝ ℂ, one_pos, by simp, rfl,
    hasFDerivAt_id _,
    Eventually.of_forall fun t => Complex.ofReal_im t,
    Eventually.of_forall fun z => polarTurn_equatorChart a α z⟩

/-- Composites of upright diffeomorphisms are upright. -/
theorem IsUpright.trans {Ψ Ψ' : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier} (h : IsUpright Ψ) (h' : IsUpright Ψ') :
    IsUpright (Ψ.trans Ψ') where
  preserves := Manifold.Orientation.Preserves.diffeomorph_trans h.preserves h'.preserves
  chart α x := by
    obtain ⟨β, y, c, g, D, hc, hD, hy, hg, hr, he⟩ := h.chart α x
    obtain ⟨γ, z, c', g', D', hc', hD', hz, hg', hr', he'⟩ := h'.chart β y
    have hgt : Tendsto g (𝓝 (x : ℂ)) (𝓝 (y : ℂ)) := hy ▸ hg.continuousAt
    refine ⟨γ, z, c' * c, g' ∘ g, D'.comp D, mul_pos hc' hc, ?_,
      (congrArg g' hy).trans hz, (hy.symm ▸ hg').comp (x : ℂ) hg, ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, hD, map_smul, hD', smul_smul, mul_comm]
    · have ht : Tendsto (fun t : ℝ => (g (t : ℂ)).re) (𝓝 x) (𝓝 y) := by
        have := (Complex.continuous_re.tendsto _).comp
          (hgt.comp (Complex.continuous_ofReal.tendsto x))
        simpa [Function.comp_def] using this
      filter_upwards [hr, ht.eventually hr'] with t h1 h2
      have e : ((g (t : ℂ)).re : ℂ) = g (t : ℂ) := Complex.ext rfl (by simp [h1])
      show (g' (g (t : ℂ))).im = 0
      exact e ▸ h2
    · filter_upwards [he, hgt.eventually he'] with w h1 h2
      exact (congrArg Ψ' h1).trans h2

end FarTopology.ConformalBlocks

end

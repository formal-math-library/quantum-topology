/-
The solid torus of a birth in a copy of the born level.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Graph
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.NewTube
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Space

/-!
# The solid torus in the born level

The solid torus about the oval lifts to every copy of the born level as a local diffeomorphism
of period one.  Where it is the exchanged tube, the turn of the circle is the turn of the normal
plane.

## Main results

* `HandleCalculus.exists_solid_lift`
* `HandleCalculus.fderiv_exchangeMap_ringTube`
-/

noncomputable section

open Set Filter Real Function Metric
open Kirby Kirby.Straightening
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold unitPoint rimPoint)

namespace HandleCalculus

/-- The four-space of the chart. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → M}

/-- **The solid torus in a copy of the born level.** -/
theorem exists_solid_lift (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {ψ : OpenPartialHomeomorph M E4} {a : ℝ}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hball : closedBall (0 : E4) 128 ⊆ ψ.target)
    (hcut : ∀ x ∈ ψ.source, N.cut x = a * Cerf.birthHeight (ψ x)) :
    ∃ σC : ℝ × ℂ → Y.carrier, (∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σC p) ∧
      (∀ t z, σC (t + 1, z) = σC (t, z)) ∧
      (∀ s t, σC (s, 0) = σC (t, 0) → ∃ k : ℤ, t = s + k) ∧
      ∀ p, j (σC p) = ψ.symm (birthSolid p) := by
  have ht : ∀ p, birthSolid p ∈ ψ.target := fun p => hball (mem_closedBall_zero_iff.2
    ((birthSolid_bounds p).2.1.le.trans (by norm_num)))
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ fun p => ψ.symm (birthSolid p) := fun p =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_target.mem_nhds (ht p))).comp p
      contDiff_birthSolid.contMDiff.contMDiffAt
  obtain ⟨S, hS, hjS⟩ := hj.exists_lift hN hg fun p => by
    show N.cut _ = 0
    rw [hcut _ (ψ.map_target (ht p)), ψ.right_inv (ht p), birthHeight_birthSolid, mul_zero]
  have hjinj : Injective j := hj.2.1.injective
  refine ⟨S, fun p => ?_, fun t z => hjinj (by rw [hjS, hjS, birthSolid_add_one]),
    fun s t e => ?_, hjS⟩
  rotate_left
  · obtain ⟨-, k, hk⟩ := birthSolid_eq_imp (ψ.symm.injOn (ht (s, 0)) (ht (t, 0))
      (by rw [← hjS, ← hjS, e]))
    exact ⟨-k, by push_cast; linarith⟩
  have hψj : MDifferentiableAt (𝓡 3) (𝓡 4) (fun y => ψ (j y)) (S p) :=
    (((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_source.mem_nhds (hjS p ▸ ψ.map_target (ht p)))).mdifferentiableAt (by simp)).comp _
      (hj.1.mdifferentiableAt (by simp))
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S p) := fun u v e => by
    have hc := mfderiv_comp p hψj (hS.mdifferentiableAt (by simp))
    rw [show ((fun y => ψ (j y)) ∘ S) = birthSolid from
      funext fun q => by simp only [comp_apply, hjS, ψ.right_inv (ht q)], mfderiv_eq_fderiv] at hc
    have hu := DFunLike.congr_fun hc u
    have hv := DFunLike.congr_fun hc v
    exact fderiv_birthSolid_injective p (hu.trans
      ((congrArg (mfderiv (𝓡 3) (𝓡 4) (fun y => ψ (j y)) (S p)) e).trans hv.symm))
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S p
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hS q)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := D.toLinearMap)).1 hinj⟩

/-- **The turn of the circle.** Off the core the exchange carries the velocity along the circle to
the velocity round the core of the solid torus. -/
theorem fderiv_exchangeMap_ringTube {c : ℝ} (hc : 0 < c) (t e : ℝ) :
    DifferentiableAt ℝ (fun p => exchangeMap (ringTube p)) (0, c • unitPoint t) ∧
      fderiv ℝ (fun p => exchangeMap (ringTube p)) (0, c • unitPoint t) (e, 0) =
        fderiv ℝ birthSolid (t, (c : ℂ)) (0, Complex.I * ((2 * π * c * e : ℝ) : ℂ)) := by
  set ζ : ℂ := c • unitPoint t with hζ
  have hne : firstCoord (ringTube (0, ζ)) ≠ -1 := fun h => by
    simp only [ringTube, firstCoord_join, ringPoint, add_eq_left, mul_eq_zero, Complex.I_ne_zero,
      false_or, smul_eq_zero] at h
    rcases h with h | h
    · norm_num at h
    · simp [Cerf.squash, hζ, hc.ne', unitPoint] at h
      exact absurd h (by positivity)
  have hd : DifferentiableAt ℝ (fun p => exchangeMap (ringTube p)) (0, ζ) :=
    ((contDiffAt_exchangeMap hne).differentiableAt (by simp)).comp _
      (contDiff_ringTube.differentiable (by simp) _)
  refine ⟨hd, ?_⟩
  have hl : HasDerivAt (fun r : ℝ => ((r * e, ζ) : ℝ × ℂ)) ((e, 0) : ℝ × ℂ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const e).prodMk (hasDerivAt_const (0 : ℝ) ζ))
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hu : HasDerivAt (fun r : ℝ => ((t, (c : ℂ) * unitPoint (r * e)) : ℝ × ℂ))
      ((0 : ℝ), Complex.I * ((2 * π * c * e : ℝ) : ℂ)) 0 := by
    have h := ((hasDerivAt_unitPoint 0).scomp_of_eq (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const e) (by simp)).const_mul (c : ℂ)
    have h' := (hasDerivAt_const (0 : ℝ) t).prodMk h
    refine h'.congr_deriv (Prod.ext rfl ?_)
    simp [unitPoint, Complex.real_smul]
    ring
  have h2 := (contDiff_birthSolid.differentiable (by simp) (t, (c : ℂ))).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hu (by simp [unitPoint])
  refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun r => ?_))
  simp only [comp_apply, hζ, Complex.real_smul]
  exact exchangeMap_ringTube t (r * e) hc

/-- The velocity along the first normal vector of an offset copy of the core. -/
theorem hasDerivAt_birthSolid_offset (t c ε : ℝ) :
    HasDerivAt (fun r : ℝ => birthSolid (t, (c : ℂ) + Complex.I * (ε • Cerf.squash (r : ℂ))))
      (fderiv ℝ birthSolid (t, (c : ℂ)) (0, Complex.I * (ε : ℂ))) 0 := by
  have h0 : Cerf.squash (0 : ℂ) = 0 := by simp [Cerf.squash]
  have h1 := squash_immersion.2.comp_hasDerivAt_of_eq (0 : ℝ)
    (show HasDerivAt (fun r : ℝ => (r : ℂ)) 1 0 by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
  have h2 := (hasDerivAt_const (0 : ℝ) t).prodMk
    (((h1.const_smul ε).const_mul Complex.I).const_add (c : ℂ))
  have h3 := (contDiff_birthSolid.differentiable (by simp) (t, (c : ℂ))).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp [h0])
  simpa [Function.comp_def, Complex.real_smul] using h3

end HandleCalculus

end

/-
Changes of a surface inside a disc of one of its planes.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.Radial
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# Changes inside a disc of a plane

The squeeze of a plane of a surface is an orientation-preserving homeomorphism of the surface
which fixes the points outside a disc of the plane.  Two maps of a surface which differ only
inside such a disc agree on first cohomology.

## Main definitions

* `BordismPresentation.ModularFunctor.squeezeHomeo hD`: the squeeze along the plane `D`.

## Main results

* `BordismPresentation.ModularFunctor.preserves_squeezeHomeo`.
* `BordismPresentation.ModularFunctor.map_eq_of_eqOn_compl_disc`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Metric Function Topology AlgebraicTopology BordismB SingularSimplex SingularCochain

noncomputable section

namespace BordismPresentation.ModularFunctor

section Move

variable {X : Type*} [TopologicalSpace X] {D : ℂ → X} (hD : IsOpenEmbedding D)
  {c : ℝ → ℝ}

/-- The part `t` of the radial move by the factor `c` in the plane `D`. -/
def planeMove (c : ℝ → ℝ) (p : I × X) : X :=
  editPlane hD (fun q : I × ℂ => D (radialMove c q.1 q.2)) Prod.snd p

theorem planeMove_apply (c : ℝ → ℝ) (t : I) (z : ℂ) :
    planeMove hD c (t, D z) = D (radialMove c t z) :=
  editPlane_apply hD _ _ t z

theorem planeMove_of_notMem (c : ℝ → ℝ) (t : I) {x : X} (hx : x ∉ range D) :
    planeMove hD c (t, x) = x :=
  editPlane_of_notMem hD _ _ t hx

theorem continuous_planeMove [T2Space X] (hc : Continuous c) {R : ℝ}
    (hR : ∀ ρ, R ≤ ρ → c ρ = 1) : Continuous (planeMove hD c) :=
  continuous_editPlane hD _ _ R (hD.continuous.comp ((continuous_radialMove hc).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))) continuous_snd
    fun t _ hz => congrArg D (radialMove_of_eq_one (t : ℝ) (hR _ hz))

theorem bijective_planeMove (hc : Continuous c) (h1 : ∀ ρ, 1 ≤ c ρ) {R : ℝ}
    (hR : ∀ ρ, R ≤ ρ → c ρ = 1) (hmono : StrictMonoOn (fun ρ => ρ * c ρ) (Ici (0 : ℝ))) (t : I) :
    Bijective fun x => planeMove hD c (t, x) := by
  have hb := bijective_radialMove hc h1 hR hmono t.2
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · simp only at h
    by_cases hx : x ∈ range D <;> by_cases hy : y ∈ range D
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      rw [planeMove_apply, planeMove_apply] at h
      rw [hb.1 (hD.injective h)]
    · obtain ⟨z, rfl⟩ := hx
      rw [planeMove_apply, planeMove_of_notMem hD c t hy] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨w, rfl⟩ := hy
      rw [planeMove_apply, planeMove_of_notMem hD c t hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [planeMove_of_notMem hD c t hx, planeMove_of_notMem hD c t hy] at h
  · by_cases hy : y ∈ range D
    · obtain ⟨w, rfl⟩ := hy
      obtain ⟨z, hz⟩ := hb.2 w
      exact ⟨D z, (planeMove_apply hD c t z).trans (congrArg D hz)⟩
    · exact ⟨y, planeMove_of_notMem hD c t hy⟩

variable [T2Space X] [CompactSpace X]

/-- The part `t` of the squeeze along the plane `D`. -/
def squeezeAt (t : I) : X ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_planeMove hD continuous_squeezeFactor
      one_le_squeezeFactor (fun _ => squeezeFactor_of_ge) strictMonoOn_mul_squeezeFactor t))
    ((continuous_planeMove hD continuous_squeezeFactor fun _ => squeezeFactor_of_ge).comp
      (continuous_const.prodMk continuous_id))

/-- The squeeze along the plane `D`: `16` times on the unit disc, the identity from the radius
`31` on and off the plane. -/
def squeezeHomeo : X ≃ₜ X :=
  squeezeAt hD 1

theorem squeezeHomeo_apply (z : ℂ) :
    squeezeHomeo hD (D z) = D (squeezeFactor ‖z‖ • z) :=
  (planeMove_apply hD squeezeFactor 1 z).trans (congrArg D (radialMove_one _ z))

theorem squeezeHomeo_of_notMem {x : X} (hx : x ∉ range D) : squeezeHomeo hD x = x :=
  planeMove_of_notMem hD _ 1 hx

/-- The squeeze fixes the points outside the disc of radius `31`. -/
theorem squeezeHomeo_of_notMem_disc {x : X} (hx : x ∉ D '' closedBall 0 31) :
    squeezeHomeo hD x = x := by
  by_cases h : x ∈ range D
  · obtain ⟨z, rfl⟩ := h
    rw [squeezeHomeo_apply, squeezeFactor_of_ge (not_lt.1 fun hlt =>
      hx (mem_image_of_mem D (mem_closedBall_zero_iff.2 hlt.le))), one_smul]
  · exact squeezeHomeo_of_notMem hD h

end Move

variable {M : ClosedOrientedManifold 2} {D : ℂ → M.carrier}

/-- **The squeeze preserves orientation.** -/
theorem preserves_squeezeHomeo (hD : IsOpenEmbedding D) :
    M.orientation.HomeomorphPreserves M.orientation (squeezeHomeo hD) := by
  refine Surface.homeomorphPreserves_of_isotopy (F := squeezeAt hD) ?_ ?_
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  · exact continuous_planeMove hD continuous_squeezeFactor fun _ => squeezeFactor_of_ge
  · refine Homeomorph.ext fun x => ?_
    show planeMove hD squeezeFactor (0, x) = x
    by_cases hx : x ∈ range D
    · obtain ⟨z, rfl⟩ := hx
      rw [planeMove_apply, Icc.coe_zero, radialMove_zero]
    · exact planeMove_of_notMem hD _ 0 hx

/-- **Maps which differ only inside a disc of a plane agree on first cohomology.** -/
theorem map_eq_of_eqOn_compl_disc {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {D : ℂ → X} (hD : IsOpenEmbedding D) {R : ℝ} (hR : 0 ≤ R) {f g : C(X, Y)}
    (h : ∀ x, x ∉ D '' closedBall 0 R → f x = g x) :
    singularCohomologyB.map ℝ ℝ 1 f = singularCohomologyB.map ℝ ℝ 1 g := by
  classical
  refine LinearMap.ext fun x => sub_eq_zero.1 ?_
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ _ ℝ _ fun p γ => ?_
  rw [map_sub, sub_eq_zero]
  set φ : singularCochain X ℝ 1 :=
    (singularCocycleMap ℝ ℝ 1 f ψ - singularCocycleMap ℝ ℝ 1 g ψ).1
  have hφ : φ ∈ oneCocycles X ℝ :=
    singularCocyclesB_mem_oneCocycles (singularCocycleMap ℝ ℝ 1 f ψ - singularCocycleMap ℝ ℝ 1 g ψ)
  have hval : ∀ (u v : X) (δ : Path u v), φ (ofPath δ) =
      (ψ : singularCochain Y ℝ 1) (ofPath (δ.map f.continuous)) -
        (ψ : singularCochain Y ℝ 1) (ofPath (δ.map g.continuous)) := fun u v δ => by
    rw [← toSSet_map_ofPath f δ, ← toSSet_map_ofPath g δ]
    rfl
  suffices hloop : φ (ofPath γ) = 0 by
    rw [hval, sub_eq_zero] at hloop
    rw [← toSSet_map_ofPath f γ, ← toSSet_map_ofPath g γ] at hloop
    exact hloop
  set K := D '' closedBall (0 : ℂ) R with hK
  have hKc : IsClosed K := ((isCompact_closedBall 0 R).image hD.continuous).isClosed
  have hoff : ∀ (u v : X) (δ : Path u v), (∀ t, δ t ∉ K) → φ (ofPath δ) = 0 := fun u v δ hδ => by
    have hu : u ∉ K := δ.source ▸ hδ 0
    have hv : v ∉ K := δ.target ▸ hδ 1
    have e : δ.map f.continuous = (δ.map g.continuous).cast (h u hu) (h v hv) :=
      Path.ext (funext fun t => h _ (hδ t))
    rw [hval, e, ofPath_cast, sub_self]
  let ι : C(ℂ, X) := ⟨D, hD.continuous⟩
  let pot : ℂ → ℝ := fun z => φ (ofPath (segPath ι 0 z))
  have hfar : ∀ u v : ℂ, R < ‖u‖ → R < ‖v‖ → pot u = pot v := by
    have hpc : IsPathConnected (closedBall (0 : ℂ) R)ᶜ :=
      isClosed_closedBall.isOpen_compl.isConnected_iff_isPathConnected.1
        ⟨⟨(R + 1 : ℝ), by
          simp only [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, not_le,
            Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R + 1)]
          linarith⟩, Jordan.isPreconnected_compl_closedBall 0 R⟩
    intro u v hu hv
    obtain ⟨δ, hδ⟩ := hpc.joinedIn u (by simpa using hu) v (by simpa using hv)
    have h0 := hoff _ _ (δ.map ι.continuous) fun t ⟨w, hw, hwe⟩ =>
      hδ t (hD.injective hwe ▸ hw)
    rw [map_ofPath_map_eq_sub hφ] at h0
    show φ _ = φ _
    linarith
  let u₀ : ℂ := (R + 1 : ℝ)
  have hu₀ : R < ‖u₀‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  let P := hD.toOpenPartialHomeomorph D
  let pg : X → ℝ := fun y => if y ∈ range D then pot (P.symm y) - pot u₀ else 0
  have hpD : ∀ z, pg (D z) = pot z - pot u₀ := fun z => by
    simp only [pg, if_pos (mem_range_self z)]
    exact congrArg (fun w => pot w - pot u₀) (P.left_inv (x := z) (by simp [P]))
  have hp0 : ∀ y ∉ K, pg y = 0 := fun y hy => by
    by_cases hyr : y ∈ range D
    · obtain ⟨z, rfl⟩ := hyr
      rw [hpD, hfar z u₀ (not_le.1 fun hle =>
        hy (mem_image_of_mem D (mem_closedBall_zero_iff.2 hle))) hu₀, sub_self]
    · exact if_neg hyr
  rw [map_ofPath_eq_sub_of_local hφ pg ?_ γ, sub_self]
  intro y
  by_cases hy : y ∈ K
  · refine ⟨range D, hD.isOpen_range.mem_nhds (image_subset_range _ _ hy), fun u v δ hδ => ?_⟩
    refine map_ofPath_eq_sub_of_range (ι := ι) hD hφ (fun z => ?_) δ hδ
    show pot z = pg (D z) - pg (D 0)
    have h0 : pot 0 = 0 := map_ofPath_eq_zero_of_forall_eq hφ _ fun t => by
      show D (Path.segment (0 : ℂ) 0 t) = D 0
      simp
    rw [hpD, hpD, h0]
    ring
  · refine ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hy, fun u v δ hδ => ?_⟩
    rw [hoff u v δ hδ, hp0 u (δ.source ▸ hδ 0), hp0 v (δ.target ▸ hδ 1), sub_self]

end BordismPresentation.ModularFunctor

end

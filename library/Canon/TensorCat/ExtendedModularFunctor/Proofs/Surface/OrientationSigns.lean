/-
Orientations of surfaces tested on planar maps, component by component.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign
import Canon.Lemmas.Surface.PunctureDisc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Orientation

/-!
# Orientations tested on planar maps

A differentiable map of the plane that preserves orientation by local degree preserves it by its
derivative.  A homeomorphism of oriented surfaces, connected or not, preserves orientation if in
every component it carries one orientation preserving map of the plane to one.

## Main results

* `BordismPresentation.ModularFunctor.preservesAt_of_preservesOrientationAt`.
* `BordismPresentation.ModularFunctor.homeomorphPreserves_of_forall_component`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Module Filter Set Metric Topology
open Surface.CircleDomain (planeEquiv)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S']

/-- A local diffeomorphism from the plane that preserves orientation by local degree preserves it
by its derivative. -/
theorem preservesAt_of_preservesOrientationAt {o : Manifold.Orientation (𝓡 2) S}
    {f : EuclideanSpace ℝ (Fin 2) → S} {z : ℂ} (hc : Continuous f)
    (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (planeEquiv z))
    (h : Surface.PreservesOrientationAt o (f ∘ planeEquiv) z) :
    (Manifold.Orientation.euclidean 2).PreservesAt o f (planeEquiv z) := by
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) f (planeEquiv z) := hf.mdifferentiableAt (by simp)
  refine ((Manifold.Orientation.euclidean 2).preservesAt_or_neg o
    (by
      rw [← hf.mfderivToContinuousLinearEquiv_coe (n := ∞) (by simp)]
      exact (hf.mfderivToContinuousLinearEquiv (by simp)).bijective)).resolve_right fun hn => ?_
  exact BordismPresentation.not_preservesOrientationAt_conj h
    (preservesOrientationAt_conj_of_neg (Surface.preservesOrientationAt_of_preservesAt hc hd hn))

/-- Two maps of the plane with a common value, both preserving orientation there: if a homeomorphism
carries the first to an orientation preserving map, then also the second. -/
theorem preservesOrientationAt_transport {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} (h : S ≃ₜ S') {φ D : ℂ → S} (hD : IsOpenEmbedding D)
    {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn φ U) (hi : InjOn φ U) {w z : ℂ} (hw : w ∈ U)
    (e : φ w = D z) (hφ : Surface.PreservesOrientationAt o φ w)
    (hh : Surface.PreservesOrientationAt o' (h ∘ φ) w)
    (hDz : Surface.PreservesOrientationAt o D z) :
    Surface.PreservesOrientationAt o' (h ∘ D) z := by
  let Φ := hD.toOpenPartialHomeomorph D
  set W : Set ℂ := U ∩ φ ⁻¹' range D
  have hW : IsOpen W := hc.isOpen_inter_preimage hU hD.isOpen_range
  have hwW : w ∈ W := ⟨hw, z, e.symm⟩
  have hsrc : range D ⊆ Φ.target := by simp [Φ]
  set τ : ℂ → ℂ := Φ.symm ∘ φ
  have hτ : ∀ u ∈ W, D (τ u) = φ u := fun u hu => Φ.right_inv (hsrc hu.2)
  have hτw : τ w = z := hD.injective ((hτ w hwW).trans e)
  have hτc : ContinuousOn τ W :=
    Φ.symm.continuousOn.comp (hc.mono inter_subset_left) fun u hu => hsrc hu.2
  have hτi : InjOn τ W := fun u hu v hv huv =>
    hi hu.1 hv.1 (by rw [← hτ u hu, ← hτ v hv, huv])
  have hev : φ =ᶠ[𝓝 w] D ∘ τ := by
    filter_upwards [hW.mem_nhds hwW] with u hu using (hτ u hu).symm
  have hop : IsOrientationPreservingAt τ w :=
    (BordismPresentation.preservesOrientationAt_comp_iff (hτw ▸ hDz) hW hτc hτi hwW).1
      (hφ.congr hev)
  rcases BordismPresentation.preservesOrientationAt_or_conj finrank_euclideanSpace_fin o'
      isOpen_univ (h.continuous.comp hD.continuous).continuousOn
      (h.injective.comp hD.injective).injOn (mem_univ z) with h1 | h1
  · exact h1
  · refine absurd ?_ (BordismPresentation.not_preservesOrientationAt_conj hh)
    have hconj : IsOrientationPreservingAt (fun u => conj (τ (conj u))) (conj w) :=
      (hop.conj Complex.conjCLE).congr (Eventually.of_forall fun u => by
        simp [Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj u).symm])
    have h2 : Surface.PreservesOrientationAt o' ((h ∘ D ∘ conj) ∘ fun u => conj (τ (conj u)))
        (conj w) := by
      refine Surface.PreservesOrientationAt.comp_right ?_ hconj
      simpa [hτw, Function.comp_assoc] using h1
    refine h2.congr ?_
    have hcw : Tendsto (conj : ℂ → ℂ) (𝓝 (conj w)) (𝓝 w) := by
      simpa using (Complex.continuous_conj.tendsto (conj w))
    filter_upwards [hcw.eventually hev] with u hu
    simp only [Function.comp_apply, Complex.conj_conj] at hu ⊢
    rw [hu]

/-- A homeomorphism preserves orientation if through every point there is an embedded plane
that it carries, with the point, orientation preservingly. -/
theorem homeomorphPreserves_of_forall_point {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} {h : S ≃ₜ S'}
    (H : ∀ x, ∃ (D : ℂ → S) (z : ℂ), IsOpenEmbedding D ∧ D z = x ∧
      Surface.PreservesOrientationAt o D z ∧ Surface.PreservesOrientationAt o' (h ∘ D) z) :
    o.HomeomorphPreserves o' h := by
  let ν : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (Manifold.Orientation.euclidean 2).toFun 0
  refine Manifold.Orientation.homeomorphPreserves_of_localSign_eq ν fun x => ?_
  obtain ⟨D, z, hD, rfl, ⟨A₀, hA, hDz⟩, ⟨B₀, hB, hhz⟩⟩ := H x
  let A : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A₀
  let B : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := B₀
  set φ := extChartAt (𝓡 2) (D z)
  set ψ := extChartAt (𝓡 2) (h (D z))
  set g : ℂ → ℂ := fun w => A.symm (φ (D w)) with hg
  set k : ℂ → ℂ := fun u => B.symm (ψ (h (φ.symm (A u))))
  have hAc : Continuous A.symm := A.symm.toContinuousLinearEquiv.continuous
  set V : Set ℂ := D ⁻¹' φ.source
  have hV : IsOpen V := (isOpen_extChartAt_source (D z)).preimage hD.continuous
  have hgc : ContinuousOn g V :=
    hAc.comp_continuousOn ((continuousOn_extChartAt (D z)).comp hD.continuous.continuousOn
      fun _ hw => hw)
  have hgi : InjOn g V := fun u hu v hv huv =>
    hD.injective (φ.injOn hu hv (A.symm.injective huv))
  have hk : IsOrientationPreservingAt k (g z) := by
    refine Complex.isOrientationPreservingAt_of_comp_right hV hgc hgi
      (mem_extChartAt_source (D z)) (hhz.congr ?_) hDz
    filter_upwards [hV.mem_nhds (mem_extChartAt_source (I := 𝓡 2) (D z))] with w hw
    show B₀.symm _ = B.symm (ψ (h (φ.symm (A (A.symm (φ (D w)))))))
    rw [A.apply_symm_apply, φ.left_inv hw]
    rfl
  let P : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := Manifold.planeToComplex.toContinuousLinearEquiv
  let LA : ℂ ≃L[ℝ] ℂ := (A.trans P.toLinearEquiv).toContinuousLinearEquiv
  let LB : ℂ ≃L[ℝ] ℂ := (B.trans P.toLinearEquiv).toContinuousLinearEquiv
  let K : ℂ ≃L[ℝ] ℂ := LA.symm.trans LB
  set r := Manifold.planarChart (𝓡 2) (h (D z)) ∘ h ∘ (Manifold.planarChart (𝓡 2) (D z)).symm
  have hr : ∀ w, r w = P (ψ (h (φ.symm (P.symm w)))) := fun w => rfl
  have hp : LA (g z) = Manifold.planarChart (𝓡 2) (D z) (D z) := by
    show P (A (A.symm (φ (D z)))) = _
    rw [A.apply_symm_apply]
    rfl
  have hop : IsOrientationPreservingAt (K.symm ∘ r) (Manifold.planarChart (𝓡 2) (D z) (D z)) := by
    rw [← hp]
    refine (hk.conj LA).congr (Eventually.of_forall fun w => ?_)
    show P (A (B.symm (ψ (h (φ.symm (A (A.symm (P.symm w)))))))) =
      P (A (B.symm (P.symm (r w))))
    rw [A.apply_symm_apply, hr, P.symm_apply_apply]
  let M : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A.symm.trans B
  have hM : _root_.Orientation.map _ M (o.toFun (D z)) = o'.toFun (h (D z)) := by
    have hAM : A.trans M = B := LinearEquiv.ext fun v => by simp [M]
    have h1 := Manifold.Orientation.PreservesAt.reindex_map_trans A M
      (Complex.finrank_real_complex.symm.trans A.finrank_eq) M.finrank_eq
      (Complex.finrank_real_complex.symm.trans B.finrank_eq) Complex.orientation
    rw [hAM] at h1
    refine Eq.trans ?_ (h1.symm.trans hB)
    refine (congrArg (_root_.Orientation.map _ M) hA.symm).trans ?_
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm
  have hdet := Manifold.ite_mul_ite_mul_det_pos ν (o.toFun (D z)) (o'.toFun (h (D z))) M hM
  have hKM : LinearMap.det ((K : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.det (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [← LinearMap.det_conj (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      P.toLinearEquiv]
    congr 1
  unfold Complex.localSign
  by_cases hr' : IsOrientationPreservingAt r (Manifold.planarChart (𝓡 2) (D z) (D z))
  · rw [if_pos hr']
    have hpos : 0 < LinearMap.det ((K : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
      refine lt_of_le_of_ne (not_lt.1 fun hn => ?_)
        (LinearEquiv.isUnit_det' K.toLinearEquiv).ne_zero.symm
      refine Complex.not_isOrientationPreservingAt_conj hr' ?_
      have h1 := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (K : ℂ →L[ℝ] ℂ)
        |>.isOrientationPreservingAt_of_det_pos (by
          show 0 < LinearMap.det (((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
            ((K : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
          rw [LinearMap.det_comp]
          exact mul_pos_of_neg_of_neg (Complex.det_conjAe.trans_lt (by norm_num)) hn) _).comp hop
      refine h1.congr (Eventually.of_forall fun w => ?_)
      show conj (K (K.symm (r w))) = conj (r w)
      rw [K.apply_symm_apply]
    rw [hKM] at hpos
    unfold Manifold.Orientation.sign
    split_ifs at hdet ⊢ <;> linarith
  · rw [if_neg hr']
    have hneg : LinearMap.det ((K : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≤ 0 := not_lt.1 fun hn =>
      hr' (((K : ℂ →L[ℝ] ℂ).isOrientationPreservingAt_of_det_pos hn _).comp hop |>.congr
        (Eventually.of_forall fun w => K.apply_symm_apply (r w)))
    rw [hKM] at hneg
    unfold Manifold.Orientation.sign
    split_ifs at hdet ⊢ <;> linarith

/-- A homeomorphism of oriented surfaces preserves orientation if in every component it carries
an orientation preserving map of the plane to one. -/
theorem homeomorphPreserves_of_forall_component {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} {h : S ≃ₜ S'}
    (H : ∀ x, ∃ (φ : ℂ → S) (U : Set ℂ) (w : ℂ), IsOpen U ∧ w ∈ U ∧ ContinuousOn φ U ∧
      InjOn φ U ∧ φ w ∈ connectedComponent x ∧ Surface.PreservesOrientationAt o φ w ∧
        Surface.PreservesOrientationAt o' (h ∘ φ) w) :
    o.HomeomorphPreserves o' h := by
  -- a positive plane about each point
  have chart : ∀ x : S, ∃ D : ℂ → S, IsOpenEmbedding D ∧ D 0 = x ∧
      ∀ z, Surface.PreservesOrientationAt o D z := fun x => by
    obtain ⟨D, -, hD, hD0, hDo, -⟩ := Surface.PunctureMarking.exists_preservesAt_disc o x
    have hP : IsOpenEmbedding (D ∘ planeEquiv) := hD.comp planeEquiv.toHomeomorph.isOpenEmbedding
    obtain ⟨A₀, hA₀, hor⟩ := hDo
    have hd : MDifferentiableAt (𝓡 2) (𝓡 2) D 0 := by
      by_contra hd
      have h0 := congrFun (congrArg DFunLike.coe (mfderiv_zero_of_not_mdifferentiableAt hd))
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
      exact hv (A₀.map_eq_zero_iff.1 ((hA₀ v).trans (h0 v)))
    have h1 : Surface.PreservesOrientationAt o (D ∘ planeEquiv) 0 :=
      Surface.preservesOrientationAt_of_preservesAt hD.continuous
        ((map_zero planeEquiv).symm ▸ hd)
        ((map_zero planeEquiv).symm ▸ (⟨A₀, hA₀, hor⟩ :
          (Manifold.Orientation.euclidean 2).PreservesAt o D 0))
    exact ⟨D ∘ planeEquiv, hP, by simpa using hD0, fun z =>
      BordismPresentation.preservesOrientationAt_of_isPreconnected finrank_euclideanSpace_fin
        isOpen_univ hP.continuous.continuousOn hP.injective.injOn isPreconnected_univ
        (subset_refl _) (mem_univ 0) h1 (mem_univ z)⟩
  choose D hD hD0 hDp using chart
  -- the points whose plane is carried to a positive one
  set Q : Set S := {x | Surface.PreservesOrientationAt o' (h ∘ D x) 0}
  have hall : ∀ x z, Surface.PreservesOrientationAt o' (h ∘ D x) 0 →
      Surface.PreservesOrientationAt o' (h ∘ D x) z := fun x z h1 =>
    BordismPresentation.preservesOrientationAt_of_isPreconnected finrank_euclideanSpace_fin
      isOpen_univ (h.continuous.comp (hD x).continuous).continuousOn
      (h.injective.comp (hD x).injective).injOn isPreconnected_univ (subset_refl _) (mem_univ 0)
      h1 (mem_univ z)
  have hmem : ∀ x, x ∈ Q ↔ ∀ y ∈ range (D x), y ∈ Q := fun x => by
    refine ⟨fun hx => ?_, fun hx => hx x ⟨0, hD0 x⟩⟩
    rintro y ⟨z, rfl⟩
    exact preservesOrientationAt_transport h (hD _) isOpen_univ (hD x).continuous.continuousOn
      (hD x).injective.injOn (mem_univ z) (hD0 _).symm (hDp x z) (hall x z hx) (hDp _ 0)
  have hconv : ∀ x y, y ∈ range (D x) → y ∈ Q → x ∈ Q := fun x y ⟨z, hz⟩ hy => by
    subst hz
    have h1 := preservesOrientationAt_transport h (hD x) isOpen_univ
      (hD (D x z)).continuous.continuousOn (hD _).injective.injOn (mem_univ 0) (hD0 _)
      (hDp _ 0) hy (hDp x z)
    exact BordismPresentation.preservesOrientationAt_of_isPreconnected finrank_euclideanSpace_fin
      isOpen_univ (h.continuous.comp (hD x).continuous).continuousOn
      (h.injective.comp (hD x).injective).injOn isPreconnected_univ (subset_refl _) (mem_univ z)
      h1 (mem_univ 0)
  have hQ : IsClopen Q := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · exact mem_of_superset ((hD x).isOpen_range.mem_nhds ⟨0, hD0 x⟩)
        fun y hy hyQ => hx (hconv x y hy hyQ)
    · exact mem_of_superset ((hD x).isOpen_range.mem_nhds ⟨0, hD0 x⟩) ((hmem x).1 hx)
  refine homeomorphPreserves_of_forall_point fun x => ⟨D x, 0, hD x, hD0 x, hDp x 0, ?_⟩
  obtain ⟨φ, U, w, hU, hw, hc, hi, hxc, hφ, hh⟩ := H x
  have hy : φ w ∈ Q := preservesOrientationAt_transport h (hD _) hU hc hi hw (hD0 _).symm hφ hh
    (hDp _ 0)
  exact hQ.connectedComponent_subset hy (connectedComponent_eq hxc ▸ mem_connectedComponent)

end BordismPresentation.ModularFunctor

end

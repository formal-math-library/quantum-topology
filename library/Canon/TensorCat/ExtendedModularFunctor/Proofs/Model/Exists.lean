/-
Every extended surface with parametrised boundary has a smooth model.
-/
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SmoothModel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.ExtendedDiscs

/-!
# Existence of smooth models

The capping discs continue to disjoint planes in the surface.  In each plane the disc is made
smooth near its centre by a small motion with compact support, and a radial motion spreads the
small smooth disc over the parameters of length less than one half.

## Main results

* `BordismPresentation.ModularFunctor.exists_smoothModel`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Metric Function Filter AlgebraicTopology BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Bijections of the pieces of disjoint open planes, each a motion with compact support, extend
to a motion of the surface. -/
theorem exists_motion_of_planes {M : ClosedOrientedManifold 2} {ι : Type*} [Finite ι]
    {D : ι → ℂ → M.carrier} (hD : ∀ i, Topology.IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) {τ : ι → I → ℂ → ℂ}
    (hτ : ∀ i, Canon.IsPlaneMotion univ (τ i)) :
    ∃ F : I → M.carrier ≃ₜ M.carrier, Continuous (fun p : I × M.carrier => F p.1 p.2) ∧
      F 0 = 1 ∧ ∀ t i z, F t (D i z) = D i (τ i t z) := by
  let E : (Σ _ : ι, ℂ) → M.carrier := fun p => D p.1 p.2
  have hE : Injective E := by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact (hdisj hij).ne_of_mem (mem_range_self z) (mem_range_self w) h
    exact congrArg (Sigma.mk i) ((hD i).injective h)
  let lift : (ι → ℂ → ℂ) → M.carrier → M.carrier := fun f =>
    extend E (fun p => D p.1 (f p.1 p.2)) id
  have happ : ∀ f i z, lift f (D i z) = D i (f i z) := fun f i z =>
    hE.extend_apply (fun p => D p.1 (f p.1 p.2)) id ⟨i, z⟩
  have hout : ∀ f x, x ∉ range E → lift f x = x := fun f x hx =>
    extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩
  have hinv : ∀ f g : ι → ℂ → ℂ, (∀ i z, g i (f i z) = z) → ∀ x, lift g (lift f x) = x := by
    intro f g h x
    by_cases hx : x ∈ range E
    · obtain ⟨⟨i, z⟩, rfl⟩ := hx
      show lift g (lift f (D i z)) = D i z
      rw [happ, happ, h]
    · rw [hout f x hx, hout g x hx]
  have hbij : ∀ t, Bijective (lift fun i => τ i t) := fun t =>
    ⟨LeftInverse.injective (hinv _ (fun i => (Equiv.ofBijective _ ((hτ i).bijective t)).symm)
        fun i z => (Equiv.ofBijective _ ((hτ i).bijective t)).symm_apply_apply z),
      RightInverse.surjective (hinv (fun i => (Equiv.ofBijective _ ((hτ i).bijective t)).symm) _
        fun i z => (Equiv.ofBijective _ ((hτ i).bijective t)).apply_symm_apply z)⟩
  choose Q hQ _ hQe using fun i => (hτ i).exists_support
  have hP : IsClosed (⋃ i, D i '' Q i) :=
    isClosed_iUnion_of_finite fun i => ((hQ i).image (hD i).continuous).isClosed
  have hc : Continuous fun p : I × M.carrier => lift (fun i => τ i p.1) p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ range E
    · obtain ⟨⟨i, z⟩, rfl⟩ := hx
      have ho := (Topology.IsOpenEmbedding.id (X := I)).prodMap (hD i)
      refine (ho.continuousAt_iff (x := (t, z))).1 ?_
      have : ((fun p : I × M.carrier => lift (fun i => τ i p.1) p.2) ∘ Prod.map id (D i)) =
          fun p : I × ℂ => D i (τ i p.1 p.2) := funext fun p => happ (fun j => τ j p.1) i p.2
      rw [this]
      exact ((hD i).continuous.comp (hτ i).continuous).continuousAt
    · refine continuousAt_snd.congr (eventually_of_mem
        ((hP.isOpen_compl.preimage continuous_snd).mem_nhds
          (show x ∉ ⋃ i, D i '' Q i from fun h => ?_)) fun p hp => ?_)
      · obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 h
        exact hx ⟨⟨i, z⟩, rfl⟩
      · by_cases hy : p.2 ∈ range E
        · obtain ⟨⟨i, z⟩, hz⟩ := hy
          have hz' : D i z = p.2 := hz
          show p.2 = lift (fun j => τ j p.1) p.2
          rw [← hz', happ (fun j => τ j p.1) i z,
            hQe i _ _ fun hq => hp (mem_iUnion.2 ⟨i, z, hq, hz'⟩)]
        · exact (hout (fun j => τ j p.1) _ hy).symm
  let F : I → M.carrier ≃ₜ M.carrier := fun t => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hbij t)) (hc.comp (continuous_const.prodMk continuous_id))
  refine ⟨F, hc, Homeomorph.ext fun x => ?_, fun t i z => happ (fun j => τ j t) i z⟩
  show lift (fun i => τ i 0) x = x
  by_cases hx : x ∈ range E
  · obtain ⟨⟨i, z⟩, rfl⟩ := hx
    show lift (fun j => τ j 0) (D i z) = D i z
    rw [happ (fun j => τ j 0) i z, (hτ i).zero]
  · exact hout (fun j => τ j 0) x hx

/-- A motion of the plane with compact support whose end is a contraction on the disc of radius
one half. -/
theorem exists_motion_contraction {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ τ, Canon.IsPlaneMotion univ τ ∧ ∀ z ∈ closedBall (0 : ℂ) (1 / 2), τ 1 z = ρ • z := by
  obtain ⟨hh, hr1⟩ : (0 : ℝ) < 1 / 2 ∧ ρ * (1 / 2) < 1 := ⟨by norm_num, by linarith⟩
  have hr : 0 < ρ * (1 / 2) := by positivity
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h0 : ∀ {a b : ℝ}, 0 < a → Jordan.radialProfile a b 1 0 = 0 := fun ha => by
    rw [Jordan.radialProfile_of_le ha.le, mul_zero]
  let ψ : ℂ ≃ₜ ℂ := Schoenflies.radialHomeo 0 (Jordan.radialProfile (1 / 2) (ρ * (1 / 2)) 1)
    (Jordan.radialProfile (ρ * (1 / 2)) (1 / 2) 1)
    (Jordan.continuous_radialProfile hh h1) (Jordan.continuous_radialProfile hr hr1) (h0 hh) (h0 hr)
    (fun s hs => Jordan.radialProfile_nonneg hh h1 hr hr1 hs)
    (fun s hs => Jordan.radialProfile_nonneg hr hr1 hh h1 hs)
    (fun s _ => Jordan.radialProfile_radialProfile hh h1 hr hr1 s)
    (fun s _ => Jordan.radialProfile_radialProfile hr hr1 hh h1 s)
  obtain ⟨τ, hτ, hτ1⟩ := Canon.exists_motion_of_bijective ψ.continuous ψ.bijective
    (a := 0) (r := 1) (fun z hz => Schoenflies.radialFun_eq_self <| by
      rw [sub_zero] at hz ⊢
      exact Jordan.radialProfile_of_ge h1 hz.le) (subset_univ _)
  refine ⟨τ, hτ, fun z hz => ?_⟩
  rw [hτ1]
  show Schoenflies.radialFun 0 _ z = ρ • z
  rw [Schoenflies.radialFun, zero_add, sub_zero,
    Jordan.radialProfile_of_le (mem_closedBall_zero_iff.1 hz)]
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
    congr 1
    field_simp

/-- **Every extended surface has a smooth model.** -/
theorem exists_smoothModel (S : ParametrizedSurface) : Nonempty (SmoothModel S) := by
  obtain ⟨D, hD, hDd, hdisj⟩ := exists_extendedDiscs S
  choose c hc using fun i => Canon.exists_complexChart (S := S.surface.carrier) (D i 0)
  have key : ∀ i, ∃ τ, Canon.IsPlaneMotion univ τ ∧
      ∀ z ∈ ball (0 : ℂ) (1 / 2),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => D i (τ 1 w)) z := by
    intro i
    obtain ⟨τ, hτ, -, O, hO, hOV, h0, hreg⟩ := Canon.exists_small_motion_regular (g := c i ∘ D i)
      (V := D i ⁻¹' (c i).source)
      (O := ∅) (K := ∅) ((c i).open_source.preimage (hD i).continuous)
      ((c i).contMDiffOn.continuousOn.comp (hD i).continuous.continuousOn fun z hz => hz)
      (fun z hz w hw h => (hD i).injective ((c i).injOn hz hw h)) isOpen_empty (empty_subset _)
      (fun z hz => absurd hz (notMem_empty z)) (by simp) subset_rfl
      (C := {0}) isCompact_singleton (singleton_subset_iff.2 (hc i)) one_pos
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO 0 (h0 (.inr rfl))
    obtain ⟨ρ, hρ, hρ1, hρδ⟩ : ∃ ρ > 0, ρ < 1 ∧ ρ ≤ δ :=
      ⟨min δ (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩
    obtain ⟨κ, hκ, hκ1⟩ := exists_motion_contraction hρ hρ1
    refine ⟨fun t z => τ t (κ t z), (hτ.mono (subset_univ _)).comp hκ, fun z hz => ?_⟩
    let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 ρ hρ.ne')
    have hLO : ∀ w ∈ ball (0 : ℂ) (1 / 2), L w ∈ O := fun w hw => hδO <| by
      rw [mem_ball_zero_iff] at hw ⊢
      show ‖ρ • w‖ < δ
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L z :=
      ⟨L.toDiffeomorph.toPartialDiffeomorph, mem_univ _, fun _ _ => rfl⟩
    have h2 := Canon.isLocalDiffeomorphAt_of_isRegularAt hO hreg (hLO z hz)
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c i).symm ((c i ∘ D i ∘ τ 1) (L z)) :=
      ⟨(c i).symm, (c i).map_source (hτ.mapsTo 1 (hOV (hLO z hz))), fun _ _ => rfl⟩
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (h1.comp (K := 𝓡 2) (P := S.surface.carrier)
        (h2.comp (K := 𝓡 2) (P := S.surface.carrier) h3))
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => ?_)
    show D i (τ 1 (κ 1 w)) = (c i).symm (c i (D i (τ 1 (L w))))
    rw [hκ1 w (ball_subset_closedBall hw)]
    exact ((c i).left_inv (hτ.mapsTo 1 (hOV (hLO w hw)))).symm
  choose τ hτ hreg using key
  obtain ⟨F, hF, hF0, hFD⟩ := exists_motion_of_planes hD hdisj hτ
  have hhom : ((F 1 : S.surface.carrier ≃ₜ S.surface.carrier) :
      C(S.surface.carrier, S.surface.carrier)).Homotopic (ContinuousMap.id _) := by
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => F p.1 p.2, hF⟩, fun x => ?_, fun x => rfl⟩⟩
    show F 0 x = x
    rw [hF0]
    rfl
  refine ⟨{ surface := S.surface
            homeo := F 1
            preserves := Manifold.Orientation.homeomorphPreserves_of_family hF hF0
            smooth := fun i z hz => IsLocalDiffeomorphAt.congr_of_eventuallyEq (hreg i z hz)
              (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => ?_)
            isLagrangian := ?_ }⟩
  · show F 1 (S.disc i w) = D i (τ i 1 w)
    rw [← hDd i (ball_subset_closedBall (ball_subset_ball (by norm_num) hw)), hFD]
  · rw [singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hhom, singularCohomologyB.map_id,
      Submodule.comap_id]
    exact S.isLagrangian

/-- The chosen smooth model of an extended surface. -/
def model (S : ParametrizedSurface) : SmoothModel S :=
  (exists_smoothModel S).some

end BordismPresentation.ModularFunctor

end

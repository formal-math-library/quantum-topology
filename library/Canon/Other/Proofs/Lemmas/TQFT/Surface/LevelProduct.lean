import Canon.Other.Proofs.Lemmas.TQFT.Surface.Circle
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelCircles
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A product structure near a regular level

Near a regular level the surface is the product of the circles of the level with an interval of
values: on a neighbourhood of each circle a smooth angle and the function are coordinates.

## Main results

* `exists_levelCoordinates_of_angle`: an angle and the function are coordinates near a circle;
* `exists_levelCoordinates`: coordinates with values in `Circle × ℝ` near one circle of a level;
* `exists_levelProduct_of_coordinates`: the product of given coordinates;
* `exists_levelProduct`: the product near a level.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- The direction of a nonzero complex number depends smoothly on it. -/
theorem contMDiffAt_circleExp_arg {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w => Circle.exp (Complex.arg w)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.arg z + Complex.arg (w / z)) z := by
    refine contDiffAt_const.add ?_
    simp only [← Complex.log_im]
    exact Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log (by simp [div_self hz])).restrict_scalars ℝ).comp z
        (contDiffAt_id.div_const z))
  refine (contMDiff_circleExp.contMDiffAt.comp z h1.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w (hw : w ≠ 0)
  refine Circle.exp_eq_exp.2 ?_
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Complex.arg_mul_coe_angle hz (div_ne_zero hw hz))
  rw [mul_div_cancel₀ _ hz] at hm
  exact ⟨m, by linarith⟩

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}

/-- A value strictly between the ends is taken only at interior points. -/
theorem isInteriorPoint_of_mem_Ioo
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {w : W.carrier}
    (hw : f w ∈ Ioo (0 : ℝ) 1) : (collarModel 1).IsInteriorPoint w := by
  refine ((collarModel 1).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb => ?_
  have hb' : w ∈ (collarModel 1).boundary W.carrier := hb
  rw [hf.boundary_eq, ← hf.preimage_zero, ← hf.preimage_one] at hb'
  rcases hb' with h | h
  exacts [hw.1.ne' h, hw.2.ne h]

/-- A smooth angle extending the parameter of a circle of a regular level is, with the function,
a system of coordinates near the circle. -/
theorem exists_levelCoordinates_of_angle (hf : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hint : ∀ x, f x = c → (collarModel 1).IsInteriorPoint x)
    (hreg : ∀ x, f x = c → ¬IsCriticalPoint (collarModel 1) f x)
    {j : Circle → W.carrier} (hj : ContMDiff (𝓡 1) (collarModel 1) ∞ j)
    (hjc : ∀ z, f (j z) = c)
    (hvel : ∀ s u, 0 < differential (collarModel 1) 𝓘(ℝ, ℝ) f (j (Circle.exp s)) u →
      Bijective (planeMap
        (differential 𝓘(ℝ, ℝ) (collarModel 1) (fun t => j (Circle.exp t)) s 1) u))
    {U : Set W.carrier} {θ : W.carrier → Circle} (hU : IsOpen U) (hjU : range j ⊆ U)
    (hθs : ContMDiffOn (collarModel 1) (𝓡 1) ∞ θ U) (hθj : ∀ z, θ (j z) = z) :
    ∃ V : Set W.carrier, IsOpen V ∧ range j ⊆ V ∧ InjOn (fun y => (θ y, f y)) V ∧
      ∀ y ∈ V, IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun y => (θ y, f y)) y := by
  set E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  set γ : ℝ → W.carrier := fun t => j (Circle.exp t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (collarModel 1) ∞ γ := hj.comp contMDiff_circleExp
  have hup : ∀ x, f x = c → ∃ u : E, differential (collarModel 1) 𝓘(ℝ, ℝ) f x u = 1 := fun x hx =>
    have h0 : (differential (collarModel 1) 𝓘(ℝ, ℝ) f x).toLinearMap ≠ 0 := fun h =>
      hreg x hx ⟨hf.mdifferentiable (by simp) x, ContinuousLinearMap.coe_injective h⟩
    LinearMap.surjective_iff_ne_zero.2 h0 1
  set Θ : W.carrier → Circle × ℝ := fun y => (θ y, f y)
  have hΘs : ContMDiffOn (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Θ U := fun y hy =>
    (hθs y hy).prodMk hf.contMDiffAt.contMDiffWithinAt
  have hloc : ∀ z, IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Θ (j z) := by
    intro z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    have hU' : U ∈ 𝓝 (γ s) := hU.mem_nhds (hjU ⟨_, rfl⟩)
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      (hint _ (hjc _)) hU' hΘs ?_
    show Bijective (differential (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) Θ (γ s))
    obtain ⟨u, hu⟩ := hup _ (hjc (Circle.exp s))
    have hp := hvel s u (hu.symm ▸ one_pos)
    set w : E := differential 𝓘(ℝ, ℝ) (collarModel 1) γ s 1
    set D : E →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
      differential (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) Θ (γ s)
    have hΘd : MDifferentiableAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) Θ (γ s) :=
      (hΘs.contMDiffAt hU').mdifferentiableAt (by simp)
    have hDw : D w = (differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s 1, 0) := by
      have hc := differential_comp (g := Θ) hΘd (hγ.mdifferentiable (by simp) s)
      rw [show Θ ∘ γ = fun t => (Circle.exp t, c) from
        funext fun t => Prod.ext (hθj _) (hjc _)] at hc
      refine (DFunLike.congr_fun hc (1 : ℝ)).symm.trans ?_
      have hd : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun t => (Circle.exp t, c)) s _ :=
        ((contMDiff_circleExp (m := (∞ : ℕ∞ω))).mdifferentiable (by simp) s).hasMFDerivAt.prodMk
          (hasMFDerivAt_const c s)
      exact (DFunLike.congr_fun hd.mfderiv (1 : ℝ)).trans rfl
    have hD2 : ∀ b : E, (D b).2 = differential (collarModel 1) 𝓘(ℝ, ℝ) f (γ s) b := fun b => by
      have hc := differential_comp (g := (Prod.snd : Circle × ℝ → ℝ)) (f := Θ)
        (J := (𝓡 1).prod 𝓘(ℝ, ℝ)) (K := 𝓘(ℝ, ℝ)) mdifferentiableAt_snd hΘd
      refine ((DFunLike.congr_fun hc b).trans ?_).symm
      show mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : Circle × ℝ → ℝ) (Θ (γ s)) (D b) = _
      rw [mfderiv_snd]
      rfl
    have hv : differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s 1 ≠ 0 := fun h =>
      one_ne_zero ((isOrientationPreserving_circleExp s).bijective.1 (h.trans (map_zero _).symm))
    have hi : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
      obtain ⟨p, rfl⟩ := hp.2 b
      rw [planeMap_apply, map_add, map_smul, map_smul] at hb
      have h2 := congrArg Prod.snd hb
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, (hD2 u).trans hu, hDw, smul_eq_mul,
        mul_zero, mul_one, zero_add] at h2
      rw [h2, zero_smul, add_zero, hDw] at hb
      have h1 : p.1 = 0 := ((smul_eq_zero).1 (congrArg Prod.fst hb)).resolve_right hv
      rw [planeMap_apply, h1, h2, zero_smul, zero_smul, add_zero]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) by simp [E])).1
        (show Injective D.toLinearMap from hi)⟩
  set Ω := {y | IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Θ y}
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun y ⟨Φ, hy, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hy) fun y' hy' => ⟨Φ, hy', hΦ⟩
  have hji : InjOn Θ (range j) := by
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    rw [← hθj z, ← hθj z', show θ (j z) = θ (j z') from congrArg Prod.fst h]
  obtain ⟨V, hV, hjV, hVi⟩ := hji.exists_isOpen_superset (isCompact_range hj.continuous)
    (fun y ⟨z, hz⟩ => hz ▸ (hloc z).contMDiffAt.continuousAt)
    (fun y ⟨z, hz⟩ => by
      obtain ⟨Φ, hy, hΦ⟩ := hz ▸ hloc z
      exact ⟨Φ.source, Φ.open_source.mem_nhds hy, fun p hp q hq h => Φ.toPartialEquiv.injOn hp hq
        ((hΦ hp).symm.trans (h.trans (hΦ hq)))⟩)
  exact ⟨V ∩ Ω, hV.inter hΩ, fun y hy => ⟨hjV hy, by obtain ⟨z, rfl⟩ := hy; exact hloc z⟩,
    hVi.mono inter_subset_left, fun y hy => hy.2⟩

/-- Near a circle of a regular level a smooth angle extending its parameter and the function are
coordinates, injectively. -/
theorem exists_levelCoordinates (hf : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hint : ∀ x, f x = c → (collarModel 1).IsInteriorPoint x)
    (hreg : ∀ x, f x = c → ¬IsCriticalPoint (collarModel 1) f x)
    {j : Circle → W.carrier} (hj : ContMDiff (𝓡 1) (collarModel 1) ∞ j) (hinj : Injective j)
    (hjc : ∀ z, f (j z) = c)
    (hvel : ∀ s u, 0 < differential (collarModel 1) 𝓘(ℝ, ℝ) f (j (Circle.exp s)) u →
      Bijective (planeMap
        (differential 𝓘(ℝ, ℝ) (collarModel 1) (fun t => j (Circle.exp t)) s 1) u)) :
    ∃ (V : Set W.carrier) (θ : W.carrier → Circle), IsOpen V ∧ range j ⊆ V ∧
      (∀ z, θ (j z) = z) ∧ InjOn (fun y => (θ y, f y)) V ∧
      ∀ y ∈ V, IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun y => (θ y, f y)) y := by
  set γ : ℝ → W.carrier := fun t => j (Circle.exp t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (collarModel 1) ∞ γ := hj.comp contMDiff_circleExp
  have hup : ∀ x, f x = c → ∃ u, differential (collarModel 1) 𝓘(ℝ, ℝ) f x u = 1 := fun x hx =>
    have h0 : (differential (collarModel 1) 𝓘(ℝ, ℝ) f x).toLinearMap ≠ 0 := fun h =>
      hreg x hx ⟨hf.mdifferentiable (by simp) x, ContinuousLinearMap.coe_injective h⟩
    LinearMap.surjective_iff_ne_zero.2 h0 1
  have hw : ∀ s, differential 𝓘(ℝ, ℝ) (collarModel 1) γ s 1 ≠ 0 := fun s h0 => by
    obtain ⟨u, hu⟩ := hup _ (hjc (Circle.exp s))
    have h := (hvel s u (hu.symm ▸ one_pos)).1 (a₁ := ((1, 0) : ℝ × ℝ)) (a₂ := (0, 0))
      (by simp [γ, h0])
    simpa using congrArg Prod.fst h
  have hK : IsClosed (range j) := (isCompact_range hj.continuous).isClosed
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (collarModel 1) (n := (⊤ : ℕ∞))
    (t := fun y => {g : ℂ | ∀ z, j z = y → g = z})
    (fun y g₁ h₁ g₂ h₂ a b _ _ hab z hz => by
      rw [h₁ z hz, h₂ z hz, ← add_smul, hab, one_smul])
    fun y₀ => by
      by_cases hy₀ : y₀ ∈ range j
      swap
      · exact ⟨(range j)ᶜ, hK.isOpen_compl.mem_nhds hy₀, fun _ => 0, contMDiffOn_const,
          fun y hy z hz => absurd ⟨z, hz⟩ hy⟩
      obtain ⟨z₀, rfl⟩ := hy₀
      obtain ⟨s₀, rfl⟩ := Circle.exp_surjective z₀
      obtain ⟨U, τ, hU, hxU, hτ, -, hτγ, -⟩ := exists_local_parameter (by simp) hf hγ
          (fun t => hjc _)
        (hint _ (hjc _)) (hreg _ (hjc _)) (hw s₀)
      refine ⟨U, hU.mem_nhds hxU, fun y => (Circle.exp (τ y) : ℂ), ?_, fun y hy z hz => ?_⟩
      · have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
        exact (contMDiff_coe_sphere.comp contMDiff_circleExp).comp_contMDiffOn hτ
      · exact congrArg (Subtype.val : Circle → ℂ)
          (hinj ((hτγ y hy (hz ▸ hjc z)).trans hz.symm))
  set θ : W.carrier → Circle := fun y => Circle.exp (Complex.arg (G y))
  have hθj : ∀ z, θ (j z) = z := fun z => by
    show Circle.exp (Complex.arg (G (j z))) = z
    rw [hG (j z) z rfl, Circle.exp_arg]
  have hG0 : ∀ z, G (j z) ≠ 0 := fun z => by rw [hG (j z) z rfl]; exact Circle.coe_ne_zero z
  obtain ⟨V, hV, hjV, hVi, hVl⟩ := exists_levelCoordinates_of_angle hf hint hreg hj hjc hvel
    (isOpen_ne.preimage G.contMDiff.continuous : IsOpen {y | G y ≠ 0})
    (fun _ ⟨z, hz⟩ => hz ▸ hG0 z)
    (fun y hy => ((contMDiffAt_circleExp_arg hy).comp y
      G.contMDiff.contMDiffAt).contMDiffWithinAt) hθj
  exact ⟨V, θ, hV, hjV, hθj, hVi, hVl⟩

/-- An injective local diffeomorphism on an open set is inverted there by local
diffeomorphisms. -/
theorem isLocalDiffeomorphAt_invFunOn {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H' N] [Nonempty M] {g : M → N} {V : Set M} {y : M} (hV : IsOpen V)
    (hinj : InjOn g V) (hy : y ∈ V) (hg : IsLocalDiffeomorphAt I J ∞ g y) :
    IsLocalDiffeomorphAt J I ∞ (invFunOn g V) (g y) := by
  refine hg.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
  have hyy : hg.localInverse (g y) = y :=
    hg.localInverse_left_inv hg.localInverse_mem_target
  have hc : ContinuousAt hg.localInverse (g y) := hg.localInverse_contMDiffAt.continuousAt
  filter_upwards [hc.preimage_mem_nhds (hV.mem_nhds (hyy.symm ▸ hy)),
    hg.localInverse_eventuallyEq_right] with q hq hqg
  rw [← hinj.leftInvOn_invFunOn hq]
  exact congrArg (invFunOn g V) hqg.symm

/-- Coordinates near all the circles of a regular interior level make the surface a product near
the level. -/
theorem exists_levelProduct_of_coordinates (hfs : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {n : ℕ} {j : Fin n → Circle → W.carrier} (hj : ∀ i, ContMDiff (𝓡 1) (collarModel 1) ∞ (j i))
    (hjinj : Injective (fun p : Fin n × Circle => j p.1 p.2)) (hjc : ∀ i z, f (j i z) = c)
    (hjsurj : ∀ x, f x = c → ∃ i z, j i z = x)
    (hjor : ∀ i s u, 0 < differential (collarModel 1) 𝓘(ℝ, ℝ) f (j i (Circle.exp s)) u →
      PreservesOrientation (planeMap (differential 𝓘(ℝ, ℝ) (collarModel 1)
          (fun t => j i (Circle.exp t)) s 1) u).toLinearMap
        (prodOrientation realOrientation realOrientation)
        (W.orientation.orient (j i (Circle.exp s))))
    {V : Fin n → Set W.carrier} {θ : Fin n → W.carrier → Circle} (hV : ∀ i, IsOpen (V i))
    (hjV : ∀ i, range (j i) ⊆ V i) (hθj : ∀ i z, θ i (j i z) = z)
    (hVi : ∀ i, InjOn (fun y => (θ i y, f y)) (V i))
    (hVl : ∀ i, ∀ y ∈ V i, IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => (θ i y, f y)) y) :
    ∃ δ > 0, ∃ P : LevelProduct W f (circlePower n).manifold (c - δ) (c + δ),
      ∀ i z, ∀ t ∈ Ioo (c - δ) (c + δ), P.toFun (circlePowerIncl n i z, t) ∈ V i ∧
        θ i (P.toFun (circlePowerIncl n i z, t)) = z := by
  have hpair : Pairwise (Disjoint on fun i => 𝓝ˢ (range (j i))) := fun i i' hii' => by
    refine separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact
      (isCompact_range (hj i).continuous) (isCompact_range (hj i').continuous) ?_)
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact hii' (congrArg Prod.fst (hjinj (a₁ := (i', z')) (a₂ := (i, z)) hz')).symm
  obtain ⟨S, hS, hSd⟩ := hpair.exists_mem_filter_of_disjoint
  choose O hO hjO hOS using fun i => mem_nhdsSet_iff_exists.1 (hS i)
  set N := fun i => V i ∩ O i
  have hN : ∀ i, IsOpen (N i) := fun i => (hV i).inter (hO i)
  have hNd : ∀ i i', (N i ∩ N i').Nonempty → i = i' := fun i i' ⟨y, hy, hy'⟩ => by
    by_contra h
    exact disjoint_left.1 (hSd h) (hOS i hy.2) (hOS i' hy'.2)
  set Θ := fun i y => (θ i y, f y)
  have hΘO : ∀ i, IsOpen (Θ i '' N i) := fun i => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := hVl i y hy.1
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (hN i)) inter_subset_left).mem_nhds
        ⟨y, ⟨hyΦ, hy⟩, (hΦ hyΦ).symm⟩) ?_
    rintro _ ⟨y', hy', rfl⟩
    exact ⟨y', hy'.2, hΦ hy'.1⟩
  have h1 : ∀ᶠ t in 𝓝 c, ∀ y, f y = t → y ∈ ⋃ i, N i := by
    have hcl : IsClosed (f '' (⋃ i, N i)ᶜ) :=
      ((isOpen_iUnion hN).isClosed_compl.isCompact.image hfs.continuous).isClosed
    refine mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) fun t ht y hy => not_not.1 fun h =>
      ht ⟨y, h, hy⟩
    rintro ⟨y, hy, hyc⟩
    obtain ⟨i, z, rfl⟩ := hjsurj y hyc
    exact hy (mem_iUnion.2 ⟨i, hjV i ⟨z, rfl⟩, hjO i ⟨z, rfl⟩⟩)
  have h2 : ∀ᶠ t in 𝓝 c, ∀ i z, ((z, t) : Circle × ℝ) ∈ Θ i '' N i := by
    refine eventually_all.2 fun i => ?_
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := c) (P := fun t z =>
      ((z, t) : Circle × ℝ) ∈ Θ i '' N i) fun z _ => ?_
    · exact this.mono fun t ht z => ht z trivial
    · refine ((hΘO i).preimage continuous_swap).mem_nhds ?_
      exact ⟨j i z, ⟨hjV i ⟨z, rfl⟩, hjO i ⟨z, rfl⟩⟩, Prod.ext (hθj i z) (hjc i z)⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have hI : ∀ t ∈ Ioo (c - δ) (c + δ), (∀ y, f y = t → y ∈ ⋃ i, N i) ∧
      ∀ i z, ((z, t) : Circle × ℝ) ∈ Θ i '' N i := fun t ht => hδsub (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set I := Ioo (c - δ) (c + δ)
  have hne : ∀ i, Nonempty W.carrier := fun i => ⟨j i 1⟩
  set q : Fin n → Circle × ℝ → W.carrier := fun i => @invFunOn _ _ (hne i) (Θ i) (N i)
  have hqN : ∀ i z t, t ∈ I → q i (z, t) ∈ N i ∧ Θ i (q i (z, t)) = (z, t) := fun i z t ht =>
    have := hne i
    ⟨invFunOn_mem ((hI t ht).2 i z), invFunOn_eq ((hI t ht).2 i z)⟩
  set P : (circlePower n).manifold.carrier × ℝ → W.carrier := fun p =>
    circlePowerMap n (fun i z => q i (z, p.2)) p.1
  have hP : ∀ i z t, P (circlePowerIncl n i z, t) = q i (z, t) := fun i z t =>
    circlePowerMap_incl (fun i z => q i (z, t)) i z
  have hPf : ∀ p ∈ (univ : Set (circlePower n).manifold.carrier) ×ˢ I, f (P p) = p.2 := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
    rw [hP]
    exact congrArg Prod.snd (hqN i z t ht).2
  set g : Fin n → ℝ × ℝ → (circlePower n).manifold.carrier × ℝ := fun i =>
    Prod.map (circlePowerIncl n i ∘ Circle.exp) id
  have hgl : ∀ i r, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (g i) r := fun i r =>
    ((isLocalDiffeomorph_circleExp r.1).comp _ _
      (isLocalDiffeomorph_circlePowerIncl n i _)).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph r.2)
  set h : Fin n → ℝ × ℝ → W.carrier := fun i r => q i (Circle.exp r.1, r.2)
  have hPg : ∀ i, P ∘ g i = h i := fun i => funext fun r => hP i _ _
  have hhl : ∀ i r, r.2 ∈ I →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ (h i) r := fun i r hr => by
    have : Nonempty W.carrier := hne i
    obtain ⟨hmem, heq⟩ := hqN i (Circle.exp r.1) r.2 hr
    have hq := isLocalDiffeomorphAt_invFunOn (hN i) ((hVi i).mono inter_subset_left) hmem
      (hVl i _ hmem.1)
    rw [show (θ i _, f _) = _ from heq] at hq
    exact ((isLocalDiffeomorph_circleExp r.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph r.2)).comp _ _ hq
  have hPl : ∀ p ∈ (univ : Set (circlePower n).manifold.carrier) ×ˢ I,
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ P p := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine (hgl i (s, t)).of_comp_right (h := P) ?_
    rw [hPg]
    exact hhl i (s, t) ht
  refine ⟨δ, hδ, {
    toFun := P
    apply_toFun := hPf
    bijOn := ⟨fun p hp => ?_, ?_, fun y hy => ?_⟩
    isLocalDiffeomorphOn := fun p => hPl p p.2
    preservesOrientation := ?_ },
    fun i z t ht => ?_⟩
  pick_goal 5
  · show P (circlePowerIncl n i z, t) ∈ V i ∧ θ i (P (circlePowerIncl n i z, t)) = z
    rw [hP]
    exact ⟨(hqN i z t ht).1.1, congrArg Prod.fst (hqN i z t ht).2⟩
  · show f (P p) ∈ I
    rw [hPf p hp]
    exact hp.2
  · rintro ⟨x, t⟩ ⟨-, ht⟩ ⟨x', t'⟩ ⟨-, ht'⟩ heq
    obtain rfl : t = t' := (hPf _ ⟨trivial, ht⟩).symm.trans
      ((congrArg f heq).trans (hPf _ ⟨trivial, ht'⟩))
    obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
    obtain ⟨i', z', rfl⟩ := exists_circlePowerIncl x'
    rw [hP, hP] at heq
    obtain rfl := hNd i i' ⟨_, (hqN i z t ht).1, heq ▸ (hqN i' z' t ht).1⟩
    have h1 := (hqN i z t ht).2
    rw [heq, (hqN i z' t ht).2] at h1
    rw [show z' = z from congrArg Prod.fst h1]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ((hI (f y) hy).1 y rfl)
    refine ⟨(circlePowerIncl n i (θ i y), f y), ⟨trivial, hy⟩, ?_⟩
    rw [hP]
    exact (hVi i).mono inter_subset_left (hqN i (θ i y) (f y) hy).1 hi
      (hqN i (θ i y) (f y) hy).2
  · rintro ⟨x, t⟩ ⟨-, ht⟩
    obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    have hcI : c ∈ I := ⟨by linarith, by linarith⟩
    have hmem : ∀ t' ∈ I, ((circlePowerIncl n i (Circle.exp s), t') :
        (circlePower n).manifold.carrier × ℝ) ∈
        (univ : Set (circlePower n).manifold.carrier) ×ˢ I := fun t' ht' => ⟨trivial, ht'⟩
    refine PreservesOrientationAt.of_isPreconnected (isPreconnected_Ioo.image
      (fun t' => ((circlePowerIncl n i (Circle.exp s), t') :
        (circlePower n).manifold.carrier × ℝ)) (continuous_const.prodMk continuous_id).continuousOn)
      (fun y ⟨t', ht', hy⟩ => hy ▸ ((hPl _ (hmem t' ht')).contMDiffAt.of_le (by simp)))
      (fun y ⟨t', ht', hy⟩ => hy ▸ bijective_differential (hPl _ (hmem t' ht')) (by simp))
      ⟨c, hcI, rfl⟩ ?_ ⟨t, ht, rfl⟩
    have hexp : IsOrientationPreserving ManifoldOrientation.real
        (circlePower n).manifold.orientation (circlePowerIncl n i ∘ Circle.exp) :=
      (isOrientationPreserving_circlePowerIncl n i).comp isOrientationPreserving_circleExp
        ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp))
        ((contMDiff_circleExp (m := (∞ : ℕ∞ω))).mdifferentiable (by simp))
    refine PreservesOrientationAt.of_comp_right (f := g i) (x := (s, c))
      ((hexp.prodMap (isOrientationPreserving_id _)
        ((isLocalDiffeomorph_circlePowerIncl n i).contMDiff.comp
          contMDiff_circleExp |>.mdifferentiable (by simp)) mdifferentiable_id) (s, c)) ?_
      ((hPl _ (hmem c hcI)).mdifferentiableAt (by simp)) ((hgl i _).mdifferentiableAt (by simp))
    rw [hPg]
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) (h i) (s, c)
    have hbase : h i (s, c) = j i (Circle.exp s) :=
      (hVi i).mono inter_subset_left (hqN i _ c hcI).1 ⟨hjV i ⟨_, rfl⟩, hjO i ⟨_, rfl⟩⟩
        ((hqN i _ c hcI).2.trans (Prod.ext (hθj i _) (hjc i _)).symm)
    have hhd := (hhl i (s, c) hcI).mdifferentiableAt (n := ∞) (by simp)
    have hD1 : D (1, 0) = differential 𝓘(ℝ, ℝ) (collarModel 1)
        (fun t => j i (Circle.exp t)) s 1 := by
      have hl : (fun r : ℝ => j i (Circle.exp r)) = h i ∘ fun r => (r, c) := funext fun r =>
        ((hVi i).mono inter_subset_left (hqN i _ c hcI).1 ⟨hjV i ⟨_, rfl⟩, hjO i ⟨_, rfl⟩⟩
          ((hqN i _ c hcI).2.trans (Prod.ext (hθj i _) (hjc i _)).symm)).symm
      have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => (r, c)) s _ :=
        (hasMFDerivAt_id s).prodMk (hasMFDerivAt_const c s)
      rw [hl]
      refine Eq.trans ?_ (DFunLike.congr_fun (differential_comp (f := fun r : ℝ => (r, c)) (x := s)
        (I := 𝓘(ℝ, ℝ)) hhd hd.mdifferentiableAt) (1 : ℝ)).symm
      refine congrArg D ?_
      exact ((DFunLike.congr_fun hd.mfderiv (1 : ℝ)).trans rfl).symm
    have hD2 : differential (collarModel 1) 𝓘(ℝ, ℝ) f (h i (s, c)) (D (0, 1)) = 1 := by
      have hev : f ∘ h i =ᶠ[𝓝 (s, c)] Prod.snd := by
        filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
          (show (s, c) ∈ (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' I from hcI)] with r hr
        exact congrArg Prod.snd (hqN i _ r.2 hr).2
      have hc := DFunLike.congr_fun (differential_comp (g := f) (K := 𝓘(ℝ, ℝ))
        (hfs.mdifferentiable (by simp) _) hhd) ((0, 1) : ℝ × ℝ)
      refine hc.symm.trans ?_
      show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ h i) (s, c) ((0, 1) : ℝ × ℝ) = 1
      rw [hev.mfderiv_eq, mfderiv_snd]
      rfl
    have hplane : D = planeMap (differential 𝓘(ℝ, ℝ) (collarModel 1)
        (fun t => j i (Circle.exp t)) s 1) (D (0, 1)) := by
      refine ContinuousLinearMap.ext fun p => ?_
      rw [planeMap_apply, ← hD1, ← map_smul, ← map_smul, ← map_add]
      simp
    show PreservesOrientation D.toLinearMap (prodOrientation realOrientation realOrientation)
      (W.orientation.orient (h i (s, c)))
    rw [hplane, hbase]
    refine hjor i s _ ?_
    rw [← hbase, hD2]
    exact one_pos

/-- Near a regular level strictly between the ends the bordism is a product of circles and an
interval of values. -/
theorem exists_levelProduct
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hreg : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ c) :
    ∃ n a b, a < c ∧ c < b ∧ Nonempty (LevelProduct W f (circlePower n).manifold a b) := by
  have hfs := hf.isMorse.1
  have hint : ∀ x, f x = c → (collarModel 1).IsInteriorPoint x := fun x hx =>
    isInteriorPoint_of_mem_Ioo hf (hx ▸ hc)
  have hreg' : ∀ x, f x = c → ¬IsCriticalPoint (collarModel 1) f x := fun x hx h => hreg x h hx
  obtain ⟨n, j, hj, hjinj, hjc, hjsurj, hjor⟩ := exists_levelCircles (by simp) W.orientation
    hfs (isClosed_singleton.preimage hfs.continuous).isCompact hint hreg'
  choose V θ hV hjV hθj hVi hVl using fun i => exists_levelCoordinates hfs hint hreg' (hj i)
    (fun z z' h => congrArg Prod.snd (hjinj (a₁ := (i, z)) (a₂ := (i, z')) h)) (hjc i)
    (fun s u hu => (hjor i s u hu).bijective)
  obtain ⟨δ, hδ, P, -⟩ :=
    exists_levelProduct_of_coordinates hfs hj hjinj hjc hjsurj hjor hV hjV hθj hVi hVl
  exact ⟨n, c - δ, c + δ, by linarith, by linarith, ⟨P⟩⟩

end Canon.TQFT

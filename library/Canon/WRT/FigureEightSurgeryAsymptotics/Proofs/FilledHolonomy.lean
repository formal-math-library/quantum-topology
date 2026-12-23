/-
The holonomy of the hyperbolic surgeries on the figure-eight knot.
-/
import Canon.Bridge.Proofs.Hyperbolic.FigureEightSurgery
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Developing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FillingHolonomy
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Hyperbolic
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume.Reparametrization
import Mathlib.Topology.Instances.Shrink

/-!
# The holonomy of the filled structures

For `5 ≤ |p|` the surgery with the slope `p` on the figure-eight knot is the filling of the
truncated core along `(-p, 1)`, which the developing pair of the filling shapes completes; its
holonomy is killed only by the multiples of the slope and their conjugates.  So a map of the
figure-eight group onto the group of a structure on the surgery that kills the slope is, up to an
isometry, the holonomy of the filling shapes.

## Main results

* `WRT.FigureEightAsymptotics.exists_isDehnFilling_cuspTorus`: the surgery as a filling of the core.
* `WRT.FigureEightAsymptotics.ker_ofStrip_holonomy_le`: the kernel is that of the slope.
* `WRT.FigureEightAsymptotics.compactSpace_surgery`: the surgery is compact.
* `WRT.FigureEightAsymptotics.exists_filledStructure`: the structure with that group.
* `WRT.FigureEightAsymptotics.exists_conj_ofStrip_holonomy`: the identification.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff MatrixGroups QuadraticAlgebra

namespace WRT.FigureEightAsymptotics

open Canon Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight Canon.DeformedEnd
open Canon.UpperHalfSpace3.FigureEight.Surgery EisensteinInt LatticeCusp

universe u

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- The surgery with the slope `p` on the figure-eight knot is, up to homeomorphism, a compact
filling of the truncated core along the slope `(-p, 1)`. -/
theorem exists_isDehnFilling_cuspTorus (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) :
    ∃ (N : Type) (_ : TopologicalSpace N), CompactSpace N ∧ Nonempty (N ≃ₜ M) ∧
      IsDehnFilling (fun _ : Unit => cuspTorus)
        (fun _ => Slope.ofCoprime (-p) 1 isCoprime_one_right) N := by
  obtain ⟨T, μ, hT, hμ, hX⟩ := exists_isZeroFramed_isDehnSurgery hM
  obtain ⟨j, g, hf⟩ := hX.isDehnFilling_solidTorusMap isCoprime_one_right
  have : Small.{0} M := by
    refine small_of_surjective (f := Sum.elim j (g ())) fun y => ?_
    rcases hf.union_eq_univ ▸ mem_univ y with hy | hy
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨Sum.inl x, rfl⟩
    · obtain ⟨-, x, rfl⟩ := mem_iUnion.1 hy
      exact ⟨Sum.inr x, rfl⟩
  obtain ⟨e₁⟩ := (T.isTube_solidTorusMap 0).nonempty_homeomorph_manifoldInterior
    Canon.manifoldInterior_sphereThree
  obtain ⟨e₂⟩ := Hyperbolic.nonempty_compl_carrier_homeomorph_orbitSpace hK
  have hcore : Canon.tubeCore (fun x : Canon.SolidTorus => T.solidTorusMap 0 x.swap) =
      K.carrier := by
    rw [T.tubeCore_solidTorusMap]
    exact Subset.antisymm (subset_iUnion (fun i => range (K i)) 0)
      (iUnion_subset fun i => Subsingleton.elim i 0 ▸ Subset.rfl)
  obtain ⟨hT2, hcpt, p', q', h, hp, hq, k, ρ, θ, V, hk, hρ, hθ, hV, hVc, hVρ, hside, hfr, hunion,
    hinter, htorus, G, hG0, hGV, y, hG1⟩ := exists_cuspSide (T.isTube_solidTorusMap 0)
      hT.isSeifertFramed (e₁.symm.trans ((Homeomorph.setCongr (congrArg compl hcore)).trans e₂))
      isCoprime_one_right ⟨_, _, hf.map_homeomorph (Shrink.homeomorph.{0} M)⟩
  have := hT2
  let γ : C(Circle, V) := ⟨fun z => ⟨G (0, z), hGV _⟩,
    (G.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hnull : γ.Nullhomotopic := ⟨⟨y, hG1 1 ▸ hGV (1, 1)⟩, ⟨{
    toFun := fun x => ⟨G x, hGV x⟩
    continuous_toFun := G.continuous.subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun z => Subtype.ext (hG1 z) }⟩⟩
  obtain ⟨f, hf', hfV, φ, hfφ, hs⟩ := exists_solidTorus_of_null_slope Smoothing.handleStraightens
    hρ hθ hV hVc.isPreconnected hVρ hside hfr h γ hG0 hnull
  refine ⟨Shrink.{0} M, inferInstance, hcpt, ⟨(Shrink.homeomorph.{0} M).symm⟩,
    isDehnFilling_of_abs_eq isCoprime_one_right ?_ ?_
      (isDehnFilling_of_solidTorus hk hunion hinter htorus hf'.isEmbedding hfV hfφ hs)⟩
  · rw [abs_neg, ← hμ]
    rcases hp with rfl | rfl <;> simp
  · rcases hq with rfl | rfl <;> simp

/-- The group of a developed end with the coefficient of a slope uniformizes the filling along
that slope. -/
theorem isUniformizingGroup_range_of_isDehnFilling {a b : ℤ} (h : IsCoprime a b) {N : Type}
    [TopologicalSpace N]
    (hN : IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => Slope.ofCoprime a b h) N)
    {D : HyperbolicDevelopingPair figureEightGroup} {H₀ : Unit → ℝ} {k : Unit → SL(2, ℂ)}
    {T u : Unit → ℂ}
    (hE : IsDevelopedEnds isHoroballTruncationBy_truncatedCore.meridianFrame
      (fun _ => toComplex longitude) H₀ D k T u)
    (heq : u () * ((a : ℂ) + b * T ()) = 2 * Real.pi * Complex.I) :
    IsUniformizingGroup D.holonomy.range N := by
  set H := isHoroballTruncationBy_truncatedCore
  set d : Unit → PrimitiveSurgeryCoefficient := fun _ => some ⟨(a, b), h⟩
  have hd : IsDehnFillingWithPrimitiveCoefficients (fun _ : Unit => cuspTorus) d N := by
    obtain ⟨j, f, hf⟩ := hN
    exact ⟨j, fun _ => f (),
      { isEmbedding := fun _ => hf.isEmbedding ()
        isClosedEmbedding := hf.isClosedEmbedding
        isClosedEmbedding_solidTorus := fun _ => hf.isClosedEmbedding_solidTorus ()
        disjoint := fun i i' hne => absurd (Subsingleton.elim i i') hne
        union_eq_univ := by
          refine eq_univ_of_forall fun x => ?_
          rcases hf.union_eq_univ.symm.subset (mem_univ x) with hx | hx
          · exact .inl hx
          · obtain ⟨⟨⟩, hx⟩ := mem_iUnion.1 hx
            exact .inr (mem_iUnion.2 ⟨⟨(), rfl⟩, hx⟩)
        inter_eq := fun _ => hf.inter_eq ()
        image_torus := fun _ => hf.image_torus ()
        meridian_slope := fun _ => hf.meridian_slope () }⟩
  obtain ⟨φ, hφ⟩ := H.exists_interior_homeomorph
  have hE' : IsDevelopedEnds H.meridianFrame
      (fun _ : Unit => toComplex longitude / (1 : ℂ)) H₀ D k T u := by
    simpa only [div_one] using hE
  have hU := hE'.isUniformizingGroup_filling H φ hφ (d := d) (fun _ hi => by cases hi)
    (fun _ _ => heq) hd
  -- the one cusp is filled, so the filling is its own interior
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient figureEightGroup UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have : T2Space truncatedCore := H.isEmbedding.t2Space
  have : Nonempty truncatedCore := ⟨cuspTorus (1, 1)⟩
  obtain ⟨η, E, hη⟩ := H.exists_cuspEnds
  obtain ⟨_, _, _, _, _, _, hm, -⟩ :=
    hη.exists_isFilledModel H.isEmbedding H.linearIndependent (fun _ => continuous_cuspTorus) hd
  refine hU.congr ((Homeomorph.setCongr ((hm.manifoldInterior_eq H).trans ?_)).trans
    (Homeomorph.Set.univ N))
  simp [d]

/-- The figure-eight group is finitely generated, by the four pairings. -/
theorem fg_figureEightGroup : Group.FG figureEightGroup :=
  Group.fg_iff.2 ⟨range groupPairing, closure_groupPairing, finite_range _⟩

/-- The filling shapes of the slope `p` have a developing pair with their holonomy and an exact
end of coefficient `(-p, 1)`. -/
theorem exists_isDevelopedEnds_ofStrip {v : ℂ} (hv : v ∈ Surgery.strip)
    (heq' : -(p : ℂ) * Surgery.meridian v + 2 * v = 2 * Real.pi * Complex.I) :
    ∃ (D : HyperbolicDevelopingPair figureEightGroup) (k : SL(2, ℂ)) (T : ℂ) (H₀ : ℝ),
      D.holonomy = (Parameters.ofStrip v).holonomy ∧
      (∀ (i : Unit) (x : UpperHalfSpace3),
        isHoroballTruncationBy_truncatedCore.meridianFrame i • x = x) ∧
      IsDevelopedEnds isHoroballTruncationBy_truncatedCore.meridianFrame
        (fun _ : Unit => toComplex longitude) (fun _ => H₀) D (fun _ => k) (fun _ => T)
        (fun _ => Surgery.meridian v) ∧
      T.im ≠ 0 ∧
      Surgery.meridian v * (((-p : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * T) = 2 * Real.pi * Complex.I := by
  have hv0 : v ≠ 0 := fun h => by
    simp [h, Surgery.meridian_zero, Real.pi_ne_zero] at heq'
  obtain ⟨-, D, k, T, H₀, hT, hmul, hhol, -, -, hdev⟩ :=
    exists_reparametrization (isEndPath_pathParameter hv hv0)
  have h1v : pathParameter v 1 = v := by simp [pathParameter]
  rw [h1v] at hhol hmul hdev
  have hkey : Surgery.meridian v * (((-p : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * T) =
      2 * Real.pi * Complex.I := by
    push_cast
    linear_combination heq' + hmul
  set H := isHoroballTruncationBy_truncatedCore
  have hframe : ∀ (i : Unit) (x : UpperHalfSpace3), H.meridianFrame i • x = x := fun i x => by
    obtain ⟨h2, h3⟩ := H.base_and_height_meridianFrame i x
    simp only [inv_one, one_smul, one_mul, norm_one] at h2 h3
    exact UpperHalfSpace3.ext h2 h3
  have hE : IsDevelopedEnds H.meridianFrame (fun _ => toComplex longitude) (fun _ => H₀) D
      (fun _ => k) (fun _ => T) (fun _ => Surgery.meridian v) :=
    ⟨fun _ => hT, fun i x hx => by rw [hframe]; exact hdev x hx,
      fun _ => .inr ⟨-p, 1, isCoprime_one_right, hkey⟩⟩
  exact ⟨D, k, T, H₀, hhol, hframe, hE, hT, hkey⟩

/-- A homomorphism that kills the slope kills the kernel of the holonomy of the filling shapes. -/
theorem ker_ofStrip_holonomy_le {v : ℂ} (hv : v ∈ Surgery.strip)
    (heq' : -(p : ℂ) * Surgery.meridian v + 2 * v = 2 * Real.pi * Complex.I) {G : Type*} [Group G]
    (ψ : figureEightGroup →* G) (hψ : ψ (toGroup (cuspShift p (-1))) = 1) :
    (Parameters.ofStrip v).holonomy.ker ≤ ψ.ker := by
  obtain ⟨D, k, T, H₀, hhol, hframe, hE, hT, hkey⟩ := exists_isDevelopedEnds_ofStrip hv heq'
  intro γ hmem
  set H := isHoroballTruncationBy_truncatedCore
  have hD := H.isCuspData (h' := fun _ => 2) fun _ => by simp
  have hE' : IsDevelopedEnds H.meridianFrame (fun _ : Unit => toComplex longitude / (1 : ℂ))
      (fun _ => H₀) D (fun _ => k) (fun _ => T) (fun _ => Surgery.meridian v) := by
    simpa only [div_one] using hE
  rw [← hhol] at hmem
  rw [IsDevelopedEnds.ker_holonomy_eq_endKernel hD hE'] at hmem
  refine Subgroup.normalClosure_le_normal ?_ hmem
  rintro _ ⟨hone, i, ⟨a, b⟩, rfl⟩
  have hlat : latticeElement (fun i => H.translation i 0 1) (fun i => H.translation i 1 0) i
      (a, b) = toGroup (cuspShift a b) := Subtype.ext (IsometryEquiv.ext fun x => by
    have h1 := IsDevelopedEnds.latticeElement_smul hD i (a, b) x
    rw [hframe, hframe] at h1
    exact h1.trans ((toGroup_cuspShift_smul a b x).trans (by simp)).symm)
  rw [IsDevelopedEnds.holonomy_latticeElement hD hE'] at hone
  have hexp : Complex.exp (Surgery.meridian v * (a + b * T)) = 1 := by
    have e0 := DFunLike.congr_fun hone (k • ⟨0, 1, one_pos⟩)
    have e1 := DFunLike.congr_fun hone (k • ⟨1, 1, one_pos⟩)
    rw [endHolonomy_apply, inv_smul_smul] at e0 e1
    have f0 := congrArg UpperHalfSpace3.base (MulAction.injective k e0)
    have f1 := congrArg UpperHalfSpace3.base (MulAction.injective k e1)
    rw [(bendIso_apply _ _ _).1] at f0 f1
    simp only [mul_zero, zero_add, mul_one] at f0 f1
    simpa [f0] using f1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  obtain ⟨rfl, rfl⟩ : a = n * -p ∧ b = n := by
    have hu : Surgery.meridian v ≠ 0 := fun h0 => by simp [h0, Real.pi_ne_zero] at hkey
    have hz : Surgery.meridian v * (((a + b * p : ℤ) : ℂ)) + ((b - n : ℤ) : ℂ) * (2 * Real.pi *
        Complex.I) = 0 := by
      push_cast at hkey ⊢
      linear_combination hn - (b : ℂ) * hkey
    have h0 : a + b * p = 0 := by
      by_contra hab
      refine hT ?_
      have hre : (Surgery.meridian v).re = 0 := by
        have := congrArg Complex.re hz
        simp [Complex.mul_re] at this
        exact this.resolve_right (by exact_mod_cast hab)
      have hTre := congrArg Complex.re hkey
      simp [Complex.mul_re, hre] at hTre
      rcases hTre with h | h
      · exact absurd (Complex.ext hre h : Surgery.meridian v = 0) hu
      · exact h
    have hbn : b = n := by
      rw [h0] at hz
      simp [Real.pi_ne_zero, sub_eq_zero] at hz
      exact_mod_cast hz
    exact ⟨by rw [← hbn]; linarith, hbn⟩
  rw [SetLike.mem_coe, hlat, MonoidHom.mem_ker]
  have hpow : toGroup (cuspShift (b * -p) b) = toGroup (cuspShift p (-1)) ^ (-b) := by
    have h := map_zpow (toGroup.comp cuspShiftHom) (Multiplicative.ofAdd (p, (-1 : ℤ))) (-b)
    rw [← ofAdd_zsmul] at h
    simpa [cuspShiftHom] using h
  rw [hpow, map_zpow, hψ, one_zpow]

/-- The surgery on the figure-eight knot is compact. -/
theorem compactSpace_surgery (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) : CompactSpace M :=
  let ⟨_, _, _, ⟨e⟩, _⟩ := exists_isDehnFilling_cuspTorus hK hM
  e.compactSpace

/-- **The filled structure.**  For `5 ≤ |p|` the holonomy of the shapes with `-p u + 2 v = 2πi`
has as image the group of a complete structure on the surgery with slope `p`. -/
theorem exists_filledStructure (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|) :
    ∃ v ∈ Surgery.strip, -(p : ℂ) * Surgery.meridian v + 2 * v = 2 * Real.pi * Complex.I ∧
      ∃ S₁ : Hyperbolic.CompleteStructure M,
        Hyperbolic.otherGroup S₁.Γ = (Parameters.ofStrip v).holonomy.range ∧
        S₁.Γ ≤ Hyperbolic.orientationPreserving := by
  obtain ⟨v, hv, heq⟩ := exists_mem_strip (p := -p) (q := 1) one_ne_zero
    (by rw [abs_neg, abs_one]; omega) (fun _ => by rwa [abs_neg])
  have heq' : -(p : ℂ) * Surgery.meridian v + 2 * v = 2 * Real.pi * Complex.I := by
    simpa using heq
  obtain ⟨D, k, T, H₀, hhol, hframe, hE, hT, hkey⟩ := exists_isDevelopedEnds_ofStrip hv heq'
  -- the filling is uniformized by the range of the holonomy
  obtain ⟨N, _, _, ⟨e⟩, hN⟩ := exists_isDehnFilling_cuspTorus hK hM
  have hU : IsUniformizingGroup D.holonomy.range M :=
    (isUniformizingGroup_range_of_isDehnFilling _ hN hE hkey).congr e
  obtain ⟨S₁, hS₁⟩ := Hyperbolic.CompleteStructure.exists_otherGroup_eq hU
  have hrange : ∀ γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = D.holonomy γ := by
    have : (⊤ : Subgroup figureEightGroup) ≤ (toIsometryEquiv.range).comap D.holonomy := by
      rw [← closure_groupPairing, Subgroup.closure_le]
      rintro _ ⟨f, rfl⟩
      exact ⟨_, by
        rw [hhol, Parameters.holonomy_groupPairing
          (Parameters.isPositive_ofStrip hv).toIsRiley]
        rfl⟩
    exact fun γ => this (Subgroup.mem_top γ)
  have h₁ : S₁.Γ ≤ Hyperbolic.orientationPreserving := fun g hg => by
    obtain ⟨γ, hγ⟩ : Hyperbolic.isometryGroupEquiv g ∈ D.holonomy.range :=
      hS₁ ▸ Subgroup.mem_map_of_mem _ hg
    obtain ⟨A, hA⟩ := hrange γ
    exact ⟨A, Hyperbolic.isometryGroupEquiv.injective
      ((Hyperbolic.isometryGroupEquiv_moebius A).trans (hA.trans hγ))⟩
  exact ⟨v, hv, heq', S₁, by rw [hS₁, hhol], h₁⟩

/-- **The holonomy of the filled structure.**  A map of the figure-eight group onto the group of a
structure on the surgery with slope `p` that kills the slope is, up to an isometry, the holonomy
of the shapes with `-p u + 2 v = 2πi`. -/
theorem exists_conj_ofStrip_holonomy (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|)
    (S : Hyperbolic.CompleteStructure M) (ρ : figureEightGroup →* S.Γ)
    (hρ : Function.Surjective ρ) (hslope : ρ (toGroup (cuspShift p (-1))) = 1) :
    ∃ v ∈ Surgery.strip, -(p : ℂ) * Surgery.meridian v + 2 * v = 2 * Real.pi * Complex.I ∧
      ∃ h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ γ, (ρ γ).1 =
        h * Hyperbolic.isometryGroupEquiv.symm ((Parameters.ofStrip v).holonomy γ) * h⁻¹ := by
  obtain ⟨v, hv, heq, S₁, hS₁, h₁⟩ := exists_filledStructure hK hM hp
  have := compactSpace_surgery hK hM
  refine ⟨v, hv, heq, ?_⟩
  let ρ₁ : figureEightGroup →* S₁.Γ := (Hyperbolic.otherGroupEquiv S₁.Γ).symm.toMonoidHom.comp
    ((MulEquiv.subgroupCongr hS₁.symm).toMonoidHom.comp
      (Parameters.ofStrip v).holonomy.rangeRestrict)
  have hval : ∀ γ, Hyperbolic.isometryGroupEquiv (ρ₁ γ).1 = (Parameters.ofStrip v).holonomy γ :=
    fun γ => congrArg Subtype.val ((Hyperbolic.otherGroupEquiv S₁.Γ).apply_symm_apply _)
  have hρ₁ : Function.Surjective ρ₁ := (Hyperbolic.otherGroupEquiv S₁.Γ).symm.surjective.comp
    ((MulEquiv.subgroupCongr hS₁.symm).surjective.comp
      (Parameters.ofStrip v).holonomy.rangeRestrict_surjective)
  -- the kernel is generated normally by the multiples of the slope
  have hker : ρ₁.ker ≤ ρ.ker := fun γ hγ => by
    refine ker_ofStrip_holonomy_le hv heq ρ hslope ?_
    rw [MonoidHom.mem_ker, ← hval, MonoidHom.mem_ker.1 hγ, OneMemClass.coe_one, map_one]
  have := fg_figureEightGroup
  obtain ⟨h, hh⟩ := VolumeConjecture.Expansion.exists_conj_of_ker_le S S₁
    (VolumeConjecture.Expansion.volume_ne_top_of_compactSpace S)
    (VolumeConjecture.Expansion.volume_ne_top_of_compactSpace S₁) h₁ ρ hρ ρ₁ hρ₁ hker
  exact ⟨h, fun γ => by rw [hh γ, ← hval, MulEquiv.symm_apply_apply]⟩

end WRT.FigureEightAsymptotics

end

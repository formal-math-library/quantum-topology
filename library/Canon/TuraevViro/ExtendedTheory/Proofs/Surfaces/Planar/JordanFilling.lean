/-
Jordan domains mapped onto each other with regular interior and given boundary values.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Models.FloerAnalysis.JordanDisc
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.CircleExtension

/-!
# Regular fillings of Jordan curves

A homeomorphism of Jordan curves extends to their closed domains with invertible derivative at
every inside point: the conformal maps of the disc turn it into a homeomorphism of the circle,
which is extended by averaging.

## Main results

* `TuraevViro.Surfaces.exists_regular_filling`: the extension.

## See more

* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*
-/

open Function Set Filter Metric Jordan
open scoped Topology ComplexConjugate

noncomputable section

namespace TuraevViro.Surfaces

/-- A complex derivative that is not zero has positive determinant. -/
theorem exists_det_pos_of_hasDerivAt {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt f c z) (hc : c ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L z ∧ 0 < L.det := by
  refine ⟨_, h.hasFDerivAt.restrictScalars ℝ, ?_⟩
  suffices e : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = Complex.normSq c
    from e ▸ Complex.normSq_pos.2 hc
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply]

/-- The conformal map of the disc onto a Jordan domain, closed up. -/
theorem exists_riemann {J : Set ℂ} (hJ : IsJordanCurve J) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' ball 0 1 = inside J ∧ F '' sphere 0 1 = J ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt F L z ∧ 0 < L.det) ∧
      ∀ w ∈ inside J, ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (invFunOn F (closedBall 0 1)) L w ∧ 0 < L.det := by
  have hΩ := hJ.isOpen_inside
  obtain ⟨γ, hγ, hγi, hrange⟩ := id hJ
  -- the curve bounds the image `H` of the closed disc
  obtain ⟨H, hHc, hHi, -, hHγ⟩ := schoenflies (γ := fun ζ : Circle => (ζ : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hγi
  rw [range_coe_circle, cell, inside_sphere one_pos, ball_union_sphere] at hHc hHi
  have hHS : H '' sphere 0 1 = J := by
    rw [← range_coe_circle, ← range_comp, ← hrange]
    exact congrArg range (funext hHγ)
  have hHB : H '' ball 0 1 = inside J := by rw [← hHS, inside_image_sphere hHc hHi]
  obtain ⟨Ψ, F, -, hFc, hΨF, hFΨ, hlt, heq, hΨd, hFd⟩ :=
    FloerAnalysis.exists_riemann_of_convex (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) hHc hHi
      (by rw [interior_closedBall _ one_ne_zero, hHB]; exact hΩ)
  rw [interior_closedBall _ one_ne_zero, hHB] at hlt hΨd
  rw [frontier_closedBall _ one_ne_zero, hHS] at heq
  have hcell : H '' closedBall 0 1 = inside J ∪ J := by
    rw [← ball_union_sphere, image_union, hHB, hHS]
  rw [hcell] at hΨF hFΨ
  have hFi : InjOn F (closedBall 0 1) := fun x hx y hy h => by
    rw [← (hFΨ x hx).2, ← (hFΨ y hy).2, h]
  have hFB : MapsTo F (ball 0 1) (inside J) := fun z hz => by
    refine (hFΨ z (ball_subset_closedBall hz)).1.resolve_right fun h => ?_
    have := heq _ h
    rw [(hFΨ z (ball_subset_closedBall hz)).2] at this
    exact absurd (mem_ball_zero_iff.1 hz) this.not_lt
  have hin : F '' ball 0 1 = inside J := hFB.image_subset.antisymm fun w hw =>
    ⟨Ψ w, mem_ball_zero_iff.2 (hlt w hw), (hΨF w (Or.inl hw)).2⟩
  have hsph : F '' sphere 0 1 = J := by
    refine subset_antisymm ?_ fun w hw =>
      ⟨Ψ w, mem_sphere_zero_iff_norm.2 (heq w hw), (hΨF w (Or.inr hw)).2⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (hFΨ z (sphere_subset_closedBall hz)).1.resolve_left fun h => ?_
    have := hlt _ h
    rw [(hFΨ z (sphere_subset_closedBall hz)).2, mem_sphere_zero_iff_norm.1 hz] at this
    exact lt_irrefl _ this
  -- the two derivatives multiply to one
  have hderiv : ∀ w ∈ inside J, deriv Ψ w ≠ 0 ∧ deriv F (Ψ w) ≠ 0 := fun w hw => by
    suffices deriv F (Ψ w) * deriv Ψ w ≠ 0 from (mul_ne_zero_iff.1 this).symm
    have hev : F ∘ Ψ =ᶠ[𝓝 w] id := by
      filter_upwards [hΩ.mem_nhds hw] with x hx using (hΨF x (Or.inl hx)).2
    rw [((hFd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hlt w hw)))
      ).hasDerivAt.comp w (hΨd.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt).unique
        ((hasDerivAt_id w).congr_of_eventuallyEq hev)]
    exact one_ne_zero
  have hgF : EqOn Ψ (invFunOn F (closedBall 0 1)) (inside J) := fun w hw => by
    conv_rhs => rw [← (hΨF w (Or.inl hw)).2]
    exact (hFi.leftInvOn_invFunOn (hΨF w (Or.inl hw)).1).symm
  refine ⟨F, hFc, hFi, hin, hsph, fun z hz => ?_, fun w hw => ?_⟩
  · refine exists_det_pos_of_hasDerivAt
      (hFd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt ?_
    have := (hderiv (F z) (hFB hz)).2
    rwa [(hFΨ z (ball_subset_closedBall hz)).2] at this
  · exact exists_det_pos_of_hasDerivAt
      ((hΨd.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt.congr_of_eventuallyEq
        (hgF.symm.eventuallyEq_of_mem (hΩ.mem_nhds hw))) (hderiv w hw).1

/-- **Regular fillings.**  A homeomorphism of two Jordan curves extends to a homeomorphism of the
closed domains with invertible derivative at every inside point. -/
theorem exists_regular_filling {J J' : Set ℂ} {h₀ : ℂ → ℂ} (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J) (hi : InjOn h₀ J) (him : h₀ '' J = J') :
    ∃ G : ℂ → ℂ, ContinuousOn G (cell J) ∧ InjOn G (cell J) ∧ G '' cell J = cell J' ∧
      EqOn G h₀ J ∧ MapsTo G (inside J) (inside J') ∧
      ∀ z ∈ inside J, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt G L z ∧ L.det ≠ 0 := by
  classical
  obtain ⟨R, hRc, hRi, hRb, hRs, -, hRinv⟩ := exists_riemann hJ
  obtain ⟨R', hR'c, hR'i, hR'b, hR's, hR'd, -⟩ := exists_riemann hJ'
  have hB : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hRcell : R '' closedBall 0 1 = cell J := by
    rw [← ball_union_sphere, image_union, hRb, hRs]; rfl
  have hR'cell : R' '' closedBall 0 1 = cell J' := by
    rw [← ball_union_sphere, image_union, hR'b, hR's]; rfl
  set g := invFunOn R (closedBall 0 1)
  set g' := invFunOn R' (closedBall 0 1)
  have hgc : ContinuousOn g (cell J) := hRcell ▸ Jordan.continuousOn_invFunOn hB hRc hRi
  have hg'c : ContinuousOn g' (cell J') := hR'cell ▸ Jordan.continuousOn_invFunOn hB hR'c hR'i
  have hgB : ∀ {w}, w ∈ inside J → g w ∈ ball (0 : ℂ) 1 := fun {w} hw => by
    obtain ⟨z, hz, rfl⟩ := hRb ▸ hw
    rwa [show g (R z) = z from hRi.leftInvOn_invFunOn (ball_subset_closedBall hz)]
  have hgS : ∀ {w}, w ∈ J → g w ∈ sphere (0 : ℂ) 1 ∧ R (g w) = w := fun {w} hw => by
    obtain ⟨z, hz, rfl⟩ := hRs.symm ▸ hw
    rw [show g (R z) = z from hRi.leftInvOn_invFunOn (sphere_subset_closedBall hz)]
    exact ⟨hz, rfl⟩
  have hg'S : ∀ {w}, w ∈ J' → g' w ∈ sphere (0 : ℂ) 1 ∧ R' (g' w) = w := fun {w} hw => by
    obtain ⟨z, hz, rfl⟩ := hR's.symm ▸ hw
    rw [show g' (R' z) = z from hR'i.leftInvOn_invFunOn (sphere_subset_closedBall hz)]
    exact ⟨hz, rfl⟩
  -- the homeomorphism of the circle
  have hmem : ∀ u : Circle, R u ∈ J := fun u =>
    hRs ▸ mem_image_of_mem R (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))
  have hmem' : ∀ u : Circle, h₀ (R u) ∈ J' := fun u => him ▸ mem_image_of_mem h₀ (hmem u)
  let θ₀ : Circle → Circle := fun u =>
    ⟨g' (h₀ (R u)), by simpa [Submonoid.unitSphere] using (hg'S (hmem' u)).1⟩
  have hθc : Continuous θ₀ := by
    refine Continuous.subtype_mk ?_ _
    refine hg'c.comp_continuous (hc.comp_continuous (hRc.comp_continuous continuous_subtype_val
      fun u => sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))) hmem)
      fun u => subset_cell J' (hmem' u)
  have hθb : Bijective θ₀ := by
    refine ⟨fun u v h => Subtype.ext ?_, fun η => ?_⟩
    · have h' : g' (h₀ (R u)) = g' (h₀ (R v)) := congrArg Subtype.val h
      have h'' : h₀ (R u) = h₀ (R v) := by
        rw [← (hg'S (hmem' u)).2, h', (hg'S (hmem' v)).2]
      exact hRi (sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)))
        (sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe v)))
        (hi (hmem u) (hmem v) h'')
    · obtain ⟨w, hw, he⟩ : R' η ∈ h₀ '' J := him ▸ hR's ▸
        mem_image_of_mem R' (mem_sphere_zero_iff_norm.2 (Circle.norm_coe η))
      obtain ⟨hS, hR⟩ := hgS hw
      refine ⟨⟨g w, by simpa [Submonoid.unitSphere] using hS⟩, Subtype.ext ?_⟩
      show g' (h₀ (R (g w))) = η
      rw [hR, he]
      exact hR'i.leftInvOn_invFunOn
        (sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe η)))
  let θ : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ₀ hθb) hθc
  -- an involution of the plane makes the degree one
  obtain ⟨c, hcc, hcinv, hcn, hcd, θ', hθ', hdeg⟩ : ∃ c : ℂ → ℂ, Continuous c ∧ Involutive c ∧
      (∀ z, ‖c z‖ = ‖z‖) ∧
      (∀ z, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt c L z ∧ L.det ≠ 0) ∧
      ∃ θ' : Circle ≃ₜ Circle, (∀ u v : Circle, c u = v → θ' v = θ u) ∧
        Circle.degree (θ' : C(Circle, Circle)) = 1 := by
    rcases Circle.degree_homeomorph θ with hd | hd
    · exact ⟨id, continuous_id, fun _ => rfl, fun _ => rfl,
        fun z => ⟨_, hasFDerivAt_id z, by simp [ContinuousLinearMap.det]⟩, θ,
        fun u v h => congrArg θ (Subtype.ext h.symm), hd⟩
    · refine ⟨conj, Complex.continuous_conj, Complex.conj_conj, Complex.norm_conj,
        fun z => ⟨_, Complex.conjCLE.toContinuousLinearMap.hasFDerivAt, ?_⟩,
        (Homeomorph.inv Circle).trans θ, fun u v h => ?_, ?_⟩
      · rw [ContinuousLinearMap.det]
        exact (LinearEquiv.isUnit_det' Complex.conjCLE.toLinearEquiv).ne_zero
      · show θ v⁻¹ = θ u
        refine congrArg θ (Subtype.ext ?_)
        rw [Circle.coe_inv_eq_conj, ← h, Complex.conj_conj]
      · have e : (((Homeomorph.inv Circle).trans θ : Circle ≃ₜ Circle) : C(Circle, Circle)) =
            (θ : C(Circle, Circle)).comp ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
          ext z
          simp
        rw [e, Circle.degree_comp, hd, Circle.degree_zpow]
        norm_num
  obtain ⟨H, hHc, hHm, hHθ, hHp⟩ := Circle.exists_strictMono_lift θ' hdeg
  obtain ⟨E, hEc, hEi, hEs, hEn, hEb, hEd⟩ := exists_circleExtension hHc hHm hHp
  have hball : ∀ {r : ℝ}, MapsTo (E ∘ c) (closedBall 0 r) (closedBall 0 r) := fun {r} z hz => by
    simpa [hEn, hcn] using hz
  have hgmem : MapsTo g (cell J) (closedBall 0 1) := fun w hw =>
    invFunOn_mem (hRcell ▸ hw : w ∈ R '' closedBall 0 1)
  refine ⟨R' ∘ (E ∘ c) ∘ g, ?_, ?_, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact hR'c.comp ((hEc.comp hcc).comp_continuousOn hgc) fun w hw => hball (hgmem hw)
  · refine hR'i.comp ((hEi.comp hcinv.injective).injOn.comp ?_ (mapsTo_univ _ _))
      fun w hw => hball (hgmem hw)
    intro v hv w hw h
    obtain ⟨a, ha, rfl⟩ := hRcell.symm ▸ hv
    obtain ⟨b, hb, rfl⟩ := hRcell.symm ▸ hw
    rw [show g (R a) = a from hRi.leftInvOn_invFunOn ha,
      show g (R b) = b from hRi.leftInvOn_invFunOn hb] at h
    rw [h]
  · have himg : g '' cell J = closedBall 0 1 := by
      rw [← hRcell, image_image]
      exact (image_congr fun a ha => hRi.leftInvOn_invFunOn ha).trans (image_id' _)
    rw [image_comp R', image_comp (E ∘ c) g, himg, ← hR'cell]
    congr 1
    refine Subset.antisymm hball.image_subset fun z hz => ?_
    obtain ⟨a, rfl⟩ := hEs z
    exact ⟨c a, by simpa [hEn, hcn] using hz, by simp [hcinv a]⟩
  · obtain ⟨hS, hR⟩ := hgS hw
    let u : Circle := ⟨g w, by simpa [Submonoid.unitSphere] using hS⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective (⟨c (g w), by
      simpa [Submonoid.unitSphere, hcn] using hS⟩ : Circle)
    have ht' : c (g w) = Complex.exp (t * Complex.I) := by
      rw [← Circle.coe_exp, ht]
    show R' (E (c (g w))) = h₀ w
    rw [ht', hEb, ← Circle.coe_exp, hHθ, hθ' u _ (by rw [ht]), show (θ u : ℂ) = g' (h₀ (R (g w)))
      from rfl, hR]
    exact (hg'S (him ▸ mem_image_of_mem h₀ hw)).2
  · rw [← hR'b]
    exact mem_image_of_mem R' (by simpa [hEn, hcn] using hgB hw)
  · obtain ⟨L₁, h₁, d₁⟩ := hRinv w hw
    obtain ⟨L₂, h₂, d₂⟩ := hcd (g w)
    obtain ⟨L₃, h₃, d₃⟩ := hEd (c (g w)) (by simpa [hcn] using hgB hw)
    obtain ⟨L₄, h₄, d₄⟩ := hR'd (E (c (g w))) (by simpa [hEn, hcn] using hgB hw)
    refine ⟨_, h₄.comp w (f := E ∘ c ∘ g) ((h₃.comp w (f := c ∘ g) (h₂.comp w h₁))), ?_⟩
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_ne_zero d₄.ne' (mul_ne_zero d₃.ne' (mul_ne_zero d₂ d₁.ne'))

end TuraevViro.Surfaces

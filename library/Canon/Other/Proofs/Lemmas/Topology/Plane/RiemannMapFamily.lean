import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.Caratheodory
import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMap
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Riemann maps of a family of Jordan domains

An embedding `e` of the closed disc in the plane with `e 0 = 0` has one normalised Riemann map: the
embedding of the closed disc, holomorphic inside, with the same images of the disc and the circle
and the same values at `0` and `1`. By Radó's theorem it depends continuously on `e`: short
crosscuts give equicontinuity up to the circle, and the Schwarz lemma identifies the limits.

## Main definitions

* `Canon.IsNormalisedDiscMap`: the normalised Riemann map of an embedded disc.

## Main results

* `Canon.IsNormalisedDiscMap.exists_of_injOn`: it exists.
* `Canon.IsNormalisedDiscMap.tendstoUniformlyOn`: it depends continuously on the disc.
* `Canon.IsNormalisedDiscMap.continuousOn_uncurry`: it is jointly continuous in a family.
-/

noncomputable section

open Complex Set Filter Metric Bornology Function
open scoped Topology Real ComplexConjugate

namespace Canon

variable {e F : ℂ → ℂ}

/-- The image of the open disc under an embedded closed disc is open. -/
lemma isOpen_image_unitBall (hc : ContinuousOn e (closedBall 0 1))
    (hi : InjOn e (closedBall 0 1)) : IsOpen (e '' ball 0 1) :=
  isOpen_image_of_continuousOn_injOn isOpen_ball (hc.mono ball_subset_closedBall)
    (hi.mono ball_subset_closedBall)

/-- The closure of the image of the open disc is the image of the closed disc. -/
lemma closure_image_unitBall (hc : ContinuousOn e (closedBall 0 1)) :
    closure (e '' ball 0 1) = e '' closedBall 0 1 := by
  refine (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed).antisymm ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ContinuousWithinAt.mem_closure_image ((hc x hx).mono ball_subset_closedBall) ?_
  rwa [closure_ball _ one_ne_zero]

/-- The images of the open disc and of the circle are disjoint. -/
lemma disjoint_image_ball_sphere (hi : InjOn e (closedBall 0 1)) :
    Disjoint (e '' ball 0 1) (e '' sphere 0 1) :=
  sphere_disjoint_ball.symm.image hi ball_subset_closedBall sphere_subset_closedBall

/-- The frontier of the image of the open disc lies in the image of the circle. -/
lemma frontier_image_unitBall_subset (hc : ContinuousOn e (closedBall 0 1))
    (hi : InjOn e (closedBall 0 1)) : frontier (e '' ball 0 1) ⊆ e '' sphere 0 1 := by
  rw [(isOpen_image_unitBall hc hi).frontier_eq, closure_image_unitBall hc, ← ball_union_sphere,
    image_union, union_sdiff_left]
  exact sdiff_subset

/-- An open set within the image of the closed disc lies in the image of the open disc. -/
lemma subset_image_unitBall_of_isOpen (hc : ContinuousOn e (closedBall 0 1))
    (hi : InjOn e (closedBall 0 1)) {V : Set ℂ} (hV : IsOpen V) (hVe : V ⊆ e '' closedBall 0 1) :
    V ⊆ e '' ball 0 1 := by
  have hg := (continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hc hi).mono hVe
  have hgi : InjOn (invFunOn e (closedBall 0 1)) V := fun x hx y hy h ↦ by
    rw [← invFunOn_eq (hVe hx), h, invFunOn_eq (hVe hy)]
  have hopen := isOpen_image_of_continuousOn_injOn hV hg hgi
  have hsub : invFunOn e (closedBall 0 1) '' V ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact hopen.subset_interior_iff.2 (image_subset_iff.2 fun x hx ↦ invFunOn_mem (hVe hx))
  exact fun x hx ↦ ⟨_, hsub (mem_image_of_mem _ hx), invFunOn_eq (hVe hx)⟩

/-- A map `F` is the normalised Riemann map of the embedded disc `e`: an embedding of the closed
disc, holomorphic inside with holomorphic inverse, with the images and the values at `0` and `1`
of `e`. -/
structure IsNormalisedDiscMap (e F : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn F (closedBall 0 1)
  differentiableOn : DifferentiableOn ℂ F (ball 0 1)
  injOn : InjOn F (closedBall 0 1)
  apply_zero : F 0 = 0
  apply_one : F 1 = e 1
  image_ball : F '' ball 0 1 = e '' ball 0 1
  image_sphere : F '' sphere 0 1 = e '' sphere 0 1
  exists_inverse : ∃ g, DifferentiableOn ℂ g (e '' ball 0 1) ∧
    InvOn g F (ball 0 1) (e '' ball 0 1)

namespace IsNormalisedDiscMap

/-- Every embedded disc through the origin has a normalised Riemann map. -/
theorem exists_of_injOn (hc : ContinuousOn e (closedBall 0 1)) (hi : InjOn e (closedBall 0 1))
    (h0 : e 0 = 0) : ∃ F, IsNormalisedDiscMap e F := by
  set Ω := e '' ball 0 1 with hΩ
  have hΩo : IsOpen Ω := isOpen_image_unitBall hc hi
  have hΩc : IsConnected Ω :=
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _
      (hc.mono ball_subset_closedBall)
  have hΩb : IsBounded Ω :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isBounded.subset
      (image_mono ball_subset_closedBall)
  have hinvc : ContinuousOn (invFunOn e (closedBall 0 1)) Ω :=
    (continuousOn_invFunOn (isCompact_closedBall _ _) hc hi).mono
      (image_mono ball_subset_closedBall)
  have hinv : ∀ x ∈ ball (0 : ℂ) 1, invFunOn e (closedBall 0 1) (e x) = x := fun x hx ↦
    hi.leftInvOn_invFunOn (ball_subset_closedBall hx)
  have hlog : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h Ω → (∀ z ∈ Ω, h z ≠ 0) → HasLogOn h Ω := by
    intro h hh hne
    have hb : HasLogOn (h ∘ e) (ball 0 1) := hasLogOn_of_convex (convex_ball 0 1)
      (hh.continuousOn.comp (hc.mono ball_subset_closedBall) (mapsTo_image _ _))
      fun x hx ↦ hne _ (mem_image_of_mem e hx)
    refine (hb.comp hinvc ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      rwa [hinv x hx]
    · rintro _ ⟨x, hx, rfl⟩
      simp [hinv x hx]
  obtain ⟨f, g, hf, hm, hg, hgm, hfg⟩ := exists_invOn_ball_of_hasLogOn hΩo hΩc hΩb hlog
  have h0Ω : (0 : ℂ) ∈ Ω := ⟨0, mem_ball_self one_pos, h0⟩
  -- the automorphism of the disc moves the preimage of the origin to the centre
  set w := g 0 with hwdef
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.1 (hgm h0Ω)
  have hnw : ‖-w‖ < 1 := by rwa [norm_neg]
  have hshift : ∀ {v : ℂ}, ‖v‖ < 1 → DifferentiableOn ℂ (discShift v) (ball 0 1) ∧
      MapsTo (discShift v) (ball 0 1) (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, discShift (-v) (discShift v z) = z := fun {v} hv ↦
    ⟨fun z hz ↦ (hasDerivAt_discShift hv
        (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt,
      fun z hz ↦ mem_ball_zero_iff.2 (norm_discShift_lt_one hv (mem_ball_zero_iff.1 hz)),
      fun z hz ↦ by
        have h1 := one_sub_conj_mul_ne_zero hv (mem_ball_zero_iff.1 hz)
        have h2 := one_sub_conj_mul_ne_zero hv hv
        simp only [discShift, map_neg, sub_neg_eq_add, neg_mul]
        have h3 : (1 : ℂ) + conj v * ((z - v) / (1 - conj v * z)) =
            (1 - conj v * v) / (1 - conj v * z) := by field_simp; ring
        rw [h3, div_add' _ _ _ h1, div_div_div_cancel_right₀ h1, div_eq_iff h2]
        ring⟩
  obtain ⟨hd₁, hm₁, hr₁⟩ := hshift hnw
  obtain ⟨hd₂, hm₂, hr₂⟩ := hshift hw
  rw [neg_neg] at hr₁
  set f₁ := f ∘ discShift (-w) with hf₁
  set g₁ := discShift w ∘ g with hg₁
  have hf₁d : DifferentiableOn ℂ f₁ (ball 0 1) := hf.comp hd₁ hm₁
  have hf₁m : MapsTo f₁ (ball 0 1) Ω := hm.comp hm₁
  have hg₁d : DifferentiableOn ℂ g₁ Ω := hd₂.comp hg hgm
  have hg₁m : MapsTo g₁ Ω (ball 0 1) := hm₂.comp hgm
  have hfg₁ : InvOn g₁ f₁ (ball 0 1) Ω :=
    ⟨fun z hz ↦ by simp [hf₁, hg₁, hfg.1 (hm₁ hz), hr₁ z hz],
      fun x hx ↦ by simp [hf₁, hg₁, hr₂ _ (hgm hx), hfg.2 hx]⟩
  have hf₁0 : f₁ 0 = 0 := by
    simp only [hf₁, Function.comp_apply, discShift, map_neg, mul_zero, sub_zero, div_one,
      sub_neg_eq_add, zero_add]
    exact hfg.2 h0Ω
  let γ : Circle → ℂ := fun u ↦ e u
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u ↦
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hγ : Continuous γ :=
    hc.comp_continuous continuous_subtype_val fun u ↦ sphere_subset_closedBall (hcirc u)
  have hγi : Injective γ := fun u v huv ↦ Subtype.ext
    (hi (sphere_subset_closedBall (hcirc u)) (sphere_subset_closedBall (hcirc v)) huv)
  have hrange : range γ = e '' sphere 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun u ↦ ⟨u, hcirc u, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(⟨x, hx⟩ : Submonoid.unitSphere ℂ), rfl⟩
  obtain ⟨F, hFc, hFi, hFeq, hFS⟩ := exists_continuousOn_closedBall_extension hΩo
    hΩc.isPreconnected (hrange ▸ frontier_image_unitBall_subset hc hi)
    (hrange ▸ disjoint_image_ball_sphere hi) hγ hγi hΩb hf₁d hf₁m hg₁d.continuousOn hg₁m hfg₁
  have hFball : F '' ball 0 1 = Ω := by
    rw [hFeq.image_eq]
    exact hf₁m.image_subset.antisymm fun x hx ↦ ⟨g₁ x, hg₁m hx, hfg₁.2 hx⟩
  rw [hrange] at hFS
  have hFsphere : F '' sphere 0 1 = e '' sphere 0 1 := by
    refine hFS.image_subset.antisymm ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ : e x ∈ F '' closedBall 0 1 := by
      have hsub : closure Ω ⊆ F '' closedBall 0 1 :=
        closure_minimal (hFball ▸ image_mono ball_subset_closedBall)
          ((isCompact_closedBall _ _).image_of_continuousOn hFc).isClosed
      exact hsub ((closure_image_unitBall hc).symm ▸
        mem_image_of_mem e (sphere_subset_closedBall hx))
    rw [← ball_union_sphere] at hy
    rcases hy with hy | hy
    · exact (disjoint_left.1 (disjoint_image_ball_sphere hi) (hFball.subset ⟨y, hy, rfl⟩)
        (hyx.symm ▸ mem_image_of_mem e hx)).elim
    · exact ⟨y, hy, hyx⟩
  obtain ⟨c, hc1, hFc1⟩ : e 1 ∈ F '' sphere 0 1 := hFsphere.symm ▸ ⟨1, by simp, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hc1
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc1
  have hrot : ∀ {r : ℝ}, (fun z ↦ c * z) '' ball (0 : ℂ) r = ball 0 r ∧
      (fun z ↦ c * z) '' sphere (0 : ℂ) r = sphere 0 r ∧
      MapsTo (fun z ↦ c * z) (closedBall (0 : ℂ) r) (closedBall 0 r) := fun {r} ↦ by
    refine ⟨?_, ?_, fun z hz ↦ by simpa [hc1] using hz⟩ <;>
    · refine Subset.antisymm (image_subset_iff.2 fun z hz ↦ by simpa [hc1] using hz) fun z hz ↦ ?_
      exact ⟨c⁻¹ * z, by simpa [hc1] using hz, by field_simp⟩
  refine ⟨fun z ↦ F (c * z), hFc.comp (by fun_prop) hrot.2.2, ?_, ?_, ?_, by simpa using hFc1,
    ?_, ?_, fun x ↦ c⁻¹ * g₁ x, hg₁d.const_mul _, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hf₁d.congr hFeq).comp (by fun_prop) fun z hz ↦ by simpa [hc1] using hz
  · exact fun x hx y hy h ↦ mul_left_cancel₀ hc0 (hFi (hrot.2.2 hx) (hrot.2.2 hy) h)
  · simp [hFeq (mem_ball_self one_pos), hf₁0]
  · rw [show (fun z ↦ F (c * z)) = F ∘ (fun z ↦ c * z) from rfl, image_comp, hrot.1, hFball]
  · rw [show (fun z ↦ F (c * z)) = F ∘ (fun z ↦ c * z) from rfl, image_comp, hrot.2.1, hFsphere]
  · have hz' : c * z ∈ ball (0 : ℂ) 1 := by simpa [hc1] using hz
    simp [hFeq hz', hfg₁.1 hz', hc0]
  · show F (c * (c⁻¹ * g₁ x)) = x
    rw [mul_inv_cancel_left₀ hc0, hFeq (hg₁m hx), hfg₁.2 hx]

end IsNormalisedDiscMap

section Limit

variable {ι : Type*} {l : Filter ι}

/-- A pointwise limit of maps that are uniformly equicontinuous near `l` is uniform on a compact
set. -/
lemma tendstoUniformlyOn_of_equicontinuous {s : Set ℂ} (hs : IsCompact s) {F : ι → ℂ → ℂ}
    {G : ℂ → ℂ}
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, dist x y < δ →
      dist (F i x) (F i y) ≤ ε)
    (hpt : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (𝓝 (G x))) : TendstoUniformlyOn F G l s := by
  rcases eq_or_neBot l with rfl | hl
  · exact Metric.tendstoUniformlyOn_iff.2 fun ε _ ↦ eventually_bot
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hev⟩ := heq (ε / 4) (by positivity)
  obtain ⟨t, hts, hcov⟩ := hs.elim_nhds_subcover (fun x ↦ ball x δ) fun x _ ↦ ball_mem_nhds x hδ
  have hG : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (G x) (G y) ≤ ε / 4 := fun x hx y hy hxy ↦
    le_of_tendsto ((hpt x hx).dist (hpt y hy)) (hev.mono fun i hi ↦ hi x hx y hy hxy)
  have hnear : ∀ᶠ i in l, ∀ x ∈ t, dist (G x) (F i x) < ε / 4 :=
    (eventually_all_finset t).2 fun x hx ↦ (Metric.tendsto_nhds.1 (hpt x (hts x hx)) _
      (by positivity : 0 < ε / 4)).mono fun i hi ↦ by rwa [dist_comm]
  filter_upwards [hev, hnear] with i hi hi' y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  linarith [dist_triangle4 (G y) (G x) (F i x) (F i y), hG y hy x (hts x hx) hyx, hi' x hx,
    hi x (hts x hx) y hy (mem_ball'.1 hyx)]

/-- A limit of points of images of a compact set lies in the image under the uniform limit. -/
lemma mem_image_of_tendsto {U : Ultrafilter ι} {K : Set ℂ} (hK : IsCompact K) {e : ι → ℂ → ℂ}
    {e₀ : ℂ → ℂ} (he₀ : ContinuousOn e₀ K) (hlim : TendstoUniformlyOn e e₀ U K) {y : ι → ℂ}
    {y₀ : ℂ} (hy : ∀ i, y i ∈ e i '' K) (ht : Tendsto y U (𝓝 y₀)) : y₀ ∈ e₀ '' K := by
  choose x hx hxy using hy
  obtain ⟨x₀, hx₀, hxt⟩ := hK.ultrafilter_le_nhds (U.map x)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hx)))
  refine ⟨x₀, hx₀, tendsto_nhds_unique (((hlim.tendsto_comp (he₀ x₀ hx₀))
    (tendsto_nhdsWithin_iff.2 ⟨hxt, Eventually.of_forall hx⟩)).congr hxy) ht⟩

variable {e F : ι → ℂ → ℂ} {e₀ F₀ : ℂ → ℂ}

/-- A compact connected part of the limit disc through the origin lies in nearby discs. -/
lemma eventually_subset_image_ball (hec : ∀ i, ContinuousOn (e i) (closedBall 0 1))
    (hei : ∀ i, InjOn (e i) (closedBall 0 1)) (he0 : ∀ i, e i 0 = 0)
    (hi₀ : InjOn e₀ (closedBall 0 1)) (hc₀ : ContinuousOn e₀ (closedBall 0 1))
    (hlim : TendstoUniformlyOn e e₀ l (closedBall 0 1)) {K : Set ℂ} (hK : IsCompact K)
    (hKp : IsPreconnected K) (hK0 : (0 : ℂ) ∈ K) (hKe : K ⊆ e₀ '' ball 0 1) :
    ∀ᶠ i in l, K ⊆ e i '' ball 0 1 := by
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist hK
    ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      (hc₀.mono sphere_subset_closedBall)).isClosed
    ((disjoint_image_ball_sphere hi₀).mono_left hKe)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim r hr] with i hi
  have hsub : K ⊆ e i '' ball 0 1 ∪ (closure (e i '' ball 0 1))ᶜ := fun x hx ↦ by
    by_contra h
    rw [mem_union, mem_compl_iff, not_or, not_not] at h
    have hfr : x ∈ frontier (e i '' ball 0 1) :=
      (isOpen_image_unitBall (hec i) (hei i)).frontier_eq ▸
        (⟨h.2, h.1⟩ : x ∈ closure (e i '' ball 0 1) \ e i '' ball 0 1)
    obtain ⟨y, hy, rfl⟩ := frontier_image_unitBall_subset (hec i) (hei i) hfr
    have h1 := hdist _ hx _ (mem_image_of_mem e₀ hy)
    rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at h1
    linarith [hi y (sphere_subset_closedBall hy), dist_comm (e₀ y) (e i y)]
  exact hKp.subset_left_of_subset_union (isOpen_image_unitBall (hec i) (hei i))
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
    ⟨0, hK0, 0, mem_ball_self one_pos, he0 i⟩

/-- Normalised Riemann maps of nearby discs are uniformly equicontinuous on the closed disc. -/
lemma exists_equicontinuous (hec : ∀ i, ContinuousOn (e i) (closedBall 0 1))
    (hei : ∀ i, InjOn (e i) (closedBall 0 1))
    (hc₀ : ContinuousOn e₀ (closedBall 0 1)) (hi₀ : InjOn e₀ (closedBall 0 1))
    (h₀0 : e₀ 0 = 0) (hlim : TendstoUniformlyOn e e₀ l (closedBall 0 1))
    (hF : ∀ i, IsNormalisedDiscMap (e i) (F i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      dist x y < δ → dist (F i x) (F i y) ≤ ε := by
  let γ : Circle → ℂ := fun u ↦ e₀ u
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u ↦
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hγ : Continuous γ :=
    hc₀.comp_continuous continuous_subtype_val fun u ↦ sphere_subset_closedBall (hcirc u)
  have hγi : Injective γ := fun u v huv ↦ Subtype.ext
    (hi₀ (sphere_subset_closedBall (hcirc u)) (sphere_subset_closedBall (hcirc v)) huv)
  obtain ⟨d, hd, hd₀⟩ : ∃ d > 0, ∀ u, d ≤ dist 0 (γ u) := by
    obtain ⟨u, hu⟩ := (continuous_const.dist hγ : Continuous fun u ↦ dist 0 (γ u))
      |>.exists_forall_le' 1 (by simp [cocompact_eq_bot])
    refine ⟨_, dist_pos.2 fun h ↦ ?_, hu⟩
    have := hi₀ (sphere_subset_closedBall (hcirc u)) (mem_closedBall_self zero_le_one)
      (h.symm.trans h₀0.symm)
    simpa [this] using Circle.norm_coe u
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc₀).isBounded
    |>.subset_closedBall 0
  set R := M + 1
  obtain ⟨η, hη, ρ', hρ', hsmall⟩ :=
    exists_mapsTo_closedBall hγ hγi R (half_pos hd) (by positivity : 0 < ε / 4)
  set ρ := min ρ' 1 with hρdef
  have hρ : 0 < ρ := lt_min hρ' one_pos
  have hR : 0 < R := by
    have := mem_closedBall.1 (hM ⟨0, mem_closedBall_self zero_le_one, h₀0⟩)
    simp only [dist_self] at this
    linarith
  refine ⟨min (ρ / 4) (ε * (ρ / 4) / (2 * R)), by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim _
    (lt_min hη (lt_min (half_pos hd) one_pos))] with i hi
  have hclose : ∀ x ∈ closedBall (0 : ℂ) 1, dist (e i x) (e₀ x) ≤ η ∧
      dist (e i x) (e₀ x) ≤ d / 2 ∧ dist (e i x) (e₀ x) ≤ 1 := fun x hx ↦ by
    have := (dist_comm (e i x) _).trans_le (hi x hx).le
    exact ⟨this.trans (min_le_left _ _), this.trans ((min_le_right _ _).trans (min_le_left _ _)),
      this.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  set Ω := e i '' ball 0 1
  have hΩR : e i '' closedBall 0 1 ⊆ closedBall 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_closedBall.2 ?_
    linarith [dist_triangle (e i x) (e₀ x) 0, mem_closedBall.1 (hM (mem_image_of_mem e₀ hx)),
      (hclose x hx).2.2]
  obtain ⟨g, hg, hgF⟩ := (hF i).exists_inverse
  have hmap : MapsTo (F i) (closedBall 0 1) (closedBall 0 R) := fun x hx ↦ by
    refine hΩR ?_
    rw [← ball_union_sphere, image_union, ← (hF i).image_ball, ← (hF i).image_sphere,
      ← image_union, ball_union_sphere]
    exact mem_image_of_mem _ hx
  have hgm : MapsTo g Ω (ball 0 1) := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := (hF i).image_ball.symm.subset hx
    rwa [hgF.1 hz]
  let γ' : Circle → ℂ := fun u ↦ e i u
  have hrange : range γ' = e i '' sphere 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun u ↦ ⟨u, hcirc u, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(⟨x, hx⟩ : Submonoid.unitSphere ℂ), rfl⟩
  have hbdry : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ x ∈ closedBall (0 : ℂ) 1, dist x ζ < ρ →
      ∀ y ∈ closedBall (0 : ℂ) 1, dist y ζ < ρ → dist (F i x) (F i y) ≤ ε / 2 := by
    intro ζ hζ x hx hxρ y hy hyρ
    rw [mem_sphere_zero_iff_norm] at hζ
    have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
    have hrot : MapsTo (fun z ↦ ζ * z) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
      simpa [hζ] using hz
    obtain ⟨a, ha⟩ := hsmall (γ' := γ') (f := fun z ↦ F i (ζ * z)) (g := fun w ↦ ζ⁻¹ * g w)
      ((hec i).comp_continuous continuous_subtype_val fun u ↦ sphere_subset_closedBall (hcirc u))
      (fun u ↦ (hclose _ (sphere_subset_closedBall (hcirc u))).1)
      (isOpen_image_unitBall (hec i) (hei i))
      ((convex_ball _ _).isPreconnected.image _ ((hec i).mono ball_subset_closedBall))
      (hrange ▸ frontier_image_unitBall_subset (hec i) (hei i))
      (hrange ▸ disjoint_image_ball_sphere (hei i))
      ((image_mono ball_subset_closedBall).trans hΩR)
      ((hF i).differentiableOn.comp (by fun_prop) hrot)
      (fun z hz ↦ (hF i).image_ball.subset (mem_image_of_mem _ (hrot hz)))
      (continuousOn_const.mul hg.continuousOn)
      (fun w hw ↦ by simpa [hζ] using hgm hw)
      ⟨fun z hz ↦ by simp [hgF.1 (hrot hz), hζ0], fun w hw ↦ by simp [hζ0, hgF.2 hw]⟩
      (fun u ↦ by
        simp only [mul_zero, (hF i).apply_zero]
        linarith [hd₀ u, dist_triangle 0 (e i u) (e₀ u),
          (hclose _ (sphere_subset_closedBall (hcirc u))).2.1])
    have hkey : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball ζ ρ, F i z ∈ closedBall a (ε / 4) := by
      intro z hz
      have hzc : z ∈ closure (ball (0 : ℂ) 1 ∩ ball ζ ρ) := by
        rw [inter_comm]
        exact isOpen_ball.inter_closure ⟨hz.2, by rw [closure_ball _ one_ne_zero]; exact hz.1⟩
      refine closure_minimal (t := closedBall a (ε / 4)) ?_ isClosed_closedBall
        (((hF i).continuousOn z hz.1).mono
          (inter_subset_left.trans ball_subset_closedBall) |>.mem_closure_image hzc)
      rintro _ ⟨v, hv, rfl⟩
      have := ha (x := ζ⁻¹ * v) ⟨by simpa [hζ] using hv.1, by
        rw [mem_ball, dist_eq_norm, show ζ⁻¹ * v - 1 = ζ⁻¹ * (v - ζ) by field_simp, norm_mul,
          norm_inv, hζ, inv_one, one_mul, ← dist_eq_norm]
        exact (mem_ball.1 hv.2).trans_le (min_le_left _ _)⟩
      simpa [hζ0] using this
    linarith [dist_triangle_right (F i x) (F i y) a,
      mem_closedBall.1 (hkey x ⟨hx, hxρ⟩), mem_closedBall.1 (hkey y ⟨hy, hyρ⟩)]
  intro x hx y hy hxy
  have hxy1 := hxy.trans_le (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  rw [mem_closedBall_zero_iff] at hx
  rcases lt_or_ge (1 - ρ / 2) ‖x‖ with hbig | hsmall'
  · have hx0 : ‖x‖ ≠ 0 := by linarith
    have hxζ : dist x ((‖x‖⁻¹ : ℝ) • x) < ρ / 2 := by
      rw [dist_eq_norm, show x - (‖x‖⁻¹ : ℝ) • x = (1 - ‖x‖⁻¹ : ℝ) • x by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (by
          rw [sub_nonpos]; exact one_le_inv_iff₀.2 ⟨by positivity, hx⟩)]
      field_simp
      linarith
    refine (hbdry ((‖x‖⁻¹ : ℝ) • x) ?_ x (mem_closedBall_zero_iff.2 hx) (by linarith) y hy ?_).trans
      (by linarith)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
    · linarith [dist_triangle y x ((‖x‖⁻¹ : ℝ) • x), dist_comm x y]
  · -- inside, the Schwarz lemma on a small disc about `x`
    have hball : ball x (ρ / 4) ⊆ ball 0 1 := fun z hz ↦ mem_ball_zero_iff.2 (by
      linarith [norm_le_norm_add_norm_sub' z x, dist_eq_norm z x, mem_ball.1 hz])
    have hxin : x ∈ ball (0 : ℂ) 1 := hball (mem_ball_self (by positivity))
    have hmaps : MapsTo (F i) (ball x (ρ / 4)) (closedBall (F i x) (2 * R)) := fun z hz ↦ by
      rw [mem_closedBall]
      linarith [dist_triangle_right (F i z) (F i x) 0,
        mem_closedBall.1 (hmap (ball_subset_closedBall (hball hz))),
        mem_closedBall.1 (hmap (ball_subset_closedBall hxin))]
    have hyb : y ∈ ball x (ρ / 4) := mem_ball'.2 hxy1
    rw [dist_comm]
    refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).differentiableOn.mono hball)
      hmaps hyb).trans ?_
    calc 2 * R / (ρ / 4) * dist y x
        ≤ 2 * R / (ρ / 4) * (ε * (ρ / 4) / (2 * R)) := by
          gcongr
          exact (dist_comm y x).trans_le (hxy.le.trans (min_le_right _ _))
      _ = ε := by field_simp

/-- A limit of normalised Riemann maps is the normalised Riemann map of the limit. -/
lemma eqOn_of_tendstoUniformlyOn {U : Ultrafilter ι}
    (hec : ∀ i, ContinuousOn (e i) (closedBall 0 1))
    (hei : ∀ i, InjOn (e i) (closedBall 0 1)) (he0 : ∀ i, e i 0 = 0)
    (hc₀ : ContinuousOn e₀ (closedBall 0 1)) (hi₀ : InjOn e₀ (closedBall 0 1))
    (hlim : TendstoUniformlyOn e e₀ U (closedBall 0 1))
    (hF : ∀ i, IsNormalisedDiscMap (e i) (F i)) (hF₀ : IsNormalisedDiscMap e₀ F₀) {G : ℂ → ℂ}
    (hG : TendstoUniformlyOn F G U (closedBall 0 1)) : EqOn G F₀ (closedBall 0 1) := by
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hGc : ContinuousOn G (closedBall 0 1) :=
    hG.continuousOn (Frequently.of_forall fun i ↦ (hF i).continuousOn)
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    (hG.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i ↦ (hF i).differentiableOn) isOpen_ball
  have hG0 : G 0 = 0 := tendsto_nhds_unique (hG.tendsto_at (mem_closedBall_self zero_le_one))
    (tendsto_const_nhds.congr fun i ↦ ((hF i).apply_zero).symm)
  have hG1 : G 1 = e₀ 1 := tendsto_nhds_unique
    ((hG.tendsto_at h1).congr fun i ↦ (hF i).apply_one) (hlim.tendsto_at h1)
  have hne : e₀ 1 ≠ 0 := fun h ↦ by
    have h00 : e₀ 0 = 0 := tendsto_nhds_unique (hlim.tendsto_at (mem_closedBall_self zero_le_one))
      (tendsto_const_nhds.congr fun i ↦ (he0 i).symm)
    simpa using hi₀ h1 (mem_closedBall_self zero_le_one) (h.trans h00.symm)
  have hGmem : MapsTo G (closedBall 0 1) (e₀ '' closedBall 0 1) := fun x hx ↦
    mem_image_of_tendsto (isCompact_closedBall _ _) hc₀ hlim
      (fun i ↦ by
        rw [← ball_union_sphere, image_union, ← (hF i).image_ball, ← (hF i).image_sphere,
          ← image_union, ball_union_sphere]
        exact mem_image_of_mem _ hx) (hG.tendsto_at hx)
  have hGball : MapsTo G (ball 0 1) (e₀ '' ball 0 1) := by
    have hopen : IsOpen (G '' ball 0 1) := by
      rcases (hGd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected
        with ⟨c, hc⟩ | h
      · exfalso
        have hce : EqOn G (fun _ ↦ c) (closedBall 0 1) :=
          EqOn.of_subset_closure hc hGc continuousOn_const ball_subset_closedBall
            (by rw [closure_ball _ one_ne_zero])
        exact hne (hG1 ▸ (hce h1).trans ((hce (mem_closedBall_self zero_le_one)).symm.trans hG0))
      · exact h _ Subset.rfl isOpen_ball
    exact fun x hx ↦ subset_image_unitBall_of_isOpen hc₀ hi₀ hopen
      ((image_mono ball_subset_closedBall).trans hGmem.image_subset) (mem_image_of_mem _ hx)
  obtain ⟨g₀, hg₀, hg₀F⟩ := hF₀.exists_inverse
  have hg₀m : MapsTo g₀ (e₀ '' ball 0 1) (ball 0 1) := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := hF₀.image_ball.symm.subset hx
    rwa [hg₀F.1 hz]
  set h := g₀ ∘ G with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := hg₀.comp hGd hGball
  have hg00 : g₀ 0 = 0 := by
    have := hg₀F.1 (mem_ball_self (x := (0 : ℂ)) one_pos)
    rwa [hF₀.apply_zero] at this
  have hh0 : h 0 = 0 := by rw [hh, Function.comp_apply, hG0, hg00]
  have hhm : MapsTo h (ball 0 1) (closedBall 0 1) :=
    (hg₀m.comp hGball).mono_right ball_subset_closedBall
  choose g hg hgF using fun i ↦ (hF i).exists_inverse
  have hgm : ∀ i, MapsTo (g i) (e i '' ball 0 1) (ball 0 1) := fun i x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := (hF i).image_ball.symm.subset hx
    rwa [hgF i |>.1 hz]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num [mem_ball_zero_iff]
  set z : ℂ := 1 / 2 with hz
  have hKsub : ∀ r < 1, F₀ '' closedBall 0 r ⊆ e₀ '' ball 0 1 := fun r hr ↦ by
    rw [← hF₀.image_ball]
    exact image_mono (closedBall_subset_ball hr)
  have hbound : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ᶠ i in U,
      F₀ z ∈ e i '' ball 0 1 ∧ ‖g i (F₀ z)‖ ≤ 1 / 2 / r := by
    intro r hr
    have hr0 : 0 < r := lt_trans (by norm_num) hr.1
    filter_upwards [eventually_subset_image_ball hec hei he0 hi₀ hc₀ hlim
      ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
        (hF₀.continuousOn.mono (closedBall_subset_closedBall hr.2.le)))
      ((convex_closedBall 0 r).isPreconnected.image _
        (hF₀.continuousOn.mono (closedBall_subset_closedBall hr.2.le)))
      ⟨0, mem_closedBall_self hr0.le, hF₀.apply_zero⟩ (hKsub r hr.2)] with i hi
    have hscale : MapsTo (fun x : ℂ ↦ (r : ℂ) * x) (ball 0 1) (closedBall 0 r) := fun x hx ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (mem_ball_zero_iff.1 hx).le
    refine ⟨hi ⟨z, by
      simp only [hz, mem_closedBall_zero_iff]; norm_num; linarith [hr.1], rfl⟩, ?_⟩
    have key := Complex.norm_le_norm_of_mapsTo_ball (f := fun x ↦ g i (F₀ (r * x)))
      ((hg i).comp (hF₀.differentiableOn.comp (by fun_prop)
        fun x hx ↦ closedBall_subset_ball hr.2 (hscale hx))
        fun x hx ↦ hi (mem_image_of_mem _ (hscale hx)))
      (fun x hx ↦ ball_subset_closedBall (hgm i (hi (mem_image_of_mem _ (hscale hx)))))
      (by
        have := hgF i |>.1 (mem_ball_self (x := (0 : ℂ)) one_pos)
        rw [(hF i).apply_zero] at this
        simp [hF₀.apply_zero, this])
      (z := z / r) (by
        rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0, hz]
        norm_num; linarith [hr.1])
    simp only [mul_div_cancel₀ _ (ofReal_ne_zero.2 hr0.ne')] at key
    refine key.trans_eq ?_
    rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, hz]
    norm_num
  have hin : ∀ᶠ i in (U : Filter ι), F₀ z ∈ e i '' ball 0 1 :=
    (hbound (3 / 4) (by norm_num)).mono fun i hi ↦ hi.1
  obtain ⟨z', hz', hzt⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (U.map fun i ↦ g i (F₀ z))
    (le_principal_iff.2 (mem_map.2 (hin.mono fun i hi ↦ ball_subset_closedBall (hgm i hi))))
  have hzle : ‖z'‖ ≤ 1 / 2 := by
    by_contra! hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between (show max (1 / 2) (1 / 2 / ‖z'‖) < 1 from
      max_lt (by norm_num) ((div_lt_one (by linarith)).2 hlt))
    have hr0 : 1 / 2 < r := (le_max_left _ _).trans_lt hr1
    have hle : ‖z'‖ ≤ 1 / 2 / r :=
      le_of_tendsto (Tendsto.norm hzt) ((hbound r ⟨hr0, hr2⟩).mono fun i hi ↦ hi.2)
    have hlt' := (le_max_right _ _).trans_lt hr1
    rw [div_lt_iff₀ (by linarith)] at hlt'
    rw [le_div_iff₀ (by linarith)] at hle
    linarith [mul_comm r ‖z'‖]
  have hz'b : z' ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hGz' : G z' = F₀ z := by
    refine tendsto_nhds_unique ((hG.tendsto_comp (hGc z' hz')
      (tendsto_nhdsWithin_iff.2 ⟨hzt, hin.mono fun i hi ↦ ball_subset_closedBall (hgm i hi)⟩)))
      (tendsto_const_nhds.congr' (hin.mono fun i hi ↦ (hgF i |>.2 hi).symm))
  have hhz' : h z' = z := by rw [hh, Function.comp_apply, hGz', hg₀F.1 hhalf]
  have hnorm : ‖z'‖ = 1 / 2 := by
    refine hzle.antisymm ?_
    have := Complex.norm_le_norm_of_mapsTo_ball hhd hhm hh0 (mem_ball_zero_iff.1 hz'b)
    rw [hhz', hz] at this
    norm_num at this ⊢
    exact this
  obtain ⟨C, hC, hlin⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hhd
    (by rwa [hh0]) ⟨z', hz'b, by
      have hz'0 : z' ≠ 0 := fun h ↦ by norm_num [h] at hnorm
      rw [dslope_of_ne _ hz'0, slope_def_field, hhz', hh0, sub_zero, sub_zero, norm_div, hnorm,
        hz]
      norm_num⟩
  rw [div_one] at hC
  simp only [hh0, sub_zero, zero_add, smul_eq_mul] at hlin
  have hball : EqOn G (fun x ↦ F₀ (x * C)) (ball 0 1) := fun x hx ↦ by
    have := hlin hx
    simp only [hh, Function.comp_apply] at this
    rw [← hg₀F.2 (hGball hx), this]
  have hCm : MapsTo (fun x : ℂ ↦ x * C) (closedBall 0 1) (closedBall 0 1) := fun x hx ↦ by
    simpa [hC] using hx
  have hall := hball.of_subset_closure hGc (hF₀.continuousOn.comp (by fun_prop) hCm)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  have hC1 : C = 1 := by
    have := hall h1
    simp only [one_mul] at this
    exact hF₀.injOn (mem_closedBall_zero_iff.2 hC.le) h1
      (this.symm.trans (hG1.trans hF₀.apply_one.symm))
  exact fun x hx ↦ by simpa [hC1] using hall hx

namespace IsNormalisedDiscMap

/-- **Radó's theorem**: normalised Riemann maps of uniformly converging discs converge uniformly
on the closed disc. -/
theorem tendstoUniformlyOn (hec : ∀ i, ContinuousOn (e i) (closedBall 0 1))
    (hei : ∀ i, InjOn (e i) (closedBall 0 1)) (he0 : ∀ i, e i 0 = 0)
    (hc₀ : ContinuousOn e₀ (closedBall 0 1)) (hi₀ : InjOn e₀ (closedBall 0 1))
    (h₀0 : e₀ 0 = 0) (hlim : TendstoUniformlyOn e e₀ l (closedBall 0 1))
    (hF : ∀ i, IsNormalisedDiscMap (e i) (F i)) (hF₀ : IsNormalisedDiscMap e₀ F₀) :
    TendstoUniformlyOn F F₀ l (closedBall 0 1) := by
  have heq := fun ε (hε : 0 < ε) ↦ exists_equicontinuous hec hei hc₀ hi₀ h₀0 hlim hF hε
  refine tendstoUniformlyOn_of_equicontinuous (isCompact_closedBall _ _) heq fun x hx ↦ ?_
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  have hlimU : TendstoUniformlyOn e e₀ U (closedBall 0 1) := fun u hu ↦ (hlim u hu).filter_mono hU
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc₀).isBounded
    |>.subset_closedBall 0
  have hbd : ∀ᶠ i in (U : Filter ι), ∀ y ∈ closedBall (0 : ℂ) 1,
      F i y ∈ closedBall (0 : ℂ) (M + 1) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlimU 1 one_pos] with i hi y hy
    have hy' : F i y ∈ e i '' closedBall 0 1 := by
      rw [← ball_union_sphere, image_union, ← (hF i).image_ball, ← (hF i).image_sphere,
        ← image_union, ball_union_sphere]
      exact mem_image_of_mem _ hy
    obtain ⟨w, hw, hwy⟩ := hy'
    rw [mem_closedBall, ← hwy]
    linarith [dist_triangle (e i w) (e₀ w) 0, mem_closedBall.1 (hM (mem_image_of_mem e₀ hw)),
      hi w hw, dist_comm (e i w) (e₀ w)]
  have hpt : ∀ y, ∃ a, y ∈ closedBall (0 : ℂ) 1 → Tendsto (fun i ↦ F i y) U (𝓝 a) := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : ℂ) 1
    · obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (M + 1)).ultrafilter_le_nhds
        (U.map fun i ↦ F i y) (le_principal_iff.2 (mem_map.2 (hbd.mono fun i hi ↦ hi y hy)))
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose G hG using hpt
  have hGu : TendstoUniformlyOn F G U (closedBall 0 1) :=
    tendstoUniformlyOn_of_equicontinuous (isCompact_closedBall _ _)
      (fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := heq ε hε
        exact ⟨δ, hδ, h.filter_mono hU⟩) hG
  exact eqOn_of_tendstoUniformlyOn hec hei he0 hc₀ hi₀ hlimU hF hF₀ hGu hx ▸ hG x hx

/-- The normalised Riemann maps of a continuous family of discs are jointly continuous. -/
theorem continuousOn_uncurry {T : Type*} [TopologicalSpace T] {e F : T → ℂ → ℂ}
    (hc : ContinuousOn (fun p : T × ℂ ↦ e p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hi : ∀ t, InjOn (e t) (closedBall 0 1)) (h0 : ∀ t, e t 0 = 0)
    (hF : ∀ t, IsNormalisedDiscMap (e t) (F t)) :
    ContinuousOn (fun p : T × ℂ ↦ F p.1 p.2) (univ ×ˢ closedBall 0 1) := by
  have hec : ∀ t, ContinuousOn (e t) (closedBall 0 1) := fun t ↦
    hc.comp (f := fun x ↦ (t, x)) (by fun_prop) fun x hx ↦ ⟨mem_univ t, hx⟩
  rintro ⟨t₀, z₀⟩ ⟨-, hz₀⟩
  have hlim : TendstoUniformlyOn e (e t₀) (𝓝 t₀) (closedBall 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      ((isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
        (P := fun t x ↦ x ∈ closedBall (0 : ℂ) 1 → dist (e t₀ x) (e t x) < ε)
        fun y hy ↦ ?_).mono fun t ht x hx ↦ ht x hx hx
    have h1 := Metric.tendsto_nhds.1 (hc (t₀, y) ⟨mem_univ _, hy⟩) (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.1 (hec t₀ y hy) (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff] at h1 h2
    filter_upwards [h1, (continuous_snd.tendsto (t₀, y)).eventually h2] with p hp hp' hpy
    linarith [dist_triangle_right (e t₀ p.2) (e p.1 p.2) (e t₀ y), hp ⟨mem_univ _, hpy⟩, hp' hpy]
  have hu := tendstoUniformlyOn hec hi h0 (hec t₀) (hi t₀) (h0 t₀) hlim hF (hF t₀)
  have ht : Tendsto Prod.fst (𝓝[univ ×ˢ closedBall (0 : ℂ) 1] (t₀, z₀)) (𝓝 t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_fst.tendsto _)
  refine (show TendstoUniformlyOn (fun p : T × ℂ ↦ F p.1) (F t₀) _ (closedBall 0 1) from
    fun u hu' ↦ ht.eventually (hu u hu')).tendsto_comp ((hF t₀).continuousOn z₀ hz₀) ?_
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_snd.tendsto _),
    eventually_nhdsWithin_of_forall fun p hp ↦ hp.2⟩

end IsNormalisedDiscMap

end Limit

end Canon

end

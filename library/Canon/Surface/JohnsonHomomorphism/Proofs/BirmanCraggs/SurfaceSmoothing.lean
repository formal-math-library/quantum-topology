/-
A topologically embedded surface with boundary made smooth in the standard surface.
-/
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Shrink
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.BoundaryCurves
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band

/-!
# Smoothing an embedded surface with boundary

A compact smooth surface with boundary embedded topologically in a copy of a standard surface
becomes smoothly embedded in the standard surface, after a push into its interior and a change
of the identification with the standard surface.  The extensions of homeomorphisms by the
identity change by isotopies only, and twists along bands correspond.

Route: the charts of the interior, carried over by the embedding, are extended to a smooth
structure of the closed surface, which is diffeomorphic to the standard one.

## Main results

* `StableMappingClass.BirmanCraggs.exists_homeomorph_isLocalDiffeomorphAt`: a structure in
  which the embedding is smooth on a compact part of the interior.
* `StableMappingClass.BirmanCraggs.exists_smoothing`: the smooth embedding.
* `StableMappingClass.BirmanCraggs.isAnnularBand_comp`,
  `StableMappingClass.BirmanCraggs.extendFun_twist`: bands and twists under a smooth embedding.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace StableMappingClass.BirmanCraggs

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : Type} [TopologicalSpace X] [T2Space X] {g' : ℕ}

/-- An interior point of a surface with boundary lies in a chart into the plane which is smooth
both ways and whose source is in the interior. -/
theorem exists_interiorChart {x : S} (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ Φ.source := by
  obtain ⟨Φ, hΦ, -⟩ := Canon.isLocalDiffeomorphAt_extChartAt hx
  exact ⟨Φ.trans (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toDiffeomorph
    ).toPartialDiffeomorph, hΦ, mem_univ _⟩

/-- A homeomorphism with a standard surface can be chosen so that a given embedding, read in the
standard surface, is a local diffeomorphism on a given compact part of the interior. -/
theorem exists_homeomorph_isLocalDiffeomorphAt [CompactSpace X] (b : X ≃ₜ Surface.standard g')
    {e : S → X} (he : IsEmbedding e) {K : Set S} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x) :
    ∃ θ : Surface.standard g' ≃ₜ X,
      ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (θ.symm ∘ e) x := by
  have hplane : Canon.HasPlaneCharts X := fun x => by
    obtain ⟨c, hc⟩ :=
      Canon.hasPlaneCharts_of_chartedSpace_euclidean (M := Surface.standard g') (b x)
    exact ⟨b.toOpenPartialHomeomorph.trans c, by simp [hc]⟩
  have hC : Canon.HasPlaneCharts ℂ := Canon.hasPlaneCharts_plane
  choose Φ hΦ using fun x : K => exists_interiorChart (hKi x x.2)
  have hinj : ∀ x : K, InjOn (e ∘ (Φ x).symm) (Φ x).target := fun x =>
    he.injective.comp_injOn (Φ x).toOpenPartialHomeomorph.symm.injOn
  have hcont : ∀ x : K, ContinuousOn (e ∘ (Φ x).symm) (Φ x).target := fun x =>
    he.continuous.comp_continuousOn (Φ x).contMDiffOn_invFun.continuousOn
  let C : K → OpenPartialHomeomorph X ℂ := fun x =>
    (OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj x).toPartialEquiv (hcont x)
      (fun U hU => by
        have h := Canon.isOpen_image_of_planeCharts hC hplane
          ((Φ x).open_target.isOpenMap_subtype_val U hU)
          ((hcont x).mono (Subtype.coe_image_subset _ U))
          ((hinj x).mono (Subtype.coe_image_subset _ U))
        exact (image_comp (e ∘ (Φ x).symm) Subtype.val U).symm ▸ h) (Φ x).open_target).symm
  have hCsrc : ∀ x : K, ∀ s ∈ (Φ x).source, e s ∈ (C x).source := fun x s hs =>
    ⟨Φ x s, (Φ x).map_source hs, congrArg e ((Φ x).toPartialEquiv.left_inv hs)⟩
  have hCsymm : ∀ (x : K) z, (C x).symm z = e ((Φ x).symm z) := fun _ _ => rfl
  have hCapp : ∀ x : K, ∀ s ∈ (Φ x).source, C x (e s) = Φ x s := fun x s hs => by
    conv_lhs => rw [← (Φ x).toPartialEquiv.left_inv hs]
    exact (C x).right_inv ((Φ x).map_source hs)
  have hfam : Canon.IsSmoothFamily (range C) := by
    rintro _ ⟨x, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨x', rfl⟩ ⟨z', hz', heq⟩
    set s := (Φ x).symm z
    have hs : s ∈ (Φ x).source := (Φ x).map_target hz
    have hs' : s ∈ (Φ x').source := by
      rw [show s = (Φ x').symm z' from he.injective heq.symm]
      exact (Φ x').map_target hz'
    show Canon.IsRegularAt (C x ∘ (C x').symm) (C x' (e s))
    rw [hCapp x' s hs']
    have hcd : ∀ a a' : K, s ∈ (Φ a).source → s ∈ (Φ a').source →
        ContDiffAt ℝ ∞ (fun w => Φ a ((Φ a').symm w)) (Φ a' s) := fun a a' ha ha' => by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (Φ a').symm (Φ a' s) :=
        (Φ a').contMDiffOn_invFun.contMDiffAt
          ((Φ a').open_target.mem_nhds ((Φ a').map_source ha'))
      have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Φ a) ((Φ a').symm (Φ a' s)) :=
        (Φ a).contMDiffOn_toFun.contMDiffAt ((Φ a).open_source.mem_nhds
          ((congrArg (· ∈ (Φ a).source) ((Φ a').toPartialEquiv.left_inv ha')).mpr ha))
      exact (h2.comp _ h1).contDiffAt
    have hopen : ∀ a a' : K, s ∈ (Φ a).source → s ∈ (Φ a').source →
        ∀ᶠ w in 𝓝 (Φ a' s), w ∈ (Φ a').target ∧ (Φ a').symm w ∈ (Φ a).source :=
      fun a a' ha ha' => ((Φ a').contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
        (Φ a').open_target (Φ a).open_source).mem_nhds ⟨(Φ a').map_source ha',
          (congrArg (· ∈ (Φ a).source) ((Φ a').toPartialEquiv.left_inv ha')).mpr ha⟩
    have hfix : Φ x ((Φ x').symm (Φ x' s)) = Φ x s :=
      congrArg (Φ x) ((Φ x').toPartialEquiv.left_inv hs')
    refine (Manifold3.isRegularAt_of_eventually_inverse (f := fun w => Φ x ((Φ x').symm w))
      (g := fun w => Φ x' ((Φ x).symm w)) (hcd x x' hs hs') (hfix.symm ▸ hcd x' x hs' hs)
      ((hopen x x' hs hs').mono fun w hw => ?_)
      (hfix.symm ▸ (hopen x' x hs' hs).mono fun w hw => ?_)).congr_of_eventuallyEq
        ((hopen x x' hs hs').mono fun w hw => ?_)
    · exact (congrArg (Φ x') ((Φ x).toPartialEquiv.left_inv hw.2)).trans
        ((Φ x').toPartialEquiv.right_inv hw.1)
    · exact (congrArg (Φ x) ((Φ x').toPartialEquiv.left_inv hw.2)).trans
        ((Φ x).toPartialEquiv.right_inv hw.1)
    · rw [comp_apply, hCsymm, hCapp x _ hw.2]
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := Canon.exists_isSmoothFamily_extend hplane hfam
    (K₀ := e '' K) (hK.image he.continuous)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨C ⟨x, hx⟩, mem_range_self _, hCsrc _ _ (hΦ ⟨x, hx⟩)⟩)
    (K := univ) isCompact_univ
  obtain ⟨cs, hm, hsm⟩ :=
    Manifold3.exists_chartedSpace_of_isSmoothFamily h𝒜 fun y => hcov y (.inr trivial)
  let := cs
  have := hm
  obtain ⟨D, -⟩ := Canon.exists_diffeomorph_areIsotopic b
  refine ⟨D.toHomeomorph.symm, fun x hx => ?_⟩
  show IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (D ∘ e) x
  let k : K := ⟨x, hx⟩
  have hxk : x ∈ (Φ k).source := hΦ k
  obtain ⟨χ, hχ, hxχ, hsub, heq⟩ :=
    hkeep (e x) ⟨x, hx, rfl⟩ (C k) (mem_range_self _) (hCsrc k x hxk)
  obtain ⟨hs1, hs2⟩ := hsm χ hχ
  let Q : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ X ∞ :=
    { toPartialEquiv := χ.symm.toPartialEquiv
      open_source := χ.open_target
      open_target := χ.open_source
      contMDiffOn_toFun := hs2
      contMDiffOn_invFun := hs1 }
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Φ k) x := ⟨Φ k, hxk, fun _ _ => rfl⟩
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q (Φ k x) :=
    ⟨Q, by rw [← hCapp k x hxk, ← heq hxχ]; exact χ.map_source hxχ, fun _ _ => rfl⟩
  have h3 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ e x := by
    refine (h1.comp (K := 𝓡 2) (P := X) h2).congr_of_eventuallyEq ?_
    filter_upwards [((χ.open_source.preimage he.continuous).inter (Φ k).open_source).mem_nhds
      ⟨hxχ, hxk⟩] with z hz
    show e z = χ.symm (Φ k z)
    rw [← hCapp k z hz.2, ← heq hz.1, χ.left_inv hz.1]
  exact h3.comp (K := 𝓡 2) (P := Surface.standard g') (D.isLocalDiffeomorph _)

/-- **Smoothing an embedded surface.**  An embedding `e` of a compact surface with boundary in
a surface homeomorphic to a standard one gives a smooth embedding `i` in the standard surface
and an identification `θ` of the two closed surfaces under which, for every homeomorphism fixing
the boundary, the extension along `i` differs from the extension along `e` by an isotopy. -/
theorem exists_smoothing [T2Space S] [CompactSpace S] [CompactSpace X]
    (hS : TopManifold.IsTopologicalManifold 2 S) (b : X ≃ₜ Surface.standard g') {e : S → X}
    (he : IsEmbedding e) :
    ∃ (θ : Surface.standard g' ≃ₜ X) (i : S → Surface.standard g'),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i ∧ Injective i ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x)) ∧
      ∀ f : S ≃ₜ S, (∀ s ∈ TopManifold.boundary 2 S, f s = s) →
        ∀ ψ : X ≃ₜ X, ⇑ψ = extendFun e f →
          ∃ Ψ : unitInterval → (X ≃ₜ X),
            Continuous (fun p : unitInterval × X => Ψ p.1 p.2) ∧ (∀ y, Ψ 1 y = y) ∧
            ∀ y, θ (extendFun i f y) = Ψ 0 (ψ (θ y)) := by
  obtain ⟨φ, hφ, hφ0, hφu, hφi⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 2) (M := S) isCompact_univ
  have hφ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (φ 1) :=
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨θ, hθ⟩ := exists_homeomorph_isLocalDiffeomorphAt b he (K := range (φ 1))
    (isCompact_range hφ1.continuous)
    (by rintro _ ⟨x, rfl⟩; exact hφi 1 one_pos x (mem_univ x))
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (θ.symm ∘ e) (φ 1 x) :=
    fun x => hθ _ (mem_range_self x)
  refine ⟨θ, θ.symm ∘ e ∘ φ 1, fun x => (hloc x).contMDiffAt.comp x (hφ1 x),
    θ.symm.injective.comp (he.injective.comp (hφu 1).1), fun x => ?_, fun f hf ψ hψ => ?_⟩
  · rw [show θ.symm ∘ e ∘ φ 1 = (θ.symm ∘ e) ∘ φ 1 from rfl,
      mfderiv_comp x ((hloc x).contMDiffAt.mdifferentiableAt (by simp))
        ((hφ1 x).mdifferentiableAt (by simp))]
    exact ((hloc x).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (Manifold.bijective_mfderiv_of_injective ((hφu 1).2.1 x))
  have hX : ∀ y : X, ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), y ∈ c.source :=
    fun y => ⟨b.toOpenPartialHomeomorph.trans (chartAt _ (b y)), by simp⟩
  obtain ⟨Ψ, hΨ, hΨ1, hΨ0⟩ := exists_isotopy_extendFun_push hφ hφ0 (fun u => (hφu u).1)
    (fun u => (hφu u).2.1) (fun u => (hφu u).2.2) hX hS he f hf ψ hψ
  refine ⟨Ψ, hΨ, hΨ1, fun y => ?_⟩
  rw [← hΨ0]
  by_cases hy : θ y ∈ range (e ∘ φ 1)
  · obtain ⟨x, hx⟩ := hy
    have hyx : y = (θ.symm ∘ e ∘ φ 1) x := by
      rw [comp_apply, hx, θ.symm_apply_apply]
    rw [← hx, extendFun_apply (he.injective.comp (hφu 1).1), hyx,
      extendFun_apply (θ.symm.injective.comp (he.injective.comp (hφu 1).1))]
    simp
  · rw [extendFun_of_notMem _ hy, extendFun_of_notMem]
    rintro ⟨x, rfl⟩
    exact hy ⟨x, (θ.apply_symm_apply _).symm⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A smooth injective map with bijective differentials carries annular bands to annular
bands. -/
theorem isAnnularBand_comp {i : S → Surface.standard g'} (hi : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i)
    (hinj : Injective i) (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x)) {b : ℝ × ℝ → S}
    (hb : Canon.IsAnnularBand (𝓡∂ 2) b) : Canon.IsAnnularBand (𝓡 2) (i ∘ b) where
  contMDiff := hi.comp hb.contMDiff
  periodic x s := congrArg i (hb.periodic x s)
  injective_mod p q h := hb.injective_mod p q (hinj h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q ((hi _).mdifferentiableAt (by simp))
      ((hb.contMDiff q).mdifferentiableAt (by simp))]
    exact (hbij _).comp (hb.bijective_mfderiv q)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The extension along a smooth embedding of the twist along a band is the twist along the
image band. -/
theorem extendFun_twist {i : S → Surface.standard g'} (hi : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i)
    (hinj : Injective i) (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x)) {b : ℝ × ℝ → S}
    (hb : Canon.IsAnnularBand (𝓡∂ 2) b) (n : ℤ) :
    extendFun i (Canon.Band.twist b n) = Canon.Band.twist (i ∘ b) n := funext fun y => by
  have hib := isAnnularBand_comp hi hinj hbij hb
  by_cases hy : y ∈ range i
  · obtain ⟨s, rfl⟩ := hy
    rw [extendFun_apply hinj]
    by_cases hs : s ∈ range b
    · obtain ⟨q, rfl⟩ := hs
      rw [Canon.Band.twist_apply hb, show i (b q) = (i ∘ b) q from rfl,
        Canon.Band.twist_apply hib]
      rfl
    · rw [Canon.Band.twist_of_notMem hs, Canon.Band.twist_of_notMem]
      rintro ⟨q, hq⟩
      exact hs ⟨q, hinj hq⟩
  · rw [extendFun_of_notMem _ hy, Canon.Band.twist_of_notMem]
    rintro ⟨q, rfl⟩
    exact hy ⟨b q, rfl⟩

end StableMappingClass.BirmanCraggs

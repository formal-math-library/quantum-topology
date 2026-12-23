import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Contraction
import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.SpanningResolution

/-!
# Contraction of flat pinned links onto the zero section

A flat pinned link whose regular shadow has no crossing is carried onto the zero section by
pinned steps. In a fibre chart the height of the link is a function on its shadow; it is extended
to the surface, supported over `U`, and the fibres are translated by it.
-/

noncomputable section

open Set Filter Bundle Topology Function Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {p : M → F} {s : F → M}

namespace Skein

omit [FiniteDimensional ℝ E] in
/-- A smooth curve has, near each point where its velocity is non-zero, a left inverse that is
smooth on a neighbourhood. -/
lemma exists_contMDiffOn_leftInverse {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {u₀ : ℝ}
    (hv : curveVelocity I γ u₀ ≠ 0) :
    ∃ (O : Set F) (ψ : F → ℝ), IsOpen O ∧ γ u₀ ∈ O ∧ ContMDiffOn I 𝓘(ℝ) ∞ ψ O ∧
      ∀ᶠ u in 𝓝 u₀, ψ (γ u) = u := by
  set κ := extChartAt I (γ u₀)
  have hsrc : IsOpen κ.source := isOpen_extChartAt_source (γ u₀)
  have hκ : ContMDiffOn I 𝓘(ℝ, E) ∞ κ κ.source := by
    simpa [κ, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := γ u₀) (n := ∞)
  set S := γ ⁻¹' κ.source
  have hS : IsOpen S := hsrc.preimage hγ.continuous
  have hu₀ : u₀ ∈ S := mem_extChartAt_source (γ u₀)
  have hc : ContDiffOn ℝ ∞ (κ ∘ γ) S :=
    contMDiffOn_iff_contDiffOn.1 (hκ.comp hγ.contMDiffOn fun _ h => h)
  have hd : deriv (κ ∘ γ) u₀ ≠ 0 := by
    have h : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (κ ∘ γ) u₀ (1 : ℝ) =
        mfderiv I 𝓘(ℝ, E) κ (γ u₀) (curveVelocity I γ u₀) := by
      rw [curveVelocity, mfderiv_comp u₀ ((hκ.contMDiffAt (hsrc.mem_nhds hu₀)).mdifferentiableAt
        (by simp)) ((hγ u₀).mdifferentiableAt (by simp))]
      rfl
    rw [mfderiv_eq_fderiv] at h
    change fderiv ℝ (κ ∘ γ) u₀ 1 = _ at h
    rw [fderiv_apply_one_eq_deriv] at h
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (γ u₀))
    rw [show deriv (κ ∘ γ) u₀ = e (curveVelocity I γ u₀) from h.trans (by rw [← he]; rfl)]
    exact fun h0 => hv (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hd
  set g := fun u => l (κ (γ u)) with hg
  have hgs : ContDiffOn ℝ ∞ g S := l.contDiff.comp_contDiffOn hc
  have hga : ∀ u ∈ S, ContDiffAt ℝ ∞ g u := fun u hu => hgs.contDiffAt (hS.mem_nhds hu)
  have hg1 : deriv g u₀ = 1 :=
    (l.hasFDerivAt.comp_hasDerivAt u₀
      (((hc.contDiffAt (hS.mem_nhds hu₀)).differentiableAt (by simp)).hasDerivAt)).deriv.trans hl
  have hgd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) u₀ := by
    refine (((hga u₀ hu₀).differentiableAt (by simp)).hasDerivAt.hasFDerivAt).congr_fderiv ?_
    ext; simp [hg1]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := (hga u₀ hu₀).toOpenPartialHomeomorph g hgd hn
  have heg : (e : ℝ → ℝ) = g := rfl
  set S' := S ∩ deriv g ⁻¹' {0}ᶜ
  have hS' : IsOpen S' :=
    (hgs.continuousOn_deriv_of_isOpen hS (by simp)).isOpen_inter_preimage hS isOpen_compl_singleton
  set T := e.target ∩ e.symm ⁻¹' S'
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hS'
  have hsymm : ContDiffOn ℝ ∞ e.symm T := fun y hy => by
    obtain ⟨hyt, hyS, hy0⟩ := hy
    refine (e.contDiffAt_symm_deriv hy0 hyt ?_ (heg ▸ hga _ hyS)).contDiffWithinAt
    rw [heg]
    exact ((hga _ hyS).differentiableAt (by simp)).hasDerivAt
  have hmem : u₀ ∈ e.source := (hga u₀ hu₀).mem_toOpenPartialHomeomorph_source hgd hn
  have hlκ : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => l (κ y)) κ.source :=
    l.contDiff.contMDiff.comp_contMDiffOn hκ
  refine ⟨κ.source ∩ (fun y => l (κ y)) ⁻¹' T, fun y => e.symm (l (κ y)),
    hlκ.continuousOn.isOpen_inter_preimage hsrc hT, ⟨hu₀, ?_, ?_⟩,
    hsymm.contMDiffOn.comp (hlκ.mono inter_subset_left) fun y hy => hy.2, ?_⟩
  · exact e.map_source hmem
  · show e.symm (e u₀) ∈ S'
    rw [e.left_inv hmem]
    exact ⟨hu₀, by simp [hg1]⟩
  · filter_upwards [e.open_source.mem_nhds hmem] with u hu
    exact e.left_inv hu

end Skein

namespace FramedLink

variable [T2Space F] [T2Space M]

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- A periodic function on a link with embedded shadow is the pullback of a function of the
surface, supported in any open set that holds the shadow points where it need not vanish. -/
lemma exists_shadow_extension {L : FramedLink J M} (hp : ContMDiff J I ∞ p)
    (hinj : ∀ i j a b, p (L.curve i a) = p (L.curve j b) → L.curve i a = L.curve j b)
    (himm : ∀ i t, L.shadowVelocity I p i t ≠ 0) {η : Fin L.numComponents → ℝ → ℝ}
    (hη : ∀ i, ContDiff ℝ ∞ (η i)) (hper : ∀ i, Periodic (η i) 1) {P O : Set F}
    (hP : IsCompact P) (hO : IsOpen O) (hPO : P ⊆ O)
    (hzero : ∀ i t, p (L.curve i t) ∉ P → η i t = 0) :
    ∃ f : F → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ tsupport f ⊆ O ∧
      ∀ i t, f (p (L.curve i t)) = η i t := by
  classical
  have hsh : ∀ i, ContMDiff 𝓘(ℝ) I ∞ fun t => p (L.curve i t) :=
    fun i => hp.comp (L.contMDiff_curve i)
  have hloc : ∀ x : F, ∃ β u : F → ℝ, ContMDiff I 𝓘(ℝ) ∞ β ∧ tsupport β ⊆ O ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun y => β y * u y) ∧
      (∀ i t, β (p (L.curve i t)) ≠ 0 → u (p (L.curve i t)) = η i t) ∧
      (x ∈ P → β =ᶠ[𝓝 x] 1) := fun x => by
    by_cases hx : x ∈ P
    swap
    · exact ⟨0, 0, contMDiff_const, by simp, by simpa using contMDiff_const,
        fun i t h => absurd rfl h, fun h => absurd h hx⟩
    obtain ⟨O', u, hO', hxO', hu, huη⟩ : ∃ (O' : Set F) (u : F → ℝ), IsOpen O' ∧ x ∈ O' ∧
        ContMDiffOn I 𝓘(ℝ) ∞ u O' ∧ ∀ i t, p (L.curve i t) ∈ O' → u (p (L.curve i t)) = η i t := by
      by_cases hsx : ∃ i t, p (L.curve i t) = x
      · obtain ⟨i₀, t₀, rfl⟩ := hsx
        obtain ⟨O₁, ψ, hO₁, hx₁, hψ, hψinv⟩ :=
          Skein.exists_contMDiffOn_leftInverse (hsh i₀) (himm i₀ t₀)
        have hev : ∀ j, ∀ᶠ y in 𝓝 (p (L.curve i₀ t₀)), ∀ v ∈ Icc (0 : ℝ) 1,
            y = p (L.curve j v) → η i₀ (ψ y) = η j v := fun j => by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
          by_cases hv : p (L.curve j v) = p (L.curve i₀ t₀)
          · obtain ⟨rfl, m, hm⟩ :=
              L.isFramedLinkBand.injective j i₀ v t₀ (hinj _ _ _ _ hv)
            have hshift : Continuous fun z : F × ℝ => z.2 + m := continuous_snd.add continuous_const
            filter_upwards [(hshift.tendsto' (p (L.curve j t₀), v) t₀ hm.symm).eventually hψinv]
              with z hz e
            have hc : L.curve j (z.2 + m) = L.curve j z.2 := by
              simpa using ((L.periodic_curve j).int_mul m) z.2
            rw [hc] at hz
            rw [e, hz]
            simpa using ((hper j).int_mul m) z.2
          · have hne : IsOpen {z : F × ℝ | z.1 ≠ p (L.curve j z.2)} :=
              isOpen_ne_fun continuous_fst ((hsh j).continuous.comp continuous_snd)
            filter_upwards [hne.mem_nhds (show p (L.curve i₀ t₀) ≠ p (L.curve j v) from Ne.symm hv)]
              with z hz e using absurd e hz
        obtain ⟨O₂, hO₂x, hO₂o, hx₂⟩ := mem_nhds_iff.1 (eventually_all.2 hev)
        refine ⟨O₁ ∩ O₂, fun y => η i₀ (ψ y), hO₁.inter hO₂o, ⟨hx₁, hx₂⟩,
          (hη i₀).contMDiff.comp_contMDiffOn (hψ.mono inter_subset_left), fun i t ht => ?_⟩
        obtain ⟨v, hv, hvt⟩ := (L.periodic_curve i).exists_mem_Ico₀ one_pos t
        obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i v t hvt.symm
        have := hO₂x ht.2 i v (Ico_subset_Icc_self hv) (congrArg p hvt)
        show η i₀ (ψ (p (L.curve i t))) = η i t
        rw [this, hk]
        simpa using (((hper i).int_mul k) v).symm
      · push Not at hsx
        have hcl : IsClosed (⋃ i, (fun t => p (L.curve i t)) '' Icc 0 1) :=
          isClosed_iUnion_of_finite fun i => (isCompact_Icc.image (hsh i).continuous).isClosed
        refine ⟨_, 0, hcl.isOpen_compl, ?_, contMDiffOn_const, fun i t ht => absurd ?_ ht⟩
        · simp only [mem_compl_iff, mem_iUnion, not_exists]
          exact fun i ⟨t, _, ht⟩ => hsx i t ht
        · obtain ⟨v, hv, hvt⟩ := (L.periodic_curve i).exists_mem_Ico₀ one_pos t
          exact mem_iUnion.2 ⟨i, v, Ico_subset_Icc_self hv, (congrArg p hvt).symm⟩
    obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      (inter_mem (hO'.mem_nhds hxO') (hO.mem_nhds (hPO hx)))
    refine ⟨β, u, β.contMDiff, hβ.trans inter_subset_right, fun y => ?_,
      fun i t h => huη i t (hβ (subset_closure h)).1, fun _ => β.eventuallyEq_one⟩
    by_cases hy : y ∈ O'
    · exact β.contMDiff.contMDiffAt.mul (hu.contMDiffAt (hO'.mem_nhds hy))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hy (hβ h).1] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  choose β u hβ hβO hβu huη hone using hloc
  obtain ⟨all, hallP, hall⟩ := hP.elim_nhds_subcover (fun x => {y | x ∈ P → β x y = 1})
    fun x hx => (hone x hx).mono fun y hy _ => hy
  suffices key : ∀ part : Finset F, ∃ f : F → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ tsupport f ⊆ O ∧
      ∀ i t, (p (L.curve i t) ∉ P ∨ ∃ x ∈ part, β x (p (L.curve i t)) = 1) →
        f (p (L.curve i t)) = η i t by
    obtain ⟨f, hf, hfO, hfη⟩ := key all
    refine ⟨f, hf, hfO, fun i t => hfη i t (or_iff_not_imp_left.2 fun h => ?_)⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hall (not_not.1 h))
    exact ⟨x, hx, hxy (hallP x hx)⟩
  intro part
  induction part using Finset.induction_on with
  | empty =>
    refine ⟨0, contMDiff_const, by simp, fun i t h => ?_⟩
    rcases h with h | ⟨x, hx, -⟩
    · exact (hzero i t h).symm
    · simp at hx
  | insert x part _ ih =>
    obtain ⟨f, hf, hfO, hfη⟩ := ih
    refine ⟨fun y => f y + (β x y * u x y - β x y * f y),
      hf.add ((hβu x).sub ((hβ x).mul hf)), ?_, fun i t h => ?_⟩
    · refine (closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport (β x)))).trans
        (union_subset hfO (hβO x))
      intro y hy
      by_contra hn
      simp only [mem_union, not_or] at hn
      exact hy (by simp [image_eq_zero_of_notMem_tsupport hn.1,
        image_eq_zero_of_notMem_tsupport hn.2])
    · rcases eq_or_ne (β x (p (L.curve i t))) 0 with h0 | h0
      · simp only [h0, zero_mul, sub_zero, add_zero]
        refine hfη i t (h.imp_right ?_)
        rintro ⟨z, hz, hz1⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [h0] at hz1; exact absurd hz1 zero_ne_one
        · exact ⟨z, hz, hz1⟩
      · show f (p (L.curve i t)) + (β x (p (L.curve i t)) * u x (p (L.curve i t)) -
          β x (p (L.curve i t)) * f (p (L.curve i t))) = η i t
        rw [huη x i t h0]
        rcases h with h | ⟨z, hz, hz1⟩
        · rw [hfη i t (.inl h)]; ring
        · rcases Finset.mem_insert.1 hz with rfl | hz
          · rw [hz1]; ring
          · rw [hfη i t (.inr ⟨z, hz, hz1⟩)]; ring

omit [T2Space F] [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [T2Space M] in
/-- A link over the shadow of one without crossings has a regular shadow without crossings. -/
lemma isRegularShadow_of_shadow_eq {L L' : FramedLink J M} (hr : L.IsRegularShadow I p)
    (h0 : L.shadowCrossings p = ∅) (e : Fin L'.numComponents ≃ Fin L.numComponents)
    (h : ∀ i t, p (L'.curve i t) = p (L.curve (e i) t)) :
    L'.IsRegularShadow I p ∧ L'.shadowCrossings p = ∅ := by
  have hone : ∀ i j a b, p (L'.curve i a) = p (L'.curve j b) → L'.curve i a = L'.curve j b := by
    intro i j a b hab
    rw [h, h] at hab
    have hc : L.curve (e i) a = L.curve (e j) b := by
      by_contra hne
      exact h0.subset (show p (L.curve (e i) a) ∈ L.shadowCrossings p from
        ⟨_, mem_image_iff.2 ⟨_, a, rfl⟩, _, mem_image_iff.2 ⟨_, b, rfl⟩, hne, rfl, hab.symm⟩)
    obtain ⟨hij, k, hk⟩ := L.isFramedLinkBand.injective _ _ a b hc
    obtain rfl := e.injective hij
    rw [hk]
    simpa using (((L'.periodic_curve i).int_mul k) a).symm
  refine ⟨⟨fun i t => h i t ▸ hr.isInteriorPoint _ _, fun i t => ?_,
    fun i j a b hab hne => absurd (hone i j a b hab) hne, ?_⟩, ?_⟩
  · show curveVelocity I (fun u => p (L'.curve i u)) t ≠ 0
    rw [show (fun u => p (L'.curve i u)) = fun u => p (L.curve (e i) u) from funext (h i)]
    exact hr.immersed _ _
  · intro y hy z hz w _ hyz _
    obtain ⟨i, a, rfl⟩ := mem_image_iff.1 hy
    obtain ⟨j, b, rfl⟩ := mem_image_iff.1 hz
    exact .inl (hone i j a b hyz)
  · refine eq_empty_of_forall_notMem fun x ⟨y, hy, z, hz, hne, hyx, hzx⟩ => hne ?_
    obtain ⟨i, a, rfl⟩ := mem_image_iff.1 hy
    obtain ⟨j, b, rfl⟩ := mem_image_iff.1 hz
    exact hone i j a b (hyx.trans hzx.symm)

variable {U : Set F}

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- Over a fibre chart a flat link without crossings moves towards the zero section in a pinned
step. -/
lemma exists_isPinnedStep_shrink (hp : ContMDiff J I ∞ p) (hU : IsOpen U) {L : FramedLink J M}
    (hf : L.IsFlatOutside p s U) (hr : L.IsRegularShadow I p) (h0 : L.shadowCrossings p = ∅)
    (C : FibreChart I J p s) {ρ : F → ℝ} (hρ : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (hρs : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρd : tsupport ρ ⊆ C.dom) :
    ∃ (L' : FramedLink J M) (e : Fin L'.numComponents ≃ Fin L.numComponents),
      IsPinnedStep p U L L' ∧ ∀ i t, L'.curve i t = C.shrink ρ (1, L.curve (e i) t) := by
  classical
  have hone : ∀ i j a b, p (L.curve i a) = p (L.curve j b) → L.curve i a = L.curve j b :=
    fun i j a b e => by
      by_contra hne
      exact h0.subset (show p (L.curve i a) ∈ L.shadowCrossings p from
        ⟨_, mem_image_iff.2 ⟨i, a, rfl⟩, _, mem_image_iff.2 ⟨j, b, rfl⟩, hne, rfl, e.symm⟩)
  have hsh : ∀ i, Continuous fun t => p (L.curve i t) :=
    fun i => hp.continuous.comp (L.continuous_curve i)
  -- the weighted height along the link
  let η : Fin L.numComponents → ℝ → ℝ :=
    fun i t => ρ (p (L.curve i t)) * C.height (L.curve i t)
  have hη : ∀ i, ContDiff ℝ ∞ (η i) := fun i => contDiff_iff_contDiffAt.2 fun t => by
    rw [← contMDiffAt_iff_contDiffAt]
    by_cases ht : p (L.curve i t) ∈ C.dom
    · exact ((hρs.comp hp).contMDiffAt.comp t ((L.contMDiff_curve i) t)).mul
        ((C.contMDiffAt_height _ ht).comp t ((L.contMDiff_curve i) t))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport ρ).isOpen_compl.preimage (hsh i)).mem_nhds
        fun h => ht (hρd h)] with u hu
      simp [η, image_eq_zero_of_notMem_tsupport hu]
  have hper : ∀ i, Periodic (η i) 1 := fun i t => by simp only [η, L.periodic_curve i t]
  let T : Fin L.numComponents → Set ℝ := fun i =>
    Icc 0 1 \ {t | ∀ᶠ u in 𝓝 t, L.curve i u = s (p (L.curve i u))}
  let P : Set F := (⋃ i, (fun t => p (L.curve i t)) '' T i) ∩ tsupport ρ
  have hP : IsCompact P := (isCompact_iUnion fun i =>
    (isCompact_Icc.diff isOpen_setOfPred_eventually_nhds).image (hsh i)).inter_right
      (isClosed_tsupport ρ)
  have hPO : P ⊆ U ∩ C.dom := by
    rintro x ⟨hx, hxρ⟩
    obtain ⟨i, t, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨by_contra fun hU' => ht ?_, hρd hxρ⟩
    exact (((L.continuous_curve i).tendsto t).eventually
      (hf _ (mem_image_iff.2 ⟨i, t, rfl⟩) hU')).mono fun u hu => hu (mem_image_iff.2 ⟨i, u, rfl⟩)
  have hzero : ∀ i t, p (L.curve i t) ∉ P → η i t = 0 := fun i t ht => by
    by_contra h
    obtain ⟨hρ0, hh0⟩ := mul_ne_zero_iff.1 h
    obtain ⟨v, hv, hvt⟩ := (L.periodic_curve i).exists_mem_Ico₀ one_pos t
    refine ht ⟨mem_iUnion.2 ⟨i, v, ⟨Ico_subset_Icc_self hv, fun hev => hh0 ?_⟩,
      (congrArg p hvt).symm⟩, subset_closure hρ0⟩
    rw [hvt, hev.self_of_nhds, C.height_section _ ?_]
    rw [← hvt]; exact hρd (subset_closure hρ0)
  obtain ⟨f, hfs, hfO, hfη⟩ := exists_shadow_extension hp hone hr.immersed hη hper hP
    (hU.inter C.dom.isOpen) hPO hzero
  -- the translation of the fibres
  let c : ℝ → ℝ := Real.smoothTransition
  let τ : ℝ × M → M := fun z => if p z.2 ∈ C.dom then
    C.point (p z.2, C.height z.2 - c z.1 * f (p z.2)) else z.2
  let W₂ : Set (ℝ × M) := {z | p z.2 ∈ C.dom ∧
    C.height z.2 - c z.1 * f (p z.2) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)}
  have hval : ContinuousOn (fun z : ℝ × M => C.height z.2 - c z.1 * f (p z.2))
      {z | p z.2 ∈ C.dom} := fun z hz =>
    ((((C.contMDiffAt_height _ hz).continuousAt).comp continuousAt_snd).sub
      ((Real.smoothTransition.continuous.continuousAt.comp continuousAt_fst).mul
        ((hfs.continuous.comp hp.continuous).continuousAt.comp
          continuousAt_snd))).continuousWithinAt
  let W : Set (ℝ × M) := {z | p z.2 ∉ tsupport f} ∪ W₂
  have hW₂o : IsOpen W₂ := hval.isOpen_inter_preimage
    (C.dom.isOpen.preimage (hp.continuous.comp continuous_snd)) isOpen_Ioo
  have hWo : IsOpen W :=
    ((isClosed_tsupport f).isOpen_compl.preimage (hp.continuous.comp continuous_snd)).union hW₂o
  have hout : ∀ z : ℝ × M, p z.2 ∉ tsupport f → τ z = z.2 := fun z hz => by
    simp only [τ, image_eq_zero_of_notMem_tsupport hz, mul_zero, sub_zero]
    split_ifs with h
    · exact C.point_height _ h
    · rfl
  have hτ : ContMDiffOn (𝓘(ℝ).prod J) J ∞ τ W := fun z hz => ContMDiffAt.contMDiffWithinAt <| by
    rcases hz with hz | ⟨hd, hI⟩
    · exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        (((isClosed_tsupport f).isOpen_compl.preimage
          (hp.continuous.comp continuous_snd)).mem_nhds hz) hout)
    · have hsnd : ContMDiffAt (𝓘(ℝ).prod J) J ∞ Prod.snd z := contMDiffAt_snd
      refine ((C.contMDiffAt_point _ hd _ hI).comp_of_eq ((hp.contMDiffAt.comp z hsnd).prodMk
        (((C.contMDiffAt_height _ hd).comp z hsnd).sub
          ((Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp z contMDiffAt_fst).mul
            ((hfs.comp hp).contMDiffAt.comp z hsnd)))) rfl).congr_of_eventuallyEq ?_
      filter_upwards [((C.dom.isOpen.preimage hp.continuous).preimage continuous_snd).mem_nhds hd]
        with w hw
      exact if_pos hw
  have hpτ : ∀ z ∈ W, p (τ z) = p z.2 := by
    rintro z (hz | ⟨hd, hI⟩)
    · rw [hout z hz]
    · simp only [τ, if_pos hd]; exact C.proj_point _ hd _ hI
  -- on the link it shrinks
  have hkey : ∀ a i t, (a, L.curve i t) ∈ W ∧
      τ (a, L.curve i t) = C.shrink ρ (a, L.curve i t) := fun a i t => by
    by_cases hd : p (L.curve i t) ∈ C.dom
    · have e : C.height (L.curve i t) - c a * f (p (L.curve i t)) =
          (1 - c a * ρ (p (L.curve i t))) * C.height (L.curve i t) := by
        rw [hfη]; simp only [η]; ring
      refine ⟨.inr ⟨hd, ?_⟩, ?_⟩
      · show C.height (L.curve i t) - c a * f (p (L.curve i t)) ∈ _
        rw [e]; exact FibreChart.shrink_height_mem (q := (a, L.curve i t)) hρ hd
      · rw [FibreChart.shrink_of_mem (q := (a, L.curve i t)) hd]
        simp only [τ, if_pos hd, e]
        rfl
    · exact ⟨.inl fun h => hd (hfO h).2,
        (if_neg hd).trans (if_neg hd : C.shrink ρ (a, L.curve i t) = _).symm⟩
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M := fun i q =>
    ⟨τ (q.1, L.curve i q.2),
      mfderiv J J (fun m => τ (q.1, m)) (L.curve i q.2) (L.band i q.2).2⟩
  have hsmooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (Φ i) := fun i q => by
    have hin : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod J).tangent ∞ fun q : ℝ × ℝ =>
        (equivTangentBundleProd 𝓘(ℝ) ℝ J M).symm (⟨q.1, 0⟩, L.band i q.2) :=
      contMDiff_equivTangentBundleProd_symm.comp
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)).comp
          contDiff_fst.contMDiff).prodMk ((L.isFramedLinkBand.smooth i).comp
            contDiff_snd.contMDiff))
    have hWq := (hkey q.1 i q.2).1
    have hT : ContMDiffAt (𝓘(ℝ).prod J).tangent J.tangent ∞
        (tangentMap (𝓘(ℝ).prod J) J τ)
        ((equivTangentBundleProd 𝓘(ℝ) ℝ J M).symm (⟨q.1, 0⟩, L.band i q.2)) := by
      have hopen : IsOpen (TotalSpace.proj ⁻¹' W : Set (TangentBundle (𝓘(ℝ).prod J) (ℝ × M))) :=
        hWo.preimage (FiberBundle.continuous_proj _ _)
      refine ((hτ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hWo.uniqueMDiffOn).contMDiffAt
        (hopen.mem_nhds hWq)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hWq] with v hv
      exact (tangentMapWithin_eq_tangentMap (hWo.uniqueMDiffWithinAt hv)
        ((hτ.contMDiffAt (hWo.mem_nhds hv)).mdifferentiableAt (by simp))).symm
    refine (hT.comp q (hin q)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    have hW' := (hkey q.1 i q.2).1
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv J J (fun m => τ (q.1, m)) (L.curve i q.2) (L.band i q.2).2 =
      mfderiv (𝓘(ℝ).prod J) J τ (q.1, L.curve i q.2) ((0 : ℝ), (L.band i q.2).2)
    have hcomp := mfderiv_comp (I' := 𝓘(ℝ).prod J) (L.curve i q.2)
      ((hτ.contMDiffAt (hWo.mem_nhds hW')).mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff J (𝓘(ℝ).prod J) ∞
        fun m : M => (q.1, m)).mdifferentiableAt (x := L.curve i q.2) (by simp))
    rw [mfderiv_prod_right] at hcomp
    exact DFunLike.congr_fun hcomp _
  have hslice : ∀ a i t, ContMDiffAt J J ∞ (fun m => τ (a, m)) (L.curve i t) := fun a i t =>
    (hτ.contMDiffAt (hWo.mem_nhds (hkey a i t).1)).comp (L.curve i t)
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hinjd : ∀ a i t, Injective (mfderiv J J (fun m => τ (a, m)) (L.curve i t)) := by
    intro a i t
    obtain ⟨hmem, -⟩ := hkey a i t
    -- the opposite translation inverts it near the point
    let κ : M → M := fun m => if p m ∈ C.dom then
      C.point (p m, C.height m + c a * f (p m)) else m
    have hslo : Continuous fun m : M => (a, m) := continuous_const.prodMk continuous_id
    have hκ : MDifferentiableAt J J κ (τ (a, L.curve i t)) ∧
        (fun m => κ (τ (a, m))) =ᶠ[𝓝 (L.curve i t)] id := by
      rcases hmem with hz | hz
      · rw [hout _ hz]
        have ho : p ⁻¹' (tsupport f)ᶜ ∈ 𝓝 (L.curve i t) :=
          ((isClosed_tsupport f).isOpen_compl.preimage hp.continuous).mem_nhds hz
        have hκid : ∀ m ∈ p ⁻¹' (tsupport f)ᶜ, κ m = m := fun m hm => by
          simp only [κ, image_eq_zero_of_notMem_tsupport hm, mul_zero, add_zero]
          split_ifs with h
          exacts [C.point_height _ h, rfl]
        refine ⟨mdifferentiableAt_id.congr_of_eventuallyEq (eventually_of_mem ho hκid), ?_⟩
        filter_upwards [ho] with m hm
        rw [hout (a, m) hm, hκid m hm]; rfl
      · have hback : ∀ m, (a, m) ∈ W₂ → p (τ (a, m)) = p m ∧
            C.height (τ (a, m)) + c a * f (p (τ (a, m))) = C.height m := fun m hm => by
          simp only [τ, if_pos hm.1, C.proj_point _ hm.1 _ hm.2, C.height_point _ hm.1 _ hm.2]
          exact ⟨trivial, by ring⟩
        obtain ⟨hpe, hhe⟩ := hback _ hz
        have hd : p (τ (a, L.curve i t)) ∈ C.dom := hpe.symm ▸ hz.1
        refine ⟨?_, ?_⟩
        · refine (((C.contMDiffAt_point _ hd _ (hhe.symm ▸ C.height_mem _ hz.1)).comp_of_eq
            (hp.contMDiffAt.prodMk ((C.contMDiffAt_height _ hd).add
              (contMDiffAt_const.mul (hfs.comp hp).contMDiffAt))) rfl).congr_of_eventuallyEq
              ?_).mdifferentiableAt (by simp)
          filter_upwards [(C.dom.isOpen.preimage hp.continuous).mem_nhds hd] with m hm
          exact if_pos hm
        · filter_upwards [(hW₂o.preimage hslo).mem_nhds hz] with m hm
          obtain ⟨e₁, e₂⟩ := hback m hm
          show κ (τ (a, m)) = m
          simp only [κ, if_pos (show p (τ (a, m)) ∈ C.dom from e₁.symm ▸ hm.1)]
          rw [e₂, e₁, C.point_height _ hm.1]
    have hcomp := mfderiv_comp (L.curve i t) hκ.1 ((hslice a i t).mdifferentiableAt (by simp))
    have hid : mfderiv J J (κ ∘ fun m => τ (a, m)) (L.curve i t) =
        mfderiv J J id (L.curve i t) := hκ.2.mfderiv_eq
    rw [hcomp, mfderiv_id] at hid
    intro v w h
    exact (DFunLike.congr_fun hid v).symm.trans
      ((congrArg (mfderiv J J κ _) h).trans (DFunLike.congr_fun hid w))
  have hfam : IsSmoothFamily Φ := by
    refine ⟨hsmooth, fun a => ⟨fun i => (hsmooth i).comp
      (contDiff_const.prodMk contDiff_id).contMDiff, fun i t => ?_,
      fun i j u v h => L.isFramedLinkBand.injective i j u v (hone i j u v ?_), fun i t => ?_⟩⟩
    · show Φ i (a, t + 1) = Φ i (a, t)
      have hb : (⟨L.curve i (t + 1), (L.band i (t + 1)).2⟩ : TangentBundle J M) =
          ⟨L.curve i t, (L.band i t).2⟩ := L.isFramedLinkBand.periodic i t
      exact congrArg (fun v : TangentBundle J M =>
        (⟨τ (a, v.proj), mfderiv J J (fun m => τ (a, m)) v.proj v.2⟩ : TangentBundle J M)) hb
    · rw [← hpτ _ (hkey a i u).1, ← hpτ _ (hkey a j v).1]
      exact congrArg p h
    · have hv : curveVelocity J (fun u => τ (a, L.curve i u)) t =
          mfderiv J J (fun m => τ (a, m)) (L.curve i t) (curveVelocity J (L.curve i) t) :=
        congrArg (fun l => l (1 : ℝ)) (mfderiv_comp t ((hslice a i t).mdifferentiableAt (by simp))
          ((L.contMDiff_curve i).mdifferentiableAt (x := t) (by simp)))
      show LinearIndependent ℝ
        ![curveVelocity J (fun u => τ (a, L.curve i u)) t, (Φ i (a, t)).2]
      rw [hv]
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      let D : E' →L[ℝ] E' := mfderiv J J (fun m => τ (a, m)) (L.curve i t)
      let v₁ : E' := curveVelocity J (L.curve i) t
      let v₂ : E' := (L.band i t).2
      have h0 : x • v₁ + y • v₂ = (0 : E') :=
        hinjd a i t <| show D (x • v₁ + y • v₂) = D 0 by
          rw [map_add, map_smul, map_smul, map_zero]
          exact hxy
      exact LinearIndependent.pair_iff.1 (L.isFramedLinkBand.independent i t) x y h0
  refine ⟨hfam.member 1, Equiv.refl _, ⟨Φ, hfam, fun i t => ?_, rfl, fun i t => ?_⟩,
    fun i t => (hkey 1 i t).2⟩
  · have he : (fun m => τ (0, m)) = id := funext fun m => by
      simp only [τ, c, Real.smoothTransition.zero, zero_mul, sub_zero]
      split_ifs with h
      exacts [C.point_height _ h, rfl]
    refine TotalSpace.ext (congrFun he _) (heq_of_eq ?_)
    show mfderiv J J (fun m => τ (0, m)) (L.curve i t) (L.band i t).2 = (L.band i t).2
    rw [he, mfderiv_id]
    rfl
  · by_cases ht : p (L.curve i t) ∈ U
    · exact .inl fun a => (hpτ _ (hkey a i t).1).symm ▸ ht
    · refine .inr ?_
      filter_upwards [((isClosed_tsupport f).isOpen_compl.preimage (hsh i)).mem_nhds
        fun h => ht (hfO h).1] with u hu a
      have he : (fun m => τ (a, m)) =ᶠ[𝓝 (L.curve i u)] id :=
        eventually_of_mem (((isClosed_tsupport f).isOpen_compl.preimage hp.continuous).mem_nhds hu)
          fun m hm => hout (a, m) hm
      refine TotalSpace.ext (hout (a, _) hu) (heq_of_eq ?_)
      show mfderiv J J (fun m => τ (a, m)) (L.curve i u) (L.band i u).2 = (L.band i u).2
      rw [he.mfderiv_eq, mfderiv_id]
      rfl

omit [FiniteDimensional ℝ E'] in
/-- **Contraction.** A flat link whose regular shadow has no crossing is a pinned step from a link
of the zero section with regular shadow and no crossing. -/
theorem exists_isPinnedStep_section (hps : IsIntervalBundleWithZeroSection I J p s) (hU : IsOpen U)
    {L : FramedLink J M} (hf : L.IsFlatOutside p s U) (hr : L.IsRegularShadow I p)
    (h0 : L.shadowCrossings p = ∅) :
    ∃ L' : FramedLink J M, IsPinnedStep p U L L' ∧ L'.IsRegularShadow I p ∧
      L'.shadowCrossings p = ∅ ∧ ∀ i t, L'.curve i t = s (p (L'.curve i t)) := by
  classical
  choose C hC using hps.exists_fibreChart
  have hbump : ∀ b : F, ∃ ρ : F → ℝ, ContMDiff I 𝓘(ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport ρ ⊆ (C b).dom ∧ ∀ᶠ x in 𝓝 b, ρ x = 1 := fun b => by
    obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) b).mem_iff.1
      ((C b).dom.isOpen.mem_nhds (hC b))
    exact ⟨φ, φ.contMDiff, fun x => ⟨φ.nonneg, φ.le_one⟩, hφ,
      φ.eventuallyEq_one⟩
  choose ρ hρ hρ01 hρd hone using hbump
  obtain ⟨hp, -, hsec, -⟩ := id hps
  obtain ⟨all, -, hall⟩ := (isCompact_iUnion fun i : Fin L.numComponents =>
    isCompact_Icc.image (hp.continuous.comp (L.continuous_curve i))).elim_nhds_subcover
      (fun b => {x | ρ b x = 1}) fun b _ => hone b
  suffices key : ∀ part : Finset F, ∃ (L' : FramedLink J M)
      (e : Fin L'.numComponents ≃ Fin L.numComponents), IsPinnedStep p U L L' ∧
      (∀ i t, p (L'.curve i t) = p (L.curve (e i) t)) ∧
      ∀ i t, ∀ b ∈ part, ρ b (p (L'.curve i t)) = 1 → L'.curve i t = s (p (L'.curve i t)) by
    obtain ⟨L', e, hstep, hsh, hs⟩ := key all
    obtain ⟨hr', h0'⟩ := isRegularShadow_of_shadow_eq hr h0 e hsh
    refine ⟨L', hstep, hr', h0', fun i t => ?_⟩
    obtain ⟨v, hv, hvt⟩ := (L.periodic_curve (e i)).exists_mem_Ico₀ one_pos t
    obtain ⟨b, hb, hb1⟩ := mem_iUnion₂.1
      (hall (mem_iUnion.2 ⟨e i, v, Ico_subset_Icc_self hv, rfl⟩))
    refine hs i t b hb ?_
    rw [hsh, hvt]
    exact hb1
  intro part
  induction part using Finset.induction_on with
  | empty => exact ⟨L, Equiv.refl _, isPinnedStep_of_support_eq rfl, fun _ _ => rfl, by simp⟩
  | insert b part _ ih =>
    obtain ⟨L', e, hstep, hsh, hs⟩ := ih
    obtain ⟨hr', h0'⟩ := isRegularShadow_of_shadow_eq hr h0 e hsh
    obtain ⟨L'', e', hstep', hcurve⟩ := exists_isPinnedStep_shrink hp hU
      (hstep.isFlatOutside hf) hr' h0' (C b) (hρ01 b) (hρ b) (hρd b)
    have hpp : ∀ i t, p (L''.curve i t) = p (L'.curve (e' i) t) := fun i t => by
      rw [hcurve]
      exact FibreChart.proj_shrink (C := C b) (hρ01 b) (1, L'.curve (e' i) t)
    refine ⟨L'', e'.trans e, hstep.trans hstep', fun i t => (hpp i t).trans (hsh _ t),
      fun i t z hz hz1 => ?_⟩
    rw [hpp] at hz1
    rw [hpp, hcurve]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact FibreChart.shrink_one hsec (hρd z (subset_closure (by simp [hz1]))) hz1
    · rw [hs _ t z hz hz1, hsec, FibreChart.shrink_section hsec]

end FramedLink

end Canon

end

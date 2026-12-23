import Canon.Other.Proofs.TQFT.Extended.Diffeomorphism
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inverses of signed maps and images of embeddings

A continuous right inverse of a signed map is signed. A smooth map on a
signed submanifold which is injective there, with injective differential on tangent vectors and
continuous inverse, has a signed submanifold as image. The normed spaces may be infinite
dimensional: only finite-dimensional tangent spaces are split off.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

/-- An inverse of a continuous map is continuous where its values lie locally in compact sets. -/
theorem continuousOn_of_leftInvOn_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Set X} {t : Set Y} {f : X → Y} {g : Y → X}
    (hf : ContinuousOn f s) (hfi : InjOn f s) (hgm : MapsTo g t s) (hfg : LeftInvOn f g t)
    (h : ∀ y ∈ t, ∃ K ⊆ s, IsCompact K ∧ ∀ᶠ z in 𝓝[t] y, g z ∈ K) : ContinuousOn g t := by
  intro y hy
  obtain ⟨K, hKs, hK, hev⟩ := h y hy
  refine hK.tendsto_nhds_of_unique_mapClusterPt hev fun x hx hc ↦ hfi (hKs hx) (hgm hy) ?_
  rw [hfg hy]
  have hne : NeBot (𝓝 x ⊓ map g (𝓝[t] y)) := hc
  have hle : 𝓝 x ⊓ map g (𝓝[t] y) ≤ 𝓝[s] x :=
    le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2
      (mem_map.2 (eventually_nhdsWithin_of_forall hgm))))
  have h1 : map f (𝓝 x ⊓ map g (𝓝[t] y)) ≤ 𝓝 (f x) :=
    (map_mono hle).trans (hf x (hKs hx))
  have h2 : map f (𝓝 x ⊓ map g (𝓝[t] y)) ≤ 𝓝 y := by
    refine (map_mono inf_le_right).trans ?_
    rw [map_map]
    exact (map_congr (eventually_nhdsWithin_of_forall fun z hz ↦ hfg hz)).le.trans
      (by simp [nhdsWithin_le_nhds])
  exact eq_of_nhds_neBot ((hne.map f).mono (le_inf h1 h2))

/-- An injective linear map from a finite-dimensional space has a continuous left inverse. -/
theorem exists_leftInverse_of_injective {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →L[ℝ] V)
    (hL : Function.Injective L) : ∃ P : V →L[ℝ] E, ∀ x, P (L x) = x := by
  obtain ⟨π, hπ⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (LinearMap.range L.toLinearMap)
  refine ⟨((LinearEquiv.ofInjective L.toLinearMap
      hL).symm.toLinearMap.toContinuousLinearMap).comp π,
    fun x ↦ ?_⟩
  have h : π (L x) = LinearEquiv.ofInjective L.toLinearMap hL x :=
    hπ ⟨L x, LinearMap.mem_range_self _ x⟩
  simp [h]

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {d : ℕ} {S : Set V} {f : V → V'} {g : V' → V}

namespace SubmanifoldChart

variable (c : SubmanifoldChart d S)

theorem contDiffOn_comp_param (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (f ∘ c.param) c.domain :=
  hf.comp c.contDiffOn_param fun x hx ↦ (c.param_mem x hx).1

/-- The differential of a map read in a chart is its differential within the set after that of
the parametrisation. -/
theorem fderiv_comp_param (hf : ContDiffOn ℝ ∞ f S) {x : Fin d → ℝ} (hx : x ∈ c.domain)
    (a : Fin d → ℝ) :
    fderiv ℝ (f ∘ c.param) x a = fderivWithin ℝ f S (c.param x) (fderiv ℝ c.param x a) := by
  have h := ((hf.differentiableOn (by simp) _ (c.param_mem x hx).1).hasFDerivWithinAt.comp x
    (c.differentiableAt_param hx).hasFDerivAt.hasFDerivWithinAt
    (fun y hy ↦ (c.param_mem y hy).1 : MapsTo c.param c.domain S)).hasFDerivAt
      (c.isOpen_domain.mem_nhds hx)
  rw [h.fderiv]
  rfl

end SubmanifoldChart

namespace SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {M : SignedSubmanifold ε d V} {N : SignedSubmanifold ε d V'}

/-- The differential of a signed map is injective on tangent vectors. -/
theorem IsSignedMap.eq_zero_of_fderivWithin_eq_zero (hf : IsSignedMap f M N) {p : V}
    (hp : p ∈ M.carrier) {w : V} (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier p))
    (h : fderivWithin ℝ f M.carrier p w = 0) : w = 0 := by
  obtain ⟨c, hc⟩ := M.isSubmanifold p hp
  have he : ∑ j, (fderiv ℝ c.coord p w) j • c.frame p j = w := by
    conv_rhs => rw [← c.fderiv_param_coord ⟨hp, hc⟩ hw, pi_eq_sum_univ' (fderiv ℝ c.coord p w)]
    simp [SubmanifoldChart.frame]
  obtain ⟨a, ha, -⟩ := M.existsUnique_hasSign (c.isTangentFrame_frame ⟨hp, hc⟩)
  have hli := (N.isTangentFrame (hf.2.2 _ _ _ ha)).2.1
  rw [← he] at h
  simp only [map_sum, map_smul] at h
  have h0 := Fintype.linearIndependent_iff.1 hli _ h
  rw [← he]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, zero_smul]

/-- A continuous right inverse of a signed map, defined on its target, is a signed map. -/
theorem IsSignedMap.isSignedMap_inv (hf : IsSignedMap f M N) (hgm : MapsTo g N.carrier M.carrier)
    (hfg : LeftInvOn f g N.carrier)
    (hgc : ContinuousOn g N.carrier) : IsSignedMap g N M := by
  have hsmooth : ContDiffOn ℝ ∞ g N.carrier := by
    intro q hq
    have hp : g q ∈ M.carrier := hgm hq
    obtain ⟨c, hc⟩ := M.isSubmanifold _ hp
    obtain ⟨c', hc'⟩ := N.isSubmanifold q hq
    set x₀ := c.coord (g q) with hx₀
    have hx₀d : x₀ ∈ c.domain := c.coord_mem _ hc
    have hpx : c.param x₀ = g q := c.param_coord _ ⟨hp, hc⟩
    have hfp : ContDiffOn ℝ ∞ (f ∘ c.param) c.domain := c.contDiffOn_comp_param hf.2.1
    set W := c.domain ∩ (f ∘ c.param) ⁻¹' c'.source
    have hW : IsOpen W := hfp.continuousOn.isOpen_inter_preimage c.isOpen_domain c'.isOpen_source
    have hxW : x₀ ∈ W := ⟨hx₀d, by simpa [Function.comp, hpx, hfg hq] using hc'⟩
    have hh : ContDiffAt ℝ ∞ (c'.coord ∘ (f ∘ c.param)) x₀ :=
      ((c'.contDiffOn_coord.comp (hfp.mono inter_subset_left) fun x hx ↦ hx.2) x₀ hxW).contDiffAt
        (hW.mem_nhds hxW)
    have hinj : Function.Injective (fderiv ℝ (c'.coord ∘ (f ∘ c.param)) x₀) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
      have hd1 : DifferentiableAt ℝ (f ∘ c.param) x₀ :=
        ((hfp x₀ hx₀d).contDiffAt (c.isOpen_domain.mem_nhds hx₀d)).differentiableAt (by simp)
      have hq' : (f ∘ c.param) x₀ = q := by simp [Function.comp, hpx, hfg hq]
      rw [fderiv_comp _ (hq'.symm ▸ c'.differentiableAt_coord hc') hd1, hq',
        ContinuousLinearMap.comp_apply, c.fderiv_comp_param hf.2.1 hx₀d, hpx] at ha
      set v := fderiv ℝ c.param x₀ a with hv
      have hvspan : v ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier (g q)) :=
        c.fderiv_param_mem_span ⟨hp, hc⟩ a
      have hspan : fderivWithin ℝ f M.carrier (g q) v ∈
          Submodule.span ℝ (tangentConeAt ℝ N.carrier q) := by
        have := HasFDerivWithinAt.mapsTo_span_tangentConeAt
          (hf.differentiableWithinAt hp).hasFDerivWithinAt hf.1 hvspan
        rwa [hfg hq] at this
      have h0 : fderivWithin ℝ f M.carrier (g q) v = 0 := by
        rw [← c'.fderiv_param_coord ⟨hq, hc'⟩ hspan, ha, map_zero]
      have hv0 := hf.eq_zero_of_fderivWithin_eq_zero hp hvspan h0
      have := c.fderiv_coord_param hx₀d a
      rw [← hv, hv0, map_zero] at this
      exact this.symm
    set e := (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (c'.coord ∘ (f ∘ c.param)) x₀).toLinearMap hinj).toContinuousLinearEquiv
    have he : HasFDerivAt (c'.coord ∘ (f ∘ c.param)) (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x₀ :=
      (hh.differentiableAt (by simp)).hasFDerivAt
    set ℓ := hh.localInverse he (by simp) with hℓ
    have hℓ' : ContDiffAt ℝ ∞ ℓ (c'.coord q) := by
      simpa [Function.comp, hpx, hfg hq] using hh.to_localInverse he (by simp)
    have hℓq : ℓ (c'.coord q) = x₀ := by
      simpa [Function.comp, hpx, hfg hq] using hh.localInverse_apply_image he (by simp)
    have hev : g =ᶠ[𝓝[N.carrier] q] c.param ∘ ℓ ∘ c'.coord := by
      have hg1 : ∀ᶠ y in 𝓝[N.carrier] q, g y ∈ c.source :=
        (hgc q hq).eventually (c.isOpen_source.mem_nhds hc)
      have hx : Tendsto (fun y ↦ c.coord (g y)) (𝓝[N.carrier] q) (𝓝 x₀) :=
        ((c.differentiableAt_coord hc).continuousAt.tendsto).comp (hgc q hq)
      filter_upwards [hg1, hx.eventually
          (hh.hasStrictFDerivAt' he (by simp)).eventually_left_inverse,
        self_mem_nhdsWithin] with y hy hy' hyN
      simp only [Function.comp] at hy' ⊢
      rw [c.param_coord _ ⟨hgm hyN, hy⟩, hfg hyN] at hy'
      rw [show ℓ (c'.coord y) = c.coord (g y) from hy', c.param_coord _ ⟨hgm hyN, hy⟩]
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev
      (by simp [hℓq, hpx])
    have hparam : ContDiffAt ℝ ∞ c.param (ℓ (c'.coord q)) := by
      rw [hℓq]
      exact (c.contDiffOn_param x₀ hx₀d).contDiffAt (c.isOpen_domain.mem_nhds hx₀d)
    exact (hparam.comp q (hℓ'.comp q ((c'.contDiffOn_coord q hc').contDiffAt
      (c'.isOpen_source.mem_nhds hc')))).contDiffWithinAt
  refine ⟨hgm, hsmooth, fun q w a h ↦ ?_⟩
  have hq := (N.isTangentFrame h).1
  have hw := (N.isTangentFrame h).2.2
  have hgd : DifferentiableWithinAt ℝ g N.carrier q :=
    (hsmooth q hq).differentiableWithinAt (by simp)
  have hback : fderivWithin ℝ f M.carrier (g q) ∘ (fderivWithin ℝ g N.carrier q ∘ w) = w := by
    funext i
    refine (fderivWithin_comp_apply (hf.differentiableWithinAt (hgm hq)) hgd hgm
        (hw i)).symm.trans ?_
    exact fderivWithin_apply_of_eventuallyEq_id
      (eventually_nhdsWithin_of_forall fun y hy ↦ hfg hy) (hfg hq) (hw i)
  have hframe : IsTangentFrame M.carrier (g q) (fderivWithin ℝ g N.carrier q ∘ w) := by
    refine ⟨hgm hq, LinearIndependent.of_comp
      (fderivWithin ℝ f M.carrier (g q)).toLinearMap ?_, fun i ↦ ?_⟩
    · have := (N.isTangentFrame h).2.1
      rwa [← hback] at this
    · exact HasFDerivWithinAt.mapsTo_span_tangentConeAt hgd.hasFDerivWithinAt hgm (hw i)
  obtain ⟨b, hb, -⟩ := M.existsUnique_hasSign hframe
  have hb' := hf.2.2 _ _ _ hb
  rw [hback, hfg hq] at hb'
  rwa [hasSign_unique h hb']

/-- A chart of the image of a smooth map which is injective on tangent vectors, near a point at
which the inverse is continuous. -/
theorem exists_chart_image (hf : ContDiffOn ℝ ∞ f M.carrier)
    (hd : ∀ p ∈ M.carrier, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier p),
      fderivWithin ℝ f M.carrier p w = 0 → w = 0)
    (hgf : LeftInvOn g f M.carrier) (hgc : ContinuousOn g (f '' M.carrier))
    (c : SubmanifoldChart d M.carrier) {p : V} (hp : p ∈ M.carrier) (hc : p ∈ c.source) :
    ∃ c' : SubmanifoldChart d (f '' M.carrier), f p ∈ c'.source ∧ c'.param = f ∘ c.param ∧
      c'.domain ⊆ c.domain := by
  set x₀ := c.coord p
  have hx₀d : x₀ ∈ c.domain := c.coord_mem _ hc
  have hpx : c.param x₀ = p := c.param_coord _ ⟨hp, hc⟩
  set F := f ∘ c.param
  have hF : ContDiffOn ℝ ∞ F c.domain := c.contDiffOn_comp_param hf
  have hFat : ContDiffAt ℝ ∞ F x₀ := (hF x₀ hx₀d).contDiffAt (c.isOpen_domain.mem_nhds hx₀d)
  have hinj : Function.Injective (fderiv ℝ F x₀) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    rw [c.fderiv_comp_param hf hx₀d, hpx] at ha
    have hv0 := hd p hp _ (c.fderiv_param_mem_span ⟨hp, hc⟩ a) ha
    have := c.fderiv_coord_param hx₀d a
    rw [hv0, map_zero] at this
    exact this.symm
  obtain ⟨P, hP⟩ := exists_leftInverse_of_injective _ hinj
  have hG : ContDiffAt ℝ ∞ (P ∘ F) x₀ := P.contDiff.contDiffAt.comp x₀ hFat
  have hGd : HasFDerivAt (P ∘ F) (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
      (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x₀ := by
    refine (P.hasFDerivAt.comp x₀ (hFat.differentiableAt (by simp)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun a ↦ ?_)
    simp [hP]
  set e := hG.toOpenPartialHomeomorph (P ∘ F) hGd (by simp)
  have hex : x₀ ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hGd (by simp)
  -- restrict to an open set of parameters on which the local inverse is smooth
  have hPF : ContDiffOn ℝ ∞ (P ∘ F) c.domain := P.contDiff.comp_contDiffOn hF
  set D := e.source ∩ (c.domain ∩ fderiv ℝ (P ∘ F) ⁻¹' range
    ((↑) : ((Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
  have hD : IsOpen D := e.open_source.inter
    ((hPF.continuousOn_fderiv_of_isOpen c.isOpen_domain (by simp)).isOpen_inter_preimage
      c.isOpen_domain ContinuousLinearEquiv.isOpen)
  have hDx : x₀ ∈ D := ⟨hex, hx₀d, _, hGd.fderiv.symm⟩
  set U'' := e.target ∩ e.symm ⁻¹' D
  have hU'' : IsOpen U'' := e.symm.isOpen_inter_preimage hD
  have hsmooth : ContDiffOn ℝ ∞ e.symm U'' := by
    rintro y ⟨hy, -, hyd, T, hT⟩
    have hat : ContDiffAt ℝ ∞ (P ∘ F) (e.symm y) :=
      (hPF _ hyd).contDiffAt (c.isOpen_domain.mem_nhds hyd)
    have hd' : HasFDerivAt (P ∘ F) (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (e.symm y) := by
      rw [hT]; exact (hat.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hd' hat).contDiffWithinAt
  -- an open set cutting the image down to the part parametrised by `D`
  obtain ⟨O, hO, hOg⟩ : ∃ O : Set V', IsOpen O ∧
      O ∩ f '' M.carrier = f '' M.carrier ∩ g ⁻¹' (c.source ∩ c.coord ⁻¹' D) := by
    obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.1 hgc _
      (c.contDiffOn_coord.continuousOn.isOpen_inter_preimage c.isOpen_source hD)
    exact ⟨O, hO, by rw [← hOe, inter_comm]⟩
  set src := O ∩ P ⁻¹' (U'' ∩ e.symm ⁻¹' (D ∩ F ⁻¹' O))
  have hFO : IsOpen (D ∩ F ⁻¹' O) :=
    (hF.mono fun x hx ↦ hx.2.1).continuousOn.isOpen_inter_preimage hD hO
  have hsrc : IsOpen src := by
    refine hO.inter (IsOpen.preimage P.continuous ?_)
    exact (e.continuousOn_symm.mono fun y hy ↦ hy.1).isOpen_inter_preimage hU'' hFO
  refine ⟨{
    domain := D ∩ F ⁻¹' O
    source := src
    param := F
    coord := e.symm ∘ P
    isOpen_domain := hFO
    isOpen_source := hsrc
    contDiffOn_param := hF.mono fun x hx ↦ hx.1.2.1
    contDiffOn_coord := hsmooth.comp P.contDiff.contDiffOn fun y hy ↦ hy.2.1
    param_mem := fun x hx ↦ by
      have hsymm : e.symm (P (F x)) = x := e.left_inv hx.1.1
      refine ⟨⟨c.param x, (c.param_mem x hx.1.2.1).1, rfl⟩, hx.2,
        ⟨e.map_source hx.1.1, ?_⟩, ?_⟩
      · show e.symm (P (F x)) ∈ D
        rw [hsymm]; exact hx.1
      · show e.symm (P (F x)) ∈ D ∩ F ⁻¹' O
        rw [hsymm]; exact hx
    coord_mem := fun y hy ↦ hy.2.2
    coord_param := fun x hx ↦ e.left_inv hx.1.1
    param_coord := ?_ }, ?_, rfl, fun x hx ↦ hx.1.2.1⟩
  · rintro y ⟨hy, hyO, hyP⟩
    have hg' : g y ∈ c.source ∩ c.coord ⁻¹' D := ((Set.ext_iff.1 hOg y).1 ⟨hyO, hy⟩).2
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hgf hz] at hg'
    have hFz : F (c.coord z) = f z := congrArg f (c.param_coord z ⟨hz, hg'.1⟩)
    have : e.symm (P (f z)) = c.coord z := by
      rw [← hFz]
      exact e.left_inv hg'.2.1
    show F (e.symm (P (f z))) = f z
    rw [this, hFz]
  · have hfO : f p ∈ O := ((Set.ext_iff.1 hOg (f p)).2
      ⟨mem_image_of_mem f hp, by rw [mem_preimage, hgf hp]; exact ⟨hc, hDx⟩⟩).1
    have hFx : F x₀ = f p := congrArg f hpx
    have hP' : e.symm (P (f p)) = x₀ := by rw [← hFx]; exact e.left_inv hex
    refine ⟨hfO, ⟨by rw [← hFx]; exact e.map_source hex, by rw [mem_preimage, hP']; exact hDx⟩, ?_⟩
    show e.symm (P (f p)) ∈ D ∩ F ⁻¹' O
    rw [hP']
    exact ⟨hDx, by rw [mem_preimage, hFx]; exact hfO⟩

/-- The image of a signed submanifold under a smooth map which is injective on it and on its
tangent vectors and has continuous inverse is a signed submanifold, and the map is a signed
diffeomorphism onto it. -/
theorem exists_image (hf : ContDiffOn ℝ ∞ f M.carrier)
    (hd : ∀ p ∈ M.carrier, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier p),
      fderivWithin ℝ f M.carrier p w = 0 → w = 0)
    (hgf : LeftInvOn g f M.carrier) (hgc : ContinuousOn g (f '' M.carrier)) :
    ∃ N : SignedSubmanifold ε d V', N.carrier = f '' M.carrier ∧ IsSignedMap f M N ∧
      IsSignedMap g N M := by
  set D : V → V →L[ℝ] V' := fun p ↦ fderivWithin ℝ f M.carrier p
  have hgm : MapsTo g (f '' M.carrier) M.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hgf hp]
  have hspan : ∀ {p v}, p ∈ M.carrier → v ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier p) →
      D p v ∈ Submodule.span ℝ (tangentConeAt ℝ (f '' M.carrier) (f p)) := fun hp hv ↦
    HasFDerivWithinAt.mapsTo_span_tangentConeAt
      ((hf.differentiableOn (by simp)) _ hp).hasFDerivWithinAt (mapsTo_image f _) hv
  have hinj : ∀ {p v w}, p ∈ M.carrier → v ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier p) →
      w ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier p) → D p v = D p w → v = w :=
    fun hp hv hw h ↦ sub_eq_zero.1 (hd _ hp _ (Submodule.sub_mem _ hv hw) (by
      rw [map_sub]; exact sub_eq_zero.2 h))
  -- in charts, frames of the image come from frames of the submanifold
  have hlift : ∀ {p : V}, p ∈ M.carrier → ∃ (c' : SubmanifoldChart d (f '' M.carrier))
      (c : SubmanifoldChart d M.carrier), f p ∈ c'.source ∧
      ∀ {q}, q ∈ f '' M.carrier ∩ c'.source → g q ∈ M.carrier ∩ c.source ∧
        c.coord (g q) = c'.coord q ∧ ∀ a, D (g q) (fderiv ℝ c.param (c'.coord q) a) =
          fderiv ℝ c'.param (c'.coord q) a := by
    intro p hp
    obtain ⟨c, hc⟩ := M.isSubmanifold p hp
    obtain ⟨c', hfc, hparam, hdom⟩ := exists_chart_image hf hd hgf hgc c hp hc
    refine ⟨c', c, hfc, fun {q} hq ↦ ?_⟩
    have hx := hdom (c'.coord_mem q hq.2)
    have hq' : f (c.param (c'.coord q)) = q := by
      have := c'.param_coord q hq
      rwa [hparam] at this
    have hgq : g q = c.param (c'.coord q) := by
      conv_lhs => rw [← hq']
      exact hgf (c.param_mem _ hx).1
    refine ⟨by rw [hgq]; exact c.param_mem _ hx, by rw [hgq, c.coord_param _ hx], fun a ↦ ?_⟩
    rw [hgq, hparam, c.fderiv_comp_param hf hx]
  let rel : V' → (Fin d → V') → ε → Prop := fun q w a ↦ IsTangentFrame (f '' M.carrier) q w ∧
    ∃ v, M.HasSign (g q) v a ∧ w = D (g q) ∘ v
  have hpre : ∀ {q : V'} {w : Fin d → V'}, IsTangentFrame (f '' M.carrier) q w → ∃ v,
      IsTangentFrame M.carrier (g q) v ∧ w = D (g q) ∘ v := by
    intro q w hw
    obtain ⟨p, hp, rfl⟩ := hw.1
    obtain ⟨c', c, hfc, hkey⟩ := hlift hp
    obtain ⟨hg, hcx, hDc⟩ := hkey ⟨hw.1, hfc⟩
    set v : Fin d → V := fun i ↦
      fderiv ℝ c.param (c'.coord (f p)) (fderiv ℝ c'.coord (f p) (w i))
    have hv : w = D (g (f p)) ∘ v := funext fun i ↦ by
      simp only [Function.comp, v, hDc]
      exact (c'.fderiv_param_coord ⟨hw.1, hfc⟩ (hw.2.2 i)).symm
    refine ⟨v, ⟨hg.1, LinearIndependent.of_comp (D (g (f p))).toLinearMap ?_, fun i ↦ ?_⟩, hv⟩
    · have := hw.2.1
      rwa [hv] at this
    · have := c.fderiv_param_mem_span hg (fderiv ℝ c'.coord (f p) (w i))
      rwa [hcx] at this
  have hsigned : ∀ (N : SignedSubmanifold ε d V'), N.carrier = f '' M.carrier →
      (∀ q w a, N.HasSign q w a ↔ rel q w a) → IsSignedMap f M N := by
    intro N hN hrel
    refine ⟨hN ▸ mapsTo_image f _, hf, fun p v a h ↦ (hrel _ _ _).2 ?_⟩
    have hp := (M.isTangentFrame h).1
    refine ⟨⟨mem_image_of_mem f hp, ?_, fun i ↦ hspan hp ((M.isTangentFrame h).2.2 i)⟩, v,
      by rwa [hgf hp], by rw [hgf hp]⟩
    refine Fintype.linearIndependent_iff.2 fun k hk ↦ ?_
    refine Fintype.linearIndependent_iff.1 (M.isTangentFrame h).2.1 k
      (hd p hp _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ ((M.isTangentFrame h).2.2 j)) ?_)
    simpa [map_sum, map_smul] using hk
  refine ⟨{
    carrier := f '' M.carrier
    HasSign := rel
    isSubmanifold := ?_
    isTangentFrame := fun h ↦ h.1
    existsUnique_hasSign := ?_
    hasSign_of_det_pos := ?_
    hasSign_of_det_neg := ?_
    eventually_hasSign := ?_ }, rfl, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c', -, hc', -⟩ := hlift hp
    exact ⟨c', hc'⟩
  · intro q w hw
    obtain ⟨v, hv, hwv⟩ := hpre hw
    obtain ⟨a, ha, hu⟩ := M.existsUnique_hasSign hv
    refine ⟨a, ⟨hw, v, ha, hwv⟩, ?_⟩
    rintro b ⟨-, v', hb, hwv'⟩
    have : v' = v := funext fun i ↦ hinj hv.1 ((M.isTangentFrame hb).2.2 i) (hv.2.2 i)
      (congrFun (hwv'.symm.trans hwv) i)
    exact hu b (this ▸ hb)
  · rintro q w a A ⟨hw, v, hv, rfl⟩ hA
    exact ⟨⟨hw.1, linearIndependent_frameComb hw.2.1 hA.ne',
      fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw.2.2 j)⟩, _,
      M.hasSign_of_det_pos hv hA, (map_frameComb (D (g q)).toLinearMap A v).symm⟩
  · rintro q w a A ⟨hw, v, hv, rfl⟩ hA
    exact ⟨⟨hw.1, linearIndependent_frameComb hw.2.1 hA.ne,
      fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw.2.2 j)⟩, _,
      M.hasSign_of_det_neg hv hA, (map_frameComb (D (g q)).toLinearMap A v).symm⟩
  · rintro q w a ⟨hw, v, hv, hwv⟩
    obtain ⟨p, hp, rfl⟩ := hw.1
    obtain ⟨c', c, hfc, hkey⟩ := hlift hp
    let Ψ : V' × (Fin d → V') → V × (Fin d → V) := fun y ↦ (c.param (c'.coord y.1),
      fun i ↦ fderiv ℝ c.param (c'.coord y.1) (fderiv ℝ c'.coord y.1 (y.2 i)))
    have hΨv : ∀ {y : V'} {u : Fin d → V'}, IsTangentFrame (f '' M.carrier) y u → y ∈ c'.source →
        Ψ (y, u) = (g y, (Ψ (y, u)).2) ∧ IsTangentFrame M.carrier (g y) (Ψ (y, u)).2 ∧
          u = D (g y) ∘ (Ψ (y, u)).2 := by
      intro y u hu hy
      obtain ⟨hg, hcy, hDc⟩ := hkey ⟨hu.1, hy⟩
      have hu' : u = D (g y) ∘ (Ψ (y, u)).2 := funext fun i ↦ by
        simp only [Function.comp, Ψ, hDc]
        exact (c'.fderiv_param_coord ⟨hu.1, hy⟩ (hu.2.2 i)).symm
      refine ⟨Prod.ext ?_ rfl, ⟨hg.1, LinearIndependent.of_comp (D (g y)).toLinearMap ?_,
        fun i ↦ ?_⟩, hu'⟩
      · show c.param (c'.coord y) = g y
        rw [← hcy, c.param_coord _ hg]
      · have := hu.2.1
        rwa [hu'] at this
      · have := c.fderiv_param_mem_span hg (fderiv ℝ c'.coord y (u i))
        rwa [hcy] at this
    obtain ⟨h1, h2, h3⟩ := hΨv hw hfc
    have hv2 : (Ψ (f p, w)).2 = v := funext fun i ↦ hinj (M.isTangentFrame hv).1 (h2.2.2 i)
      ((M.isTangentFrame hv).2.2 i) (congrFun (h3.symm.trans hwv) i)
    have hΨc : ContinuousAt Ψ (f p, w) := by
      refine ContinuousOn.continuousAt (s := c'.source ×ˢ univ) ?_
        ((c'.isOpen_source.prod isOpen_univ).mem_nhds ⟨hfc, trivial⟩)
      have hx : ContinuousOn (fun y : V' × (Fin d → V') ↦ c'.coord y.1) (c'.source ×ˢ univ) :=
        c'.contDiffOn_coord.continuousOn.comp continuousOn_fst fun _ hy ↦ hy.1
      have hmaps : MapsTo (fun y : V' × (Fin d → V') ↦ c'.coord y.1) (c'.source ×ˢ univ)
          c.domain := by
        intro y hy
        obtain ⟨hg, hcy, -⟩ := hkey (q := c'.param (c'.coord y.1))
          (c'.param_mem _ (c'.coord_mem _ hy.1))
        rw [c'.coord_param _ (c'.coord_mem _ hy.1)] at hcy
        show c'.coord y.1 ∈ c.domain
        rw [← hcy]
        exact c.coord_mem _ hg.2
      refine (c.contDiffOn_param.continuousOn.comp hx hmaps).prodMk (continuousOn_pi.2 fun i ↦ ?_)
      exact ((c.contDiffOn_param.continuousOn_fderiv_of_isOpen c.isOpen_domain (by simp)).comp hx
        hmaps).clm_apply (((c'.contDiffOn_coord.continuousOn_fderiv_of_isOpen c'.isOpen_source
          (by simp)).comp continuousOn_fst fun _ hy ↦ hy.1).clm_apply
            ((continuous_apply i).comp continuous_snd).continuousOn)
    have hev := eventually_nhdsWithin_iff.1 (M.eventually_hasSign hv)
    rw [show (g (f p), v) = Ψ (f p, w) by rw [h1, hv2]] at hev
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hΨc.eventually hev,
      continuous_fst.continuousAt.eventually (c'.isOpen_source.mem_nhds hfc)] with ⟨y, u⟩ hy hys hyu
    obtain ⟨h1', h2', h3'⟩ := hΨv hyu hys
    rw [h1'] at hy
    exact ⟨hyu, _, hy h2', h3'⟩
  · exact hsigned _ rfl fun _ _ _ ↦ Iff.rfl
  · exact (hsigned _ rfl fun _ _ _ ↦ Iff.rfl).isSignedMap_inv hgm
      (by rintro _ ⟨p, hp, rfl⟩; rw [hgf hp]) hgc

end SignedSubmanifold

end Canon

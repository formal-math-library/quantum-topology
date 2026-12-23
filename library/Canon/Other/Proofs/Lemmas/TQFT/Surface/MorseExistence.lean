import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Ends

/-!
# Adapted Morse functions on bordisms

Every bordism has an adapted Morse function which is the collar coordinate near the incoming end
and one minus it near the outgoing end.

## Main results

* `contMDiff_extend_zero`: a function with compact support in the source of an open smooth
  embedding extends by zero to a smooth function;
* `Bordism.exists_isAdaptedMorseFunction_eq_collar`: existence of adapted Morse functions.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- Through an open embedding which is a local diffeomorphism, a smooth function vanishing
outside a compact set extends by zero to a smooth function. -/
theorem contMDiff_extend_zero {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {A M : Type*} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace M] [ChartedSpace H' M]
    [T2Space M] {c : A → M} (hc : Topology.IsOpenEmbedding c) (hcd : IsLocalDiffeomorph I J ∞ c)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : A → G} (hh : ContMDiff I 𝓘(ℝ, G) ∞ h) {K : Set A} (hK : IsCompact K)
    (hsupp : ∀ a ∉ K, h a = 0) : ContMDiff J 𝓘(ℝ, G) ∞ (Function.extend c h (fun _ ↦ (0 : G))) := by
  intro y
  by_cases hy : y ∈ range c
  · obtain ⟨a, rfl⟩ := hy
    have hs : (hcd a).localInverse.source ∈ 𝓝 (c a) :=
      (hcd a).localInverse_open_source.mem_nhds (hcd a).localInverse_mem_source
    have hd : ContMDiffAt J 𝓘(ℝ, G) ∞ (h ∘ (hcd a).localInverse) (c a) :=
      hh.contMDiffAt.comp (c a) ((hcd a).contmdiffOn_localInverse.contMDiffAt hs)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hs] with z hz
    conv_lhs => rw [← (hcd a).localInverse_right_inv hz]
    exact hc.injective.extend_apply h _ _
  · refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(hK.image hc.continuous).isClosed.isOpen_compl.mem_nhds
      fun h ↦ hy (image_subset_range c K h)] with z hz
    by_cases hz' : z ∈ range c
    · obtain ⟨a, rfl⟩ := hz'
      rw [hc.injective.extend_apply]
      exact hsupp a fun ha ↦ hz (mem_image_of_mem c ha)
    · exact Function.extend_apply' h _ z fun ⟨a, ha⟩ ↦ hz' ⟨a, ha⟩

namespace Bordism

open Canon.Manifold

variable {d : ℕ}

/-- A cutoff of the collar coordinate: it is `1` up to `1/4` and `0` from `1/2` on. -/
def endCutoff (t : ℝ) : ℝ := 1 - Real.smoothTransition (4 * t - 1)

theorem endCutoff_eq_one {t : ℝ} (h : t ≤ 1 / 4) : endCutoff t = 1 := by
  rw [endCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem endCutoff_eq_zero {t : ℝ} (h : 1 / 2 ≤ t) : endCutoff t = 0 := by
  rw [endCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem endCutoff_mem_Icc (t : ℝ) : endCutoff t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The collar coordinate less one half, cut off. -/
def endFunction {Z : ClosedOrientedManifold d} (p : Z.Collar) : ℝ :=
  endCutoff (halfLineCoord p.2) * (halfLineCoord p.2 - 1 / 2)

variable {Z : ClosedOrientedManifold d}

theorem contMDiff_endFunction :
    ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ (endFunction (Z := Z)) :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
      (contDiff_id.sub contDiff_const)).contMDiff.comp
        (contMDiff_halfLineCoord.comp contMDiff_snd)

theorem endFunction_eq_of_le {p : Z.Collar} (h : halfLineCoord p.2 ≤ 1 / 4) :
    endFunction p = halfLineCoord p.2 - 1 / 2 := by
  rw [endFunction, endCutoff_eq_one h, one_mul]

theorem endFunction_mem (p : Z.Collar) :
    endFunction p ∈ Icc (-(1 / 2) : ℝ) 0 ∧
      (0 < halfLineCoord p.2 → -(1 / 2) < endFunction p) := by
  obtain ⟨h0, h1⟩ := endCutoff_mem_Icc (halfLineCoord p.2)
  have ht := halfLineCoord_nonneg p.2
  unfold endFunction
  by_cases h : 1 / 2 ≤ halfLineCoord p.2
  · simp [endCutoff_eq_zero h]
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hp ↦ ?_⟩
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith
    · rw [h1, one_mul]; linarith

/-- The part of a collar below the height `1/2` is compact. -/
theorem isCompact_collar_le_half :
    IsCompact ((univ : Set Z.carrier) ×ˢ {s | halfLineCoord s ≤ 1 / 2}) := by
  refine isCompact_univ.prod ?_
  have : {s | halfLineCoord s ≤ 1 / 2} = halfLineMk '' Icc 0 (1 / 2 : ℝ) := by
    refine Subset.antisymm (fun s hs ↦ ⟨halfLineCoord s, ⟨halfLineCoord_nonneg s, hs⟩, by simp⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    show halfLineCoord (halfLineMk t) ≤ 1 / 2
    simpa [ht.1] using ht.2
  rw [this]
  exact isCompact_Icc.image continuous_halfLineMk

theorem endFunction_eq_zero {p : Z.Collar}
    (h : p ∉ (univ : Set Z.carrier) ×ˢ {s | halfLineCoord s ≤ 1 / 2}) : endFunction p = 0 := by
  have h' : 1 / 2 ≤ halfLineCoord p.2 := (not_le.1 fun h' ↦ h ⟨mem_univ _, h'⟩).le
  rw [endFunction, endCutoff_eq_zero h', zero_mul]

variable {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The collar coordinate near the incoming end and one minus it near the outgoing end, joined
by one half. -/
def endsFunction : W.carrier → ℝ := fun z ↦
  1 / 2 + Function.extend W.inCollar endFunction (fun _ ↦ (0 : ℝ)) z -
    Function.extend W.outCollar endFunction (fun _ ↦ (0 : ℝ)) z

theorem contMDiff_endsFunction : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ W.endsFunction := by
  have hout := (contDiff_neg (𝕜 := ℝ) (F := ℝ) (n := ∞)).contMDiff.comp
    (contMDiff_extend_zero W.isOpenEmbedding_outCollar W.isLocalDiffeomorph_outCollar
      contMDiff_endFunction isCompact_collar_le_half fun _ ↦ endFunction_eq_zero)
  refine (((contMDiff_const (c := (1 / 2 : ℝ))).add
    (contMDiff_extend_zero W.isOpenEmbedding_inCollar W.isLocalDiffeomorph_inCollar
      contMDiff_endFunction isCompact_collar_le_half fun _ ↦ endFunction_eq_zero)).add hout).congr
    fun z ↦ ?_
  exact sub_eq_add_neg _ _

theorem endsFunction_inCollar (p : X.Collar) :
    W.endsFunction (W.inCollar p) = 1 / 2 + endFunction p := by
  rw [endsFunction, W.isOpenEmbedding_inCollar.injective.extend_apply,
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦
      disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨q, hq⟩]
  simp

theorem endsFunction_outCollar (p : Y.Collar) :
    W.endsFunction (W.outCollar p) = 1 / 2 - endFunction p := by
  rw [endsFunction, W.isOpenEmbedding_outCollar.injective.extend_apply,
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦
      disjoint_left.1 W.disjoint_collars ⟨q, hq⟩ ⟨p, rfl⟩]
  simp

/-- A function which near a point of a collar is the collar coordinate, up to sign and a
constant, has no critical point there. -/
theorem not_isCriticalPoint_of_eq_coord {f : W.carrier → ℝ} {c : Z.Collar → W.carrier}
    (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c) {s : ℝ} (hs : s ≠ 0) {a : ℝ}
    {p : Z.Collar} (h : (fun q ↦ f (c q)) =ᶠ[𝓝 p] fun q ↦ a + s * halfLineCoord q.2) :
    ¬ IsCriticalPoint (collarModel d) f (c p) := fun hcrit ↦ by
  have hd := mfderiv_comp p hcrit.1 ((hc p).mdifferentiableAt (by simp))
  rw [hcrit.2, ContinuousLinearMap.zero_comp] at hd
  have hd' : mfderiv (collarModel d) 𝓘(ℝ, ℝ)
      (fun q : Z.Collar ↦ a + s * halfLineCoord q.2) p = 0 := by
    rw [← h.mfderiv_eq]
    exact hd
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hL : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun x : EuclideanHalfSpace 1 ↦ a + s * halfLineCoord x)
      p.2 ((s • L).comp (ContinuousLinearMap.id ℝ _)) :=
    (((L.hasFDerivAt.const_mul s).const_add a).hasMFDerivAt).comp p.2 (𝓡∂ 1).hasMFDerivAt
  have hm : mfderiv (collarModel d) 𝓘(ℝ, ℝ) (fun q : Z.Collar ↦ a + s * halfLineCoord q.2) p = _ :=
    (hL.comp p (hasMFDerivAt_snd p)).mfderiv
  have := DFunLike.congr_fun (hm.symm.trans hd')
      ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single 0 (1 : ℝ))
  refine hs ?_
  have h1 : s * L (EuclideanSpace.single 0 (1 : ℝ)) = 0 := this
  simpa [L] using h1

/-- Near the incoming end the joined function is the collar coordinate. -/
theorem endsFunction_eq_inCollar {p : X.Collar} (hp : halfLineCoord p.2 < 1 / 4) :
    (fun q ↦ W.endsFunction (W.inCollar q)) =ᶠ[𝓝 p] fun q ↦ halfLineCoord q.2 := by
  filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd)).mem_nhds hp]
    with q hq
  rw [W.endsFunction_inCollar, endFunction_eq_of_le (le_of_lt hq)]
  ring

/-- Near the outgoing end the joined function is one minus the collar coordinate. -/
theorem endsFunction_eq_outCollar {p : Y.Collar} (hp : halfLineCoord p.2 < 1 / 4) :
    (fun q ↦ W.endsFunction (W.outCollar q)) =ᶠ[𝓝 p] fun q ↦ 1 - halfLineCoord q.2 := by
  filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd)).mem_nhds hp]
    with q hq
  rw [W.endsFunction_outCollar, endFunction_eq_of_le (le_of_lt hq)]
  ring

/-- Every bordism has an adapted Morse function which near the incoming end is the collar
coordinate and near the outgoing end one minus it. -/
theorem exists_isAdaptedMorseFunction_eq_collar :
    ∃ f : W.carrier → ℝ, IsAdaptedMorseFunction (collarModel d) f W.inBoundary W.outBoundary ∧
      (∀ x, (fun p ↦ f (W.inCollar p)) =ᶠ[𝓝 (x, 0)] fun p ↦ halfLineCoord p.2) ∧
      ∀ y, (fun p ↦ f (W.outCollar p)) =ᶠ[𝓝 (y, 0)] fun p ↦ 1 - halfLineCoord p.2 := by
  have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < 1 / 4 := by simp
  have hin (x : X.carrier) : W.inCollar (x, 0) ∈ (collarModel d).boundary W.carrier :=
    W.boundary_eq_union ▸ Or.inl ⟨x, rfl⟩
  have hout (y : Y.carrier) : W.outCollar (y, 0) ∈ (collarModel d).boundary W.carrier :=
    W.boundary_eq_union ▸ Or.inr ⟨y, rfl⟩
  obtain ⟨f, hf, hfg⟩ : ∃ f : W.carrier → ℝ,
      IsAdaptedMorseFunction (collarModel d) f W.inBoundary W.outBoundary ∧
        ∀ z ∈ (collarModel d).boundary W.carrier, f =ᶠ[𝓝 z] W.endsFunction := by
    refine exists_isAdaptedMorseFunction_eq_near_boundary
      W.contMDiff_endsFunction W.boundary_eq_union ?_ ?_ ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ((W.endsFunction_eq_inCollar (p := (x, 0)) h0).eq_of_nhds).trans halfLineCoord_zero
    · rintro _ ⟨y, rfl⟩
      exact ((W.endsFunction_eq_outCollar (p := (y, 0)) h0).eq_of_nhds).trans (by simp)
    · intro z hz
      rw [W.boundary_eq_union] at hz
      have hopen : IsOpen {p : X.Collar | halfLineCoord p.2 < 1 / 4} :=
        isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd)
      have hopen' : IsOpen {p : Y.Collar | halfLineCoord p.2 < 1 / 4} :=
        isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd)
      rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · filter_upwards [(W.isOpenEmbedding_inCollar.isOpenMap _ hopen).mem_nhds
          (mem_image_of_mem _ (show ((x, 0) : X.Collar) ∈ _ from h0))]
        rintro _ ⟨p, hp, rfl⟩
        refine W.not_isCriticalPoint_of_eq_coord W.isLocalDiffeomorph_inCollar one_ne_zero
          (a := 0) ((W.endsFunction_eq_inCollar hp).trans (.of_forall fun q ↦ ?_))
        simp
      · filter_upwards [(W.isOpenEmbedding_outCollar.isOpenMap _ hopen').mem_nhds
          (mem_image_of_mem _ (show ((y, 0) : Y.Collar) ∈ _ from h0))]
        rintro _ ⟨p, hp, rfl⟩
        refine W.not_isCriticalPoint_of_eq_coord W.isLocalDiffeomorph_outCollar
          (neg_ne_zero.2 one_ne_zero) (a := 1)
          ((W.endsFunction_eq_outCollar hp).trans (.of_forall fun q ↦ ?_))
        ring
    · intro z hz
      have hzb : z ∉ (collarModel d).boundary W.carrier := fun h ↦
        ((collarModel d).disjoint_interior_boundary).le_bot ⟨hz, h⟩
      have hpos {Z : ClosedOrientedManifold d} {c : Z.Collar → W.carrier}
          (hcb : ∀ x, c (x, 0) ∈ (collarModel d).boundary W.carrier) {p : Z.Collar}
          (hp : c p = z) : 0 < halfLineCoord p.2 := by
        refine (halfLineCoord_nonneg _).lt_of_ne fun h ↦ hzb ?_
        rw [← hp, show p = (p.1, 0) from Prod.ext rfl (halfLineCoord_eq_zero.1 h.symm)]
        exact hcb _
      by_cases h : z ∈ range W.inCollar
      · obtain ⟨p, rfl⟩ := h
        obtain ⟨⟨-, h2⟩, h3⟩ := endFunction_mem p
        rw [W.endsFunction_inCollar]
        constructor <;> linarith [h3 (hpos hin rfl)]
      · by_cases h' : z ∈ range W.outCollar
        · obtain ⟨p, rfl⟩ := h'
          obtain ⟨⟨-, h2⟩, h3⟩ := endFunction_mem p
          rw [W.endsFunction_outCollar]
          constructor <;> linarith [h3 (hpos hout rfl)]
        · rw [endsFunction, Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ h ⟨q, hq⟩,
            Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ h' ⟨q, hq⟩]
          norm_num
  refine ⟨f, hf, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact ((hfg _ (hin x)).comp_tendsto W.isOpenEmbedding_inCollar.continuous.continuousAt).trans
      (W.endsFunction_eq_inCollar (p := (x, 0)) h0)
  · exact ((hfg _ (hout y)).comp_tendsto
      W.isOpenEmbedding_outCollar.continuous.continuousAt).trans
        (W.endsFunction_eq_outCollar (p := (y, 0)) h0)

end Bordism

end Canon

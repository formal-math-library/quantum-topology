import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Covering maps from sections of uniform size

A separated local homeomorphism with a section over a fixed neighbourhood of every point of the
base through each point above it is a covering map. In a metric base it is enough that the images
of injective neighbourhoods contain balls of one radius.

## Main results

* `IsLocalHomeomorph.isCoveringMap_of_sections`
* `IsLocalHomeomorph.isCoveringMap_of_ball_subset_image`
* `IsCoveringMap.bijective_of_simplyConnected`
-/

open Set Topology

variable {X Z : Type*} [TopologicalSpace X]

namespace IsLocalHomeomorph

/-- A separated local homeomorphism is a covering map if every point of the base has an open
preconnected neighbourhood with a continuous section through each point above it. -/
theorem isCoveringMap_of_sections [TopologicalSpace Z] {f : X → Z} (hf : IsLocalHomeomorph f)
    (hsep : IsSeparatedMap f)
    (h : ∀ z, ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ IsPreconnected V ∧
      ∀ x, f x ∈ V → ∃ s : Z → X, ContinuousOn s V ∧ (∀ v ∈ V, f (s v) = v) ∧ s (f x) = x) :
    IsCoveringMap f := by
  intro z
  obtain ⟨V, hV, hzV, hconn, hsec⟩ := h z
  have : DiscreteTopology (f ⁻¹' {z}) :=
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun e _ => by
      obtain ⟨φ, hφ, rfl⟩ := hf e
      exact ⟨φ, hφ, rfl⟩).1
  rcases isEmpty_or_nonempty (f ⁻¹' {z}) with he | hne
  · refine .of_preimage_eq_empty _ (hV.mem_nhds hzV) (eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨s, -, hs, -⟩ := hsec x hx
    exact he.false ⟨s z, hs z hzV⟩
  have hfib : ∀ x : f ⁻¹' {z}, f x.1 ∈ V := fun x => by
    rw [show f x.1 = z from x.2]; exact hzV
  choose s hs hfs hsx using fun x : f ⁻¹' {z} => hsec x.1 (hfib x)
  -- two sections agree as soon as they agree at one point
  have huniq : ∀ {t t' : Z → X}, ContinuousOn t V → ContinuousOn t' V →
      (∀ v ∈ V, f (t v) = v) → (∀ v ∈ V, f (t' v) = v) → ∀ {v}, v ∈ V → t v = t' v →
      EqOn t t' V := fun ht ht' hft hft' v hv heq =>
    hsep.eqOn_of_comp_eqOn hf.isLocallyInjective hconn ht ht'
      (fun w hw => (hft w hw).trans (hft' w hw).symm) hv heq
  have hopen : ∀ (x : f ⁻¹' {z}) {W : Set Z}, W ⊆ V → IsOpen W → IsOpen (s x '' W) := by
    intro x W hWV hW
    have he : IsOpenEmbedding (V.domRestrict (s x)) := hf.isOpenEmbedding_of_comp
      (by rw [show f ∘ V.domRestrict (s x) = Subtype.val from funext fun v => hfs x v.1 v.2]
          exact hV.isOpenEmbedding_subtypeVal) (hs x).domRestrict
    convert he.isOpenMap _ (hW.preimage continuous_subtype_val) using 1
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hWV hw⟩, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, hw, rfl⟩
  have hpre : ∀ (x : f ⁻¹' {z}) {W : Set Z}, W ⊆ V → f ⁻¹' W ∩ s x '' V = s x '' W := by
    intro x W hWV
    ext y
    constructor
    · rintro ⟨hy, v, hv, rfl⟩
      exact ⟨v, by rwa [mem_preimage, hfs x v hv] at hy, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by rwa [mem_preimage, hfs x w (hWV hw)], w, hWV hw, rfl⟩
  have : Nonempty (Z → X) := ⟨s hne.some⟩
  refine IsEvenlyCovered.of_trivialization
    (t := hV.trivializationDiscrete (f := f) (fun x : f ⁻¹' {z} => s x '' V) V (fun x {W} hWV => ?_)
      (fun x => ?_) (fun x v hv => ⟨s x v, mem_image_of_mem _ hv, hfs x v hv⟩)
      (fun x x' hne => disjoint_left.2 ?_) (fun y hy => ?_)) hzV
  · rw [hpre x hWV]
    refine ⟨hopen x hWV, fun h' => ?_⟩
    have := hf.isOpenMap _ h'
    rwa [image_image, image_congr fun w hw => hfs x w (hWV hw), image_id'] at this
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    rw [hfs x v hv, hfs x w hw] at hvw
    rw [hvw]
  · rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    have hwv' : w = v := by rw [← hfs x' w hw, hwv, hfs x v hv]
    subst hwv'
    refine hne (Subtype.ext ?_)
    have e := huniq (hs x) (hs x') (hfs x) (hfs x') hw hwv.symm hzV
    have hx : s x z = x.1 := by rw [← hsx x, show f x.1 = z from x.2]
    have hx' : s x' z = x'.1 := by rw [← hsx x', show f x'.1 = z from x'.2]
    rw [← hx, ← hx', e]
  · obtain ⟨t, ht, hft, hty⟩ := hsec y hy
    refine mem_iUnion.2 ⟨⟨t z, hft z hzV⟩, f y, hy, ?_⟩
    have hx : s ⟨t z, hft z hzV⟩ z = t z := by
      simpa [hft z hzV] using hsx ⟨t z, hft z hzV⟩
    rw [huniq (hs _) ht (hfs _) hft hzV hx hy, hty]

variable [PseudoMetricSpace Z] [LocallyConnectedSpace Z] {f : X → Z}

/-- A separated local homeomorphism to a locally connected metric space is a covering map if, for
one radius, every point has an open neighbourhood on which it is injective and whose image contains
the ball about the image of the point. -/
theorem isCoveringMap_of_ball_subset_image (hf : IsLocalHomeomorph f) (hsep : IsSeparatedMap f)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn f W ∧ Metric.ball (f x) r ⊆ f '' W) :
    IsCoveringMap f := by
  refine hf.isCoveringMap_of_sections hsep fun z => ?_
  obtain ⟨V, hVb, hV, hzV, hconn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› z _
    (Metric.ball_mem_nhds z (half_pos hr))
  refine ⟨V, hV, hzV, hconn.isPreconnected, fun x hx => ?_⟩
  obtain ⟨W, hW, hxW, hinj, hball⟩ := h x
  have hVW : V ⊆ f '' W := by
    refine subset_trans (fun v hv => Metric.mem_ball.2 ?_) hball
    have h₁ := Metric.mem_ball.1 (hVb hv)
    have h₂ := Metric.mem_ball.1 (hVb hx)
    linarith [dist_triangle_right v (f x) z]
  classical
  have : Nonempty X := ⟨x⟩
  refine ⟨Function.invFunOn f W, ?_, fun v hv => Function.invFunOn_eq (hVW hv),
    hinj.leftInvOn_invFunOn hxW⟩
  refine ContinuousOn.mono ?_ hVW
  refine continuousOn_iff'.2 fun O hO => ⟨f '' (O ∩ W), hf.isOpenMap _ (hO.inter hW), ?_⟩
  ext v
  constructor
  · rintro ⟨hv, w, hw, rfl⟩
    exact ⟨⟨w, ⟨hinj.leftInvOn_invFunOn hw ▸ hv, hw⟩, rfl⟩, w, hw, rfl⟩
  · rintro ⟨⟨w, ⟨hwO, hw⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hinj.leftInvOn_invFunOn hw]; exact hwO, w, hw, rfl⟩

omit [LocallyConnectedSpace Z] in
/-- Over a compact set a local homeomorphism has injective neighbourhoods whose images contain
balls of one radius. -/
theorem exists_ball_subset_image (hf : IsLocalHomeomorph f) {K : Set X} (hK : IsCompact K) :
    ∃ r > 0, ∀ x ∈ K, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn f W ∧
      Metric.ball (f x) r ⊆ f '' W := by
  refine hK.induction_on ⟨1, one_pos, fun x hx => hx.elim⟩
    (fun s t hst ⟨r, hr, h⟩ => ⟨r, hr, fun x hx => h x (hst hx)⟩) ?_ fun x _ => ?_
  · rintro s t ⟨r, hr, hs⟩ ⟨r', hr', ht⟩
    refine ⟨min r r', lt_min hr hr', fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨W, h₁, h₂, h₃, h₄⟩ := hs x hx
      exact ⟨W, h₁, h₂, h₃, (Metric.ball_subset_ball (min_le_left _ _)).trans h₄⟩
    · obtain ⟨W, h₁, h₂, h₃, h₄⟩ := ht x hx
      exact ⟨W, h₁, h₂, h₃, (Metric.ball_subset_ball (min_le_right _ _)).trans h₄⟩
  obtain ⟨e, he, rfl⟩ := hf x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source he)
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) (ε / 2), mem_nhdsWithin_of_mem_nhds ?_,
    ε / 2, half_pos hε, fun y hy => ⟨e.source, e.open_source, hy.1, e.injOn, ?_⟩⟩
  · exact (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball).mem_nhds
      ⟨he, Metric.mem_ball_self (half_pos hε)⟩
  · rw [e.image_source_eq_target]
    intro v hv
    refine hball (Metric.mem_ball.2 ?_)
    have h₁ := Metric.mem_ball.1 hv
    have h₂ := Metric.mem_ball.1 hy.2
    linarith [dist_triangle v (e y) (e x)]

end IsLocalHomeomorph

/-- A covering map from a connected space to a simply connected, locally path connected one is
bijective. -/
theorem IsCoveringMap.bijective_of_simplyConnected [TopologicalSpace Z] [ConnectedSpace X]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] {f : X → Z} (hf : IsCoveringMap f) :
    Function.Bijective f := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨σ, ⟨hσ₀, hσ⟩, -⟩ := hf.existsUnique_continuousMap_lifts (ContinuousMap.id Z) (f x₀) x₀ rfl
  have hsec : ∀ z, f (σ z) = z := fun z => congrFun hσ z
  refine ⟨?_, fun z => ⟨σ z, hsec z⟩⟩
  -- `σ ∘ f` and the identity are lifts of `f` which agree at `x₀`
  have h : (σ ∘ f : X → X) = id :=
    hf.eq_of_comp_eq (σ.continuous.comp hf.continuous) continuous_id
      (funext fun x => hsec (f x)) x₀ hσ₀
  intro a b hab
  rw [← show σ (f a) = a from congrFun h a, hab, show σ (f b) = b from congrFun h b]

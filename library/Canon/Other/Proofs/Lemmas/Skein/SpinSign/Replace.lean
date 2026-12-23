import Canon.Other.Proofs.Lemmas.Skein.SpinSign.CutOut
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Flips
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootExtension

/-!
# Replacing a cut-out function on a compact set

If two links agree outside a closed set `K` in a simply connected open set `B`, and functions on
`B` that cut them out agree outside `K`, a root atlas of one link becomes one of the other by
replacing the function on `K`. The spin signs then differ by the parity of the jumps of square
roots of the two functions along the framings that agree outside `K`.
-/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L L' : FramedLink I M}

/-- A chart on a smaller open set. -/
def RootChart.restrict (c : RootChart M) (W : Opens M) : RootChart M :=
  { c with domain := c.domain ⊓ W }

omit [IsManifold I ∞ M] in
lemma RootChart.slope_eq_of_eventuallyEq {c d : RootChart M} {z : M}
    (h : d.fn =ᶠ[𝓝 z] c.fn) : d.slope I z = c.slope I z := by
  simp only [RootChart.slope, differential]
  exact h.mfderiv_eq

/-- Compatibility depends only on the derivatives at the point and the choices near it. -/
lemma IsCompatible.congr {c c' d d' : RootChart M} {z : M} (h : IsCompatible L c c' z)
    (himg : z ∈ L'.image → z ∈ L.image) (h₁ : d.slope I z = c.slope I z)
    (h₂ : d'.slope I z = c'.slope I z) (h₃ : d.root =ᶠ[𝓝 z] c.root)
    (h₄ : d'.root =ᶠ[𝓝 z] c'.root) : IsCompatible L' d d' z := by
  obtain ⟨Q, hodd, hlift, hlim⟩ := h
  refine ⟨Q, hodd, fun hz => by rw [h₁, h₂]; exact hlift (himg hz), hlim.congr' ?_⟩
  filter_upwards [h₃, h₄] with y hy hy'
  rw [hy, hy']

lemma mem_image_iff_of_agree {K : Set M}
    (hagree : ∀ p : TangentBundle I M, p.proj ∉ K → (p ∈ L.support ↔ p ∈ L'.support)) {z : M}
    (hz : z ∉ K) : z ∈ L.image ↔ z ∈ L'.image := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hagree p hz).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hagree p hz).2 hp, rfl⟩

variable [FiniteDimensional ℝ E] [T2Space M] {B : Opens M} [SimplyConnectedSpace B]
  [LocallyPathConnectedSpace B] {K U : Set M} {F F' : M → ℂ} {q q' : M → Circle}
  {P P' : Finset M}

lemma spinSigns_mapsTo_of_cutOut (hE : Module.finrank ℝ E = 3) (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUB : closure U ⊆ B) (hfin : (frontier U ∩ L.image).Finite)
    (hagree : ∀ p : TangentBundle I M, p.proj ∉ K → (p ∈ L.support ↔ p ∈ L'.support))
    (hF : IsCutOut L B F) (hF' : IsCutOut L' B F') (heq : EqOn F F' (↑B \ K))
    (hq : IsFramingRoot L B F q P) (hq' : IsFramingRoot L' B F' q' P')
    (hP : ↑P ⊆ K) (hP' : ↑P' ⊆ K) (hqq : EqOn q q' ((L.image ∩ B) \ K)) :
    MapsTo (fun s : ℤˣ => (-1) ^ (P.card + P'.card) * s) (spinSigns L) (spinSigns L') := by
  classical
  rintro _ ⟨A, J, hA, hJ, rfl⟩
  obtain ⟨r, hA₀⟩ := hA.exists_insert hE hF
  have hJ₀ := hJ.insert hA hA₀
  set k : RootChart M := ⟨B, F, r⟩
  have hk : k ∈ insert k A := mem_insert k A
  have hkc : IsRootChart L k := hA₀.isRootChart k hk
  have hUB' : U ⊆ B := subset_closure.trans hUB
  -- change the signs so that the choices are `q` on the link inside `U`
  let ε : M → Circle := fun y => if y ∈ U ∧ y ∈ L.image then q y / r y else 1
  have hε : ∀ y, ε y ^ 2 = 1 := fun y => by
    simp only [ε]
    split_ifs with h
    · obtain ⟨p, hp, rfl⟩ := h.2
      have h₁ : r p.proj ^ 2 = direction (differential I 𝓘(ℝ, ℂ) F p.proj p.2) :=
        hkc.root_sq_framing p hp (hUB' h.1)
      rw [div_pow, hq.sq p hp (hUB' h.1), h₁, div_self']
    · exact one_pow 2
  let D : Finset M := J ∪ P ∪ hfin.toFinset
  have hD : ∀ z ∈ L.image, z ∉ D → ContinuousWithinAt ε L.image z := fun z hz hzD => by
    simp only [D, Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hzD
    by_cases hzU : z ∈ U
    · refine ((hq.continuousWithinAt z ⟨hz, hUB' hzU⟩ hzD.1.2).div'
        (hJ₀.continuousWithinAt k hk z (hUB' hzU) hz hzD.1.1)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)]
          with y hy hyU
        exact if_pos ⟨hyU, hy⟩
      · exact if_pos ⟨hzU, hz⟩
    · have hcl : z ∉ closure U := fun h => hzD.2 ⟨hU.frontier_eq ▸ ⟨h, hzU⟩, hz⟩
      refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_
          (if_neg fun h => hzU h.1)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl)]
        with y hy
      exact if_neg fun h => hy (subset_closure h.1)
  obtain ⟨ε', J₁, hε', hoffD, hoffL, -, hA₁, hJ₁, hpar⟩ := hA₀.exists_relabel hE hJ₀ hε hD
  set A₁ := (fun c => RootChart.relabel c ε') '' insert k A
  set r₁ : M → Circle := fun y => ε' y * r y
  set k₁ : RootChart M := ⟨B, F, r₁⟩
  have hk₁ : k₁ ∈ A₁ := ⟨k, hk, rfl⟩
  have hk₁c : IsRootChart L k₁ := hA₁.isRootChart k₁ hk₁
  -- in `U` the flips are now the jumps of `q`
  have hnear : ∀ z ∈ U, r₁ =ᶠ[𝓝[L.image \ {z}] z] q := fun z hz => by
    filter_upwards [eventually_notMem_finset (D ∪ J) z L.image, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with y hy hyL hyU
    show ε' y * r y = q y
    rw [hoffD y hy]
    show (if y ∈ U ∧ y ∈ L.image then q y / r y else 1) * r y = q y
    rw [if_pos ⟨hyU, hyL.1⟩, div_mul_cancel]
  have hin : ∀ z ∈ U, z ∈ L.image → z ∉ P → z ∉ J₁ ∧ r₁ z = q z := fun z hzU hzL hzP => by
    have := nhdsWithin_image_neBot (L := L) hzL
    have hlim : Tendsto r₁ (𝓝[L.image \ {z}] z) (𝓝 (q z)) :=
      Tendsto.congr' (hnear z hzU).symm
        ((hq.continuousWithinAt z ⟨hzL, hUB' hzU⟩ hzP).mono sdiff_subset)
    have hzJ : z ∉ J₁ := fun h => hJ₁.not_tendsto k₁ hk₁ z (hUB' hzU) h _ hlim
    exact ⟨hzJ, tendsto_nhds_unique
      ((hJ₁.continuousWithinAt k₁ hk₁ z (hUB' hzU) hzL hzJ).mono sdiff_subset) hlim⟩
  have hPJ : P ⊆ J₁ := fun z hz => by
    by_contra h
    have hzU := hKU (hP (Finset.mem_coe.2 hz))
    exact hq.not_tendsto z hz (r₁ z) (Tendsto.congr' (hnear z hzU)
      ((hJ₁.continuousWithinAt k₁ hk₁ z (hUB' hzU) (hq.subset (Finset.mem_coe.2 hz)).1 h).mono
        sdiff_subset))
  -- the new chart and atlas
  let W : Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  let r' : M → Circle := fun y =>
    if y ∈ K then (if y ∈ L'.image then q' y else halfTurn (F' y)) else r₁ y
  let k' : RootChart M := ⟨B, F', r'⟩
  have hr'U : ∀ y ∈ U, y ∈ L'.image → r' y = q' y := fun y hyU hyL => by
    by_cases hyK : y ∈ K
    · simp only [r', if_pos hyK, if_pos hyL]
    · have hyL₀ : y ∈ L.image := (mem_image_iff_of_agree hagree hyK).2 hyL
      simp only [r', if_neg hyK]
      rw [(hin y hyU hyL₀ fun h => hyK (hP (Finset.mem_coe.2 h))).2]
      exact hqq ⟨⟨hyL₀, hUB' hyU⟩, hyK⟩
  have hr'off : ∀ z ∉ K, r' =ᶠ[𝓝 z] r₁ := fun z hz =>
    eventuallyEq_iff_exists_mem.2 ⟨Kᶜ, hK.isOpen_compl.mem_nhds hz, fun y hy => if_neg hy⟩
  have hFF : ∀ z ∈ B, z ∉ K → k'.slope I z = k₁.slope I z := fun z hz hzK =>
    RootChart.slope_eq_of_eventuallyEq (eventuallyEq_iff_exists_mem.2
      ⟨↑B \ K, (B.isOpen.sdiff hK).mem_nhds ⟨hz, hzK⟩, fun y hy => (heq hy).symm⟩)
  have hk'c : IsRootChart L' k' := by
    refine hF'.isRootChart (fun z hz hzL => ?_) (fun p hp hz => ?_)
    · by_cases hzK : z ∈ K
      · simp only [r', if_pos hzK, if_neg hzL, halfTurn_sq]
      · simp only [r', if_neg hzK]
        rw [← heq ⟨hz, hzK⟩]
        exact hk₁c.root_sq z hz fun h => hzL ((mem_image_iff_of_agree hagree hzK).1 h)
    · by_cases hzK : p.proj ∈ K
      · simp only [r', if_pos hzK, if_pos (show p.proj ∈ L'.image from ⟨p, hp, rfl⟩)]
        exact hq'.sq p hp hz
      · simp only [r', if_neg hzK]
        have h := hk₁c.root_sq_framing p ((hagree p hzK).2 hp) hz
        rwa [← hFF _ hz hzK] at h
  let A' : Set (RootChart M) := insert k' ((fun c => c.restrict W) '' A₁)
  have hA' : IsRootAtlas L' A' := by
    refine ⟨?_, fun z => ?_, ?_⟩
    · rintro _ (rfl | ⟨c, hc, rfl⟩)
      · exact hk'c
      · have h := hA₁.isRootChart c hc
        refine ⟨h.contMDiffOn.mono fun y hy => hy.1, fun z hz => ?_, fun z hz hzL => ?_,
          fun z hz hzL => ?_, fun p hp hz => ?_⟩
        · exact (h.fn_eq_zero_iff z hz.1).trans (mem_image_iff_of_agree hagree hz.2)
        · exact h.surjective z hz.1 ((mem_image_iff_of_agree hagree hz.2).2 hzL)
        · exact h.root_sq z hz.1 fun h' => hzL ((mem_image_iff_of_agree hagree hz.2).1 h')
        · exact h.root_sq_framing p ((hagree p hz.2).2 hp) hz.1
    · by_cases hzK : z ∈ K
      · exact ⟨k', mem_insert _ _, hUB' (hKU hzK)⟩
      · obtain ⟨c, hc, hz⟩ := hA₁.exists_mem z
        exact ⟨c.restrict W, mem_insert_of_mem _ ⟨c, hc, rfl⟩, hz, hzK⟩
    · rintro _ (rfl | ⟨c, hc, rfl⟩) _ (rfl | ⟨c', hc', rfl⟩) z hz hz'
      · exact isCompatible_self _ _ _
      · exact (hA₁.isCompatible k₁ hk₁ c' hc' z hz hz'.1).congr
          (mem_image_iff_of_agree hagree hz'.2).2 (hFF z hz hz'.2) rfl (hr'off z hz'.2)
          EventuallyEq.rfl
      · exact (hA₁.isCompatible c hc k₁ hk₁ z hz.1 hz').congr
          (mem_image_iff_of_agree hagree hz.2).2 rfl (hFF z hz' hz.2) EventuallyEq.rfl
          (hr'off z hz.2)
      · exact (hA₁.isCompatible c hc c' hc' z hz.1 hz'.1).congr
          (mem_image_iff_of_agree hagree hz.2).2 rfl rfl EventuallyEq.rfl EventuallyEq.rfl
  -- its flips
  have hout : ∀ z ∈ J₁ \ P, z ∉ U := fun z hz hzU => by
    rw [Finset.mem_sdiff] at hz
    exact (hin z hzU (hJ₁.subset (Finset.mem_coe.2 hz.1)) hz.2).1 hz.1
  let J' : Finset M := (J₁ \ P) ∪ P'
  have hdisj : Disjoint (J₁ \ P) P' := Finset.disjoint_left.2 fun z hz hz' =>
    hout z hz (hKU (hP' (Finset.mem_coe.2 hz')))
  refine ⟨A', J', hA', IsFlipSet.of_forall_exists hA' ?_ fun z hzL => ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with h | h
    · exact (mem_image_iff_of_agree hagree fun h' => hout z h (hKU h')).1
        (hJ₁.subset (Finset.mem_coe.2 (Finset.mem_sdiff.1 h).1))
    · exact (hq'.subset (Finset.mem_coe.2 h)).1
  · by_cases hzU : z ∈ U
    · refine ⟨k', mem_insert _ _, hUB' hzU, fun hzJ => ?_, fun hzJ b hb => ?_⟩
      · refine (hq'.continuousWithinAt z ⟨hzL, hUB' hzU⟩
          fun h => hzJ (Finset.mem_union_right _ h)).congr_of_eventuallyEq ?_ (hr'U z hzU hzL)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)]
          with y hy hyU using hr'U y hyU hy
      · refine hq'.not_tendsto z ?_ b (hb.congr' ?_)
        · exact (Finset.mem_union.1 hzJ).resolve_left fun h => hout z h hzU
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)]
            with y hy hyU using hr'U y hyU hy.1
    · have hzK : z ∉ K := fun h => hzU (hKU h)
      have hzL₀ : z ∈ L.image := (mem_image_iff_of_agree hagree hzK).2 hzL
      have hJiff : z ∈ J' ↔ z ∈ J₁ := by
        simp only [J', Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h => h.elim And.left fun h' => absurd (hP' (Finset.mem_coe.2 h')) hzK,
          fun h => Or.inl ⟨h, fun h' => hzK (hP (Finset.mem_coe.2 h'))⟩⟩
      have hset : ∀ s : Set M, 𝓝[L'.image \ s] z = 𝓝[L.image \ s] z := fun s =>
        nhdsWithin_eq_nhdsWithin (mem_compl hzK) hK.isOpen_compl (by
          ext y
          simp only [mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
          exact ⟨fun h => ⟨⟨(mem_image_iff_of_agree hagree h.2).2 h.1.1, h.1.2⟩, h.2⟩,
            fun h => ⟨⟨(mem_image_iff_of_agree hagree h.2).1 h.1.1, h.1.2⟩, h.2⟩⟩)
      obtain ⟨c, hc, hz⟩ := hA₁.exists_mem z
      refine ⟨c.restrict W, mem_insert_of_mem _ ⟨c, hc, rfl⟩, ⟨hz, hzK⟩, fun hzJ => ?_,
        fun hzJ => ?_⟩
      · have h := hset ∅
        rw [sdiff_empty, sdiff_empty] at h
        show Tendsto c.root _ _
        rw [h]
        exact hJ₁.continuousWithinAt c hc z hz hzL₀ fun h' => hzJ (hJiff.2 h')
      · rw [hset]
        exact hJ₁.not_tendsto c hc z hz (hJiff.1 hzJ)
  · show (-1 : ℤˣ) ^ (P.card + P'.card) * (-1) ^ J.card = (-1) ^ J'.card
    rw [← hpar, ← Finset.card_sdiff_add_card_eq_card hPJ, Finset.card_union_of_disjoint hdisj,
      ← pow_add, show P.card + P'.card + ((J₁ \ P).card + P.card) =
        (J₁ \ P).card + P'.card + 2 * P.card by omega, pow_add _ _ (2 * P.card), pow_mul,
      neg_one_sq, one_pow, mul_one]

/-- Replacing a cut-out function on a compact set multiplies the spin signs by the parity of the
jumps of the two square roots along the framings. -/
theorem spinSigns_eq_of_cutOut (hE : Module.finrank ℝ E = 3) (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUB : closure U ⊆ B) (hfin : (frontier U ∩ L.image).Finite)
    (hagree : ∀ p : TangentBundle I M, p.proj ∉ K → (p ∈ L.support ↔ p ∈ L'.support))
    (hF : IsCutOut L B F) (hF' : IsCutOut L' B F') (heq : EqOn F F' (↑B \ K))
    (hq : IsFramingRoot L B F q P) (hq' : IsFramingRoot L' B F' q' P')
    (hP : ↑P ⊆ K) (hP' : ↑P' ⊆ K) (hqq : EqOn q q' ((L.image ∩ B) \ K)) :
    spinSigns L' = (fun s : ℤˣ => (-1) ^ (P.card + P'.card) * s) '' spinSigns L := by
  refine Subset.antisymm (fun s hs => ⟨(-1) ^ (P.card + P'.card) * s, ?_, ?_⟩)
    (image_subset_iff.2
      (spinSigns_mapsTo_of_cutOut hE hK hU hKU hUB hfin hagree hF hF' heq hq hq' hP hP' hqq))
  · rw [add_comm]
    refine spinSigns_mapsTo_of_cutOut hE hK hU hKU hUB (hfin.subset ?_)
      (fun p hp => (hagree p hp).symm) hF' hF heq.symm hq' hq hP' hP ?_ hs
    · rintro z ⟨hz, hzL⟩
      exact ⟨hz, (mem_image_iff_of_agree hagree fun h => (hU.frontier_eq ▸ hz).2 (hKU h)).2 hzL⟩
    · rintro z ⟨⟨hzL, hzB⟩, hzK⟩
      exact (hqq ⟨⟨(mem_image_iff_of_agree hagree hzK).2 hzL, hzB⟩, hzK⟩).symm
  · show _ * (_ * s) = s
    rw [← mul_assoc, Int.units_mul_self, one_mul]

end Canon.Skein

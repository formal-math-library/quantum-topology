import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutMorphism
import Canon.Other.Proofs.Lemmas.TQFT.Surface.EndComponents
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelEnds
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten

/-!
# The two halves of a Morse function with two critical points

An adapted Morse function with two critical points, one on either side of a regular value `t`,
writes its bordism as a composite of two bordisms with one critical point each, on the sublevel
and on the superlevel at `t`. If the function has no local maximum or minimum at critical points,
all parts of these halves reach the corresponding end.

## Main definitions

* `Canon.TQFT.Halves W f t`: such a pair of bordisms.

## Main results

* `exists_halves`;
* `Halves.partsMeetOut_lower`, `Halves.partsMeetIn_lower`, `Halves.partsMeetOut_upper`,
  `Halves.partsMeetIn_upper`.
-/

open Set Filter Function Topology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

namespace TQFT

variable {X Y : ClosedOrientedManifold 1}

/-- Two bordisms with standard Morse functions with one critical point each, lying on the sublevel
and on the superlevel of `f` at `t` and composing to `W`. -/
structure Halves (W : Bordism X Y) (f : W.carrier → ℝ) (t : ℝ) where
  /-- The middle manifold. -/
  mid : ClosedOrientedManifold 1
  /-- The lower half. -/
  lower : Bordism X mid
  /-- The upper half. -/
  upper : Bordism mid Y
  /-- They compose to the bordism. -/
  homMk_eq : Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
    Bord.homMk (Y := ⟨mid⟩) lower ≫ Bord.homMk upper
  /-- The lower half has a standard function with one critical point. -/
  exists_lowerFun : ∃ g, IsStandardMorse lower g ∧
    ∃ z, {q | IsCriticalPoint (collarModel 1) g q} = {z}
  /-- The upper half has a standard function with one critical point. -/
  exists_upperFun : ∃ g, IsStandardMorse upper g ∧
    ∃ z, {q | IsCriticalPoint (collarModel 1) g q} = {z}
  /-- The lower half as the sublevel. -/
  lowerVal : lower.carrier → W.carrier
  /-- The upper half as the superlevel. -/
  upperVal : upper.carrier → W.carrier
  isEmbedding_lowerVal : IsEmbedding lowerVal
  isEmbedding_upperVal : IsEmbedding upperVal
  range_lowerVal : range lowerVal = {w | f w ≤ t}
  range_upperVal : range upperVal = {w | t ≤ f w}
  lowerVal_inCollar : ∀ x, lowerVal (lower.inCollar (x, 0)) = W.inCollar (x, 0)
  upperVal_outCollar : ∀ y, upperVal (upper.outCollar (y, 0)) = W.outCollar (y, 0)
  lowerVal_outBoundary : lowerVal '' lower.outBoundary = f ⁻¹' {t}
  upperVal_inBoundary : upperVal '' upper.inBoundary = f ⁻¹' {t}

variable {W : Bordism X Y} {f : W.carrier → ℝ} {t : ℝ}

/-- An adapted Morse function with exactly two critical points, on either side of a regular value,
has two halves. -/
theorem exists_halves (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    (ht : t ∈ Ioo (0 : ℝ) 1) {z₁ z₂ : W.carrier}
    (hc : {z | IsCriticalPoint (collarModel 1) f z} = {z₁, z₂}) (h₁ : f z₁ < t) (h₂ : t < f z₂) :
    Nonempty (Halves W f t) := by
  have hmem : ∀ {z}, IsCriticalPoint (collarModel 1) f z → z = z₁ ∨ z = z₂ :=
    fun {z} hz ↦ (hc.subset hz : z ∈ ({z₁, z₂} : Set W.carrier))
  have hreg : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ t := fun z hz ↦ by
    rcases hmem hz with rfl | rfl
    exacts [h₁.ne, h₂.ne']
  obtain ⟨f', hf', hmod, -⟩ := Bordism.exists_isStandardMorse_isModification hf isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _) (T := {t}) (finite_singleton t)
    fun z hz ↦ hreg z hz
  have hle : ∀ w, f' w ≤ t ↔ f w ≤ t := fun w ↦ by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hmod.compare t rfl w).1, (hmod.compare t rfl w).2]
  have hge : ∀ w, t ≤ f' w ↔ t ≤ f w := fun w ↦ by
    rw [← not_lt, ← not_lt, (hmod.compare t rfl w).1]
  have hlev : f' ⁻¹' {t} = f ⁻¹' {t} := Set.ext fun w ↦ (hmod.compare t rfl w).2
  have hr' : ∀ z, IsCriticalPoint (collarModel 1) f' z → f' z ≠ t := fun z hz ↦ by
    rw [hmod.apply_eq ((hmod.isCriticalPoint_iff z).1 hz)]
    exact hreg z ((hmod.isCriticalPoint_iff z).1 hz)
  obtain ⟨n, p, q, hp, hq, ⟨L⟩⟩ := exists_levelProduct hf'.adapted ht hr'
  let l := CutLevel.ofProduct hf'.adapted.isMorse.1.continuous
    (L.restrict (le_max_left p 0) (min_le_left q 1)) (le_max_right p 0) (min_le_right q 1)
    (t := t) ⟨max_lt hp ht.1, lt_min hq ht.2⟩
  obtain ⟨P, hP⟩ := exists_isSlab hf'.adapted (CutLevel.bottom hf') l ht.1
  obtain ⟨Q, hQ⟩ := exists_isSlab hf'.adapted l (CutLevel.top hf') ht.2
  obtain ⟨R, hR⟩ := exists_isSlab hf'.adapted (CutLevel.bottom hf') (CutLevel.top hf') zero_lt_one
  have h0 : ∀ z, IsCriticalPoint (collarModel 1) f' z → f' z ≠ 0 ∧ f' z ≠ 1 := fun z hz ↦
    ⟨(hf'.adapted.criticalValue_mem_Ioo hz).1.ne', (hf'.adapted.criticalValue_mem_Ioo hz).2.ne⟩
  obtain ⟨g, hg, hgc⟩ := hP.exists_isStandardMorse hf' ht.1 fun z hz ↦ ⟨(h0 z hz).1, hr' z hz⟩
  obtain ⟨h, hh, hhc⟩ := hQ.exists_isStandardMorse hf' ht.2 fun z hz ↦ ⟨hr' z hz, (h0 z hz).2⟩
  have hone : ∀ {A B : ClosedOrientedManifold 1} {P : W.Piece A B} {S : Set P.Space}
      {a b : ℝ} {z : W.carrier}, P.val '' S = {w | IsCriticalPoint (collarModel 1) f' w ∧
        f' w ∈ Ioo a b} → IsCriticalPoint (collarModel 1) f z → f z ∈ Ioo a b →
      (∀ w, IsCriticalPoint (collarModel 1) f w → f w ∈ Ioo a b → w = z) → ∃ q, S = {q} := by
    intro A B P S a b z hS hz hza huniq
    obtain ⟨q, hq, rfl⟩ : z ∈ P.val '' S :=
      hS ▸ ⟨(hmod.isCriticalPoint_iff z).2 hz, (hmod.apply_eq hz).symm ▸ hza⟩
    refine ⟨q, Subset.antisymm (fun q' hq' ↦ P.val_injective ?_) (singleton_subset_iff.2 hq)⟩
    obtain ⟨hc', hv⟩ := hS.subset (mem_image_of_mem P.val hq')
    have hc'' := (hmod.isCriticalPoint_iff _).1 hc'
    exact huniq _ hc'' (hmod.apply_eq hc'' ▸ hv)
  have hz₁ : IsCriticalPoint (collarModel 1) f z₁ := hc.superset (mem_insert _ _)
  have hz₂ : IsCriticalPoint (collarModel 1) f z₂ := hc.superset (mem_insert_of_mem _ rfl)
  refine ⟨{
    mid := (circlePower n).manifold
    lower := P.toBordism
    upper := Q.toBordism
    homMk_eq := ((hP.homMk_comp hQ hR ht.1 ht.2).trans hR.homMk_eq_self).symm
    exists_lowerFun := ⟨g, hg, hone hgc hz₁ ⟨(hf.criticalValue_mem_Ioo hz₁).1, h₁⟩
      fun w hw hv ↦ (hmem hw).resolve_right fun e ↦ lt_asymm h₂ (e ▸ hv.2)⟩
    exists_upperFun := ⟨h, hh, hone hhc hz₂ ⟨h₂, (hf.criticalValue_mem_Ioo hz₂).2⟩
      fun w hw hv ↦ (hmem hw).resolve_left fun e ↦ lt_asymm h₁ (e ▸ hv.1)⟩
    lowerVal := P.val
    upperVal := Q.val
    isEmbedding_lowerVal := IsEmbedding.subtypeVal
    isEmbedding_upperVal := IsEmbedding.subtypeVal
    range_lowerVal := ?_
    range_upperVal := ?_
    lowerVal_inCollar := fun x ↦ ?_
    upperVal_outCollar := fun y ↦ ?_
    lowerVal_outBoundary := ?_
    upperVal_inBoundary := ?_ }⟩
  · refine (P.range_val.trans hP.carrier_eq).trans ?_
    ext w
    exact ⟨fun hw ↦ (hle w).1 hw.2, fun hw ↦ ⟨(hf'.adapted.mem_Icc w).1, (hle w).2 hw⟩⟩
  · refine (Q.range_val.trans hQ.carrier_eq).trans ?_
    ext w
    exact ⟨fun hw ↦ (hge w).1 hw.1, fun hw ↦ ⟨(hge w).2 hw, (hf'.adapted.mem_Icc w).2⟩⟩
  · exact (hP.inMap_zero x).trans (by simp [CutLevel.bottom, Manifold.halfLineMk_of_nonpos le_rfl])
  · exact (hQ.outMap_zero y).trans (by simp [CutLevel.top, Manifold.halfLineMk_of_nonpos le_rfl])
  · rw [← hlev, hP.level_right]
    refine ((range_comp P.val fun y ↦ P.toBordism.outCollar (y, 0)).symm).trans ?_
    ext w
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(y, 0), rfl, hy⟩, fun ⟨⟨y, s⟩, hs, hy⟩ ↦ ⟨y, by cases hs; exact hy⟩⟩
  · rw [← hlev, hQ.level_left]
    refine ((range_comp Q.val fun y ↦ Q.toBordism.inCollar (y, 0)).symm).trans ?_
    ext w
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(y, 0), rfl, hy⟩, fun ⟨⟨y, s⟩, hs, hy⟩ ↦ ⟨y, by cases hs; exact hy⟩⟩

section Extrema

variable (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)

include hf in
/-- An adapted function has neither a local maximum on the incoming end nor a local minimum on
the outgoing one. -/
theorem not_isLocalExtr_end (w : W.carrier) :
    (f w = 0 → ¬ IsLocalMax f w) ∧ (f w = 1 → ¬ IsLocalMin f w) := by
  have key : ∀ {Z : ClosedOrientedManifold 1} (c : Z.Collar → W.carrier), Continuous c →
      Injective c → ∀ (a : ℝ), f ⁻¹' {a} = range (fun x ↦ c (x, 0)) → f w = a →
      ¬ ∀ᶠ v in 𝓝 w, f v = a := by
    intro Z c hc hinj a hpre hw hev
    obtain ⟨x, rfl⟩ := hpre.subset (show w ∈ f ⁻¹' {a} from hw)
    have ht : Tendsto (fun s : ℝ ↦ c (x, Manifold.halfLineMk s)) (𝓝[>] 0) (𝓝 (c (x, 0))) := by
      have h :=
          ((hc.comp ((continuous_const (y := x)).prodMk Manifold.continuous_halfLineMk)).tendsto
        (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [comp_def, Manifold.halfLineMk_of_nonpos le_rfl] using h
    obtain ⟨s, hs, hs0⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
    obtain ⟨x', hx'⟩ := hpre.subset (show c (x, Manifold.halfLineMk s) ∈ f ⁻¹' {a} from hs)
    have := congrArg (Manifold.halfLineCoord ∘ Prod.snd) (hinj hx')
    have hs0' : (0 : ℝ) < s := hs0
    simp [Manifold.halfLineCoord_mk, max_eq_left hs0'.le] at this
    linarith
  exact ⟨fun h hm ↦ key W.inCollar W.isOpenEmbedding_inCollar.continuous
      W.isOpenEmbedding_inCollar.injective 0 hf.preimage_zero h
      (hm.mono fun v hv ↦ le_antisymm (hv.trans_eq h) (hf.mem_Icc v).1),
    fun h hm ↦ key W.outCollar W.isOpenEmbedding_outCollar.continuous
      W.isOpenEmbedding_outCollar.injective 1 hf.preimage_one h
      (hm.mono fun v hv ↦ le_antisymm (hf.mem_Icc v).2 (h.symm.trans_le hv))⟩

include hf in
/-- An adapted function without local maxima at critical points has none below `1`. -/
theorem not_isLocalMax_of_lt_one
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z) {w : W.carrier}
    (hw : f w < 1) : ¬ IsLocalMax f w := fun hm ↦ by
  rcases (collarModel 1).isInteriorPoint_or_isBoundaryPoint w with h | h
  · exact hmax w (isCriticalPoint_of_isLocalExtr hf.isMorse.1 h (Or.inr hm)) hm
  · rcases hf.boundary_eq.subset (show w ∈ (collarModel 1).boundary W.carrier from h) with h | h
    · exact (not_isLocalExtr_end hf w).1 (hf.preimage_zero.superset h) hm
    · exact hw.ne (hf.preimage_one.superset h)

include hf in
/-- An adapted function without local minima at critical points has none above `0`. -/
theorem not_isLocalMin_of_pos
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z) {w : W.carrier}
    (hw : 0 < f w) : ¬ IsLocalMin f w := fun hm ↦ by
  rcases (collarModel 1).isInteriorPoint_or_isBoundaryPoint w with h | h
  · exact hmin w (isCriticalPoint_of_isLocalExtr hf.isMorse.1 h (Or.inl hm)) hm
  · rcases hf.boundary_eq.subset (show w ∈ (collarModel 1).boundary W.carrier from h) with h | h
    · exact hw.ne' (hf.preimage_zero.superset h)
    · exact (not_isLocalExtr_end hf w).2 (hf.preimage_one.superset h) hm

namespace Halves

variable (H : Halves W f t)

/-- A clopen part of a half is, in the bordism, compact and open relative to that half. -/
theorem exists_open_image {S T : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace T]
    {v : S → T} (hv : IsEmbedding v) {K : Set S} (hK : IsClopen K) :
    IsCompact (v '' K) ∧ ∃ U, IsOpen U ∧ v '' K = range v ∩ U := by
  obtain ⟨U, hU, rfl⟩ := hv.isInducing.isOpen_iff.1 hK.2
  exact ⟨hK.1.isCompact.image hv.continuous, U, hU, image_preimage_eq_range_inter⟩

include hf in
/-- Without local maxima every part of the lower half reaches the level. -/
theorem partsMeetOut_lower (ht : t ≤ 1)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z) :
    H.lower.PartsMeetOut := by
  intro K hK hne
  obtain ⟨hc, U, hU, hKU⟩ := exists_open_image H.isEmbedding_lowerVal hK
  obtain ⟨x, hx, hmaxx⟩ := hc.exists_isMaxOn (hne.image _) hf.isMorse.1.continuous.continuousOn
  have hxt : f x ≤ t := H.range_lowerVal.subset (image_subset_range _ _ hx)
  rcases hxt.lt_or_eq with hlt | he
  · refine absurd ?_ (not_isLocalMax_of_lt_one hf hmax (hlt.trans_le ht))
    filter_upwards [(isOpen_Iio.preimage hf.isMorse.1.continuous).mem_nhds hlt,
      hU.mem_nhds (hKU.subset hx).2] with v hv hvU
    exact hmaxx (hKU.superset ⟨H.range_lowerVal.superset (le_of_lt (show f v < t from hv)), hvU⟩)
  · obtain ⟨q, ⟨y, rfl⟩, hq⟩ := H.lowerVal_outBoundary.superset (show x ∈ f ⁻¹' {t} from he)
    obtain ⟨q', hq', e⟩ := hx
    exact ⟨y, Set.mem_of_eq_of_mem (H.isEmbedding_lowerVal.injective (e.trans hq.symm)).symm hq'⟩

include hf in
/-- Without local minima every part of the upper half reaches the level. -/
theorem partsMeetIn_upper (ht : 0 ≤ t)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z) :
    H.upper.PartsMeetIn := by
  intro K hK hne
  obtain ⟨hc, U, hU, hKU⟩ := exists_open_image H.isEmbedding_upperVal hK
  obtain ⟨x, hx, hminx⟩ := hc.exists_isMinOn (hne.image _) hf.isMorse.1.continuous.continuousOn
  have hxt : t ≤ f x := H.range_upperVal.subset (image_subset_range _ _ hx)
  rcases hxt.lt_or_eq with hlt | he
  · refine absurd ?_ (not_isLocalMin_of_pos hf hmin (ht.trans_lt hlt))
    filter_upwards [(isOpen_Ioi.preimage hf.isMorse.1.continuous).mem_nhds hlt,
      hU.mem_nhds (hKU.subset hx).2] with v hv hvU
    exact hminx (hKU.superset ⟨H.range_upperVal.superset (le_of_lt (show t < f v from hv)), hvU⟩)
  · obtain ⟨q, ⟨y, rfl⟩, hq⟩ := H.upperVal_inBoundary.superset (show x ∈ f ⁻¹' {t} from he.symm)
    obtain ⟨q', hq', e⟩ := hx
    exact ⟨y, Set.mem_of_eq_of_mem (H.isEmbedding_upperVal.injective (e.trans hq.symm)).symm hq'⟩

include hf in
/-- Without local minima every part of the lower half reaches the incoming end. -/
theorem partsMeetIn_lower
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z) :
    H.lower.PartsMeetIn := by
  intro K hK hne
  obtain ⟨hc, U, hU, hKU⟩ := exists_open_image H.isEmbedding_lowerVal hK
  obtain ⟨x, hx, hminx⟩ := hc.exists_isMinOn (hne.image _) hf.isMorse.1.continuous.continuousOn
  have hxt : f x ≤ t := H.range_lowerVal.subset (image_subset_range _ _ hx)
  rcases (hf.mem_Icc x).1.lt_or_eq with hlt | he
  · refine absurd ?_ (not_isLocalMin_of_pos hf hmin hlt)
    filter_upwards [hU.mem_nhds (hKU.subset hx).2] with v hvU
    rcases le_or_gt (f v) t with hv | hv
    exacts [hminx (hKU.superset ⟨H.range_lowerVal.superset hv, hvU⟩), hxt.trans hv.le]
  · obtain ⟨y, rfl⟩ := hf.preimage_zero.subset (show x ∈ f ⁻¹' {0} from he.symm)
    obtain ⟨q', hq', e⟩ := hx
    exact ⟨y, H.isEmbedding_lowerVal.injective (e.trans (H.lowerVal_inCollar y).symm) ▸ hq'⟩

include hf in
/-- Without local maxima every part of the upper half reaches the outgoing end. -/
theorem partsMeetOut_upper
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z) :
    H.upper.PartsMeetOut := by
  intro K hK hne
  obtain ⟨hc, U, hU, hKU⟩ := exists_open_image H.isEmbedding_upperVal hK
  obtain ⟨x, hx, hmaxx⟩ := hc.exists_isMaxOn (hne.image _) hf.isMorse.1.continuous.continuousOn
  have hxt : t ≤ f x := H.range_upperVal.subset (image_subset_range _ _ hx)
  rcases (hf.mem_Icc x).2.lt_or_eq with hlt | he
  · refine absurd ?_ (not_isLocalMax_of_lt_one hf hmax hlt)
    filter_upwards [hU.mem_nhds (hKU.subset hx).2] with v hvU
    rcases le_or_gt t (f v) with hv | hv
    exacts [hmaxx (hKU.superset ⟨H.range_upperVal.superset hv, hvU⟩), hv.le.trans hxt]
  · obtain ⟨y, rfl⟩ := hf.preimage_one.subset (show x ∈ f ⁻¹' {1} from he)
    obtain ⟨q', hq', e⟩ := hx
    exact ⟨y, H.isEmbedding_upperVal.injective (e.trans (H.upperVal_outCollar y).symm) ▸ hq'⟩

end Halves

end Extrema

end TQFT

end Canon

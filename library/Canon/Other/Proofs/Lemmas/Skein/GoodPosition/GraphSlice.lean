import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GraphSite
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slices

/-!
# Slices of data

Data of a site that differ only near one level give, after translating that level to zero, two
tangles that form a slice pair with the data there as parts in the strip.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed points of strands made into a tangle. -/
lemma mem_support_ofStrands {n m : ℕ} {γ : Strands F n m} (hT : IsTangle γ)
    {σ : Fin m × Bool → ℤˣ} {q : FramedPoint F} :
    q ∈ (StatedTangle.ofStrands γ hT σ).support ↔ ∃ k, ∃ s ∈ times k, γ k s = q := by
  simp only [Tangle.support, StatedTangle.ofStrands, mem_union, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro (⟨i, s, rfl⟩ | ⟨i, s, hs, rfl⟩)
    · exact ⟨.inl i, s, trivial, rfl⟩
    · exact ⟨.inr i, s, hs, rfl⟩
  · rintro ⟨i | i, s, hs, rfl⟩
    · exact .inl ⟨i, s, rfl⟩
    · exact .inr ⟨i, s, hs, rfl⟩

/-- The data over the levels in `Icc (y - w) (y + w)`, moved to the levels in `Icc (-w) w`. -/
def GraphData.localPart {N : ℕ} (H : GraphData N) (y w : ℝ) : Set ((ℝ × ℂ) × (ℝ × ℂ)) :=
  {q | ∃ j, ∃ x ∈ Icc (-w) w, q = ((x, H.place j (y + x)), H.vector j (y + x))}

namespace GraphSite

variable {ι : Type*} [Finite ι] [DecidableEq ι] {b : ι → LevelBand F} {e : ι} {N : ℕ} {V : Type*}
  (S : GraphSite b e N) (hb : Pairwise (Disjoint on fun e => (b e).range))
include hb

/-- The tangle of data, with the level `y` translated to zero. -/
def translated (σ : LevelShift) {H : GraphData N} (hH : S.Allows H) : StatedTangle F :=
  (S.tangle hH).map (bandsDiffeomorph hb (singleShift e σ))

variable {y w : ℝ} {σ : LevelShift} (hσ : ∀ x ∈ Icc (y - w - 1) (y + w + 1), σ.toFun x = x - y)
include hσ

/-- A translated point lies in the strip about zero exactly when the point is about the level. -/
lemma framedMap_mem_centre (hw : 0 ≤ w) (p : FramedPoint F) :
    (framedMap (bandsDiffeomorph hb (singleShift e σ)) p).proj.1 ∈ (b e).strip (-w) w ↔
      p.proj.1 ∈ (b e).strip (y - w) (y + w) := by
  show bandsMap b (fun i => (singleShift e σ i).toFun) p.proj.1 ∈ (b e).strip (-w) w ↔ _
  simp only [LevelBand.mem_strip, bandsMap_mem_range_iff hb, and_congr_right_iff]
  rintro ⟨q, hq⟩
  have h₁ := hσ (y - w) ⟨by linarith, by linarith⟩
  have h₂ := hσ (y + w) ⟨by linarith, by linarith⟩
  have hm := σ.strictMono
  rw [← hq, bandsMap_toFun hb, LevelBand.level_toFun, LevelBand.level_toFun, singleShift,
    update_self]
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨hm.le_iff_le.1 (show σ.toFun (y - w) ≤ σ.toFun q.1 by rw [h₁]; linarith),
      hm.le_iff_le.1 (show σ.toFun q.1 ≤ σ.toFun (y + w) by rw [h₂]; linarith)⟩
  · rintro ⟨ha, hc⟩
    rw [hσ q.1 ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩

/-- A translated point over the strip has translated coordinates. -/
lemma coords_translate {p : FramedPoint F} (hp : p.proj.1 ∈ (b e).strip (y - w) (y + w)) :
    (b e).coords (framedMap (bandsDiffeomorph hb (singleShift e σ)) p) =
      ((((b e).coords p).1.1 - y, ((b e).coords p).1.2), ((b e).coords p).2) := by
  obtain ⟨hr, hlev⟩ := (b e).mem_strip.1 hp
  have hx : ((b e).coords p).1.1 ∈ Ioo (y - w - 1) (y + w + 1) := by
    obtain ⟨h₁, h₂⟩ : y - w ≤ ((b e).coords p).1.1 ∧ ((b e).coords p).1.1 ≤ y + w := hlev
    exact ⟨by linarith, by linarith⟩
  have hd : deriv σ.toFun ((b e).coords p).1.1 = 1 := by
    rw [(show σ.toFun =ᶠ[𝓝 ((b e).coords p).1.1] fun x => x - y from
      (isOpen_Ioo.eventually_mem hx).mono fun x hx => hσ x (Ioo_subset_Icc_self hx)).deriv_eq]
    simp
  rw [coords_framedMap hb _ hr]
  simp [singleShift, hσ _ (Ioo_subset_Icc_self hx), hd]

variable (hw : 0 < w) (ha : S.a' ≤ y - w) (hc : y + w ≤ S.c')
include hw ha hc

/-- The translated data over the strip are the local part of the data. -/
lemma inside_translated {H : GraphData N} (hH : S.Allows H) :
    {q ∈ (S.translated hb σ hH).support | q.proj.1 ∈ (b e).strip (-w) w} =
      (b e).point '' H.localPart y w := by
  have hsub : Icc (y - w) (y + w) ⊆ Icc S.a S.c := fun x hx =>
    ⟨S.lt_lower.le.trans (ha.trans hx.1), hx.2.trans (hc.trans S.lt_upper.le)⟩
  have hgraph := S.isGraphOn.reshape S.isProper S.isTangle S.lt_lower S.lt_upper hH.proper hH.agree
  rw [translated, StatedTangle.support_map]
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hm⟩
    obtain ⟨k, s, hs, rfl⟩ := (mem_support_ofStrands _).1 hp
    have hm' := (framedMap_mem_centre hb hσ hw.le _).1 hm
    obtain ⟨-, j, hj⟩ := hgraph.covered k s hs ((b e).strip_mono
      (S.lt_lower.le.trans ha) (hc.trans S.lt_upper.le) hm')
    obtain ⟨hr, h₁, h₂⟩ := (b e).mem_strip.1 hm'
    set x := (b e).level (reshapeStrands (b e) S.a S.c S.data H S.strands k s).proj.1
    refine ⟨((x - y, H.place j x), H.vector j x), ⟨j, x - y, ⟨by linarith, by linarith⟩,
      by simp⟩, ?_⟩
    refine Eq.trans ?_ ((b e).point_coords
      ((b e).strip_subset_range _ _ hm))
    rw [coords_translate hb hσ hm', hj]
    rfl
  · rintro ⟨_, ⟨j, x, hx, rfl⟩, rfl⟩
    obtain ⟨k, s, hs, hr, hj⟩ := hgraph.hit j (y + x)
      (hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hl : (b e).level (reshapeStrands (b e) S.a S.c S.data H S.strands k s).proj.1 = y + x :=
      congrArg (fun q => q.1.1) hj
    have hm : (reshapeStrands (b e) S.a S.c S.data H S.strands k s).proj.1 ∈
        (b e).strip (y - w) (y + w) :=
      (b e).mem_strip.2 ⟨hr, hl.symm ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hm' := (framedMap_mem_centre hb hσ hw.le _).2 hm
    refine ⟨⟨_, (mem_support_ofStrands _).2 ⟨k, s, hs, rfl⟩, ?_⟩, ?_⟩
    · refine ((b e).point_coords ((b e).strip_subset_range _ _ hm')).symm.trans ?_
      rw [coords_translate hb hσ hm, hj]
      simp [GraphData.coordsAt]
    · rw [(b e).proj_point]
      exact (b e).mem_strip.2 ⟨⟨_, rfl⟩, by simpa [LevelBand.thick, LevelBand.level_toFun] using hx⟩

/-- Data that differ only about the level give a slice pair. -/
theorem isSlicePair_translated {H H' : GraphData N} (hH : S.Allows H) (hH' : S.Allows H')
    (hHH : H.AgreeOutside H' (y - w) (y + w)) :
    IsSlicePair (b e) w (H.localPart y w) (H'.localPart y w)
      (S.translated hb σ hH) (S.translated hb σ hH') where
  width_pos := hw
  left := S.inside_translated hb hσ hw ha hc hH
  right := S.inside_translated hb hσ hw ha hc hH'
  ends := by
    rw [translated, translated, StatedTangle.statedEnds_map, StatedTangle.statedEnds_map]
    congr 1
    refine congrArg range (funext fun p : Fin S.numArcs × Bool => ?_)
    have h : ∀ {K : GraphData N}, reshapeStrands (b e) S.a S.c S.data K S.strands (.inr p.1)
        (endTime p.2) = S.strands (.inr p.1) (endTime p.2) := fun {K} =>
      reshape_of_notMem fun hm => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        ((b e).isInteriorPoint ((b e).strip_subset_range _ _ hm)) (S.isTangle.end_boundary _ _)
    exact congrArg (fun q : FramedPoint F => (q.proj, S.state p)) (h.trans h.symm)
  outside := by
    have key : ∀ {K K' : GraphData N} (hK : S.Allows K) (hK' : S.Allows K'),
        (∀ j x, x ∉ Icc (y - w) (y + w) → K'.coordsAt j x = K.coordsAt j x) →
        {q ∈ (S.translated hb σ hK).support | q.proj.1 ∉ (b e).strip (-w) w} ⊆
          {q ∈ (S.translated hb σ hK').support | q.proj.1 ∉ (b e).strip (-w) w} := by
      intro K K' hK hK' hKK
      simp only [translated, StatedTangle.support_map]
      rintro q ⟨⟨p, hp, rfl⟩, hm⟩
      obtain ⟨k, s, hs, rfl⟩ := (mem_support_ofStrands _).1 hp
      refine ⟨⟨_, (mem_support_ofStrands _).2 ⟨k, s, hs, rfl⟩, congrArg _ ?_⟩, hm⟩
      have hn := (framedMap_mem_centre hb hσ hw.le _).not.1 hm
      by_cases hin : (S.strands k s).proj.1 ∈ (b e).strip S.a S.c
      · obtain ⟨j, hj, he, -⟩ := S.isGraphOn.coords_reshape S.isProper (G' := K) hs hin
        have he' := reshape_of_mem (G' := K') S.isProper hin
          (congrArg (fun q => q.1.2) hj)
        show reshape (b e) S.a S.c S.data K' _ = reshape (b e) S.a S.c S.data K _
        rw [he, he', hKK j _ fun hx => hn ((S.isGraphOn.reshape_mem_strip_iff S.isProper hs).2
          ((b e).mem_strip.2 ⟨((b e).mem_strip.1 hin).1, hx⟩))]
      · exact (reshape_of_notMem hin).trans (reshape_of_notMem hin).symm
    exact (key hH hH' hHH).antisymm (key hH' hH fun j x hx => (hHH j x hx).symm)

omit hσ hw ha hc in
/-- Data admissible at `y` that differ from other data only about `y` have their value, if every
slice pair with these parts has equal values. -/
theorem value_eq_of_slice {v : StatedTangle F → V} (hP : IsStepInvariant b v) {y w : ℝ} (hw : 0 < w)
    (ha : S.a' ≤ y - w) (hc : y + w ≤ S.c') {H H' : GraphData N} (hH : S.Allows H)
    (hH' : S.Allows H') (hHH : H.AgreeOutside H' (y - w) (y + w)) (hy : H.IsAdmissibleLevel y)
    (hy' : H'.IsAdmissibleLevel y)
    (hslice : ∀ α β, IsAdmissible b (fun _ => 0) α.strands → IsAdmissible b (fun _ => 0) β.strands →
      IsSlicePair (b e) w (H.localPart y w) (H'.localPart y w) α β → v α = v β) :
    S.value hb v y H = S.value hb v y H' := by
  obtain ⟨σ, hσ⟩ := LevelShift.exists_translate y 0 (W := w + 1) (by linarith)
  have hσ' : ∀ x ∈ Icc (y - w - 1) (y + w + 1), σ.toFun x = x - y := fun x hx => by
    rw [hσ x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  have hlev : ∀ i, (singleShift e σ i).toFun (S.levels y i) = 0 := fun i => by
    by_cases hi : i = e
    · subst hi
      simp [singleShift, levels, hσ' y ⟨by linarith, by linarith⟩]
    · simp [singleShift, levels, hi, LevelShift.refl]
  have hyI : y ∈ Icc S.a S.c :=
    ⟨by linarith [S.lt_lower], by linarith [S.lt_upper]⟩
  have hadm : ∀ {K : GraphData N} (hK : S.Allows K), K.IsAdmissibleLevel y →
      IsAdmissible b (fun _ => 0) (S.translated hb σ hK).strands := fun hK hKy => by
    have := isAdmissible_map hb (singleShift e σ) (S.isAdmissible hb hK hyI hKy)
    simpa only [hlev, translated] using this
  have hval : ∀ {K : GraphData N} (hK : S.Allows K), K.IsAdmissibleLevel y →
      S.value hb v y K = v (S.translated hb σ hK) := fun hK hKy => by
    rw [S.value_eq hb v y hK, levelValue_eq hP (S.isAdmissible hb hK hyI hKy) _ hlev, translated]
  rw [hval hH hy, hval hH' hy']
  exact hslice _ _ (hadm hH hy) (hadm hH' hy')
    (S.isSlicePair_translated hb hσ' hw ha hc hH hH' hHH)

end GraphSite

end Canon.Skein

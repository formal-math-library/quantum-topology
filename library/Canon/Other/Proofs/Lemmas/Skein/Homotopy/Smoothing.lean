import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.OuterPiece
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.TwoArcLink

/-!
# Every crossing has its two smoothings

A link that is a crossing in a cube keeps its two outer pieces when the middle of the crossing is
cut out. The pieces are closed up by the arcs of a smoothing, so both smoothings of the crossing
are framed links, and together with the crossing they form a Kauffman triple.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
  {L : FramedLink I M} {σ σ' ε ε' : ℝ} {X Y : ℝ → TangentBundle I M} {S T : ℝ}

/-- Two outer pieces that, with the middle, make up the components through the crossing give the
smoothing once they are closed up by its arcs. -/
lemma exists_agreesWith_of_loops (hφ : IsOpenEmbedding φ) (hL : AgreesWith φ K crossingModel L)
    {u u' v v' a a' b b' : ℝ} (hu : u = 1 ∨ u = -1) (hu' : u' = 1 ∨ u' = -1)
    (hv : v = 1 ∨ v = -1) (hv' : v' = 1 ∨ v' = -1) (ha : |a| ≤ 3 / 4) (ha' : |a'| ≤ 3 / 4)
    (hb : |b| ≤ 3 / 4) (hb' : |b'| ≤ 3 / 4)
    (hX : IsOuterPiece φ L (φ (smoothingPoint u a)) (φ (smoothingPoint u' a')) X S)
    (hY : IsOuterPiece φ L (φ (smoothingPoint v b)) (φ (smoothingPoint v' b')) Y T)
    (hcover : ∀ i, ¬Disjoint (range (L.curve i)) (φ '' smoothingCore) →
      range (L.band i) ⊆ X '' Icc 0 S ∪ Y '' Icc 0 T ∪ localPiece φ (crossingModel ∩ smoothingCore))
    {n : ℕ} {P : Fin n → ℝ → TangentBundle I M} {U : Fin n → ℝ}
    (hP : ∀ k, IsBandPath (P k) (U k)) (hclose : ∀ k, (fun t => P k (U k + t)) =ᶠ[𝓝 0] P k)
    (hdisj : Pairwise fun k l => Disjoint ((fun t => (P k t).proj) '' Icc 0 (U k))
      ((fun t => (P l t).proj) '' Icc 0 (U l)))
    (himg : ⋃ k, P k '' Icc 0 (U k) = (smoothingBand φ (-1) '' Icc (-(3 / 4)) (3 / 4) ∪
      smoothingBand φ 1 '' Icc (-(3 / 4)) (3 / 4)) ∪ (X '' Icc 0 S ∪ Y '' Icc 0 T)) :
    ∃ LA : FramedLink I M, AgreesWith φ K smoothingModelA LA := by
  classical
  set A : Set (TangentBundle I M) := smoothingBand φ (-1) '' Icc (-(3 / 4)) (3 / 4) ∪
    smoothingBand φ 1 '' Icc (-(3 / 4)) (3 / 4) with hA
  have hAeq : A = localPiece φ (smoothingModelA ∩ smoothingCore) := by
    rw [localPiece, inter_eq_left.2 (inter_subset_right.trans smoothingCore_subset),
      smoothingModelA_core, image_union, image_image, image_image]
    rfl
  have hAcore : ∀ z ∈ A, z.proj ∈ φ '' smoothingCore := fun z hz => by
    rw [hAeq] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact mem_image_of_mem φ hq.1.2
  have hmeet : ∀ z ∈ X '' Icc 0 S ∪ Y '' Icc 0 T, ∃ i,
      ¬Disjoint (range (L.curve i)) (φ '' smoothingCore) ∧ z ∈ range (L.band i) := by
    rintro _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
    exacts [hX.mem.imp fun i h => ⟨h.1, h.2 t⟩, hY.mem.imp fun i h => ⟨h.1, h.2 t⟩]
  have hend : ∀ {Z : ℝ → TangentBundle I M} {W c d e f : ℝ}, (c = 1 ∨ c = -1) → |d| ≤ 3 / 4 →
      (e = 1 ∨ e = -1) → |f| ≤ 3 / 4 →
      IsOuterPiece φ L (φ (smoothingPoint c d)) (φ (smoothingPoint e f)) Z W →
      ∀ t ∈ Icc 0 W, (Z t).proj ∈ φ '' smoothingCore → Z t ∈ A := by
    intro Z W c d e f hc hd he hf hZ t ht hmem
    have key : ∀ {σ w}, (σ = 1 ∨ σ = -1) → |w| ≤ 3 / 4 →
        (Z t).proj = φ (smoothingPoint σ w) → Z t ∈ A := by
      intro σ w hσ hw hp
      have hz := (eq_tangentMap_of_mem_support hφ hL (hZ.mem_support t)
        (smoothingCore_subset (smoothingPoint_mem_core hσ hw)) hp).2
      rcases hσ with rfl | rfl
      exacts [.inr ⟨w, abs_le.1 hw, hz.symm⟩, .inl ⟨w, abs_le.1 hw, hz.symm⟩]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact key hc hd hZ.source
    rcases eq_or_lt_of_le ht.2 with rfl | hW
    · exact key he hf hZ.target
    exact absurd hmem (hZ.avoid t ⟨h0, hW⟩)
  -- the other components stay
  let J := {i // Disjoint (range (L.curve i)) (φ '' smoothingCore)} ⊕ Fin n
  let Q : J → ℝ → TangentBundle I M := Sum.elim (fun i => L.band i.1) P
  let V : J → ℝ := Sum.elim (fun _ => 1) U
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hQ : ∀ k, IsBandPath (Q k) (V k) := by
    rintro (⟨i, hi⟩ | k)
    · refine ⟨one_pos, fun t _ => L.isFramedLinkBand.isBandAt i t, fun s hs t ht h => ?_⟩
      exact (isCircuit_curveMap L i).eq_of_mem_Ico (a := 0) (by simpa [V] using hs)
        (by simpa [V] using ht) h
    · exact hP k
  have hQclose : ∀ k, (fun t => Q k (V k + t)) =ᶠ[𝓝 0] Q k := by
    rintro (⟨i, hi⟩ | k)
    · refine .of_forall fun t => ?_
      show L.band i (1 + t) = L.band i t
      rw [add_comm]; exact L.isFramedLinkBand.periodic i t
    · exact hclose k
  have hother : ∀ (i : {i // Disjoint (range (L.curve i)) (φ '' smoothingCore)}) k,
      Disjoint ((fun t => (L.band i.1 t).proj) '' Icc 0 1)
        ((fun t => (P k t).proj) '' Icc 0 (U k)) := by
    intro i k
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, -, rfl⟩ ⟨t, ht, h⟩
    rcases himg.subset (mem_iUnion.2 ⟨k, mem_image_of_mem (P k) ht⟩) with hm | hm
    · exact i.2.notMem_of_mem_left ⟨s, rfl⟩
        ((show (P k t).proj = L.curve i.1 s from h) ▸ hAcore _ hm)
    · obtain ⟨j, hj, r, hr⟩ := hmeet _ hm
      obtain rfl := (L.isFramedLinkBand.injective i.1 j s r
        (h.symm.trans (congrArg (fun p => p.proj) hr.symm))).1
      exact hj i.2
  have hQdisj : Pairwise fun k l => Disjoint ((fun t => (Q k t).proj) '' Icc 0 (V k))
      ((fun t => (Q l t).proj) '' Icc 0 (V l)) := by
    rintro (i | k) (j | l) hne
    · exact (L.disjoint_range_curve fun h => hne (congrArg Sum.inl (Subtype.ext h))).mono
        (image_subset_range _ _) (image_subset_range _ _)
    · exact hother i l
    · exact (hother j k).symm
    · exact hdisj fun h => hne (congrArg Sum.inr h)
  obtain ⟨LA, hLA⟩ := exists_framedLink_of_loops (P := fun m => Q (e.symm m))
    (T := fun m => V (e.symm m)) (fun m => hQ _) (fun m => hQclose _)
    fun m m' hm => hQdisj (e.symm.injective.ne hm)
  refine ⟨LA, hL.1, ?_⟩
  have hsupp : LA.support =
      (⋃ i : {i // Disjoint (range (L.curve i)) (φ '' smoothingCore)}, range (L.band i.1)) ∪
        (A ∪ (X '' Icc 0 S ∪ Y '' Icc 0 T)) := by
    rw [hLA, e.symm.surjective.iUnion_comp (g := fun k => Q k '' Icc 0 (V k)), iUnion_sum, ← himg]
    congr 1
    refine iUnion_congr fun i => ?_
    have := (L.isFramedLinkBand.periodic i.1).image_Icc one_pos 0
    simpa [Q, V] using this
  have hout : ∀ q ∈ crossingModel ∩ modelBox, q ∉ smoothingCore →
      q ∈ smoothingModelA ∩ modelBox := fun q hq hc =>
    (crossingModel_diff_core.subset ⟨hq, hc⟩).1
  rw [hsupp]
  refine subset_antisymm ?_ ?_
  · have hold : ∀ z ∈ L.support, z.proj ∉ φ '' smoothingCore →
        z ∈ K ∪ localPiece φ smoothingModelA := fun z hz hc => by
      rcases hL.2.subset hz with hK | ⟨q, hq, rfl⟩
      · exact .inl hK
      · exact .inr ⟨q, hout q hq fun h => hc (mem_image_of_mem φ h), rfl⟩
    rintro z (hz | hz | hz)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact hold _ (mem_iUnion.2 ⟨i.1, t, rfl⟩) (i.2.notMem_of_mem_left ⟨t, rfl⟩)
    · rw [hAeq] at hz
      exact .inr (image_mono (inter_subset_inter_left _ inter_subset_left) hz)
    · by_cases hc : z.proj ∈ φ '' smoothingCore
      · have : z ∈ A := by
          rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          exacts [hend hu ha hu' ha' hX t ht hc, hend hv hb hv' hb' hY t ht hc]
        rw [hAeq] at this
        exact .inr (image_mono (inter_subset_inter_left _ inter_subset_left) this)
      · obtain ⟨i, -, hi⟩ := hmeet z hz
        exact hold z (mem_iUnion.2 ⟨i, hi⟩) hc
  · have hold : ∀ z ∈ L.support, z ∉ localPiece φ (crossingModel ∩ smoothingCore) →
        z ∈ (⋃ i : {i // Disjoint (range (L.curve i)) (φ '' smoothingCore)}, range (L.band i.1)) ∪
          (A ∪ (X '' Icc 0 S ∪ Y '' Icc 0 T)) := fun z hz hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      by_cases hd : Disjoint (range (L.curve i)) (φ '' smoothingCore)
      · exact .inl (mem_iUnion.2 ⟨⟨i, hd⟩, hi⟩)
      · exact .inr (.inr ((hcover i hd hi).resolve_right hc))
    rintro z (hK | ⟨q, hq, rfl⟩)
    · refine hold z (hL.2.symm.subset (.inl hK)) ?_
      rintro ⟨q, hq, rfl⟩
      exact hL.1.notMem_of_mem_left (mem_image_of_mem _ hK) (mem_image_of_mem φ hq.2)
    · by_cases hc : q ∈ smoothingCore
      · refine .inr (.inl ?_)
        rw [hAeq]
        exact ⟨q, ⟨⟨hq.1, hc⟩, hq.2⟩, rfl⟩
      · refine hold _ (hL.2.symm.subset
          (.inr ⟨q, ⟨(crossingModel_diff_core.symm.subset ⟨hq, hc⟩).1.1,
          hq.2⟩, rfl⟩)) ?_
        rintro ⟨q', hq', h⟩
        have e : q' = q := hφ.injective (congrArg (fun p => p.proj) h)
        exact hc (e ▸ hq'.1.2)

/-- A piece of a component between two times, outside the middle of the crossing. -/
lemma isOuterPiece_band {i : Fin L.numComponents} {b d : ℝ} (hbd : b < d) (hd : d < b + 1)
    (hmeet : ¬Disjoint (range (L.curve i)) (φ '' smoothingCore))
    (havoid : ∀ t ∈ Ioo b d, L.curve i t ∉ φ '' smoothingCore) :
    IsOuterPiece φ L (L.curve i b) (L.curve i d) (fun t => L.band i (b + t)) (d - b) where
  pos := sub_pos.2 hbd
  band t := by
    have := (L.isFramedLinkBand.isBandAt i (b + 1 * t)).comp_affine one_ne_zero
    simpa using this
  mem := ⟨i, hmeet, fun t => mem_range_self _⟩
  source := by simp [FramedLink.curve]
  target := by simp [FramedLink.curve]
  injOn s hs t ht e := by
    have := (isCircuit_curveMap L i).eq_of_mem_Ico (a := b) (s := b + s) (t := b + t)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ e
    linarith
  avoid t ht := havoid (b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma image_band_piece (i : Fin L.numComponents) (b d : ℝ) :
    (fun t => L.band i (b + t)) '' Icc 0 (d - b) = L.band i '' Icc b d := by
  rw [← image_image (L.band i) (fun t => b + t), image_const_add_Icc, add_zero, add_sub_cancel]

variable [T2Space M]

/-- An arc inside a link is an interval of one of its components. -/
lemma exists_interval (δ : C(ℝ, M)) (hδ : InjOn δ (Icc 0 1)) (hsub : δ '' Icc 0 1 ⊆ L.image) :
    ∃ (i : Fin L.numComponents) (a b : ℝ), a < b ∧ b < a + 1 ∧
      L.curve i '' Icc a b = δ '' Icc 0 1 ∧
      (L.curve i a = δ 0 ∧ L.curve i b = δ 1 ∨ L.curve i a = δ 1 ∧ L.curve i b = δ 0) := by
  obtain ⟨i, hi⟩ := exists_component L ((nonempty_Icc.2 zero_le_one).image _)
    (isPreconnected_Icc.image _ δ.continuous.continuousOn) hsub
  obtain ⟨a, ha⟩ := hi ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨θ, hθ0, hθ, himg, hne, hlo, hhi⟩ :=
    (isCircuit_curveMap L i).exists_lift_arc δ hδ hi ha
  have hc : L.curve i '' uIcc a (θ 1) = δ '' Icc 0 1 := by
    rw [← himg, image_image]
    exact image_congr hθ
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, θ 1, a, h, by linarith, by rwa [uIcc_of_ge h.le] at hc,
      .inr ⟨hθ 1 ⟨zero_le_one, le_rfl⟩, ha⟩⟩
  · exact ⟨i, a, θ 1, h, hhi, by rwa [uIcc_of_le h.le] at hc,
      .inl ⟨ha, hθ 1 ⟨zero_le_one, le_rfl⟩⟩⟩

/-- A crossing in any embedded cube has its A-smoothing. -/
theorem exists_agreesWith_smoothingModelA (hφ : IsOpenEmbedding φ) (hs : ContMDiff (𝓡 3) I ∞ φ)
    (hi : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (hL : AgreesWith φ K crossingModel L) :
    ∃ LA : FramedLink I M, AgreesWith φ K smoothingModelA LA := by
  let r : C(ℝ, ℝ) := ⟨fun s => 1 / 8 + 3 / 4 * s, by fun_prop⟩
  let δ : C(ℝ, EuclideanSpace ℝ (Fin 3)) → C(ℝ, M) := fun α =>
    (⟨φ, hφ.continuous⟩ : C(EuclideanSpace ℝ (Fin 3), M)).comp (α.comp r)
  have hr : r '' Icc 0 1 = Icc (1 / 8) (7 / 8) := by
    show (fun s => 1 / 8 + 3 / 4 * s) '' Icc (0 : ℝ) 1 = _
    rw [← image_image (fun x => (1 / 8 : ℝ) + x) (fun s => 3 / 4 * s),
      image_mul_left_Icc (by norm_num) zero_le_one, image_const_add_Icc]
    norm_num
  have hδimg : ∀ α, δ α '' Icc 0 1 = φ '' (α '' Icc (1 / 8) (7 / 8)) := fun α => by
    rw [show (δ α : ℝ → M) = φ ∘ α ∘ r from rfl, image_comp, image_comp, hr]
  have hcross : crossingModel ∩ smoothingCore =
      overArc '' Icc (1 / 8) (7 / 8) ∪ underArc '' Icc (1 / 8) (7 / 8) := by
    ext p
    constructor
    · rintro ⟨hp, hc⟩
      rcases crossingModel_inter_modelBox.subset ⟨hp, smoothingCore_subset hc⟩ with
        ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
      · refine .inl ⟨x, ?_, rfl⟩
        obtain ⟨h1, h2⟩ := abs_le.1 hc.1
        simp [overArc] at h1 h2
        constructor <;> linarith
      · refine .inr ⟨x, ?_, rfl⟩
        obtain ⟨h1, h2⟩ := abs_le.1 hc.2.1
        simp [underArc] at h1 h2
        constructor <;> linarith
    · have hmem : ∀ x ∈ Icc (1 / 8 : ℝ) (7 / 8), |2 * x - 1| ≤ 3 / 4 := fun x hx =>
        abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;>
        refine ⟨(crossingModel_inter_modelBox.symm.subset ?_).1, ?_⟩
      · exact .inl (mem_image_of_mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      · refine ⟨hmem x hx, by norm_num [overArc], ?_⟩
        show |bend ((2 * x - 1) ^ 2)| < 1
        rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le ((2 * x - 1) ^ 2)]
      · exact .inr (mem_image_of_mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      · exact ⟨by norm_num [underArc], hmem x hx, by norm_num [underArc]⟩
  have himage : L.image ∩ φ '' smoothingCore = δ overArc '' Icc 0 1 ∪ δ underArc '' Icc 0 1 := by
    rw [hδimg, hδimg, ← image_union, ← hcross, image_of_agreesWith hL, union_inter_distrib_right,
      (hL.1.mono_right (image_mono smoothingCore_subset)).inter_eq, empty_union,
      ← image_inter hφ.injective, inter_assoc, inter_eq_right.2 smoothingCore_subset]
  have hαsub : δ overArc '' Icc 0 1 ⊆ L.image := fun x hx => (himage.symm.subset (.inl hx)).1
  have hβsub : δ underArc '' Icc 0 1 ⊆ L.image := fun x hx => (himage.symm.subset (.inr hx)).1
  have hdisj : Disjoint (δ overArc '' Icc 0 1) (δ underArc '' Icc 0 1) := by
    rw [hδimg, hδimg, disjoint_image_iff hφ.injective]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    have h0 := congrArg (· 0) e; have h2 := congrArg (· 2) e
    simp [overArc, underArc] at h0 h2
    rw [← h0, zero_pow two_ne_zero] at h2
    exact (bend_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne h2
  obtain ⟨i, a, b, hab, hba, hio, hends⟩ := exists_interval (δ overArc)
    (fun x _ y _ e => by
      have := congrArg (· 0) (hφ.injective e)
      simp [overArc, r] at this
      linarith) hαsub
  obtain ⟨j, c, d, hcd, hdc, hju, hends'⟩ := exists_interval (δ underArc)
    (fun x _ y _ e => by
      have := congrArg (· 1) (hφ.injective e)
      simp [underArc, r] at this
      linarith) hβsub
  have hw : ∀ {s : ℝ}, s = 1 ∨ s = -1 → smoothingWidth (s * (3 / 4)) = 3 / 4 := fun hs => by
    rw [smoothingWidth_of_half_le_abs] <;> rcases hs with rfl | rfl <;> norm_num
  have hb9 : ∀ x : ℝ, 1 / 4 ≤ x → bend x = 0 := fun x hx => bend_eq_zero hx
  have hδ0 : δ overArc 0 = φ (smoothingPoint (-1) (-1 * (3 / 4))) ∧
      δ overArc 1 = φ (smoothingPoint 1 (1 * (3 / 4))) ∧
      δ underArc 0 = φ (smoothingPoint 1 (-1 * (3 / 4))) ∧
      δ underArc 1 = φ (smoothingPoint (-1) (1 * (3 / 4))) := by
    refine ⟨congrArg φ ?_, congrArg φ ?_, congrArg φ ?_, congrArg φ ?_⟩ <;>
      (ext k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smoothingPoint_zero,
          smoothingPoint_one, smoothingPoint_two, hw (.inl rfl), hw (.inr rfl)] <;>
        simp [overArc, underArc, r] <;> norm_num <;> exact hb9 _ (by norm_num))
  obtain ⟨s, hs', hca, hcb⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      L.curve i a = φ (smoothingPoint s (s * (3 / 4))) ∧
      L.curve i b = φ (smoothingPoint (-s) (-s * (3 / 4))) := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨-1, .inr rfl, h1.trans hδ0.1, by rw [h2, hδ0.2.1]; norm_num⟩
    · exact ⟨1, .inl rfl, h1.trans hδ0.2.1, by rw [h2, hδ0.1]⟩
  obtain ⟨q, hq, hqc, hqd⟩ : ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
      L.curve j c = φ (smoothingPoint q (-q * (3 / 4))) ∧
      L.curve j d = φ (smoothingPoint (-q) (q * (3 / 4))) := by
    rcases hends' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, .inl rfl, h1.trans hδ0.2.2.1, h2.trans hδ0.2.2.2⟩
    · exact ⟨-1, .inr rfl, by rw [h1, hδ0.2.2.2]; norm_num, by rw [h2, hδ0.2.2.1]; norm_num⟩
  have hns : -s = 1 ∨ -s = -1 := by rcases hs' with rfl | rfl <;> norm_num
  have hnq : -q = 1 ∨ -q = -1 := by rcases hq with rfl | rfl <;> norm_num
  have hle : ∀ {x : ℝ}, x = 1 ∨ x = -1 → |x * (3 / 4)| ≤ 3 / 4 := fun hx => by
    rcases hx with rfl | rfl <;> norm_num
  have hval : ∀ k t, L.curve k t ∈ φ '' smoothingCore →
      L.curve k t ∈ L.curve i '' Icc a b ∪ L.curve j '' Icc c d := fun k t ht => by
    rw [hio, hju]; exact himage.subset ⟨L.proj_band_mem_image k t, ht⟩
  have hlocal : ∀ k t, L.curve k t ∈ L.curve i '' Icc a b ∪ L.curve j '' Icc c d →
      L.band k t ∈ localPiece φ (crossingModel ∩ smoothingCore) := fun k t ht => by
    rw [hio, hju, ← himage] at ht
    obtain ⟨p, hp, e⟩ := ht.2
    obtain ⟨h1, h2⟩ := eq_tangentMap_of_mem_support hφ hL (mem_iUnion.2 ⟨k, t, rfl⟩)
      (smoothingCore_subset hp) e.symm
    exact ⟨p, ⟨⟨h1, hp⟩, smoothingCore_subset hp⟩, h2.symm⟩
  have hmeet : ∀ {k : Fin L.numComponents} {t : ℝ},
      L.curve k t ∈ L.curve i '' Icc a b ∪ L.curve j '' Icc c d →
      ¬Disjoint (range (L.curve k)) (φ '' smoothingCore) := fun {k t} ht hd => by
    rw [hio, hju, ← himage] at ht
    exact hd.notMem_of_mem_left (mem_range_self t) ht.2
  have hmi := hmeet (k := i) (t := a) (.inl (mem_image_of_mem _ ⟨le_rfl, hab.le⟩))
  have hmj := hmeet (k := j) (t := c) (.inr (mem_image_of_mem _ ⟨le_rfl, hcd.le⟩))
  have hend1 : L.curve i (a + 1) = L.curve i a := L.periodic_curve i a
  have hproj : ∀ k x y, (fun t => (L.band k (x + t)).proj) '' Icc 0 (y - x) =
      L.curve k '' Icc x y := fun k x y => by
    show (fun t => L.curve k (x + t)) '' _ = _
    rw [← image_image (L.curve k) (fun t => x + t), image_const_add_Icc, add_zero, add_sub_cancel]
  rcases eq_or_ne i j with rfl | hij
  · -- both strands on one component
    obtain ⟨m, hm, hqc', hqd', hju'⟩ : ∃ m, m ∈ Ico a (a + 1) ∧
        L.curve i m = L.curve i c ∧ L.curve i (m + (d - c)) = L.curve i d ∧
        L.curve i '' Icc m (m + (d - c)) = L.curve i '' Icc c d := by
      refine ⟨c - ⌊c - a⌋, ⟨by linarith [Int.floor_le (c - a)],
        by linarith [Int.lt_floor_add_one (c - a)]⟩, ?_, ?_, ?_⟩
      · simpa using (L.periodic_curve i).sub_int_mul_eq (n := ⌊c - a⌋) (x := c)
      · rw [show c - (⌊c - a⌋ : ℝ) + (d - c) = d - ⌊c - a⌋ * 1 by ring]
        exact (L.periodic_curve i).sub_int_mul_eq _
      · rw [show c - (⌊c - a⌋ : ℝ) + (d - c) = d - ⌊c - a⌋ by ring, ← image_sub_const_Icc,
          image_image]
        exact image_congr fun x _ => by
          simpa using (L.periodic_curve i).sub_int_mul_eq (n := ⌊c - a⌋) (x := x)
    have hsep : ∀ t ∈ Icc a b, ∀ t' ∈ Icc m (m + (d - c)), L.curve i t ≠ L.curve i t' :=
      fun t ht t' ht' e => hdisj.notMem_of_mem_left (hio ▸ mem_image_of_mem _ ht)
        (hju ▸ hju' ▸ e ▸ mem_image_of_mem _ ht')
    have hbm : b < m := lt_of_not_ge fun h => hsep m ⟨hm.1, h⟩ m ⟨le_rfl, by linarith⟩ rfl
    have hn : m + (d - c) < a + 1 := lt_of_not_ge fun h =>
      hsep a ⟨le_rfl, hab.le⟩ (a + 1) ⟨hm.2.le, h⟩ hend1.symm
    have havoid : ∀ t ∈ Ico a (a + 1), t ∉ Icc a b → t ∉ Icc m (m + (d - c)) →
        L.curve i t ∉ φ '' smoothingCore := fun t ht h1 h2 hmem => by
      rcases hval i t hmem with ⟨t', ht', e⟩ | h
      · exact h1 ((isCircuit_curveMap L i).eq_of_mem_Ico ⟨ht'.1, by linarith [ht'.2]⟩ ht e ▸ ht')
      · obtain ⟨t', ht', e⟩ := hju'.symm.subset h
        exact h2 ((isCircuit_curveMap L i).eq_of_mem_Ico
          ⟨by linarith [ht'.1, hm.1], by linarith [ht'.2]⟩ ht e ▸ ht')
    have hX := isOuterPiece_band (φ := φ) (i := i) hbm (by linarith [hm.2]) hmi fun t ht =>
      havoid t ⟨by linarith [ht.1], by linarith [ht.2, hm.2]⟩ (fun h => by linarith [ht.1, h.2])
        fun h => by linarith [ht.2, h.1]
    have hY := isOuterPiece_band (φ := φ) (i := i) hn (by linarith [hm.1, hab]) hmi fun t ht =>
      havoid t ⟨by linarith [ht.1, hm.1], ht.2⟩ (fun h => by linarith [ht.1, h.2])
        fun h => by linarith [ht.1, h.2]
    rw [hcb, hqc', hqc] at hX
    rw [hqd', hqd, hend1, hca] at hY
    have hXY : Disjoint ((fun t => (L.band i (b + t)).proj) '' Icc 0 (m - b))
        ((fun t => (L.band i (m + (d - c) + t)).proj) '' Icc 0 (a + 1 - (m + (d - c)))) := by
      rw [hproj, hproj]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      have := (isCircuit_curveMap L i).eq_of_mem_Ico (a := b)
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ⟨ht.1, by linarith [ht.2, hm.2]⟩ e
      linarith [ht.2, ht'.1]
    have hcover : ∀ k, ¬Disjoint (range (L.curve k)) (φ '' smoothingCore) →
        range (L.band k) ⊆ L.band i '' Icc b m ∪ L.band i '' Icc (m + (d - c)) (a + 1) ∪
          localPiece φ (crossingModel ∩ smoothingCore) := fun k hk => by
      obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := Set.not_disjoint_iff.1 hk
      have hki : k = i := by
        rcases hval k t₀ ht₀ with ⟨t', -, e⟩ | ⟨t', -, e⟩ <;>
          exact (L.isFramedLinkBand.injective k i t₀ t' e.symm).1
      rw [hki]
      rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht', e⟩ := (L.isFramedLinkBand.periodic i).exists_mem_Ico one_pos t a
      rw [e]
      rcases le_or_gt t' b with h1 | h1
      · exact .inr (hlocal i t' (.inl (mem_image_of_mem _ ⟨ht'.1, h1⟩)))
      rcases le_or_gt t' m with h2 | h2
      · exact .inl (.inl (mem_image_of_mem _ ⟨h1.le, h2⟩))
      rcases le_or_gt t' (m + (d - c)) with h3 | h3
      · exact .inr (hlocal i t' (.inr (hju'.subset (mem_image_of_mem _ ⟨h2.le, h3⟩))))
      · exact .inl (.inr (mem_image_of_mem _ ⟨h3.le, ht'.2.le⟩))
    rw [← image_band_piece i b m, ← image_band_piece i (m + (d - c)) (a + 1)] at hcover
    obtain rfl | rfl : q = -s ∨ q = s := by
      rcases hq with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num
    · obtain ⟨n, P, U, hP, hcl, hdP, himg⟩ := exists_two_loops (ε := s) (ε' := s) hφ hs hi hL
        hns hs' hs' (by simpa using hX) (by simpa using hY) hXY
      exact exists_agreesWith_of_loops hφ hL hns
        (by simpa using hns) (by simpa using hs') (by simpa using hs') (hle hns)
        (by simpa using hle hs') (by simpa using hle hns) (hle hs') hX hY hcover hP hcl hdP himg
    · have hX' : IsOuterPiece φ L (φ (smoothingPoint (-q) (-q * (3 / 4))))
          (φ (smoothingPoint (- -q) (-q * (3 / 4)))) (fun t => L.band i (b + t)) (m - b) := by
        simpa using hX
      obtain ⟨Y', hY', hYi⟩ : ∃ Y', IsOuterPiece φ L (φ (smoothingPoint (- -q) (- -q * (3 / 4))))
          (φ (smoothingPoint (-q) (q * (3 / 4)))) Y' (a + 1 - (m + (d - c))) ∧
          Y' '' Icc 0 (a + 1 - (m + (d - c))) =
            (fun t => L.band i (m + (d - c) + t)) '' Icc 0 (a + 1 - (m + (d - c))) :=
        ⟨_, by simpa using hY.reverse, image_reverse _ _⟩
      obtain ⟨P, U, hP, hcl, himg⟩ := exists_loop hφ hs hi hL hns hq hnq hX' hY' (by
        rwa [← image_image Bundle.TotalSpace.proj Y', hYi, image_image])
      rw [← hYi] at hcover
      exact exists_agreesWith_of_loops hφ hL hns (by simpa using hq) (by simpa using hq) hnq
        (hle hnq) (hle hnq) (by simpa using hle hq) (hle hq) hX' hY' hcover (n := 1)
        (P := fun _ => P) (U := fun _ => U) (fun _ => hP)
        (fun _ => hcl) (fun k l h => absurd (Subsingleton.elim k l) h) (by rw [iUnion_const, himg])
  · -- the strands on two components
    have havoidi : ∀ t ∈ Ioo b (a + 1), L.curve i t ∉ φ '' smoothingCore := fun t ht hmem => by
      rcases hval i t hmem with ⟨t', ht', e⟩ | ⟨t', -, e⟩
      · have := (isCircuit_curveMap L i).eq_of_mem_Ico (a := a) ⟨ht'.1, by linarith [ht'.2]⟩
          ⟨by linarith [ht.1], ht.2⟩ e
        linarith [ht.1, ht'.2]
      · exact hij (L.isFramedLinkBand.injective i j t t' e.symm).1
    have havoidj : ∀ t ∈ Ioo d (c + 1), L.curve j t ∉ φ '' smoothingCore := fun t ht hmem => by
      rcases hval j t hmem with ⟨t', -, e⟩ | ⟨t', ht', e⟩
      · exact hij (L.isFramedLinkBand.injective i j t' t e).1
      · have := (isCircuit_curveMap L j).eq_of_mem_Ico (a := c) ⟨ht'.1, by linarith [ht'.2]⟩
          ⟨by linarith [ht.1], ht.2⟩ e
        linarith [ht.1, ht'.2]
    have hX := isOuterPiece_band (φ := φ) (i := i) hba (by linarith) hmi havoidi
    have hY := isOuterPiece_band (φ := φ) (i := j) hdc (by linarith) hmj havoidj
    rw [hcb, hend1, hca] at hX
    rw [hqd, L.periodic_curve j c, hqc] at hY
    have hXY : Disjoint ((fun t => (L.band i (b + t)).proj) '' Icc 0 (a + 1 - b))
        ((fun t => (L.band j (d + t)).proj) '' Icc 0 (c + 1 - d)) := by
      rw [hproj, hproj]
      exact (L.disjoint_range_curve hij).mono (image_subset_range _ _) (image_subset_range _ _)
    have hcover : ∀ k, ¬Disjoint (range (L.curve k)) (φ '' smoothingCore) →
        range (L.band k) ⊆ L.band i '' Icc b (a + 1) ∪ L.band j '' Icc d (c + 1) ∪
          localPiece φ (crossingModel ∩ smoothingCore) := fun k hk => by
      obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := Set.not_disjoint_iff.1 hk
      rintro _ ⟨t, rfl⟩
      rcases hval k t₀ ht₀ with ⟨t', -, e⟩ | ⟨t', -, e⟩
      · obtain rfl := (L.isFramedLinkBand.injective k i t₀ t' e.symm).1
        obtain ⟨u', hu', e'⟩ := (L.isFramedLinkBand.periodic k).exists_mem_Ico one_pos t a
        rw [e']
        rcases le_or_gt u' b with h1 | h1
        · exact .inr (hlocal k u' (.inl (mem_image_of_mem _ ⟨hu'.1, h1⟩)))
        · exact .inl (.inl (mem_image_of_mem _ ⟨h1.le, hu'.2.le⟩))
      · obtain rfl := (L.isFramedLinkBand.injective k j t₀ t' e.symm).1
        obtain ⟨u', hu', e'⟩ := (L.isFramedLinkBand.periodic k).exists_mem_Ico one_pos t c
        rw [e']
        rcases le_or_gt u' d with h1 | h1
        · exact .inr (hlocal k u' (.inr (mem_image_of_mem _ ⟨hu'.1, h1⟩)))
        · exact .inl (.inr (mem_image_of_mem _ ⟨h1.le, hu'.2.le⟩))
    rw [← image_band_piece i b (a + 1), ← image_band_piece j d (c + 1)] at hcover
    obtain ⟨Y', hY', hYi⟩ : ∃ Y', IsOuterPiece φ L (φ (smoothingPoint s (-s * (3 / 4))))
        (φ (smoothingPoint (-s) (s * (3 / 4)))) Y' (c + 1 - d) ∧
        Y' '' Icc 0 (c + 1 - d) = (fun t => L.band j (d + t)) '' Icc 0 (c + 1 - d) := by
      obtain rfl | rfl : q = -s ∨ q = s := by
        rcases hq with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num
      · exact ⟨_, by simpa using hY, rfl⟩
      · exact ⟨_, hY.reverse, image_reverse (fun t => L.band j (d + t)) _⟩
    have hX' : IsOuterPiece φ L (φ (smoothingPoint (-s) (-s * (3 / 4))))
        (φ (smoothingPoint (- -s) (s * (3 / 4)))) (fun t => L.band i (b + t)) (a + 1 - b) := by
      simpa using hX
    have hY'' : IsOuterPiece φ L (φ (smoothingPoint (- -s) (-s * (3 / 4))))
        (φ (smoothingPoint (-s) (s * (3 / 4)))) Y' (c + 1 - d) := by simpa using hY'
    obtain ⟨P, U, hP, hcl, himg⟩ := exists_loop hφ hs hi hL hns hs' hs' hX' hY'' (by
      rwa [← image_image Bundle.TotalSpace.proj (Y'), hYi, image_image])
    rw [← hYi] at hcover
    exact exists_agreesWith_of_loops hφ hL hns (by simpa using hs') (by simpa using hs') hns
      (hle hns) (hle hs') (hle hns) (hle hs') hX' hY'' hcover (n := 1) (P := fun _ => P)
      (U := fun _ => U) (fun _ => hP) (fun _ => hcl) (fun k l h => absurd (Subsingleton.elim k l) h)
      (by rw [iUnion_const, himg])

end Canon.Skein

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
  {L : FramedLink I M}

omit [IsManifold I ∞ M] in
/-- A linear change of coordinates that fixes the vertical vector moves the local pieces. -/
lemma localPiece_comp (hs : ContMDiff (𝓡 3) I ∞ φ)
    (ℓ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) (hv : ℓ vertical = vertical)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hbox : ℓ ⁻¹' modelBox = modelBox) :
    localPiece (I := I) (φ ∘ ℓ) S = localPiece φ (ℓ '' S) := by
  have hℓ : ∀ p, tangentMap (𝓡 3) (𝓡 3) ℓ ⟨p, vertical⟩ =
      (⟨ℓ p, vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun p => by
    have h : mfderiv (𝓡 3) (𝓡 3) ℓ p vertical = vertical := by
      rw [mfderiv_eq_fderiv, ℓ.fderiv]
      exact hv
    exact congrArg (Bundle.TotalSpace.mk (ℓ p)) h
  rw [localPiece, localPiece, show ℓ '' S ∩ modelBox = ℓ '' (S ∩ modelBox) by
      rw [← image_inter_preimage, hbox],
    image_image, tangentMap_comp (hs.mdifferentiable (by simp))
      (ℓ.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp))]
  exact image_congr fun p _ => by rw [comp_apply, hℓ]

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M}

/-- A crossing in a positively embedded cube forms a Kauffman triple with two framed links. -/
theorem exists_kauffmanTriple (hφ : IsPositiveEmbedding o φ)
    (hL : AgreesWith φ K crossingModel L) :
    ∃ LA LB : FramedLink I M,
      AgreesWith φ K smoothingModelA LA ∧ AgreesWith φ K smoothingModelB LB := by
  obtain ⟨LA, hA⟩ := exists_agreesWith_smoothingModelA hφ.1 hφ.2.1
    (fun p => (hφ.bijective_mfderiv p).injective) hL
  have hs : ContMDiff (𝓡 3) I ∞ (φ ∘ mirror) := hφ.2.1.comp mirror.contDiff.contMDiff
  have hv : mirror vertical = vertical := by ext i; fin_cases i <;> simp [vertical]
  have himg : (φ ∘ mirror) '' modelBox = φ '' modelBox := by
    conv_lhs => rw [image_comp, ← mirror_preimage_modelBox,
      image_preimage_eq _ mirror.surjective]
  have hcross : mirror '' crossingModel = crossingModel := by
    conv_lhs => rw [← mirror_preimage_crossingModel]
    exact image_preimage_eq _ mirror.surjective
  have hopen : IsOpenEmbedding (φ ∘ mirror) := hφ.1.comp mirror.toHomeomorph.isOpenEmbedding
  obtain ⟨LB, hB⟩ := exists_agreesWith_smoothingModelA hopen
    hs (fun p => by
      rw [mfderiv_comp p (hφ.2.1.mdifferentiableAt (by simp))
        (mirror.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
      refine (hφ.bijective_mfderiv _).injective.comp ?_
      rw [mfderiv_eq_fderiv, mirror.fderiv]
      exact mirror.injective)
    (K := K) (L := L) ⟨himg ▸ hL.1, by
      rw [localPiece_comp hφ.2.1 mirror hv mirror_preimage_modelBox, hcross]; exact hL.2⟩
  refine ⟨LA, LB, hA, himg ▸ hB.1, ?_⟩
  rw [hB.2, localPiece_comp hφ.2.1 mirror hv mirror_preimage_modelBox,
    ← mirror_preimage_smoothingModelB, image_preimage_eq _ mirror.surjective]

end Canon.Skein

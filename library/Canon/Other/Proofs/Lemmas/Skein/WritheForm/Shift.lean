import Canon.Other.Proofs.Lemmas.Skein.Homotopy.OuterPiece
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.PushOff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Shifts that are straight near a local model

In the chart of a local model there are cutoffs that are one on a slab around the model. The shift
of a link cut off by one is the vertical translation there, and for small shifts nothing from
outside gets into the middle of the chart.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.WritheForm

open FrameParity

/-- The closed box with half sides `a` horizontally and `h` vertically. -/
def slab (a h : ℝ) : Set E3 := {q | |q 0| ≤ a ∧ |q 1| ≤ a ∧ |q 2| ≤ h}

lemma slab_mono {a b h k : ℝ} (hab : a ≤ b) (hhk : h ≤ k) : slab a h ⊆ slab b k := fun _ hq =>
  ⟨hq.1.trans hab, hq.2.1.trans hab, hq.2.2.trans hhk⟩

lemma slab_subset_modelBox {a h : ℝ} (ha : a < 1) (hh : h < 1) : slab a h ⊆ modelBox :=
  fun q hq i => by
    fin_cases i
    exacts [hq.1.trans_lt ha, hq.2.1.trans_lt ha, hq.2.2.trans_lt hh]

lemma isCompact_slab (a h : ℝ) : IsCompact (slab a h) := by
  have hK : slab a h ⊆
      (fun v : Fin 3 → ℝ => WithLp.toLp 2 v) '' Set.pi univ ![Icc (-a) a, Icc (-a) a, Icc (-h) h] :=
    fun q hq => ⟨q.ofLp, fun i _ => by
      fin_cases i
      exacts [abs_le.1 hq.1, abs_le.1 hq.2.1, abs_le.1 hq.2.2], WithLp.toLp_ofLp 2 q⟩
  have hc : ∀ i, Continuous fun q : E3 => |q i| := fun i => by fun_prop
  refine ((isCompact_univ_pi fun i => ?_).image (PiLp.continuous_toLp 2 _)).of_isClosed_subset
    ?_ hK
  · fin_cases i <;> exact isCompact_Icc
  · exact (isClosed_le (hc 0) continuous_const).inter
      ((isClosed_le (hc 1) continuous_const).inter (isClosed_le (hc 2) continuous_const))

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3} {χ : E3 → ℝ}

lemma isClosed_image_slab (hφ : IsPositiveEmbedding o φ) (a h : ℝ) : IsClosed (φ '' slab a h) :=
  ((isCompact_slab a h).image hφ.1.continuous).isClosed

lemma isOpen_openSlab (a h : ℝ) :
    IsOpen {q : E3 | |q 0| < a ∧ |q 1| < a ∧ |q 2| < h} := by
  have hc : ∀ i, Continuous fun q : E3 => |q i| := fun i => by fun_prop
  exact (isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const))

/-- A cutoff supported in the cube of a chart that is one on a large slab. -/
lemma exists_cutoff (hφ : IsPositiveEmbedding o φ) :
    ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ φ '' modelBox ∧
      ∀ q ∈ slab (9 / 10) (6 / 10), χ (φ q) = 1 := by
  set U : Set E3 := {q | |q 0| < 19 / 20 ∧ |q 1| < 19 / 20 ∧ |q 2| < 19 / 20}
  have hU : IsOpen U := isOpen_openSlab _ _
  have hd : Disjoint (φ '' U)ᶜ (φ '' slab (9 / 10) (6 / 10)) :=
    disjoint_compl_left_iff_subset.2 (image_mono fun q hq => by
      obtain ⟨h0, h1, h2⟩ := hq
      exact ⟨by linarith, by linarith, by linarith⟩)
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    (hφ.1.isOpenMap U hU).isClosed_compl (isClosed_image_slab hφ _ _) hd
  refine ⟨f, f.contMDiff.contDiff, ?_, fun q hq => h1 ⟨q, hq, rfl⟩⟩
  refine (closure_minimal (fun x hx => ?_) (isClosed_image_slab hφ (19 / 20) (19 / 20))).trans
    (image_mono (slab_subset_modelBox (by norm_num) (by norm_num)))
  obtain ⟨q, ⟨h0', h1', h2'⟩, rfl⟩ : x ∈ φ '' U := not_not.1 fun h => hx (h0 h)
  exact ⟨q, ⟨h0'.le, h1'.le, h2'.le⟩, rfl⟩

variable {K : Set (TangentBundle (𝓡 3) E3)} {S S' : Set E3} {L N : FramedLink (𝓡 3) E3}

/-- Links that agree with models equal outside a slab have the same framed points outside it. -/
lemma mem_support_iff_of_agreesWith (hL : AgreesWith φ K S L) (hN : AgreesWith φ K S' N)
    {a h : ℝ} (hd : (S ∩ modelBox) \ slab a h = (S' ∩ modelBox) \ slab a h)
    {z : TangentBundle (𝓡 3) E3} (hz : z.proj ∉ φ '' slab a h) :
    z ∈ L.support ↔ z ∈ N.support := by
  rw [hL.2, hN.2, mem_union, mem_union]
  refine or_congr_right ?_
  constructor <;> rintro ⟨q, hq, rfl⟩
  · exact ⟨q, (hd.subset ⟨hq, fun h' => hz ⟨q, h', rfl⟩⟩).1, rfl⟩
  · exact ⟨q, (hd.symm.subset ⟨hq, fun h' => hz ⟨q, h', rfl⟩⟩).1, rfl⟩

/-- Over the slab the shift is the vertical translation of the chart. -/
lemma modifiedPush_chart (hφ : IsPositiveEmbedding o φ)
    (hχ1 : ∀ q ∈ slab (9 / 10) (6 / 10), χ (φ q) = 1) {p : E3} (hp : p ∈ slab (9 / 10) (6 / 10))
    (ε : ℝ) {x : TangentBundle (𝓡 3) E3} (hx : x.proj = φ p) :
    modifiedPush φ χ ε x = φ (p + ε • vertical) := by
  rw [modifiedPush, hx, hχ1 p hp, leftInverse_invFun hφ.1.injective p, sub_self, mul_zero]
  erw [zero_smul, add_zero]
  rw [one_smul, add_sub_cancel]

variable (φ χ L) in
/-- A shift small enough to give the linking matrix and to be the vertical translation wherever
it comes into the middle of the chart. -/
structure IsGoodShift (ε : ℝ) : Prop where
  pos : 0 < ε
  lt : ε < 1 / 32
  linking : ∀ i j, ∃ h : AreDisjointLoops (L.curve i) fun t => modifiedPush φ χ ε (L.band j t),
    linkingNumber h = (toSpatial L).linkingMatrix i j
  chart : ∀ j t, ∀ q ∈ slab (7 / 8) (1 / 2), modifiedPush φ χ ε (L.band j t) = φ q →
    ∃ p ∈ slab (9 / 10) (6 / 10), p ∈ S ∧
      L.band j t = tangentMap (𝓡 3) (𝓡 3) φ ⟨p, vertical⟩ ∧ q = p + ε • vertical

/-- All small positive shifts are good. -/
theorem eventually_isGoodShift (hφ : IsPositiveEmbedding o φ) (hL : AgreesWith φ K S L)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ φ '' modelBox)
    (hχ1 : ∀ q ∈ slab (9 / 10) (6 / 10), χ (φ q) = 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGoodShift φ χ (S := S) L ε := by
  have hrange := hsupp.trans (image_subset_range φ modelBox)
  set V : Set E3 := {q | |q 0| < 9 / 10 ∧ |q 1| < 9 / 10 ∧ |q 2| < 6 / 10}
  have hV : IsOpen (φ '' V) := hφ.1.isOpenMap V (isOpen_openSlab _ _)
  have hfar : ∀ j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1 ∩ L.curve j ⁻¹' (φ '' V)ᶜ,
      modifiedPush φ χ ε (L.band j t) ∉ φ '' slab (7 / 8) (1 / 2) := fun j => by
    refine (isCompact_Icc.inter_right
      (hV.isClosed_compl.preimage (L.continuous_curve j))).eventually_forall_of_forall_eventually
      fun t ht => ?_
    have hc : Continuous fun z : ℝ × ℝ => modifiedPush φ χ z.1 (L.band j z.2) := by
      have e : (fun z : ℝ × ℝ => modifiedPush φ χ z.1 (L.band j z.2)) = fun z =>
          L.curve j z.2 + chartShift φ χ (z.1, L.curve j z.2) +
            (z.1 * (1 - χ (L.curve j z.2))) • framing L j z.2 := rfl
      rw [e]
      have h1 := ((contDiff_curve L j).continuous).comp (continuous_snd (X := ℝ))
      have h2 := (contDiff_chartShift hφ hχ hrange).continuous.comp
        ((continuous_fst (Y := ℝ)).prodMk h1)
      exact (h1.add h2).add ((continuous_fst.mul (continuous_const.sub
        (hχ.continuous.comp h1))).smul ((contDiff_framing L j).continuous.comp continuous_snd))
    refine (hc.continuousAt (x := (0, t))).eventually_mem
      ((isClosed_image_slab hφ _ _).isOpen_compl.mem_nhds ?_)
    have e0 : modifiedPush φ χ 0 (L.band j t) = L.curve j t := by
      have h0 := chartShift_zero hφ hrange (L.curve j t)
      simp only [chartShift] at h0
      simp only [modifiedPush, FramedLink.curve] at h0 ⊢
      rw [h0, zero_mul]
      erw [zero_smul, add_zero, add_zero]
    show modifiedPush φ χ 0 (L.band j t) ∉ _
    rw [e0]
    rintro ⟨q, ⟨h0, h1, h2⟩, e⟩
    exact ht.2 ⟨q, ⟨by linarith, by linarith, by linarith⟩, e⟩
  filter_upwards [eventually_linkingNumber_modifiedPush hφ hL hχ hsupp,
    nhdsWithin_le_nhds (eventually_all.2 hfar),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 32 by norm_num)] with ε hlk hε hε0
  refine ⟨hε0.1, hε0.2, hlk, fun j t q hq e => ?_⟩
  obtain ⟨t', ⟨ht0, ht1⟩, et⟩ := (L.isFramedLinkBand.periodic j).exists_mem_Ico₀ one_pos t
  have hcl : L.curve j t' ∈ φ '' V := not_not.1 fun h =>
    hε j t' ⟨⟨ht0, ht1.le⟩, h⟩ ⟨q, hq, (et ▸ e).symm⟩
  obtain ⟨p, hp, hpe⟩ := hcl
  have hp' : p ∈ slab (9 / 10) (6 / 10) := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  obtain ⟨hpS, hband⟩ := eq_tangentMap_of_mem_support hφ.1 hL
    (mem_iUnion.2 ⟨j, t', rfl⟩ : L.band j t' ∈ L.support)
    (slab_subset_modelBox (by norm_num) (by norm_num) hp') hpe.symm
  refine ⟨p, hp', hpS, et ▸ hband, hφ.1.injective ?_⟩
  rw [← e, et, modifiedPush_chart hφ hχ1 hp' ε hpe.symm]

end Canon.Skein.WritheForm

end

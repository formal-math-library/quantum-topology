import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Reach

lemma mem_ins_of_conn {J S : Set ℂ} {w x : ℂ} (hw : w ∈ ins J) (hS : IsPreconnected S)
    (hwS : w ∈ S) (hxS : x ∈ S) (hSJ : S ⊆ Jᶜ) : x ∈ ins J := by
  have h1 : S ⊆ connectedComponentIn Jᶜ w := hS.subset_connectedComponentIn hwS hSJ
  refine ⟨hSJ hxS, ?_⟩
  rw [← connectedComponentIn_eq (h1 hxS)]
  exact hw.2

lemma seg_diff_sub (w z : ℂ) :
    segment ℝ w z \ {z} ⊆ AffineMap.lineMap w z '' Ico (0 : ℝ) 1 := by
  rintro x ⟨hx, hxz⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨t, ⟨ht0, lt_of_le_of_ne ht1 ?_⟩, rfl⟩
  rintro rfl
  exact hxz (by simp)

lemma preconn_lineMap (w z : ℂ) : IsPreconnected (AffineMap.lineMap w z '' Ico (0 : ℝ) 1) :=
  isPreconnected_Ico.image _ (AffineMap.lineMap_continuous.continuousOn)

lemma acc_of {J : Set ℂ} {w z : ℂ} (hw : w ∈ ins J) (hwz : w ≠ z)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap w z t ∉ J) : Accessible J z := by
  refine ⟨w, hwz, fun x hx => ?_⟩
  refine mem_ins_of_conn hw (preconn_lineMap w z) ⟨0, ⟨le_rfl, one_pos⟩, by simp⟩
    (seg_diff_sub w z hx) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

lemma jordan_compact {J : Set ℂ} (hJ : IsJordan J) : IsCompact J := by
  obtain ⟨γ, hγ, -, rfl⟩ := hJ
  exact isCompact_range hγ

lemma circle_nontriv : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, fun h => by
  have := congrArg (fun x : Circle => (x : ℂ)) h
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
  norm_num at this⟩⟩

lemma jordan_perf {J : Set ℂ} (hJ : IsJordan J) {z : ℂ} (hz : z ∈ J) {ε : ℝ} (hε : 0 < ε)
    (s : Finset ℂ) : ∃ z₁ ∈ J, dist z₁ z < ε ∧ z₁ ∉ s := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨t, rfl⟩ := hz
  have := circle_nontriv
  have ho : IsOpen ((↑s \ {γ t} : Set ℂ)ᶜ) :=
    ((s.finite_toSet.sdiff).isClosed).isOpen_compl
  have h1 : ∀ᶠ t' in 𝓝 t, γ t' ∈ ((↑s \ {γ t} : Set ℂ)ᶜ) ∩ ball (γ t) ε :=
    hγ.continuousAt.preimage_mem_nhds
      (Filter.inter_mem (ho.mem_nhds (show γ t ∈ (↑s \ {γ t} : Set ℂ)ᶜ by simp))
        (ball_mem_nhds _ hε))
  obtain ⟨t', ⟨h2, h3⟩, h4⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {t}ᶜ) h1).and
    (self_mem_nhdsWithin (s := {t}ᶜ))).exists
  refine ⟨γ t', mem_range_self _, h3, fun hs => h2 ⟨hs, fun he => h4 (hinj he)⟩⟩

theorem part1 (hJCT : JCT) (J : Set ℂ) (hJ : IsJordan J) :
    ∀ z ∈ J, ∀ ε > 0, ∀ s : Finset ℂ, ∃ z' ∈ J, dist z' z < ε ∧ z' ∉ s ∧ Accessible J z' := by
  intro z hz ε hε s
  obtain ⟨z₁, hz₁, hd₁, hs₁⟩ := jordan_perf hJ hz hε s
  have ho : IsOpen ((↑s : Set ℂ)ᶜ ∩ ball z ε) :=
    (s.finite_toSet.isClosed.isOpen_compl).inter isOpen_ball
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 ho z₁ ⟨hs₁, hd₁⟩
  obtain ⟨hop, -, -, hfr, -⟩ := hJCT J hJ
  have hcl : z₁ ∈ closure (ins J) := frontier_subset_closure (by rw [hfr]; exact hz₁)
  obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.1 hcl (ρ / 2) (half_pos hρ)
  have hK := jordan_compact hJ
  obtain ⟨z', hz', hzz'⟩ := hK.exists_infDist_eq_dist ⟨z, hz⟩ w
  have hwJ : w ∉ J := hw.1
  have hpos : 0 < infDist w J := (hK.isClosed.notMem_iff_infDist_pos ⟨z, hz⟩).1 hwJ
  have hle : infDist w J ≤ dist w z₁ := infDist_le_dist_of_mem hz₁
  have hz'b : z' ∈ ball z₁ ρ := by
    rw [mem_ball]
    calc dist z' z₁ ≤ dist z' w + dist w z₁ := dist_triangle _ _ _
      _ < ρ := by rw [dist_comm z' w, ← hzz']; rw [dist_comm] at hdw; linarith
  obtain ⟨hzs, hzb⟩ := hball hz'b
  refine ⟨z', hz', hzb, hzs, acc_of hw ?_ ?_⟩
  · rintro rfl; exact hwJ hz'
  · intro t ht hJt
    have h1 := infDist_le_dist_of_mem (x := w) hJt
    rw [dist_left_lineMap, ← hzz', Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    nlinarith [ht.2]

lemma line_ne_top (z d : ℂ) : AffineSubspace.mk' z (ℝ ∙ d) ≠ ⊤ := by
  intro h
  have h2 := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at h2
  by_cases hd : d = 0
  · subst hd
    have : (1 : ℂ) ∈ (ℝ ∙ (0 : ℂ)) := by rw [h2]; trivial
    rw [Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    simp at ha
  · have h3 := finrank_span_singleton (K := ℝ) hd
    rw [h2, finrank_top, Complex.finrank_real_complex] at h3
    norm_num at h3

theorem part3 (hJCT : JCT) (J : Set ℂ) (hJ : IsJordan J) :
    ∀ z ∈ J, (∃ r > 0, ∃ Q, IsPoly Q ∧ J ∩ ball z r ⊆ Q) → Accessible J z := by
  classical
  rintro z hz ⟨r, hr, Q, ⟨S, rfl⟩, hQ⟩
  obtain ⟨hop, -, -, hfr, -⟩ := hJCT J hJ
  set K := ⋃ p ∈ S.filter (fun p => z ∉ segment ℝ p.1 p.2), segment ℝ p.1 p.2 with hKdef
  have hK : IsClosed K := isClosed_biUnion_finset fun p _ => by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hzK : z ∉ K := by
    intro hzK'
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hzK'
    exact (Finset.mem_filter.1 hp).2 hzp
  obtain ⟨r', hr', hr'K⟩ := Metric.isOpen_iff.1 hK.isOpen_compl z hzK
  set r₀ := min r r' with hr₀
  have hr₀p : 0 < r₀ := lt_min hr hr'
  let L : ℂ × ℂ → Set ℂ := fun p => (AffineSubspace.mk' z (ℝ ∙ (p.2 - p.1)) : Set ℂ)
  have hN : MeasureTheory.volume (⋃ p ∈ (↑S : Set (ℂ × ℂ)), L p) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff S.countable_toSet).2 fun p _ =>
      MeasureTheory.Measure.addHaar_affineSubspace _ _ (line_ne_top _ _)
  have hcl : z ∈ closure (ins J) := frontier_subset_closure (by rw [hfr]; exact hz)
  obtain ⟨w₀, hw₀, hdw₀⟩ := Metric.mem_closure_iff.1 hcl r₀ hr₀p
  have hU : IsOpen (ins J ∩ ball z r₀) := hop.inter isOpen_ball
  have hUpos : MeasureTheory.volume (ins J ∩ ball z r₀) ≠ 0 :=
    (hU.measure_pos _ ⟨w₀, hw₀, by rw [mem_ball, dist_comm]; exact hdw₀⟩).ne'
  obtain ⟨w, ⟨hw, hwb⟩, hwL⟩ := MeasureTheory.nonempty_of_measure_ne_zero
    (by rw [MeasureTheory.measure_sdiff_null hN]; exact hUpos)
  have hwz : w ≠ z := by rintro rfl; exact hw.1 hz
  refine acc_of hw hwz fun t ht hJt => ?_
  have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
  have hy : AffineMap.lineMap w z t - z = (1 - t) • (w - z) := by
    simp [AffineMap.lineMap_apply, Complex.real_smul]; ring
  have hyb : AffineMap.lineMap w z t ∈ ball z r₀ := by
    rw [mem_ball, dist_eq_norm, hy, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2])]
    rw [mem_ball, dist_eq_norm] at hwb
    nlinarith [ht.1, norm_nonneg (w - z)]
  have hyQ := hQ ⟨hJt, ball_subset_ball (min_le_left _ _) hyb⟩
  simp only [mem_iUnion] at hyQ
  obtain ⟨p, hp, hyp⟩ := hyQ
  by_cases hzp : z ∈ segment ℝ p.1 p.2
  · apply hwL
    simp only [mem_iUnion]
    refine ⟨p, hp, ?_⟩
    show w ∈ AffineSubspace.mk' z (ℝ ∙ (p.2 - p.1))
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    rw [segment_eq_image'] at hzp hyp
    obtain ⟨a, -, ha⟩ := hyp
    obtain ⟨b, -, hb⟩ := hzp
    beta_reduce at ha hb
    have hab : (a - b) • (p.2 - p.1) = AffineMap.lineMap w z t - z := by
      rw [← ha, ← hb, sub_smul]; abel
    refine ⟨(1 - t)⁻¹ * (a - b), ?_⟩
    rw [mul_smul, hab, hy, smul_smul, inv_mul_cancel₀ h1t, one_smul, vsub_eq_sub]
  · exact hr'K (ball_subset_ball (min_le_right _ _) hyb)
      (mem_biUnion (Finset.mem_filter.2 ⟨hp, hzp⟩) hyp)

lemma arc_union {A B : Set ℂ} {a b c : ℂ} (hA : IsArc A a b) (hB : IsArc B b c)
    (hAB : A ∩ B = {b}) : IsArc (A ∪ B) a c := by
  obtain ⟨γ₁, hc₁, hi₁, hr₁, h0₁, h1₁⟩ := hA
  obtain ⟨γ₂, hc₂, hi₂, hr₂, h0₂, h1₂⟩ := hB
  let p₁ : Path a b := ⟨⟨γ₁, hc₁⟩, h0₁, h1₁⟩
  let p₂ : Path b c := ⟨⟨γ₂, hc₂⟩, h0₂, h1₂⟩
  have key : ∀ u v : unitInterval, γ₁ u = γ₂ v → u = 1 ∧ v = 0 := fun u v h => by
    have hm : γ₁ u ∈ A ∩ B := ⟨hr₁ ▸ mem_range_self u, h ▸ hr₂ ▸ mem_range_self v⟩
    rw [hAB, mem_singleton_iff] at hm
    exact ⟨hi₁ (hm.trans h1₁.symm), hi₂ ((h ▸ hm).trans h0₂.symm)⟩
  refine ⟨p₁.trans p₂, (p₁.trans p₂).continuous, ?_, ?_, (p₁.trans p₂).source,
    (p₁.trans p₂).target⟩
  · intro s t hst
    rw [Path.trans_apply, Path.trans_apply] at hst
    split_ifs at hst with h1 h2 h2
    · have := congrArg Subtype.val (hi₁ hst)
      simp only at this
      exact Subtype.ext (by linarith)
    · obtain ⟨-, e2⟩ := key _ _ hst
      have := congrArg Subtype.val e2
      simp only [Set.Icc.coe_zero] at this
      exfalso; linarith [not_le.1 h2]
    · obtain ⟨-, e2⟩ := key _ _ hst.symm
      have := congrArg Subtype.val e2
      simp only [Set.Icc.coe_zero] at this
      exfalso; linarith [not_le.1 h1]
    · have := congrArg Subtype.val (hi₂ hst)
      simp only at this
      exact Subtype.ext (by linarith)
  · rw [Path.trans_range, ← hr₁, ← hr₂]
    rfl

lemma seg_arc {a b : ℂ} (h : a ≠ b) : IsArc (segment ℝ a b) a b := by
  refine ⟨fun t => AffineMap.lineMap a b (t : ℝ),
    AffineMap.lineMap_continuous.comp continuous_subtype_val,
    fun s t hst => Subtype.ext (AffineMap.lineMap_injective ℝ h hst), ?_, by simp, by simp⟩
  rw [segment_eq_image_lineMap]
  ext x
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

lemma poly_union {P Q : Set ℂ} (hP : IsPoly P) (hQ : IsPoly Q) : IsPoly (P ∪ Q) := by
  classical
  obtain ⟨s, rfl⟩ := hP
  obtain ⟨t, rfl⟩ := hQ
  exact ⟨s ∪ t, by rw [Finset.set_biUnion_union]⟩

lemma poly_seg (a b : ℂ) : IsPoly (segment ℝ a b) := ⟨{(a, b)}, by simp⟩

/-- The set `P` is a polygonal arc from `a` to `b`: the image of an injective path every initial
piece of which, the whole of `P` included, is a finite union of segments.  Such arcs end in
accessible points, so they need not wind into a point through infinitely many segments. -/
def Good (P : Set ℂ) (a b : ℂ) : Prop := ∃ γ : unitInterval → ℂ, Continuous γ ∧
  Function.Injective γ ∧ range γ = P ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ s, IsPoly (γ '' Iic s)

lemma val_Iic (s : unitInterval) : Subtype.val '' Iic s = Icc 0 (s : ℝ) := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t.2.1, ht⟩
  · rintro ⟨h0, h1⟩; exact ⟨⟨x, h0, h1.trans s.2.2⟩, h1, rfl⟩

lemma good_seg {a b : ℂ} (h : a ≠ b) : Good (segment ℝ a b) a b := by
  refine ⟨fun t => AffineMap.lineMap a b (t : ℝ),
    AffineMap.lineMap_continuous.comp continuous_subtype_val,
    fun s t hst => Subtype.ext (AffineMap.lineMap_injective ℝ h hst), ?_, by simp, by simp,
    fun s => ?_⟩
  · rw [segment_eq_image_lineMap]
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have : (fun t : unitInterval => AffineMap.lineMap a b (t : ℝ)) '' Iic s =
      segment ℝ a (AffineMap.lineMap a b (s : ℝ)) := by
    calc _ = AffineMap.lineMap a b '' (Subtype.val '' Iic s) := (image_image _ _ _).symm
      _ = _ := by rw [val_Iic, ← segment_eq_Icc s.2.1, image_segment]; simp
  rw [this]; exact poly_seg _ _

lemma good_arc {P : Set ℂ} {a b : ℂ} (h : Good P a b) : IsArc P a b ∧ IsPoly P := by
  obtain ⟨γ, hc, hi, hr, h0, h1, hp⟩ := h
  refine ⟨⟨γ, hc, hi, hr, h0, h1⟩, ?_⟩
  have := hp 1
  rwa [show Iic (1 : unitInterval) = univ from eq_univ_of_forall fun t => t.2.2, image_univ,
    hr] at this

lemma good_sub {P : Set ℂ} {a b : ℂ} (h : Good P a b) : ∀ x ∈ P, x ≠ a →
    ∃ P' ⊆ P, Good P' a x := by
  obtain ⟨γ, hc, hi, hr, h0, h1, hp⟩ := h
  rintro x hx hxa
  rw [← hr] at hx
  obtain ⟨s, rfl⟩ := hx
  have hs : (0 : ℝ) < s := by
    rcases s.2.1.eq_or_lt with h | h
    · exact absurd (by rw [← h0]; congr 1; exact Subtype.ext h.symm) hxa
    · exact h
  let m : unitInterval → unitInterval := fun t => ⟨s * t, unitInterval.mul_mem s.2 t.2⟩
  have hm : Continuous m := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have key : ∀ t, (γ ∘ m) '' Iic t = γ '' Iic (m t) := by
    intro t; ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨m u, show (s : ℝ) * u ≤ s * t from mul_le_mul_of_nonneg_left hu hs.le, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' : (v : ℝ) ≤ s * t := hv
      have hle : (v : ℝ) / s ≤ t := by rw [div_le_iff₀ hs]; linarith
      refine ⟨⟨v / s, div_nonneg v.2.1 hs.le, hle.trans t.2.2⟩, hle, ?_⟩
      simp only [Function.comp, m]
      congr 1; exact Subtype.ext (by simp only; field_simp)
  refine ⟨γ '' Iic s, fun y ⟨u, _, hu⟩ => hr ▸ ⟨u, hu⟩, γ ∘ m, hc.comp hm, fun u v huv => ?_,
    ?_, ?_, ?_, fun t => key t ▸ hp _⟩
  · have := congrArg Subtype.val (hi huv)
    simp only [m] at this
    exact Subtype.ext (mul_left_cancel₀ hs.ne' this)
  · rw [← image_univ, show (univ : Set unitInterval) = Iic 1 from
      (eq_univ_of_forall fun t => t.2.2).symm, key]
    congr 2; exact Subtype.ext (by simp [m])
  · simp only [Function.comp, m]; rw [← h0]; congr 1; exact Subtype.ext (by simp)
  · simp only [Function.comp, m]; congr 1; exact Subtype.ext (by simp)

lemma good_trans {A B : Set ℂ} {a b c : ℂ} (hA : Good A a b) (hB : Good B b c)
    (hAB : A ∩ B = {b}) : Good (A ∪ B) a c := by
  obtain ⟨γ₁, hc₁, hi₁, hr₁, h0₁, h1₁, hp₁⟩ := hA
  obtain ⟨γ₂, hc₂, hi₂, hr₂, h0₂, h1₂, hp₂⟩ := hB
  let p₁ : Path a b := ⟨⟨γ₁, hc₁⟩, h0₁, h1₁⟩
  let p₂ : Path b c := ⟨⟨γ₂, hc₂⟩, h0₂, h1₂⟩
  have key : ∀ u v : unitInterval, γ₁ u = γ₂ v → u = 1 ∧ v = 0 := fun u v h => by
    have hm : γ₁ u ∈ A ∩ B := ⟨hr₁ ▸ mem_range_self u, h ▸ hr₂ ▸ mem_range_self v⟩
    rw [hAB, mem_singleton_iff] at hm
    exact ⟨hi₁ (hm.trans h1₁.symm), hi₂ ((h ▸ hm).trans h0₂.symm)⟩
  refine ⟨p₁.trans p₂, (p₁.trans p₂).continuous, ?_, ?_, (p₁.trans p₂).source,
    (p₁.trans p₂).target, fun s => ?_⟩
  · intro s t hst
    rw [Path.trans_apply, Path.trans_apply] at hst
    split_ifs at hst with h1 h2 h2
    · have := congrArg Subtype.val (hi₁ hst)
      simp only at this
      exact Subtype.ext (by linarith)
    · obtain ⟨-, e2⟩ := key _ _ hst
      have := congrArg Subtype.val e2
      simp only [Set.Icc.coe_zero] at this
      exfalso; linarith [not_le.1 h2]
    · obtain ⟨-, e2⟩ := key _ _ hst.symm
      have := congrArg Subtype.val e2
      simp only [Set.Icc.coe_zero] at this
      exfalso; linarith [not_le.1 h1]
    · have := congrArg Subtype.val (hi₂ hst)
      simp only at this
      exact Subtype.ext (by linarith)
  · rw [Path.trans_range, ← hr₁, ← hr₂]
    rfl
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · have h2s : 2 * (s : ℝ) ∈ unitInterval := ⟨by linarith [s.2.1], by linarith⟩
    convert hp₁ ⟨2 * s, h2s⟩ using 1
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : (t : ℝ) ≤ s := ht
      rw [Path.trans_apply, dif_pos (ht'.trans hs)]
      exact ⟨_, show 2 * (t : ℝ) ≤ 2 * s by linarith, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : (u : ℝ) ≤ 2 * s := hu
      refine ⟨⟨u / 2, by linarith [u.2.1], by linarith [u.2.2]⟩,
        show (u : ℝ) / 2 ≤ s by linarith, ?_⟩
      rw [Path.trans_apply, dif_pos (show (u : ℝ) / 2 ≤ 1 / 2 by linarith [u.2.2])]
      show γ₁ _ = γ₁ u
      congr 1; exact Subtype.ext (by simp only; ring)
  · have hs' : 1 / 2 < (s : ℝ) := not_le.1 hs
    have h2s : 2 * (s : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [s.2.2]⟩
    have hA : IsPoly A := by
      have := hp₁ 1
      rwa [show Iic (1 : unitInterval) = univ from eq_univ_of_forall fun t => t.2.2,
        image_univ, hr₁] at this
    convert poly_union hA (hp₂ ⟨2 * s - 1, h2s⟩) using 1
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : (t : ℝ) ≤ s := ht
      rw [Path.trans_apply]
      split_ifs with h
      · exact Or.inl (hr₁ ▸ mem_range_self _)
      · exact Or.inr ⟨_, show 2 * (t : ℝ) - 1 ≤ 2 * s - 1 by linarith, rfl⟩
    · rintro (hx | ⟨u, hu, rfl⟩)
      · rw [← hr₁] at hx
        obtain ⟨u, rfl⟩ := hx
        refine ⟨⟨u / 2, by linarith [u.2.1], by linarith [u.2.2]⟩,
          show (u : ℝ) / 2 ≤ s by linarith [u.2.2], ?_⟩
        rw [Path.trans_apply, dif_pos (show (u : ℝ) / 2 ≤ 1 / 2 by linarith [u.2.2])]
        show γ₁ _ = γ₁ u
        congr 1; exact Subtype.ext (by simp only; ring)
      · have hu' : (u : ℝ) ≤ 2 * s - 1 := hu
        refine ⟨⟨(u + 1) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩,
          show ((u : ℝ) + 1) / 2 ≤ s by linarith, ?_⟩
        rw [Path.trans_apply]
        split_ifs with h
        · have hu0 : u = 0 := Subtype.ext (by
            simp only at h; rw [Set.Icc.coe_zero]; linarith [u.2.1])
          subst hu0
          show γ₁ _ = γ₂ 0
          rw [h0₂, ← h1₁]; congr 1; exact Subtype.ext (by simp)
        · show γ₂ _ = γ₂ u
          congr 1; exact Subtype.ext (by simp only; ring)

lemma good_mem {P : Set ℂ} {a b : ℂ} (h : Good P a b) : b ∈ P := by
  obtain ⟨γ, -, -, hr, -, h1, -⟩ := h
  exact hr ▸ h1 ▸ mem_range_self _

lemma good_compact {P : Set ℂ} {a b : ℂ} (h : Good P a b) : IsCompact P := by
  obtain ⟨γ, hc, -, hr, -⟩ := h
  exact hr ▸ isCompact_range hc

lemma good_ext {P : Set ℂ} {a x y : ℂ} (hP : Good P a x) (hya : y ≠ a) :
    ∃ q ∈ segment ℝ x y, ∃ P', Good P' a y ∧ P' ⊆ P ∪ segment ℝ q y := by
  by_cases hyP : y ∈ P
  · obtain ⟨P', hsub, hG⟩ := good_sub hP y hyP hya
    exact ⟨y, right_mem_segment _ _ _, P', hG, fun z hz => Or.inl (hsub hz)⟩
  have hK : IsCompact (P ∩ segment ℝ x y) := (good_compact hP).inter_right (by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed)
  obtain ⟨q, hqK, hq⟩ := hK.exists_infDist_eq_dist ⟨x, good_mem hP, left_mem_segment _ _ _⟩ y
  have hqy : q ≠ y := fun h => hyP (h ▸ hqK.1)
  have hsub : segment ℝ q y ⊆ segment ℝ x y :=
    (convex_segment x y).segment_subset hqK.2 (right_mem_segment _ _ _)
  have claim : ∀ p ∈ P, p ∈ segment ℝ q y → p = q := by
    intro p hp hps
    have h1 := infDist_le_dist_of_mem (x := y)
      (show p ∈ P ∩ segment ℝ x y from ⟨hp, hsub hps⟩)
    rw [hq] at h1
    rw [segment_eq_image_lineMap] at hps
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hps
    rw [dist_comm y, dist_comm y, dist_lineMap_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at h1
    have hd : 0 < dist q y := dist_pos.2 hqy
    have ht : t = 0 := by nlinarith
    simp [ht]
  by_cases hqa : q = a
  · subst hqa
    exact ⟨q, hqK.2, _, good_seg hqy, fun z hz => Or.inr hz⟩
  obtain ⟨P₁, hP₁, hG₁⟩ := good_sub hP q hqK.1 hqa
  refine ⟨q, hqK.2, P₁ ∪ segment ℝ q y, good_trans hG₁ (good_seg hqy) ?_,
    union_subset_union_left _ hP₁⟩
  ext z; constructor
  · rintro ⟨h1, h2⟩; exact claim z (hP₁ h1) h2
  · rintro rfl; exact ⟨good_mem hG₁, left_mem_segment _ _ _⟩

lemma reach {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {a w : ℂ} (ha : a ∉ U)
    (hw : w ∈ U) (hw' : ∃ P, Good P a w ∧ P \ {a} ⊆ U) :
    ∀ x ∈ U, ∃ P, Good P a x ∧ P \ {a} ⊆ U := by
  set R := {x | ∃ P, Good P a x ∧ P \ {a} ⊆ U} with hR
  have step : ∀ x ∈ R, ∀ y, segment ℝ x y ⊆ U → y ∈ R := by
    rintro x ⟨P, hG, hPU⟩ y hxy
    have hya : y ≠ a := fun h => ha (h ▸ hxy (right_mem_segment _ _ _))
    obtain ⟨q, hq, P', hG', hP'⟩ := good_ext hG hya
    refine ⟨P', hG', fun z ⟨hz, hza⟩ => ?_⟩
    rcases hP' hz with h | h
    · exact hPU ⟨h, hza⟩
    · exact hxy ((convex_segment x y).segment_subset hq (right_mem_segment _ _ _) h)
  have hu : IsOpen (R ∩ U) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxR, hxU⟩
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU x hxU
    refine ⟨ρ, hρ, fun y hy => ⟨step x hxR y ?_, hb hy⟩⟩
    exact ((convex_ball x ρ).segment_subset (mem_ball_self hρ) hy).trans hb
  have hv : IsOpen (U \ R) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, hxR⟩
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU x hxU
    refine ⟨ρ, hρ, fun y hy => ⟨hb hy, fun hyR => hxR (step y hyR x ?_)⟩⟩
    exact ((convex_ball x ρ).segment_subset hy (mem_ball_self hρ)).trans hb
  intro x hx
  by_contra hxR
  obtain ⟨z, -, hzu, hzv⟩ := hc _ _ hu hv (fun y hy => by
    by_cases h : y ∈ R
    · exact Or.inl ⟨h, hy⟩
    · exact Or.inr ⟨hy, h⟩) ⟨w, hw, hw', hw⟩ ⟨x, hx, hx, hxR⟩
  exact hzv.2 hzu.1

theorem part2 (hJCT : JCT) (J : Set ℂ) (hJ : IsJordan J) :
    ∀ a ∈ J, ∀ b ∈ J, a ≠ b → Accessible J a → Accessible J b → ∃ P, IsPoly P ∧ IsCrosscut J P a b := by
  rintro a ha b hb hab ⟨wa, hwa, hsa⟩ ⟨wb, hwb, hsb⟩
  obtain ⟨hop, hcon, -, -, -⟩ := hJCT J hJ
  have haU : a ∉ ins J := fun h => h.1 ha
  have hwaU : wa ∈ ins J := hsa ⟨left_mem_segment _ _ _, hwa⟩
  have hwbU : wb ∈ ins J := hsb ⟨left_mem_segment _ _ _, hwb⟩
  obtain ⟨P₀, hG₀, hP₀⟩ := reach hop hcon.isPreconnected haU hwaU
    ⟨segment ℝ a wa, good_seg hwa.symm, by rw [segment_symm]; exact hsa⟩ wb hwbU
  obtain ⟨q, hq, P, hG, hP⟩ := good_ext hG₀ hab.symm
  obtain ⟨hA, hPo⟩ := good_arc hG
  refine ⟨P, hPo, hA, ha, hb, fun z ⟨hz, hzab⟩ => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzab
  rcases hP hz with h | h
  · exact hP₀ ⟨h, hzab.1⟩
  · exact hsb ⟨(convex_segment wb b).segment_subset hq (right_mem_segment _ _ _) h, hzab.2⟩

end Reach

theorem access : JCT → Access :=
  fun hJCT J hJ => ⟨Reach.part1 hJCT J hJ, Reach.part2 hJCT J hJ, Reach.part3 hJCT J hJ⟩

end Schoenflies

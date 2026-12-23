import Canon.Other.Proofs.Lemmas.Manifold.Inward.Reflect
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Bands
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Layers.OpenSurjective
import Canon.Other.Proofs.Lemmas.Skein.StackComm
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Peripheral loops are central

A peripheral loop is isotopic to one inside the open punctured disc that it bounds, and the skein
algebra of that disc comes from any smaller punctured disc round the end. As every framed link
misses a small enough one, the skein of the loop commutes with everything, for every parameter.

## Main results

* `Canon.SkeinAlgebra.commute_skein_of_isPeripheral`: peripheral loops are central.
* `Canon.SkeinAlgebra.peripheralSkeins_subset_center`: the same for the set of their skeins.
-/

noncomputable section

open Set Function Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

/-- The open unit disc of the complex numbers without the origin. -/
private def punctUnitDisc : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 1}

private lemma isPreconnected_punctUnitDisc : IsPreconnected punctUnitDisc := by
  have h : punctUnitDisc = ball (0 : ℂ) 1 \ {0} := by
    ext z
    simp [punctUnitDisc, and_comm]
  rw [h]
  refine isPreconnected_ball_diff_center (E := ℂ) ?_ 0 1
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

private lemma isOpen_punctUnitDisc : IsOpen punctUnitDisc :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

/-- In a space parametrised by the punctured unit disc, a path off a point `p` with ends nearer
to the puncture than `r` is homotopic, off `p`, to one that stays nearer than `r`, if `p` does. -/
private lemma exists_homotopic_norm_lt {W : Type*} [TopologicalSpace W] (φ : W ≃ₜ punctUnitDisc)
    {p : W} {r : ℝ} (hr : r ≤ 1) (hp : ‖(φ p : ℂ)‖ < r) {x y : ({p}ᶜ : Set W)}
    (hx : ‖(φ x : ℂ)‖ < r) (hy : ‖(φ y : ℂ)‖ < r) (γ : Path x y) :
    ∃ δ : Path x y, γ.Homotopic δ ∧ ∀ t, ‖(φ (δ t : W) : ℂ)‖ < r := by
  set r₀ := max ‖(φ p : ℂ)‖ (max ‖(φ x : ℂ)‖ ‖(φ y : ℂ)‖) with hr₀def
  have hr₀ : r₀ < r := max_lt hp (max_lt hx hy)
  have hpos : ∀ w, 0 < ‖(φ w : ℂ)‖ := fun w => norm_pos_iff.2 (φ w).2.1
  set c := (r - r₀) / (1 - r₀) with hcdef
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have hc1 : c ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  -- the new distance from the puncture
  let G : ℝ → ℝ → ℝ := fun l ρ => min ρ r₀ + max (ρ - r₀) 0 * (1 - l + l * c)
  have hGle : ∀ l, ∀ ρ ≤ r₀, G l ρ = ρ := fun l ρ h => by
    simp [G, min_eq_left h, max_eq_right (sub_nonpos.2 h)]
  have hGgt : ∀ l, ∀ ρ, r₀ < ρ → G l ρ = r₀ + (ρ - r₀) * (1 - l + l * c) := fun l ρ h => by
    simp [G, min_eq_right h.le, max_eq_left (sub_nonneg.2 h.le)]
  have hfac : ∀ l ∈ unitInterval, 0 < 1 - l + l * c ∧ 1 - l + l * c ≤ 1 := fun l hl => by
    constructor <;> nlinarith [hl.1, hl.2, hc, hc1]
  have hGpos : ∀ l ∈ unitInterval, ∀ w, 0 < G l ‖(φ w : ℂ)‖ ∧ G l ‖(φ w : ℂ)‖ < 1 := fun l hl w =>
      by
    rcases le_or_gt ‖(φ w : ℂ)‖ r₀ with h | h
    · rw [hGle l _ h]; exact ⟨hpos w, (φ w).2.2⟩
    · rw [hGgt l _ h]
      have := hfac l hl
      exact ⟨add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (le_max_left _ _))
        (mul_pos (sub_pos.2 h) this.1), by nlinarith [(φ w).2.2, this.2]⟩
  let S : unitInterval × W → W := fun q => φ.symm
      ⟨((G q.1 ‖(φ q.2 : ℂ)‖) / ‖(φ q.2 : ℂ)‖) • (φ q.2 : ℂ),
    smul_ne_zero (div_pos (hGpos _ q.1.2 _).1 (hpos _)).ne' (φ q.2).2.1, by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hGpos _ q.1.2 _).1.le (norm_nonneg _)),
        div_mul_cancel₀ _ (hpos _).ne']
      exact (hGpos _ q.1.2 _).2⟩
  have hScont : Continuous S := by
    refine φ.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    have hn : Continuous fun q : unitInterval × W => (φ q.2 : ℂ) := by fun_prop
    refine Continuous.smul (Continuous.div ?_ hn.norm fun q => (hpos q.2).ne') hn
    fun_prop
  have hSnorm : ∀ q, ‖(φ (S q) : ℂ)‖ = G q.1 ‖(φ q.2 : ℂ)‖ := fun q => by
    simp only [S, Homeomorph.apply_symm_apply]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hGpos _ q.1.2 _).1.le (norm_nonneg _)),
      div_mul_cancel₀ _ (hpos _).ne']
  have hSid : ∀ (q : unitInterval × W), G q.1 ‖(φ q.2 : ℂ)‖ = ‖(φ q.2 : ℂ)‖ → S q = q.2 := fun q h
      => by
    apply φ.injective
    simp only [S, Homeomorph.apply_symm_apply]
    refine Subtype.ext ?_
    show (G q.1 ‖(φ q.2 : ℂ)‖ / ‖(φ q.2 : ℂ)‖) • (φ q.2 : ℂ) = φ q.2
    rw [h, div_self (hpos _).ne', one_smul]
  have hS0 : ∀ w, S (0, w) = w := fun w => hSid _ <| by
    rcases le_or_gt ‖(φ w : ℂ)‖ r₀ with h | h
    · exact hGle _ _ h
    · rw [hGgt _ _ h]; simp
  have hSne : ∀ l, ∀ w ≠ p, S (l, w) ≠ p := fun l w hw he => by
    rcases le_or_gt ‖(φ w : ℂ)‖ r₀ with h | h
    · exact hw ((hSid (l, w) (hGle _ _ h)).symm.trans he)
    · have h1 : G l ‖(φ w : ℂ)‖ = ‖(φ p : ℂ)‖ := by rw [← hSnorm (l, w), he]
      rw [hGgt _ _ h] at h1
      have := (hfac l l.2).1
      nlinarith [le_max_left ‖(φ p : ℂ)‖ (max ‖(φ x : ℂ)‖ ‖(φ y : ℂ)‖)]
  have hSlt : ∀ w, ‖(φ (S (1, w)) : ℂ)‖ < r := fun w => by
    rw [hSnorm]
    rcases le_or_gt ‖(φ w : ℂ)‖ r₀ with h | h
    · rw [hGle _ _ h]; linarith
    · rw [hGgt _ _ h]
      have h1 : (‖(φ w : ℂ)‖ - r₀) * c < r - r₀ := by
        have h2 : (1 - r₀) * c = r - r₀ := mul_div_cancel₀ _ (by linarith)
        rw [← h2]
        exact mul_lt_mul_of_pos_right (by linarith [(φ w).2.2]) hc
      simp only [Icc.coe_one, sub_self, zero_add, one_mul]
      linarith
  have hend : ∀ l, ∀ w : ({p}ᶜ : Set W), ‖(φ w : ℂ)‖ ≤ r₀ → S (l, w) = w := fun l w h =>
    hSid (l, w) (hGle _ _ h)
  let K : unitInterval × unitInterval → ({p}ᶜ : Set W) := fun q =>
      ⟨S (q.1, γ q.2), hSne _ _ (γ q.2).2⟩
  have hKc : Continuous K := (hScont.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _
  have hKx : ∀ l, K (l, 0) = x := fun l => Subtype.ext <| by
    show S (l, γ 0) = (x : W)
    rw [γ.source]
    exact hend l x ((le_max_left _ _).trans (le_max_right _ _))
  have hKy : ∀ l, K (l, 1) = y := fun l => Subtype.ext <| by
    show S (l, γ 1) = (y : W)
    rw [γ.target]
    exact hend l y ((le_max_right _ _).trans (le_max_right _ _))
  let δ : Path x y :=
    { toFun := fun t => K (1, t)
      continuous_toFun := hKc.comp (continuous_const.prodMk continuous_id)
      source' := hKx 1
      target' := hKy 1 }
  refine ⟨δ, ⟨{ toFun := K
                continuous_toFun := hKc
                map_zero_left := fun t => Subtype.ext (hS0 _)
                map_one_left := fun t => rfl
                prop' := fun l t ht => ?_ }⟩, fun t => hSlt _⟩
  rcases ht with rfl | rfl
  · exact (hKx l).trans γ.source.symm
  · exact (hKy l).trans γ.target.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A simple closed curve that is the frontier of a closed embedded punctured disc is isotopic to
one inside the open punctured disc, up to the parametrisation. -/
private lemma exists_curve_mem_disc (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    {γ : SimpleClosedCurve I F} {f : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} → F}
    (hf : Topology.IsClosedEmbedding f) (hcirc : f '' {z | ‖(z : ℂ)‖ = 1} = γ.range)
    (hopen : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1})) :
    ∃ η : SimpleClosedCurve I F, γ.flatLift.IsIsotopic η.flatLift ∧
      η.range ⊆ f '' {z | ‖(z : ℂ)‖ < 1} := by
  obtain ⟨e, δ, hδ, hband, -, he⟩ := exists_curveBands hE o (fun _ : Fin 1 => γ)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hb := hband 0
  have hzero : ∀ t s, |s| ≤ δ → e 0 (t, s) ∈ γ.range → s = 0 := fun t s hs hmem => by
    obtain ⟨t', ht'⟩ := hmem
    exact (hb.injective t t' s 0 hs (by simpa using hδ.le) (ht'.symm.trans (he 0 t').symm)).1
  -- a point of the band in the open disc
  let z₀ : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} := ⟨1, one_ne_zero, by simp⟩
  obtain ⟨t₀, ht₀⟩ : f z₀ ∈ γ.range :=
    hcirc ▸ ⟨z₀, by simp [z₀], rfl⟩
  let box : Set (ℝ × ℝ) := Ioo (t₀ - 1 / 4) (t₀ + 1 / 4) ×ˢ Ioo (-δ) δ
  have hbox : IsOpen (e 0 '' box) :=
    (isOpen_image_and_interior_of_injOn (I := I) (P := ℝ × ℝ)
      (by rw [hE, finrank_prod, finrank_self]) (isOpen_Ioo.prod isOpen_Ioo)
      hb.smooth.continuous.continuousOn fun a ha b hb' hab => by
        obtain ⟨hs, k, hk⟩ := hb.injective a.1 b.1 a.2 b.2 (abs_le.2 ⟨ha.2.1.le, ha.2.2.le⟩)
          (abs_le.2 ⟨hb'.2.1.le, hb'.2.2.le⟩) hab
        have h1 : (k : ℝ) < 1 := by linarith [ha.1.1, hb'.1.2]
        have h2 : (-1 : ℝ) < k := by linarith [ha.1.2, hb'.1.1]
        norm_cast at h1 h2
        obtain rfl : k = 0 := by omega
        exact Prod.ext (by simpa using hk.symm) hs).1
  have hnhd : f ⁻¹' (e 0 '' box) ∈ 𝓝 z₀ :=
    hf.continuous.continuousAt.preimage_mem_nhds (hbox.mem_nhds
      ⟨(t₀, 0), ⟨⟨by linarith, by linarith⟩, by linarith, hδ⟩, (he 0 t₀).trans ht₀⟩)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.1 hnhd
  set a : ℝ := 1 - min (ρ / 2) (1 / 2)
  have ha : 0 < a ∧ a < 1 := ⟨by linarith [min_le_right (ρ / 2) (1 / 2)],
    by linarith [lt_min (half_pos hρ) one_half_pos]⟩
  let z₁ : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} := ⟨(a : ℂ), Complex.ofReal_ne_zero.2 ha.1.ne', by
    rw [Complex.norm_real, Real.norm_of_nonneg ha.1.le]; exact ha.2.le⟩
  obtain ⟨⟨t₁, s₁⟩, hts, hx⟩ := hρball (show z₁ ∈ ball z₀ ρ by
    rw [mem_ball, Subtype.dist_eq, Complex.dist_eq]
    show ‖(a : ℂ) - 1‖ < ρ
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [min_le_left (ρ / 2) (1 / 2), half_lt_self hρ])
  have hz₁ : f z₁ ∈ f '' {z | ‖(z : ℂ)‖ < 1} := ⟨z₁, by
    show ‖(a : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg ha.1.le]; exact ha.2, rfl⟩
  have hdisj : ∀ x ∈ f '' {z | ‖(z : ℂ)‖ < 1}, x ∉ γ.range := by
    rintro _ ⟨z, hz, rfl⟩ hm
    rw [← hcirc, hf.injective.mem_set_image] at hm
    exact (ne_of_lt hz) hm
  have hs₁ : |s₁| ≤ δ := abs_le.2 ⟨hts.2.1.le, hts.2.2.le⟩
  have hs₁0 : s₁ ≠ 0 := fun h0 => hdisj _ hz₁ ⟨t₁, (he 0 t₁).symm.trans (h0 ▸ hx)⟩
  -- its side of the band lies in the disc
  let J : Set ℝ := if 0 < s₁ then Ioc 0 δ else Ico (-δ) 0
  have hJ : ∀ s ∈ J, |s| ≤ δ ∧ s ≠ 0 := fun s hs => by
    by_cases h : 0 < s₁ <;> simp only [J, h, if_true, if_false] at hs
    · exact ⟨abs_le.2 ⟨by linarith [hs.1], hs.2⟩, hs.1.ne'⟩
    · exact ⟨abs_le.2 ⟨hs.1, by linarith [hs.2]⟩, hs.2.ne⟩
  have hJ₁ : s₁ ∈ J := by
    by_cases h : 0 < s₁ <;> simp only [J, h, if_true, if_false]
    · exact ⟨h, (abs_le.1 hs₁).2⟩
    · exact ⟨(abs_le.1 hs₁).1, lt_of_le_of_ne (not_lt.1 h) hs₁0⟩
  have hJc : IsPreconnected J := by
    by_cases h : 0 < s₁ <;> simp only [J, h, if_true, if_false]
    exacts [isPreconnected_Ioc, isPreconnected_Ico]
  have hAc : IsPreconnected (e 0 '' (univ ×ˢ J)) :=
    (isPreconnected_univ.prod hJc).image _ hb.smooth.continuous.continuousOn
  have hsub : e 0 '' (univ ×ˢ J) ⊆ f '' {z | ‖(z : ℂ)‖ < 1} := by
    refine hAc.subset_left_of_subset_union hopen hf.isClosed_range.isOpen_compl
      (disjoint_compl_right.mono_left (image_subset_range _ _)) (fun x hx' => ?_)
      ⟨f z₁, ⟨(t₁, s₁), ⟨mem_univ _, hJ₁⟩, hx⟩, hz₁⟩
    obtain ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := hx'
    by_cases hr : e 0 (t, s) ∈ range f
    · obtain ⟨z, hz⟩ := hr
      rcases lt_or_eq_of_le z.2.2 with hlt | heq
      · exact Or.inl ⟨z, hlt, hz⟩
      · exact absurd (hzero t s (hJ s hs).1 (hz ▸ hcirc ▸ ⟨z, heq, rfl⟩)) (hJ s hs).2
    · exact Or.inr hr
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  refine ⟨hb.longitudeCurve hs₁, .trans _ (hb.longitudeCurve h0).flatLift _
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_)
    (hb.isIsotopic_longitudeCurve h0 hs₁).flatLift, ?_⟩
  · exact congrArg Set.range (funext fun t => (he 0 t).symm)
  · rintro _ ⟨t, rfl⟩
    exact hsub ⟨(t, s₁), ⟨mem_univ _, hJ₁⟩, rfl⟩

namespace SkeinAlgebra

/-- The skein of a peripheral loop is central, for every parameter. -/
theorem commute_skein_of_isPeripheral (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) {γ : SimpleClosedCurve I F} (hγ : γ.IsPeripheral)
    (x : SkeinAlgebra o R A) : Commute (γ.skein o R A) x := by
  classical
  induction x using SkeinAlgebra.induction_on with
  | h0 => exact Commute.zero_right _
  | hadd a b ha hb => exact ha.add_right hb
  | hmk k L => ?_
  refine Commute.smul_right ?_ k
  obtain ⟨f, hf, hcirc⟩ := hγ
  let g : ℂ → F := fun z => if h : z ≠ 0 ∧ ‖z‖ ≤ 1 then f ⟨z, h⟩ else γ 0
  have hmem : ∀ z : punctUnitDisc, (z : ℂ) ≠ 0 ∧ ‖(z : ℂ)‖ ≤ 1 := fun z => ⟨z.2.1, z.2.2.le⟩
  have hg : ∀ z : punctUnitDisc, g z = f ⟨z, hmem z⟩ := fun z => dif_pos (hmem z)
  have hgc : ContinuousOn g punctUnitDisc := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.continuous.comp (continuous_subtype_val.subtype_mk hmem)).congr fun z => (hg z).symm
  have hgi : InjOn g punctUnitDisc := fun a ha b hb hab => by
    rw [show g a = _ from hg ⟨a, ha⟩, show g b = _ from hg ⟨b, hb⟩] at hab
    exact congrArg Subtype.val (hf.injective hab)
  have himage : ∀ P : Set ℂ, P ⊆ punctUnitDisc → g '' P = f '' {z | (z : ℂ) ∈ P} := fun P hP => by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hmem ⟨z, hP hz⟩⟩, hz, (hg ⟨z, hP hz⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, hg ⟨z, hP hz⟩⟩
  have hfin : finrank ℝ ℂ = finrank ℝ E := by rw [hE, Complex.finrank_real_complex]
  have hdisc : g '' punctUnitDisc = f '' {z | ‖(z : ℂ)‖ < 1} := by
    rw [himage _ subset_rfl]
    congr 1
    ext z
    exact ⟨fun h => h.2, fun h => ⟨z.2.1, h⟩⟩
  have hopen : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := hdisc ▸
    (isOpen_image_and_interior_of_injOn (I := I) hfin isOpen_punctUnitDisc hgc hgi).1
  obtain ⟨η, hiso, hη⟩ := exists_curve_mem_disc hE o hf hcirc hopen
  show Commute (mk o R A γ.flatLift) (mk o R A L)
  rw [mk_eq_of_isIsotopic o R A hiso]
  -- a radius below which the link has no points
  obtain ⟨r, hr0, hr⟩ : ∃ r > (0 : ℝ), ∀ z, f z ∈ Prod.fst '' L.image → r ≤ ‖(z : ℂ)‖ :=
    (hf.isCompact_preimage ((FramedLink.isCompact_image L).image continuous_fst)).exists_forall_le'
      (continuous_norm.comp continuous_subtype_val).continuousOn
      fun z _ => norm_pos_iff.2 z.2.1
  set r' := min r 1
  have hr' : 0 < r' ∧ r' ≤ 1 := ⟨lt_min hr0 one_pos, min_le_right _ _⟩
  let W : Opens F := ⟨g '' punctUnitDisc,
    (isOpen_image_and_interior_of_injOn (I := I) hfin isOpen_punctUnitDisc hgc hgi).1⟩
  let small : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < r'}
  have hsmall : small ⊆ punctUnitDisc := fun z hz => ⟨hz.1, hz.2.trans_le hr'.2⟩
  let U : Opens W := ⟨Subtype.val ⁻¹' (g '' small),
    ((isOpen_image_and_interior_of_injOn (I := I) hfin
      (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)) (hgc.mono hsmall)
      (hgi.mono hsmall)).1).preimage continuous_subtype_val⟩
  have : PreconnectedSpace W :=
    Subtype.preconnectedSpace (isPreconnected_punctUnitDisc.image g hgc)
  -- the parameter of a point of the open disc
  have hrange : ∀ w : W, (w : F) ∈ range f := fun w => by
    obtain ⟨z, hz, hzw⟩ := w.2
    exact ⟨_, (hg ⟨z, hz⟩).symm.trans hzw⟩
  let ι := hf.toIsEmbedding.toHomeomorph
  have hι : ∀ w : W, f (ι.symm ⟨w, hrange w⟩) = w := fun w =>
    congrArg Subtype.val (ι.apply_symm_apply ⟨(w : F), hrange w⟩)
  have hιmem : ∀ w : W, (ι.symm ⟨w, hrange w⟩ : ℂ) ∈ punctUnitDisc := fun w => by
    obtain ⟨z, hz, hzw⟩ := w.2
    have : ι.symm ⟨w, hrange w⟩ = ⟨z, hmem ⟨z, hz⟩⟩ :=
      hf.injective ((hι w).trans (hzw.symm.trans (hg ⟨z, hz⟩)))
    rw [this]
    exact hz
  let φ : W ≃ₜ punctUnitDisc :=
    { toFun := fun w => ⟨(ι.symm ⟨w, hrange w⟩ : ℂ), hιmem w⟩
      invFun := fun z => ⟨g z, mem_image_of_mem g z.2⟩
      left_inv := fun w => Subtype.ext ((hg ⟨_, hιmem w⟩).trans (hι w))
      right_inv := fun z => by
        have e := hf.injective ((hι ⟨g z, mem_image_of_mem g z.2⟩).trans (hg z))
        apply Subtype.ext
        have e' := congrArg Subtype.val e
        exact e'
      continuous_toFun := (continuous_subtype_val.comp (ι.symm.continuous.comp
        (continuous_subtype_val.subtype_mk hrange))).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hgc).subtype_mk _ }
  have hU : ∀ w : W, w ∈ U ↔ ‖(φ w : ℂ)‖ < r' := fun w => by
    constructor
    · rintro ⟨z, hz, hzw⟩
      obtain rfl : φ.symm ⟨z, hsmall hz⟩ = w := Subtype.ext hzw
      rw [φ.apply_symm_apply]
      exact hz.2
    · intro h
      exact ⟨φ w, ⟨(φ w).2.1, h⟩, congrArg Subtype.val (φ.symm_apply_apply w)⟩
  let p : W := φ.symm ⟨((r' / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (half_pos hr'.1).ne', by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hr'.1).le]; linarith⟩
  have hp : ‖(φ p : ℂ)‖ < r' := by
    rw [φ.apply_symm_apply, Complex.norm_real, Real.norm_of_nonneg (half_pos hr'.1).le]
    exact half_lt_self hr'.1
  have hsurj : Surjective (mapOpens (o.restrict W) R A U) :=
    mapOpens_surjective_of_homotopic hE _ R A ((hU p).2 hp) fun x y hx hy q => by
      obtain ⟨δ, hδ, hmemδ⟩ :=
        exists_homotopic_norm_lt φ hr'.2 hp ((hU x).1 hx) ((hU y).1 hy) q
      exact ⟨δ, hδ, fun t => (hU _).2 (hmemδ t)⟩
  obtain ⟨a, ha⟩ := mk_mem_range_map (o := o) R A W η.flatLift fun x hx => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    show η t ∈ g '' punctUnitDisc
    exact hdisc ▸ hη ⟨t, rfl⟩
  obtain ⟨b, rfl⟩ := hsurj a
  rw [← ha]
  clear ha
  induction b using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd u v hu hv => simpa only [map_add] using hu.add_left hv
  | hmk l K =>
    show Commute ((mapOpens o R A W) ((mapOpens (o.restrict W) R A U) _)) _
    rw [map_smul, map_smul]
    refine Commute.smul_left ?_ l
    simp only [mapOpens, inducedMap_mk]
    show _ * _ = _ * _
    rw [mk_mul_mk, mk_mul_mk]
    refine mk_eq_of_isIsotopic o R A (FramedLink.stack_comm_of_disjoint _ _ ?_)
    refine Set.disjoint_left.2 ?_
    rintro y ⟨q, hq, rfl⟩ hy
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hq
    obtain ⟨z, hz, hzw⟩ := ((K.band i t).proj.1).2
    have hle := hr ⟨z, hmem ⟨z, hsmall hz⟩⟩ (by rw [← hg ⟨z, hsmall hz⟩, hzw]; exact hy)
    exact absurd hle (not_le.2 (hz.2.trans_le (min_le_left _ _)))

/-- The skeins of peripheral loops lie in the centre, for every parameter. -/
theorem peripheralSkeins_subset_center (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    peripheralSkeins o R A ⊆ Subalgebra.center R (SkeinAlgebra o R A) := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact Subalgebra.mem_center_iff.2 fun x =>
    ((commute_skein_of_isPeripheral hE o R A hγ x).eq).symm

end SkeinAlgebra

end Canon

import Canon.Other.Proofs.Lemmas.Analysis.PeriodicStraightening
import Canon.Other.Proofs.Lemmas.Manifold.BandLifts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Lemmas.Skein.Layers.HeightMap
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram

/-!
# Positioning flat links against a pants decomposition

A flat link is moved by motions in bands round the curves of a diagram until its shadow crosses
every curve transversally, and then until it runs straight through every band at given positions,
with the same numbers of crossings. So every vector of a handlebody is a combination of those of
transversal flat links.

## Main results

* `Canon.FramedLink.IsFlat.exists_isTransverseFlat`
* `Canon.FramedLink.IsTransverseFlat.exists_isStraightAt`
* `Canon.collarVector_mk_mem_crossingSpan_collarSigns`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

namespace FramedLink

variable {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {b : ℝ × ℝ → F}
  {γ : SimpleClosedCurve I F}

/-- A flat link follows a motion of an annular band. -/
theorem IsFlat.exists_bandMove (hL : L.IsFlat) (hb : IsAnnularBand I b)
    {g : ℝ → ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => g p.1 p.2)
    (hper : ∀ s x y, g s (x + 1, y) = g s (x, y) + (1, 0)) (hinj : ∀ s, Injective (g s))
    (hd : ∀ s q, Injective (fderiv ℝ (g s) q)) (h0 : ∀ q, g 0 q = q) {a : ℝ}
    (hfix : ∀ s q, a < |q.2| → g s q = q) :
    ∃ (L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
      (e : Fin L.numComponents ≃ Fin L'.numComponents) (Φ : F → F),
      L.IsIsotopic L' ∧ L'.IsFlat ∧ Injective Φ ∧ (∀ q, Φ (b q) = b (g 1 q)) ∧
      (∀ x ∉ b '' {q | |q.2| ≤ a}, Φ x = x) ∧
      (∀ i t, (L'.curve (e i) t).1 = Φ (L.curve i t).1) ∧ L'.shadow = Φ '' L.shadow := by
  obtain ⟨Φ, hΦ, hΦi, hΦd, hin, hout, hid⟩ := hb.exists_motion hg hper hinj hd hfix
  obtain ⟨L', e, hiso, hv, he⟩ :=
    hL.isVerticallyFramed.exists_isIsotopic_move hΦ hΦi hΦd (hid 0 (funext h0))
  refine ⟨L', e, Φ 1, hiso, hL.of_fst_eq hv e (hΦi 1) (fun i t => congrArg Prod.fst (he i t))
    (fun i j s t h => by rw [he, he, h]), hΦi 1, hin 1, hout 1,
    fun i t => congrArg Prod.fst (he i t), ?_⟩
  ext x
  rw [mem_shadow]
  constructor
  · rintro ⟨j, t, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨_, mem_shadow.2 ⟨i, t, rfl⟩, (congrArg Prod.fst (he i t)).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_shadow.1 hy
    exact ⟨e i, t, congrArg Prod.fst (he i t)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Transversality to a curve is kept by a move that rests near the curve. -/
lemma IsShadowTransverse.of_move (h : L.IsShadowTransverse γ)
    {L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) {Φ : F → F} (hinj : Injective Φ)
    (he : ∀ i t, (L'.curve (e i) t).1 = Φ (L.curve i t).1) {K : Set F} (hK : IsCompact K)
    (hd : Disjoint γ.range K) (hfix : ∀ x ∉ K, Φ x = x) : L'.IsShadowTransverse γ := by
  intro j s t hst
  obtain ⟨i, rfl⟩ := e.surjective j
  have hmem : γ t ∉ K := disjoint_left.1 hd ⟨t, rfl⟩
  have hx : (L.curve i s).1 = γ t := hinj (by rw [hfix _ hmem, ← he]; exact hst)
  have hev : (fun u => (L'.curve (e i) u).1) =ᶠ[𝓝 s] fun u => (L.curve i u).1 := by
    filter_upwards [(L.contMDiff_curve_fst i).continuous.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds (show (L.curve i s).1 ∈ Kᶜ by rwa [mem_compl_iff, hx]))]
      with u hu
    rw [he, hfix _ hu]
  have hvel : L'.shadowVelocity I Prod.fst (e i) s = L.shadowVelocity I Prod.fst i s := by
    show (mfderiv 𝓘(ℝ) I (fun u => (L'.curve (e i) u).1) s (1 : ℝ) : E) = _
    rw [hev.mfderiv_eq]
    rfl
  rw [hvel]
  exact h i s t hx

omit [TopologicalSpace F] [T2Space F] in
/-- A move of a band changes no point of a set off the band. -/
lemma inter_eq_of_move {Φ : F → F} (hΦb : ∀ q, ∃ q', Φ (b q) = b q')
    (hfix : ∀ x ∉ range b, Φ x = x) (S : Set F) {O : Set F} (hO : Disjoint O (range b)) :
    Φ '' S ∩ O = S ∩ O := by
  ext y
  refine ⟨?_, fun ⟨hy, hyO⟩ => ⟨⟨y, hy, hfix y (disjoint_left.1 hO hyO)⟩, hyO⟩⟩
  rintro ⟨⟨x, hx, rfl⟩, hyO⟩
  have hxb : x ∉ range b := by
    rintro ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := hΦb q
    exact disjoint_left.1 hO hyO ⟨q', hq'.symm⟩
  rw [hfix x hxb] at hyO ⊢
  exact ⟨hx, hyO⟩

/-- A flat link is moved inside a band to one crossing the core transversally. -/
theorem IsFlat.exists_isShadowTransverse_core (hL : L.IsFlat) (hb : IsAnnularBand I b)
    (hcore : ∀ t, b (t, 0) = γ t) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧ L'.IsFlat ∧
      L'.IsShadowTransverse γ ∧
      ∀ δ : SimpleClosedCurve I F, Disjoint δ.range (range b) → L.IsShadowTransverse δ →
        L'.IsShadowTransverse δ := by
  obtain ⟨s₀, hs₀, hreg⟩ :=
    hb.exists_regular_level (f := fun i t => (L.curve i t).1) fun i => L.contMDiff_curve_fst i
  obtain ⟨ψ, hψ, hψd, hψfix, hψ0⟩ := exists_move_point (p := -1) (q := 1)
    (⟨by linarith [hs₀.1], hs₀.2⟩ : s₀ ∈ Ioo (-1 : ℝ) 1) (⟨by norm_num, by norm_num⟩ :
      (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
  obtain ⟨g, hg, hper, hinj, hd, h0, hfix, hg1⟩ := exists_height_motion hψ hψd (a := 1)
    fun t ht => hψfix t fun h => ht.not_ge (abs_le.2 ⟨h.1.le, h.2.le⟩)
  obtain ⟨L', e, Φ, hiso, hflat, hΦi, hin, hout, he, -⟩ :=
    hL.exists_bandMove hb hg hper hinj hd h0 hfix
  refine ⟨L', hiso, hflat, fun j t u hju => ?_, fun δ hδ h =>
    h.of_move e hΦi he (hb.isCompact_image_strip 1) (hδ.mono_right (image_subset_range _ _)) hout⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [he, ← hcore] at hju
  -- the point comes from the regular level
  have hxb : (L.curve i t).1 ∈ range b := by
    by_contra hx
    rw [hout _ fun h => hx (image_subset_range _ _ h)] at hju
    exact hx ⟨_, hju.symm⟩
  obtain ⟨q, hq⟩ := hxb
  rw [← hq, hin, hg1] at hju
  obtain ⟨h2, m, h1⟩ := hb.injective_mod _ _ hju
  have hq2 : q.2 = s₀ :=
    (strictMono_of_deriv_pos hψd).injective (by rw [hψ0]; exact h2)
  have hq' : b (u, s₀) = (L.curve i t).1 := by
    rw [← hq, show (u, s₀) = (q.1 + m, q.2) from Prod.ext h1 hq2.symm, hb.apply_add_int]
  obtain ⟨w, V, hV, htV, hw, hwt, hew⟩ :=
    hb.exists_lift (f := fun t => (L.curve i t).1) (L.contMDiff_curve_fst i) hq'
  have hwd : HasDerivAt w (deriv w t) t :=
    ((hw.contDiffAt (hV.mem_nhds htV)).differentiableAt (by simp)).hasDerivAt
  have hev : b ∘ w =ᶠ[𝓝 t] fun t => (L.curve i t).1 := eventually_of_mem (hV.mem_nhds htV) hew
  have hne := hreg i w t hwd.differentiableAt (by rw [hwt]) hev
  have hw₁ : HasDerivAt (fun x => g 1 (w x))
      ((deriv w t).1, deriv ψ (w t).2 * (deriv w t).2) t := by
    simp only [hg1]
    exact ((hasFDerivAt_fst (p := w t)).comp_hasDerivAt t hwd).prodMk
      ((hψ.differentiable (by simp) _).hasDerivAt.comp t
        ((hasFDerivAt_snd (p := w t)).comp_hasDerivAt t hwd))
  have hev₁ : b ∘ (fun x => g 1 (w x)) =ᶠ[𝓝 t] fun x => (L'.curve (e i) x).1 :=
    hev.mono fun x hx => by
      show b (g 1 (w x)) = _
      rw [← hin, show b (w x) = _ from hx]
      exact (he i x).symm
  refine (hb.linearIndependent_velocity_iff hcore hw₁.differentiableAt
    (by rw [hg1, hwt]; exact Prod.ext rfl hψ0) hev₁).2 ?_
  rw [hw₁.deriv]
  exact mul_ne_zero (hψd _).ne' hne

omit [FiniteDimensional ℝ E] in
/-- The parameters of a period at which a shadow lies on a curve that it crosses transversally
are finite in number. -/
lemma IsShadowTransverse.finite_times (h : L.IsShadowTransverse γ)
    (hb : IsAnnularBand I b) (hcore : ∀ t, b (t, 0) = γ t) (i : Fin L.numComponents) :
    {t ∈ Icc (0 : ℝ) 1 | (L.curve i t).1 ∈ γ.range}.Finite := by
  have hc : IsCompact {t ∈ Icc (0 : ℝ) 1 | (L.curve i t).1 ∈ γ.range} :=
    isCompact_Icc.inter_right
      ((γ.periodic.compact_of_continuous one_ne_zero γ.contMDiff_toFun.continuous).isClosed.preimage
        (L.contMDiff_curve_fst i).continuous)
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun t ⟨_, u, hu⟩ => ?_)
  obtain ⟨w, V, hV, htV, hw, hwt, hew⟩ := hb.exists_lift (f := fun t => (L.curve i t).1)
    (L.contMDiff_curve_fst i) (q := (u, 0)) (by rw [hcore]; exact hu)
  have hwd := (hw.contDiffAt (hV.mem_nhds htV)).differentiableAt (n := ∞) (by simp)
  have hne := (hb.linearIndependent_velocity_iff hcore hwd hwt
    (eventually_of_mem (hV.mem_nhds htV) hew)).1 (h i t u hu.symm)
  have hd : HasDerivAt (fun x => (w x).2) (deriv w t).2 t :=
    (hasFDerivAt_snd (p := w t)).comp_hasDerivAt t hwd.hasDerivAt
  obtain ⟨O, hOsub, hO, htO⟩ := mem_nhds_iff.1 (inter_mem (hV.mem_nhds htV)
    (eventually_nhdsWithin_iff.1 (hd.eventually_ne hne (c := 0))))
  refine ⟨O, hO, Subset.antisymm (fun x ⟨hxO, _, v, hv⟩ => ?_)
    (by simpa using ⟨htO, ‹_›, u, hu⟩)⟩
  by_contra hxt
  obtain ⟨hxV, hx⟩ := hOsub hxO
  refine hx hxt ?_
  have he : b (w x) = b (v, 0) := (hew hxV).trans (hv.symm.trans (hcore v).symm)
  exact (hb.injective_mod _ _ he).1

omit [FiniteDimensional ℝ E] in
/-- A shadow meets a curve that it crosses transversally in finitely many points. -/
lemma IsShadowTransverse.finite_inter (h : L.IsShadowTransverse γ)
    (hb : IsAnnularBand I b) (hcore : ∀ t, b (t, 0) = γ t) :
    (L.shadow ∩ γ.range).Finite := by
  refine ((finite_iUnion fun i => (h.finite_times hb hcore i).image
    fun t => (L.curve i t).1)).subset ?_
  rintro _ ⟨hx, hγ⟩
  obtain ⟨i, t, rfl⟩ := mem_shadow.1 hx
  have hfr : L.curve i (Int.fract t) = L.curve i t := by
    rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor]]
    exact (L.periodic_band_proj i).sub_int_mul_eq _
  exact mem_iUnion.2 ⟨i, Int.fract t,
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by rwa [hfr]⟩,
    congrArg Prod.fst hfr⟩

omit [FiniteDimensional ℝ E] in
/-- Near a curve that it crosses transversally the shadow of a flat link consists of as many
graphs over the second coordinate of a band as there are crossings. -/
theorem IsFlat.exists_graphs (hL : L.IsFlat) (hb : IsAnnularBand I b)
    (hcore : ∀ t, b (t, 0) = γ t) (h : L.IsShadowTransverse γ) {n : ℕ}
    (hn : (L.shadow ∩ γ.range).ncard = n) :
    ∃ f : Fin n → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧ StrictMono (fun j => f j 0) ∧
      (∀ i j, f j 0 < f i 0 + 1) ∧ ∃ ε > 0, ∀ x s, |s| ≤ ε →
        (b (x, s) ∈ L.shadow ↔ ∃ j, ∃ m : ℤ, x = f j s + m) := by
  classical
  -- the parameters of the crossings on the curve
  set P : Set ℝ := {u ∈ Ico (0 : ℝ) 1 | γ u ∈ L.shadow}
  have hinj : InjOn γ.toFun P := fun u hu v hv huv => by
    obtain ⟨m, hm⟩ := γ.injective_mod u v huv
    have h1 : -1 < (m : ℝ) := by linarith [hu.1.2, hv.1.1]
    have h2 : (m : ℝ) < 1 := by linarith [hu.1.1, hv.1.2]
    have h1' : -1 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    obtain rfl : m = 0 := by omega
    simpa using hm.symm
  have himg : γ.toFun '' P = L.shadow ∩ γ.range := by
    refine Subset.antisymm (fun _ ⟨u, hu, e⟩ => e ▸ ⟨hu.2, u, rfl⟩) ?_
    rintro _ ⟨hx, u, rfl⟩
    have hfr : γ (Int.fract u) = γ u := by
      rw [show Int.fract u = u - ⌊u⌋ * 1 by rw [mul_one, Int.self_sub_floor]]
      exact γ.periodic.sub_int_mul_eq _
    exact ⟨Int.fract u, ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, by rwa [hfr]⟩, hfr⟩
  have hPf : P.Finite := by
    refine Set.Finite.of_finite_image ?_ hinj
    rw [himg]
    exact h.finite_inter hb hcore
  have hcard : hPf.toFinset.card = n := by
    rw [← ncard_eq_toFinset_card _ hPf, ← hinj.ncard_image, himg, hn]
  set c := hPf.toFinset.orderEmbOfFin hcard
  have hcP : ∀ j, c j ∈ P := fun j => hPf.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard j)
  have hcsurj : ∀ u ∈ P, ∃ j, c j = u := fun u hu => by
    have : u ∈ range c := by
      rw [Finset.range_orderEmbOfFin]
      exact hPf.mem_toFinset.2 hu
    exact this
  -- one graph through each crossing
  choose i₀ t₀ ht₀ using fun j => mem_shadow.1 (hcP j).2
  choose f hf hf0 hfu hfs using fun j => hb.exists_graph (f := fun t => (L.curve (i₀ j) t).1)
    (L.contMDiff_curve_fst (i₀ j)) hcore (ht₀ j) (h (i₀ j) (t₀ j) (c j) (ht₀ j))
  refine ⟨f, hf, by simpa only [hf0] using c.strictMono, fun i j => ?_, ?_⟩
  · rw [hf0, hf0]
    linarith [(hcP i).1.1, (hcP j).1.2]
  -- no other points of the shadow near the curve
  let G : Set F := {y | ∃ j s, y = b (f j s, s)}
  have hkey : ∀ i τ, (L.curve i τ).1 ∈ γ.range → ∀ᶠ u in 𝓝 τ, (L.curve i u).1 ∈ G := by
    intro i τ ⟨u, hu⟩
    have hu' : γ u = (L.curve i τ).1 := hu
    obtain ⟨j, hj⟩ := hcsurj (Int.fract u) ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, by
      rw [show Int.fract u = u - ⌊u⌋ * 1 by rw [mul_one, Int.self_sub_floor],
        show γ (u - ⌊u⌋ * 1) = γ u from γ.periodic.sub_int_mul_eq _, hu']
      exact mem_shadow.2 ⟨i, τ, rfl⟩⟩
    have heq : (L.curve (i₀ j) (t₀ j)).1 = (L.curve i τ).1 := by
      rw [ht₀ j, hj, show Int.fract u = u - ⌊u⌋ * 1 by rw [mul_one, Int.self_sub_floor],
        show γ (u - ⌊u⌋ * 1) = γ u from γ.periodic.sub_int_mul_eq _, hu']
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective (i₀ j) i (t₀ j) τ
      (hL.injOn_fst (L.proj_band_mem_image _ _) (L.proj_band_mem_image _ _) heq)
    have hc : Tendsto (fun v : ℝ => v - (k : ℝ)) (𝓝 τ) (𝓝 (t₀ j)) := by
      have := (continuous_sub_right (k : ℝ)).tendsto τ
      rwa [show τ - (k : ℝ) = t₀ j by rw [hk]; ring] at this
    filter_upwards [hc.eventually (hfu j)] with v ⟨s, hs⟩
    refine ⟨j, s, ?_⟩
    rw [← hs]
    have hp := (L.periodic_band_proj (i₀ j)).sub_int_mul_eq k (x := v)
    rw [mul_one] at hp
    exact (congrArg Prod.fst hp).symm
  let K : Set F := ⋃ i, (fun t => (L.curve i t).1) ''
    (Icc 0 1 \ interior {t | (L.curve i t).1 ∈ G})
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.diff isOpen_interior).image (L.contMDiff_curve_fst i).continuous
  have hKγ : ∀ x, b (x, 0) ∉ K := fun x hx => by
    obtain ⟨i, t, ⟨-, ht⟩, e⟩ := mem_iUnion.1 hx
    exact ht (mem_interior_iff_mem_nhds.2 (hkey i t ⟨x, ((e.trans (hcore x)).symm :)⟩))
  obtain ⟨u₁, v₁, -, hv₁, hu₁, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hK.isClosed.isOpen_compl.preimage hb.contMDiff.continuous)
    (fun ⟨x, y⟩ hxy => by obtain ⟨-, rfl⟩ : x ∈ Icc (0 : ℝ) 1 ∧ y = 0 := hxy; exact hKγ x)
  obtain ⟨ε, hε, hεv⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 hfs).and (hv₁.mem_nhds (hv0 rfl)))
  refine ⟨ε / 2, by linarith, fun x s hs => ⟨fun hx => ?_, ?_⟩⟩
  · have hε' := hεv (show dist s 0 < ε by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    have hnK : b (x, s) ∉ K := by
      rw [← hb.apply_fract x s]
      exact huv (show (Int.fract x, s) ∈ u₁ ×ˢ v₁ from
        ⟨hu₁ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hε'.2⟩)
    obtain ⟨i, t, ht⟩ := mem_shadow.1 hx
    have hfr : L.curve i (Int.fract t) = L.curve i t := by
      rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor]]
      exact (L.periodic_band_proj i).sub_int_mul_eq _
    have hG : (L.curve i (Int.fract t)).1 ∈ G := by
      by_contra hG
      exact hnK (mem_iUnion.2 ⟨i, Int.fract t,
        ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun h => hG (interior_subset h :)⟩,
        (congrArg Prod.fst hfr).trans ht⟩)
    obtain ⟨j, s', hs'⟩ := hG
    rw [hfr, ht] at hs'
    obtain ⟨h2, m, h1⟩ := hb.injective_mod _ _ hs'.symm
    simp only at h1 h2
    exact ⟨j, m, by rw [h1, h2]⟩
  · rintro ⟨j, m, rfl⟩
    obtain ⟨t, ht⟩ := (hεv (show dist s 0 < ε by
      rw [dist_zero_right, Real.norm_eq_abs]; linarith)).1 j
    rw [hb.apply_add_int, ← ht]
    exact mem_shadow.2 ⟨_, t, rfl⟩

/-- A flat link crossing the core of a band transversally is moved inside the band to one that
runs straight through it at given positions. -/
theorem IsFlat.exists_isStraightAt_band (hL : L.IsFlat) (hb : IsAnnularBand I b)
    (hcore : ∀ t, b (t, 0) = γ t) (h : L.IsShadowTransverse γ) {n : ℕ}
    (hn : (L.shadow ∩ γ.range).ncard = n) {x : Fin n → ℝ} (hx : StrictMono x)
    (hx1 : ∀ i j, x j < x i + 1) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧ L'.IsFlat ∧
      L'.IsStraightAt b x ∧
      (∀ O : Set F, Disjoint O (range b) → L'.shadow ∩ O = L.shadow ∩ O) ∧
      ∀ δ : SimpleClosedCurve I F, Disjoint δ.range (range b) → L.IsShadowTransverse δ →
        L'.IsShadowTransverse δ := by
  obtain ⟨f, hf, hf0, hf1, ε, hε, hgraph⟩ := hL.exists_graphs hb hcore h hn
  obtain ⟨g, ε', hε', hg, hper, hinj, hd, hg0, hg2, hfix, hend⟩ :=
    exists_periodic_straightening hf hf0 hf1 hx hx1 (a := 1) one_pos
  obtain ⟨L₁, e₁, Φ₁, hiso₁, hflat₁, hΦ₁, hin₁, hout₁, he₁, hsh₁⟩ :=
    hL.exists_bandMove hb hg hper hinj hd hg0 hfix
  set η := min (min ε ε') 1
  have hη : 0 < η := lt_min (lt_min hε hε') one_pos
  obtain ⟨ψ₁, hψ₁, hψ₁d, hψ₁fix, hψ₁η⟩ := exists_move_point (p := 0) (q := 2)
    (⟨hη, (min_le_right _ _).trans_lt one_lt_two⟩ : η ∈ Ioo (0 : ℝ) 2)
    (⟨one_pos, one_lt_two⟩ : (1 : ℝ) ∈ Ioo (0 : ℝ) 2)
  obtain ⟨ψ₂, hψ₂, hψ₂d, hψ₂fix, hψ₂η⟩ := exists_move_point (p := -2) (q := 0)
    (⟨by linarith [min_le_right (min ε ε') 1], by linarith⟩ : -η ∈ Ioo (-2 : ℝ) 0)
    (⟨by norm_num, by norm_num⟩ : (-1 : ℝ) ∈ Ioo (-2 : ℝ) 0)
  set ψ := ψ₁ ∘ ψ₂
  have hψd : ∀ t, 0 < deriv ψ t := fun t => by
    rw [deriv_comp t (hψ₁.differentiable (by simp) _) (hψ₂.differentiable (by simp) _)]
    exact mul_pos (hψ₁d _) (hψ₂d _)
  have hψη : ψ η = 1 ∧ ψ (-η) = -1 :=
    ⟨(congrArg ψ₁ (hψ₂fix η fun h => by linarith [h.2])).trans hψ₁η,
      (congrArg ψ₁ hψ₂η).trans (hψ₁fix _ fun h => by linarith [h.1])⟩
  obtain ⟨g', hg', hper', hinj', hd', hg'0, hfix', hg'1⟩ := exists_height_motion
    (hψ₁.comp hψ₂) hψd (a := 2) fun t ht => by
      show ψ₁ (ψ₂ t) = t
      rw [hψ₂fix t fun h => ht.not_ge (abs_le.2 ⟨h.1.le, by linarith [h.2]⟩),
        hψ₁fix t fun h => ht.not_ge (abs_le.2 ⟨by linarith [h.1], h.2.le⟩)]
  obtain ⟨L₂, e₂, Φ₂, hiso₂, hflat₂, hΦ₂, hin₂, hout₂, he₂, hsh₂⟩ :=
    hflat₁.exists_bandMove hb hg' hper' hinj' hd' hg'0 hfix'
  have hmono : StrictMono ψ := strictMono_of_deriv_pos hψd
  have hfix₁ : ∀ y ∉ range b, Φ₁ y = y := fun y hy => hout₁ y fun h => hy (image_subset_range _ _ h)
  have hfix₂ : ∀ y ∉ range b, Φ₂ y = y := fun y hy => hout₂ y fun h => hy (image_subset_range _ _ h)
  -- the graphs end on the lines
  have hline : ∀ j s, |s| ≤ η → Φ₂ (Φ₁ (b (f j s, s))) = b (x j, ψ s) := fun j s hs => by
    rw [hin₁, hend j s (hs.trans ((min_le_left _ _).trans (min_le_right _ _))), hin₂, hg'1]
  have hψle : ∀ s, |ψ s| ≤ 1 ↔ |s| ≤ η := fun s => by
    rw [abs_le, abs_le, ← hψη.2, ← hψη.1, hmono.le_iff_le, hmono.le_iff_le]
  refine ⟨L₂, .trans _ _ _ hiso₁ hiso₂, hflat₂, fun t s hs => ⟨fun hts => ?_, ?_⟩,
    fun O hO => ?_, fun δ hδ hδt => (hδt.of_move e₁ hΦ₁ he₁ (hb.isCompact_image_strip 1)
      (hδ.mono_right (image_subset_range _ _)) hout₁).of_move e₂ hΦ₂ he₂
      (hb.isCompact_image_strip 2) (hδ.mono_right (image_subset_range _ _)) hout₂⟩
  · rw [hsh₂, hsh₁, image_image] at hts
    obtain ⟨y, hy, (hyts : Φ₂ (Φ₁ y) = b (t, s))⟩ := hts
    have hyb : y ∈ range b := by
      by_contra hyb
      rw [hfix₁ y hyb, hfix₂ y hyb] at hyts
      exact hyb ⟨_, hyts.symm⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := hyb
    have hv : |v| ≤ η := by
      rw [hin₁, hin₂, hg'1] at hyts
      obtain ⟨h2, -⟩ := hb.injective_mod _ _ hyts
      rw [← hψle]
      simp only [hg2] at h2
      show |(ψ₁ ∘ ψ₂) v| ≤ 1
      rwa [h2]
    obtain ⟨j, m, rfl⟩ :=
      (hgraph u v (hv.trans ((min_le_left _ _).trans (min_le_left _ _)))).1 hy
    rw [hb.apply_add_int, hline j v hv] at hyts
    obtain ⟨-, k, hk⟩ := hb.injective_mod _ _ hyts
    exact ⟨j, k, hk⟩
  · rintro ⟨j, m, rfl⟩
    obtain ⟨v, -, rfl⟩ : ∃ v ∈ Icc (-η) η, ψ v = s := by
      refine intermediate_value_Icc (by linarith) (hψ₁.comp hψ₂).continuous.continuousOn ?_
      show s ∈ Icc (ψ (-η)) (ψ η)
      rw [hψη.1, hψη.2]
      exact abs_le.1 hs
    have hv := (hψle v).1 hs
    rw [hb.apply_add_int, ← hline j v hv, hsh₂, hsh₁]
    refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
    exact (hgraph _ _ (hv.trans ((min_le_left _ _).trans (min_le_left _ _)))).2 ⟨j, 0, by simp⟩
  · rw [hsh₂, inter_eq_of_move (fun q => ⟨_, hin₂ q⟩) hfix₂ _ hO, hsh₁,
      inter_eq_of_move (fun q => ⟨_, hin₁ q⟩) hfix₁ _ hO]

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- A flat link whose shadow near the core of a band lies in straight strands crosses the core
transversally. -/
theorem IsFlat.isShadowTransverse_of_straight (hL : L.IsFlat) (hb : IsAnnularBand I b)
    (hcore : ∀ t, b (t, 0) = γ t) {n : ℕ} {x : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t s, |s| ≤ δ → b (t, s) ∈ L.shadow → ∃ j, ∃ m : ℤ, t = x j + m) :
    L.IsShadowTransverse γ := by
  intro i t u hu
  obtain ⟨w, V, hV, htV, hw, hwt, hew⟩ := hb.exists_lift (f := fun t => (L.curve i t).1)
    (L.contMDiff_curve_fst i) (q := (u, 0)) (by rw [hcore]; exact hu.symm)
  have hwd := (hw.contDiffAt (hV.mem_nhds htV)).differentiableAt (n := ∞) (by simp)
  have hev : b ∘ w =ᶠ[𝓝 t] fun t => (L.curve i t).1 := eventually_of_mem (hV.mem_nhds htV) hew
  refine (hb.linearIndependent_velocity_iff hcore hwd hwt hev).2 fun h0 => ?_
  -- the first coordinate takes countably many values near the parameter
  have hc1 : ContinuousAt (fun y => (w y).2) t :=
    continuous_snd.continuousAt.comp hwd.continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hV.mem_nhds htV)
    (hc1.preimage_mem_nhds (Icc_mem_nhds (show -δ < (w t).2 by rw [hwt]; linarith)
      (show (w t).2 < δ by rw [hwt]; exact hδ))))
  have hsub : (fun y => (w y).1) '' Metric.ball t r ⊆ ⋃ j, ⋃ m : ℤ, {x j + (m : ℝ)} := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyV, hy2⟩ := hball hy
    obtain ⟨j, m, hjm⟩ := h (w y).1 (w y).2 (abs_le.2 hy2) (by
      rw [Prod.mk.eta, show b (w y) = _ from hew hyV]
      exact mem_shadow.2 ⟨i, y, rfl⟩)
    exact mem_iUnion₂.2 ⟨j, m, hjm⟩
  have hss : ((fun y => (w y).1) '' Metric.ball t r).Subsingleton := by
    by_contra hns
    rw [not_subsingleton_iff] at hns
    obtain ⟨a, ha, c, hc, hac⟩ := hns
    have hconv := (isPreconnected_iff_ordConnected.1 ((convex_ball t r).isPreconnected.image
      _ (continuous_fst.comp_continuousOn (hw.continuousOn.mono fun y hy => (hball hy).1))))
    have hcount : (uIcc a c).Countable := Countable.mono ((hconv.uIcc_subset ha hc).trans hsub)
      (countable_iUnion fun j => countable_iUnion fun m => countable_singleton _)
    have hzero := hcount.measure_zero MeasureTheory.volume
    rw [Real.volume_interval, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hzero
    exact hac hzero.symm
  have hconst : (fun y => (w y).1) =ᶠ[𝓝 t] fun _ => (w t).1 := by
    filter_upwards [Metric.ball_mem_nhds t hr] with y hy
    exact hss ⟨y, hy, rfl⟩ ⟨t, Metric.mem_ball_self hr, rfl⟩
  have h1 : (deriv w t).1 = 0 := by
    have hd : HasDerivAt (fun y => (w y).1) (deriv w t).1 t :=
      (hasFDerivAt_fst (p := w t)).comp_hasDerivAt t hwd.hasDerivAt
    rw [← hd.deriv, hconst.deriv_eq, deriv_const]
  refine hL.isVerticallyFramed.curveVelocity_fst_ne_zero i t ?_
  show (curveVelocity I (fun u => (L.curve i u).1) t : E) = 0
  rw [hb.curveVelocity_of_lift hwd hev]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (w t))
    (show deriv w t = 0 from Prod.ext h1 h0)).trans (map_zero _)

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- A flat link straight in a band crosses its core transversally. -/
theorem IsFlat.isShadowTransverse_of_isStraightAt (hL : L.IsFlat) (hb : IsAnnularBand I b)
    (hcore : ∀ t, b (t, 0) = γ t) {n : ℕ} {x : Fin n → ℝ} (h : L.IsStraightAt b x) :
    L.IsShadowTransverse γ :=
  hL.isShadowTransverse_of_straight hb hcore one_pos fun t s hs => (h t s hs).1

variable {P : SimpleDiagram I F} {β : Fin P.numComponents → ℝ × ℝ → F}

/-- A flat link is isotopic to one whose shadow crosses all curves of a diagram transversally. -/
theorem IsFlat.exists_isTransverseFlat (hL : L.IsFlat) (hb : ∀ i, IsAnnularBand I (β i))
    (hcore : ∀ i t, β i (t, 0) = P.component i t)
    (hdis : Pairwise (Disjoint on fun i => range (β i))) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsIsotopic L' ∧ L'.IsTransverseFlat P := by
  classical
  suffices h : ∀ S : Finset (Fin P.numComponents),
      ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
        L.IsIsotopic L' ∧ L'.IsFlat ∧ ∀ i ∈ S, L'.IsShadowTransverse (P.component i) by
    obtain ⟨L', hiso, hflat, ht⟩ := h Finset.univ
    exact ⟨L', hiso, hflat, fun i => ht i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨L, .refl _, hL, by simp⟩
  | insert i S hi ih =>
    obtain ⟨L₁, hiso₁, hflat₁, ht₁⟩ := ih
    obtain ⟨L₂, hiso₂, hflat₂, ht₂, hkeep⟩ :=
      hflat₁.exists_isShadowTransverse_core (hb i) (hcore i)
    refine ⟨L₂, .trans _ _ _ hiso₁ hiso₂, hflat₂, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact ht₂
    · refine hkeep _ ((hdis (ne_of_mem_of_not_mem hk hi)).mono_left ?_) (ht₁ k hk)
      rintro _ ⟨t, rfl⟩
      exact ⟨(t, 0), hcore k t⟩

/-- A transversal flat link is isotopic to one that has the same numbers of crossings and runs
straight through all bands at given positions. -/
theorem IsTransverseFlat.exists_isStraightAt (hL : L.IsTransverseFlat P)
    (hb : ∀ i, IsAnnularBand I (β i)) (hcore : ∀ i t, β i (t, 0) = P.component i t)
    (hdis : Pairwise (Disjoint on fun i => range (β i)))
    (x : ∀ i, Fin (crossingNumbers P L i) → ℝ) (hx : ∀ i, StrictMono (x i))
    (hx1 : ∀ i j, |x i j| < 1 / 4) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧
      L'.IsTransverseFlat P ∧ crossingNumbers P L' = crossingNumbers P L ∧
      ∀ i, L'.IsStraightAt (β i) (x i) := by
  classical
  have hrange : ∀ k, (P.component k).range ⊆ range (β k) := fun k => by
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), hcore k t⟩
  suffices h : ∀ S : Finset (Fin P.numComponents),
      ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧ L'.IsFlat ∧
        (∀ i ∈ S, L'.IsStraightAt (β i) (x i)) ∧
        ∀ i ∉ S, L'.IsShadowTransverse (P.component i) ∧
          crossingNumbers P L' i = crossingNumbers P L i by
    obtain ⟨L', hiso, hflat, hst, -⟩ := h Finset.univ
    refine ⟨L', hiso, ⟨hflat, fun i => hflat.isShadowTransverse_of_isStraightAt (hb i) (hcore i)
      (hst i (Finset.mem_univ i))⟩, funext fun i => ?_, fun i => hst i (Finset.mem_univ i)⟩
    exact (hst i (Finset.mem_univ i)).ncard_inter (hb i) (hcore i)
      (fun j => (hx1 i j).trans (by norm_num)) (hx i).injective
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨L, .refl _, hL.1, by simp, fun i _ => ⟨hL.2 i, rfl⟩⟩
  | insert i S hi ih =>
    obtain ⟨L₁, hiso₁, hflat₁, hst₁, hrest₁⟩ := ih
    obtain ⟨ht, hn⟩ := hrest₁ i hi
    obtain ⟨L₂, hiso₂, hflat₂, hst₂, hsame, hkeep⟩ :=
      hflat₁.exists_isStraightAt_band (hb i) (hcore i) ht hn (hx i) fun j k => by
        have h1 := abs_lt.1 (hx1 i j)
        have h2 := abs_lt.1 (hx1 i k)
        linarith
    refine ⟨L₂, .trans _ _ _ hiso₁ hiso₂, hflat₂, fun k hk => ?_, fun k hk => ?_⟩
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hst₂
      · intro t s hs
        rw [← hst₁ k hk t s hs]
        have h := Set.ext_iff.1 (hsame _ (hdis (ne_of_mem_of_not_mem hk hi))) (β k (t, s))
        simpa using h
    · rw [Finset.mem_insert, not_or] at hk
      obtain ⟨hk1, hk2⟩ := hrest₁ k hk.2
      refine ⟨hkeep _ ((hdis hk.1).mono_left (hrange k)) hk1, ?_⟩
      rw [← hk2, crossingNumbers, crossingNumbers, hsame _ ((hdis hk.1).mono_left (hrange k))]

end FramedLink

variable {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- The vector of a link of the collar is a combination of those of transversal flat links with the
same signs round the holes. -/
theorem collarVector_mk_mem_crossingSpan_collarSigns (hE : Module.finrank ℝ E = 2)
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    (R : Type*) [CommRing R] (A : Rˣ) {P : SimpleDiagram I F}
    {β : Fin P.numComponents → ℝ × ℝ → F} (hb : ∀ i, IsAnnularBand I (β i))
    (hcore : ∀ i t, β i (t, 0) = P.component i t)
    (hdis : Pairwise (Disjoint on fun i => range (β i)))
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    collarVector hc R A (SkeinModule.mk (Skein.thickeningOrientation o) R A L) ∈
      crossingSpan hc R A P (collarSigns c L) (fun _ => True) := by
  obtain ⟨L', hiso, hreg⟩ := FramedLink.exists_isIsotopic_isRegularShadow hE
    (isIntervalBundleWithZeroSection_prod I F) (Skein.thickeningOrientation o) L
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, collarSigns_eq_of_isIsotopic hc hiso]
  have hspan := SkeinModule.mk_mem_span_flatResolutions hE o R A isClosed_empty L' hreg
    (disjoint_empty _)
  refine (show Submodule.span R _ ≤ (crossingSpan hc R A P (collarSigns c L') fun _ => True).comap
    (collarVector hc R A) from Submodule.span_le.2 ?_) hspan
  rintro _ ⟨L₁, ⟨hflat, -, hsign⟩, rfl⟩
  obtain ⟨L₂, hiso₂, ht⟩ := hflat.exists_isTransverseFlat hb hcore hdis
  have hσ : collarSigns c L₁ = collarSigns c L' :=
    funext fun q => hsign (fun p => BHMVPlanar.holeAngle q (c p))
      (mdifferentiable_collarAngle hc.contMDiff q)
  have hmem : collarVector hc R A (SkeinModule.mk (Skein.thickeningOrientation o) R A L₂) ∈
      crossingSpan hc R A P (collarSigns c L') (fun _ => True) :=
    collarVector_mk_mem_crossingSpan hc (Q := fun _ => True) ht
      ((collarSigns_eq_of_isIsotopic hc hiso₂).symm.trans hσ) trivial
  rw [SetLike.mem_coe, Submodule.mem_comap, SkeinModule.mk_eq_mk_of_isIsotopic hiso₂]
  exact hmem

end Canon

end

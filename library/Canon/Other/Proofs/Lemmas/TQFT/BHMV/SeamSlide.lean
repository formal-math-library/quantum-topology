import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Skein.Layers.HeightMap
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamCap
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram

/-!
# Slides of a chord across a meridian disc

A flat link that runs along a chord of an annulus beside the curve of a meridian disc, the rest of
the annulus being crossed by straight strands only, slides beneath the strands across a parallel
copy of the disc. In the state space it is a combination of flat links which have lost the chord
and are unchanged away from the annulus.

## Main results

* `Canon.DiscPlane.exists_seamSlide`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein.LineKink (Space)
open SeamSlide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- A map which, near a point, carries a vertical segment of the collar to another one at the same
heights carries the vertical vectors of the first to those of the second. -/
lemma IsBoundaryCollar.tangentMap_vertical (hc : IsBoundaryCollar oP oU c) {Φ : U → U}
    (hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ) {τ : ℝ → openUnitInterval}
    (hτ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ τ) (hτ' : 0 < deriv (fun u => (τ u : ℝ)) 0) {x x' : F}
    (he : ∀ᶠ u in 𝓝 0, Φ (c (x, τ u)) = c (x', τ u)) (a : ℝ) :
    tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) (Φ ∘ c) ⟨(x, τ 0), ((0, a) : E × ℝ)⟩ =
      tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c ⟨(x', τ 0), ((0, a) : E × ℝ)⟩ := by
  have hl : ∀ y : F, HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (y, τ u)) 0
      ((0 : ℝ →L[ℝ] E).prod (mfderiv 𝓘(ℝ) 𝓘(ℝ) τ 0)) := fun y =>
    (hasMFDerivAt_const y (0 : ℝ)).prodMk (hτ.mdifferentiableAt (by simp)).hasMFDerivAt
  set v : ℝ := deriv (fun u => (τ u : ℝ)) 0
  have hv : (mfderiv 𝓘(ℝ) 𝓘(ℝ) τ 0 : ℝ → ℝ) 1 = v := by
    have hc' := mfderiv_comp (0 : ℝ) ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
      (τ 0)) (hτ.mdifferentiable (by simp) 0)
    rw [mfderiv_opens_val, mfderiv_eq_fderiv] at hc'
    refine ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hc').trans rfl).symm.trans ?_
    exact fderiv_apply_one_eq_deriv
  have hΦc := (hΦ.comp hc.contMDiff).mdifferentiableAt (x := (x, τ 0)) (by simp)
  have h1 := (hΦc.hasMFDerivAt.comp 0 (hl x)).mfderiv
  have h2 := ((hc.contMDiff.mdifferentiableAt (x := (x', τ 0)) (by simp)).hasMFDerivAt.comp 0
    (hl x')).mfderiv
  have e0 : (Φ ∘ c) (x, τ 0) = c (x', τ 0) := he.self_of_nhds
  have hev : (Φ ∘ c) ∘ (fun u => (x, τ u)) =ᶠ[𝓝 (0 : ℝ)] c ∘ fun u => (x', τ u) := he
  rw [hev.mfderiv_eq, h2] at h1
  have h3 := congrArg (fun L : ℝ →L[ℝ] Space => L 1) h1
  refine Bundle.TotalSpace.ext e0 (heq_of_eq ?_)
  set L₁ : E × ℝ →L[ℝ] Space := mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) (Φ ∘ c) (x, τ 0)
  set L₂ : E × ℝ →L[ℝ] Space := mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c (x', τ 0)
  show L₁ (0, a) = L₂ (0, a)
  have h4 : L₁ (0, v) = L₂ (0, v) := by
    rw [← hv]
    exact h3.symm
  rw [show ((0, a) : E × ℝ) = (a / v) • ((0, v) : E × ℝ) by
    simp [div_mul_cancel₀ a hτ'.ne'], map_smul, map_smul, h4]

namespace SeamSlide

variable {e : ℝ × ℝ → F} {h : openUnitInterval} {η sg ρ : ℝ} {τ : ℝ → openUnitInterval}
  {Ψ : Space → U}

/-- The chord of the plane. -/
def chordLine : Set Space := (fun y : ℝ => !₂[-2, y, 0]) '' Icc (-(12 / 5)) (12 / 5)

/-- The moved chord of the plane. -/
def movedLine (a : ℝ) : Set Space :=
  (fun y : ℝ => !₂[movedChord a y, y, 0]) '' Icc (-(12 / 5)) (12 / 5)

lemma isCompact_movedLine (a : ℝ) : IsCompact (movedLine a) := by
  refine isCompact_Icc.image ((contDiff_euclidean (n := 0)).2 fun i => ?_).continuous
  fin_cases i
  exacts [(contDiff_movedChord a).of_le (by simp), contDiff_id, contDiff_const]

omit [FiniteDimensional ℝ E] in
/-- A flat link which crosses the zone by strands and a chord may be raised so that there the
chord is at the height `h` and the strands are above `h + η`. -/
theorem exists_raised [FiniteDimensional ℝ E] [T2Space F] [CompactSpace F] (he : IsAnnularBand I e)
    (hρ : 0 < ρ) {h : openUnitInterval} (hη : 0 < η) (hη' : (h : ℝ) + 2 * η < 1)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, |x j| < 1 / 8)
    (hzone : ∀ t r, 0 < r → r < 4 → (e (t, ρ * r) ∈ L.shadow ↔ (∃ j, ∃ m : ℤ, t = x j + m) ∨
      ∃ Y, ∃ m : ℤ, t = 1 / 2 + Real.arctan Y / (2 * π) + m ∧ r = 2 * √(1 + Y ^ 2))) :
    ∃ L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L₁ ∧
      L₁.IsVerticallyFramed ∧ InjOn Prod.fst L₁.image ∧ L₁.shadow = L.shadow ∧
      (∀ q ∈ L₁.image, h ≤ q.2) ∧
      (∀ Y, 2 * √(1 + Y ^ 2) ≤ 18 / 5 → (chordPoint e ρ Y, h) ∈ L₁.image) ∧
      ∀ q ∈ L₁.image, ∀ t r, 0 ≤ r → r ≤ 18 / 5 → q.1 = e (t, ρ * r) →
        ((h : ℝ) + η < q.2 ∧ (0 < r → ∃ j, ∃ m : ℤ, t = x j + m)) ∨
          ∃ Y, 2 * √(1 + Y ^ 2) ≤ 18 / 5 ∧ q = (chordPoint e ρ Y, h) := by
  have hint : ∀ m : ℤ, (m : ℝ) ≠ 0 → 1 ≤ |(m : ℝ)| := fun m hm => by
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hm)
  have hchord : ∀ Y, 2 * √(1 + Y ^ 2) ≤ 18 / 5 → chordPoint e ρ Y ∈ L.shadow := fun Y hY => by
    rw [← chordPoint_eq (ρ := ρ) he (m := 0) (t := 1 / 2 + Real.arctan Y / (2 * π)) (by simp) rfl]
    exact (hzone _ _ (by positivity) (by linarith)).2 (.inr ⟨Y, 0, by simp, rfl⟩)
  set T₀ : Set F := L.shadow ∩ e '' (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (2 * ρ) (18 / 5 * ρ))
  set T₁ : Set F := L.shadow ∩ (e '' (Icc (-(1 / 4) : ℝ) (1 / 4) ×ˢ Icc 0 (18 / 5 * ρ)) ∪
    e '' (Icc (0 : ℝ) 1 ×ˢ {0}))
  have hcl : ∀ {K : Set (ℝ × ℝ)}, IsCompact K → IsClosed (e '' K) := fun hK =>
    (hK.image he.contMDiff.continuous).isClosed
  have hT₀ : IsClosed T₀ :=
    L.isCompact_shadow.isClosed.inter (hcl (isCompact_Icc.prod isCompact_Icc))
  have hT₁ : IsClosed T₁ := L.isCompact_shadow.isClosed.inter
    ((hcl (isCompact_Icc.prod isCompact_Icc)).union (hcl (isCompact_Icc.prod isCompact_singleton)))
  have hTdis : Disjoint T₀ T₁ := by
    rw [disjoint_left]
    rintro y ⟨hy, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ ⟨-, h1 | h1⟩ <;>
      obtain ⟨⟨t', s'⟩, ⟨ht', hs'⟩, e1⟩ := h1 <;>
      obtain ⟨hss, m, hm⟩ := he.injective_mod _ _ e1 <;> simp only at hss hm
    · rcases (hzone t (s / ρ) (div_pos (by linarith [hs.1]) hρ)
        ((div_lt_iff₀ hρ).2 (by linarith [hs.2]))).1 (by rwa [mul_div_cancel₀ _ hρ.ne']) with
        ⟨j, k, hk⟩ | ⟨Y, k, hk, -⟩
      · have hj := abs_lt.1 (hx j)
        rcases eq_or_ne (k : ℝ) 0 with h0 | h0
        · linarith [ht.1]
        · rcases le_abs.1 (hint k h0) with h1 | h1 <;> linarith [ht.1, ht.2]
      · have hY := half_add_arctan_mem Y
        rcases eq_or_ne (k : ℝ) 0 with h0 | h0
        · rcases eq_or_ne (m : ℝ) 0 with h2 | h2
          · linarith [ht'.2, hY.1]
          · rcases le_abs.1 (hint m h2) with h3 | h3 <;> linarith [ht'.1, ht'.2, hY.1, hY.2]
        · rcases le_abs.1 (hint k h0) with h3 | h3 <;> linarith [ht.1, ht.2, hY.1, hY.2]
    · have hs0 : s' = 0 := hs'
      linarith [hs.1]
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤) hT₀ hT₁ hTdis
  let hgt : F → openUnitInterval := fun y => ⟨(h : ℝ) + f y * (2 * η), by
    nlinarith [(hf01 y).1, h.2.1], by nlinarith [(hf01 y).2]⟩
  have hgts : ContMDiff I 𝓘(ℝ) ∞ hgt :=
    Skein.contMDiff_iff_val.2 (contMDiff_const.add (f.contMDiff.mul contMDiff_const))
  have hgt0 : ∀ y ∈ T₀, hgt y = h := fun y hy => Subtype.ext (by
    show (h : ℝ) + f y * (2 * η) = h
    rw [show f y = 0 from hf0 hy]
    simp)
  have hgt1 : ∀ y ∈ T₁, (h : ℝ) + η < hgt y := fun y hy => by
    show (h : ℝ) + η < h + f y * (2 * η)
    rw [show f y = 1 from hf1 hy]
    linarith
  obtain ⟨L₁, hiso, hv, himg⟩ := hL.isVerticallyFramed.exists_isIsotopic_heights
    (η := fun p => hgt p.1) (fun p _ => (hgts.comp contMDiff_fst) p)
    fun p hp q hq hpq hlt => absurd hlt (by rw [hL.injOn_fst hp hq hpq]; exact lt_irrefl _)
  have hsh : L₁.shadow = L.shadow := by
    rw [FramedLink.shadow, himg, image_image]
    rfl
  have hhgt : ∀ q ∈ L₁.image, q.2 = hgt q.1 := fun q hq => by
    rw [himg] at hq
    obtain ⟨p, -, rfl⟩ := hq
    rfl
  have hmem : ∀ y ∈ L.shadow, (y, hgt y) ∈ L₁.image := fun y ⟨p, hp, hpy⟩ => by
    rw [himg]
    exact ⟨p, hp, Prod.ext hpy (congrArg hgt hpy)⟩
  have hchord0 : ∀ Y, 2 * √(1 + Y ^ 2) ≤ 18 / 5 → chordPoint e ρ Y ∈ T₀ := fun Y hY => by
    have h1 : 1 ≤ √(1 + Y ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    exact ⟨hchord Y hY, _, ⟨⟨(half_add_arctan_mem Y).1.le, (half_add_arctan_mem Y).2.le⟩,
      ⟨by nlinarith, by nlinarith⟩⟩, rfl⟩
  refine ⟨L₁, hiso, hv, fun p hp q hq hpq => Prod.ext hpq (by rw [hhgt p hp, hhgt q hq, hpq]),
    hsh, fun q hq => ?_, fun Y hY => ?_, fun q hq t r hr hr' hqt => ?_⟩
  · rw [hhgt q hq]
    show (h : ℝ) ≤ h + f q.1 * (2 * η)
    nlinarith [(hf01 q.1).1]
  · exact hgt0 _ (hchord0 Y hY) ▸ hmem _ (hchord Y hY)
  · have hy : q.1 ∈ L.shadow := hsh ▸ ⟨q, hq, rfl⟩
    rw [hhgt q hq]
    rcases hr.eq_or_lt with rfl | hr0
    · refine .inl ⟨hgt1 _ ⟨hy, .inr ⟨(Int.fract t, 0), ⟨⟨Int.fract_nonneg t,
        (Int.fract_lt_one t).le⟩, rfl⟩, ?_⟩⟩, fun h => absurd h (lt_irrefl _)⟩
      rw [hqt, mul_zero]
      conv_rhs => rw [← Int.fract_add_floor t, he.apply_add_int]
    rcases (hzone t r hr0 (by linarith)).1 (hqt ▸ hy) with ⟨j, m, hm⟩ | ⟨Y, m, hm, hY⟩
    · have hj := abs_lt.1 (hx j)
      refine .inl ⟨hgt1 _ ⟨hy, .inl ⟨(x j, ρ * r), ⟨⟨by linarith, by linarith⟩,
        ⟨by positivity, by nlinarith⟩⟩, ?_⟩⟩, fun _ => ⟨j, m, hm⟩⟩
      rw [hqt, hm, he.apply_add_int]
    · have hqY : q.1 = chordPoint e ρ Y := hqt.trans (chordPoint_eq he hm hY)
      refine .inr ⟨Y, hY ▸ hr', Prod.ext hqY ?_⟩
      rw [hhgt q hq, hqY]
      exact hgt0 _ (hchord0 Y (hY ▸ hr'))

/-- A vertically framed link which meets the box of the move only along the chord moves to a
vertically framed link along the moved chord. -/
theorem exists_moved [I.Boundaryless] (hc : IsBoundaryCollar oP oU c)
    (hS : IsSlideCap oU c e h η sg ρ τ Ψ) {a : ℝ} {g : ℝ → Space → Space}
    (ha : a ∈ Ioo (19 / 10 : ℝ) (21 / 10)) (hgs : ContDiff ℝ ∞ fun q : ℝ × Space => g q.1 q.2)
    (hgbij : ∀ s, Bijective (g s)) (hgd : ∀ s p, Bijective (fderiv ℝ (g s) p))
    (hgfix : ∀ s p, p ∉ moveBox → g s p = p) (hg0 : g 0 = id)
    (hg1 : ∀ y z, |z| ≤ 1 / 4 → g 1 !₂[-2, y, z] = !₂[movedChord a y, y, z])
    {L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hv : L₁.IsVerticallyFramed)
    (hmeet : ∀ p ∈ moveBox, ∀ q ∈ L₁.image, Ψ p = c q → p ∈ chordLine)
    (hline : ∀ p ∈ chordLine, ∃ q ∈ L₁.image, Ψ p = c q) :
    ∃ L₂ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L₂.IsVerticallyFramed ∧
      (∀ q, q ∈ L₂.image ↔
        (q ∈ L₁.image ∧ c q ∉ Ψ '' chordLine) ∨ c q ∈ Ψ '' movedLine a) ∧
      (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).IsIsotopic
        (L₂.map hc.contMDiff hc.injective hc.injective_mfderiv) := by
  have hΨ := hS.isPositiveEmbedding
  have : Nonempty U := ⟨Ψ 0⟩
  obtain ⟨Φ, hΦs, hΦΨ, hΦid, hΦout⟩ := exists_diffeomorph_extend (I := 𝓡 3) (J := 𝓡 3) hΨ.1
    hΨ.2.1 hΨ.bijective_mfderiv (g := g)
    (hgs.contMDiff.comp ((contMDiff_fst.prodMk_space contMDiff_snd)))
    hgbij (fun s p => by rw [mfderiv_eq_fderiv]; exact hgd s p) isCompact_moveBox hgfix
  have hbox : IsClosed (Ψ '' moveBox) := (isCompact_moveBox.image hΨ.2.1.continuous).isClosed
  have hline_box : chordLine ⊆ moveBox := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [moveBox, abs_le] using ⟨by norm_num, hy⟩
  have hmoved : ∀ y ∈ Icc (-(12 / 5) : ℝ) (12 / 5), ∃ y' : F, ∀ z, |z| < 1 →
      Ψ !₂[movedChord a y, y, z] = c (y', τ z) := fun y hy => by
    obtain ⟨-, h1, h2⟩ := movedChord_bounds ha (abs_le.2 hy)
    obtain ⟨r, t, -, -, -, -, -, hz⟩ := hS.exists_polar h1 (h2.trans (by norm_num))
    exact ⟨_, hz⟩
  have hvert : ∀ y ∈ Icc (-(12 / 5) : ℝ) (12 / 5), ∃ y₀ : F, ∀ z, |z| < 1 →
      Ψ !₂[-2, y, z] = c (y₀, τ z) := fun y hy => by
    obtain ⟨r, t, -, -, -, -, -, hz⟩ := hS.exists_polar (a := -2) (b := y)
      (by nlinarith) (by nlinarith [hy.1, hy.2])
    exact ⟨_, hz⟩
  -- how the move acts on the points of the link
  have hΦ1 : ∀ q ∈ L₁.image, (c q ∉ Ψ '' moveBox ∧ Φ 1 (c q) = c q) ∨
      ∃ y ∈ Icc (-(12 / 5) : ℝ) (12 / 5), c q = Ψ !₂[-2, y, 0] ∧
        ∀ z, |z| < 1 / 4 → Φ 1 (Ψ !₂[-2, y, z]) = Ψ !₂[movedChord a y, y, z] := fun q hq => by
    by_cases hm : c q ∈ Ψ '' moveBox
    · obtain ⟨p, hp, hpq⟩ := hm
      obtain ⟨y, hy, rfl⟩ := hmeet p hp q hq hpq
      exact .inr ⟨y, hy, hpq.symm, fun z hz => by rw [hΦΨ, hg1 _ _ hz.le]⟩
    · exact .inl ⟨hm, hΦout 1 _ hm⟩
  have hΦc : ∀ s, Injective fun q => Φ s (c q) := fun s => (Φ s).injective.comp hc.injective
  have hΦm : ∀ s, ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ fun q => Φ s (c q) := fun s =>
    (Φ s).contMDiff.comp hc.contMDiff
  have hΦd : ∀ s q, Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) (fun q => Φ s (c q)) q) := fun s q => by
    show Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) (Φ s ∘ c) q)
    rw [mfderiv_comp q ((Φ s).contMDiff.mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))]
    exact ((Φ s).mfderivToContinuousLinearEquiv (by simp) (c q)).injective.comp
      (hc.injective_mfderiv q)
  set K := L₁.map (hΦm 1) (hΦc 1) (hΦd 1)
  have hKimg : K.image ⊆ range c := fun u hu => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hu
    rcases hΦ1 _ (L₁.proj_band_mem_image i t) with ⟨-, h1⟩ | ⟨y, hy, h1, h2⟩
    · exact ⟨_, h1.symm⟩
    · obtain ⟨y', hy'⟩ := hmoved y hy
      refine ⟨(y', τ 0), ?_⟩
      show _ = Φ 1 (c (L₁.band i t).proj)
      rw [h1, h2 0 (by norm_num), hy' 0 (by norm_num)]
  obtain ⟨L₂, hL₂⟩ := FramedLink.exists_map_eq hc.contMDiff hc.injective hc.bijective_mfderiv K
    hKimg
  have hsupp : ∀ i t, ∃ j u, tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c (L₂.band i t) =
      tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) (fun q => Φ 1 (c q)) (L₁.band j u) := fun i t => by
    have h1 : tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c (L₂.band i t) ∈ K.support := by
      rw [← hL₂]; exact mem_iUnion.2 ⟨i, t, rfl⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h1
    exact ⟨j, u, hu.symm⟩
  have hsupp' : ∀ j u, ∃ i t, c (L₂.band i t).proj = Φ 1 (c (L₁.band j u).proj) := fun j u => by
    have h1 : tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) (fun q => Φ 1 (c q)) (L₁.band j u) ∈
        (L₂.map hc.contMDiff hc.injective fun q => (hc.bijective_mfderiv q).1).support := by
      rw [hL₂]; exact mem_iUnion.2 ⟨j, u, rfl⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h1
    exact ⟨i, t, congrArg Bundle.TotalSpace.proj ht⟩
  refine ⟨L₂, fun i t => ?_, fun q => ⟨fun hq => ?_, fun hq => ?_⟩, ?_⟩
  · obtain ⟨j, u, hju⟩ := hsupp i t
    obtain ⟨b, hb, hbv⟩ := hv j u
    refine ⟨b, hb, ?_⟩
    rcases hΦ1 _ (L₁.proj_band_mem_image j u) with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
    · have hev : (fun q => Φ 1 (c q)) =ᶠ[𝓝 (L₁.band j u).proj] c :=
        eventually_of_mem ((hbox.isOpen_compl.preimage hc.contMDiff.continuous).mem_nhds h1)
          fun q hq => hΦout 1 _ hq
      have h3 : tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c (L₂.band i t) =
          tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c (L₁.band j u) := by
        rw [hju]
        exact Bundle.TotalSpace.ext h2 (heq_of_eq
          (congrArg (fun L : E × ℝ →L[ℝ] Space => L (L₁.band j u).2) hev.mfderiv_eq))
      rw [injective_tangentMap hc.injective hc.injective_mfderiv h3, hbv]
    · obtain ⟨y', hy'⟩ := hmoved y hy
      obtain ⟨y₀, hy₀⟩ := hvert y hy
      have hb1 : L₁.band j u = ⟨(y₀, τ 0), ((0, b) : E × ℝ)⟩ :=
        Bundle.TotalSpace.ext (hc.injective (h1.trans (hy₀ 0 (by norm_num)))) (heq_of_eq hbv)
      have hev : ∀ᶠ z in 𝓝 (0 : ℝ), Φ 1 (c (y₀, τ z)) = c (y', τ z) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
        rw [← hy₀ z (by linarith), h2 z hz, hy' z (by linarith)]
      have h3 := hju.trans ((congrArg _ hb1).trans
        (hc.tangentMap_vertical (Φ 1).contMDiff hS.contMDiff (hS.deriv_pos 0) hev b))
      rw [injective_tangentMap hc.injective hc.injective_mfderiv h3]
  · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hq
    obtain ⟨j, u, hju⟩ := hsupp i t
    have hp := congrArg Bundle.TotalSpace.proj hju
    change c (L₂.band i t).proj = Φ 1 (c (L₁.band j u).proj) at hp
    rcases hΦ1 _ (L₁.proj_band_mem_image j u) with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
    · rw [h2] at hp
      rw [hc.injective hp]
      exact .inl ⟨L₁.proj_band_mem_image j u, fun h3 => h1 (image_mono hline_box h3)⟩
    · exact .inr ⟨_, ⟨y, hy, rfl⟩, by rw [hp, h1, h2 0 (by norm_num)]⟩
  · suffices h1 : ∃ p ∈ L₁.image, Φ 1 (c p) = c q by
      obtain ⟨p, hp, hpq⟩ := h1
      obtain ⟨j, u, rfl⟩ := FramedLink.mem_image.1 hp
      obtain ⟨i, t, ht⟩ := hsupp' j u
      exact hc.injective (ht.trans hpq) ▸ L₂.proj_band_mem_image i t
    rcases hq with ⟨hq, hne⟩ | ⟨_, ⟨y, hy, rfl⟩, hq⟩
    · rcases hΦ1 q hq with ⟨-, h1⟩ | ⟨y, hy, h1, -⟩
      · exact ⟨q, hq, h1⟩
      · exact absurd ⟨_, ⟨y, hy, rfl⟩, h1.symm⟩ hne
    · obtain ⟨p, hp, hpy⟩ := hline _ ⟨y, hy, rfl⟩
      exact ⟨p, hp, by rw [← hpy, hΦΨ, hg1 _ _ (by norm_num)]; exact hq⟩
  · rw [hL₂]
    exact .rel _ _ (L₁.isotopyStep_map_family (g := fun s q => Φ s (c q))
      (hΦs.comp (contMDiff_fst.prodMk (hc.contMDiff.comp contMDiff_snd))) hΦc hΦd
      (funext fun q => hΦid 0 hg0 (c q)) rfl _ _ _ _ _ _)

/-- In the coordinates of the plane a curve along a ray to the right and a curve along the moved
chord cross transversally. -/
theorem linearIndependent_of_ray (hc : IsBoundaryCollar oP oU c)
    (hS : IsSlideCap oU c e h η sg ρ τ Ψ) {a : ℝ} (ha : -2 ≤ a) {α β : ℝ → F} {s t : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ) I α s) (hβ : MDifferentiableAt 𝓘(ℝ) I β t) (hst : α s = β t)
    (hz : c (α s, h) ∈ Ψ '' capZone) {X y : ℝ} (hX : 0 < X)
    (hW : capCoord c Ψ h (α s) = (X, y))
    (hray : ∀ᶠ u in 𝓝 s, X * (capCoord c Ψ h (α u)).2 - y * (capCoord c Ψ h (α u)).1 = 0)
    (hgraph : ∀ᶠ u in 𝓝 t,
      (capCoord c Ψ h (β u)).1 = movedChord a (capCoord c Ψ h (β u)).2)
    (hα0 : curveVelocity I α s ≠ 0) (hβ0 : curveVelocity I β t ≠ 0) :
    LinearIndependent ℝ (M := E) ![curveVelocity I α s, curveVelocity I β t] := by
  set W := capCoord c Ψ h
  obtain ⟨hWd, hWi⟩ := hS.injective_mfderiv_capCoord hc hz
  set vα : E := curveVelocity I α s
  set vβ : E := curveVelocity I β t
  set T : E →L[ℝ] ℝ × ℝ := mfderiv I 𝓘(ℝ, ℝ × ℝ) W (α s)
  set Dα : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I α s
  set Dβ : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I β t
  have hd1 : HasFDerivAt (W ∘ α) (T.comp Dα) s :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hWd.hasMFDerivAt.comp s hα.hasMFDerivAt)
  have hT : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) W (α s) T := hWd.hasMFDerivAt
  have hTi : Injective T := hWi
  clear_value T
  have hd2 : HasFDerivAt (W ∘ β) (T.comp Dβ) t := by
    rw [hst] at hT
    exact hasMFDerivAt_iff_hasFDerivAt.1 (hT.comp t hβ.hasMFDerivAt)
  set w : ℝ × ℝ := T vα
  set w' : ℝ × ℝ := T vβ
  have hw : HasDerivAt (W ∘ α) w s := hd1.hasDerivAt
  have hw' : HasDerivAt (W ∘ β) w' t := hd2.hasDerivAt
  have hw1 : HasDerivAt (fun u => (W (α u)).1) w.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw
  have hw2' : HasDerivAt (fun u => (W (α u)).2) w.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw
  have hv1 : HasDerivAt (fun u => (W (β u)).1) w'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw'
  have hv2 : HasDerivAt (fun u => (W (β u)).2) w'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw'
  have hwe : X * w.2 - y * w.1 = 0 :=
    ((hw2'.const_mul X).sub (hw1.const_mul y)).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hray)
  have hwe' : w'.1 = deriv (movedChord a) y * w'.2 :=
    hv1.unique ((((contDiff_movedChord a).differentiable (by simp) y).hasDerivAt.comp_of_eq t
      hv2 (by show y = (W (β t)).2; rw [← hst, hW])).congr_of_eventuallyEq hgraph)
  have hne : w ≠ 0 := fun h0 => hα0 (hTi (h0.trans (map_zero T).symm))
  have hne' : w' ≠ 0 := fun h0 => hβ0 (hTi (h0.trans (map_zero T).symm))
  have hM := mul_deriv_movedChord_nonpos ha y
  refine LinearIndependent.pair_iff.2 fun k l hkl => ?_
  have h0 : k • w + l • w' = (0 : ℝ × ℝ) := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact (congrArg T hkl).trans (map_zero T)
  obtain ⟨h01, h02⟩ := Prod.ext_iff.1 h0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h01 h02
  have hl : l * w'.2 * (X - y * deriv (movedChord a) y) = 0 := by
    linear_combination X * h02 - y * h01 - k * hwe + (l * y) * hwe'
  have hw2 : w'.2 ≠ 0 := fun h2 => hne' (Prod.ext (by rw [hwe', h2, mul_zero]; rfl) h2)
  have hl0 : l = 0 := ((mul_eq_zero.1 ((mul_eq_zero.1 hl).resolve_right
    (by linarith : (0 : ℝ) < X - y * deriv (movedChord a) y).ne')).resolve_right hw2)
  refine ⟨?_, hl0⟩
  rw [hl0, zero_smul, add_zero] at h0
  exact (smul_eq_zero.1 h0).resolve_right hne

/-- A ray through a point of the zone: a curve of points of the zone on strands stays on the ray
of the strand through it. -/
theorem eventually_mem_ray (hc : IsBoundaryCollar oP oU c)
    (hS : IsSlideCap oU c e h η sg ρ τ Ψ) {n : ℕ} {x : Fin n → ℝ} {α : ℝ → F} {s X y : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ) I α s) (hz : c (α s, h) ∈ Ψ '' capZone)
    (hW : capCoord c Ψ h (α s) = (X, y))
    (hstrand : ∀ᶠ u in 𝓝 s, ∀ t r, 0 < r → r < 18 / 5 → α u = e (t, ρ * r) →
      ∃ j, ∃ m : ℤ, t = x j + m) :
    ∀ᶠ u in 𝓝 s, X * (capCoord c Ψ h (α u)).2 - y * (capCoord c Ψ h (α u)).1 = 0 := by
  set W := capCoord c Ψ h
  have hWc : ContinuousAt (fun u => W (α u)) s :=
    ((hS.injective_mfderiv_capCoord hc hz).1.continuousAt.comp hα.continuousAt :)
  have hnear : ∀ᶠ u in 𝓝 s, c (α u, h) ∈ Ψ '' capZone :=
    ((IsSlideCap.continuous_level hc h).continuousAt.comp hα.continuousAt).preimage_mem_nhds
      ((hS.isPositiveEmbedding.1.isOpenMap _ isOpen_capZone).mem_nhds hz)
  have hdir : ∀ᶠ u in 𝓝 s, ∀ j, Real.cos (2 * π * x j) * y -
      sg * Real.sin (2 * π * x j) * X ≠ 0 →
      Real.cos (2 * π * x j) * (W (α u)).2 - sg * Real.sin (2 * π * x j) * (W (α u)).1 ≠ 0 := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : Real.cos (2 * π * x j) * y - sg * Real.sin (2 * π * x j) * X = 0
    · exact Eventually.of_forall fun u hu => absurd hj hu
    have hcont : ContinuousAt (fun u => Real.cos (2 * π * x j) * (W (α u)).2 -
        sg * Real.sin (2 * π * x j) * (W (α u)).1) s :=
      (continuousAt_const.mul hWc.snd).sub (continuousAt_const.mul hWc.fst)
    exact (hcont.eventually_ne (by rwa [hW])).mono fun u hu _ => hu
  filter_upwards [hnear, hdir, hstrand] with u hu hu' hu''
  obtain ⟨r, t, hr, hr', hWu, hxu, -⟩ := hS.exists_polar_of_mem hc hu
  obtain ⟨j, m, hm⟩ := hu'' (sg * t) r (by linarith) hr' hxu
  have hcs : Real.cos (2 * π * t) = Real.cos (2 * π * x j) ∧
      Real.sin (2 * π * t) = sg * Real.sin (2 * π * x j) := by
    rcases hS.sign with rfl | rfl
    · rw [one_mul] at hm
      rw [hm, mul_add, mul_comm (2 * π) (m : ℝ)]
      exact ⟨Real.cos_add_int_mul_two_pi _ _, by rw [Real.sin_add_int_mul_two_pi]; ring⟩
    · rw [show t = -(x j + m) by linarith, mul_neg, Real.cos_neg, Real.sin_neg, mul_add,
        mul_comm (2 * π) (m : ℝ)]
      exact ⟨Real.cos_add_int_mul_two_pi _ _, by rw [Real.sin_add_int_mul_two_pi]; ring⟩
  by_cases hj : Real.cos (2 * π * x j) * y - sg * Real.sin (2 * π * x j) * X = 0
  · rw [show W (α u) = _ from hWu, hcs.1, hcs.2]
    linear_combination (-r) * hj
  · refine absurd ?_ (hu' j hj)
    rw [show W (α u) = _ from hWu, hcs.1, hcs.2]
    ring

end SeamSlide

section Main

variable {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c}
  {γ : SimpleClosedCurve I F} {d : openUnitDisc → standardHandlebodyUnion genera}
  [I.Boundaryless] [T2Space F] [CompactSpace F]

/-- **Slides.** Beside the curve of a meridian disc there is an annulus such that a flat link
which runs in it along straight strands and one chord is, in the state space, a combination of
flat links with the same signs which agree with the link without the chord near every closed set
that meets the annulus only on the middle ray of the chord. -/
theorem DiscPlane.exists_seamSlide (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R]
    (A : Rˣ) (D : DiscPlane hc γ d) {e : ℝ × ℝ → F} (he : IsAnnularBand I e)
    (hcore : ∀ t, e (t, 0) = γ t) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4 * ρ < 1 ∧
      ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsFlat →
      ∀ (n : ℕ) (x : Fin n → ℝ), (∀ j, |x j| < 1 / 8) →
      (∀ t r, 0 < r → r < 4 → (e (t, ρ * r) ∈ L.shadow ↔ (∃ j, ∃ m : ℤ, t = x j + m) ∨
        ∃ Y, ∃ m : ℤ, t = 1 / 2 + Real.arctan Y / (2 * π) + m ∧ r = 2 * √(1 + Y ^ 2))) →
      ∀ O : Set F, IsClosed O →
        (∀ t s, 0 < s → s ≤ 1 → e (t, s) ∈ O → Int.fract t = 1 / 2) →
        collarVector hc R A (SkeinModule.mk _ R A L) ∈ Submodule.span R
          ((fun L' => collarVector hc R A (SkeinModule.mk _ R A L')) ''
            {L' | L'.IsFlat ∧ collarSigns c L' = collarSigns c L ∧ ∃ N, IsOpen N ∧ O ⊆ N ∧
              L'.shadow ∩ N =
                (L.shadow \ chordPoint e ρ '' Icc (-(6 / 5)) (6 / 5)) ∩ N}) := by
  obtain ⟨h, hh⟩ : ∃ h : openUnitInterval, D.height 0 < h :=
    ⟨⟨((D.height 0 : ℝ) + 1) / 2, by linarith [(D.height 0).2.1], by linarith [(D.height 0).2.2]⟩,
      show (D.height 0 : ℝ) < ((D.height 0 : ℝ) + 1) / 2 by linarith [(D.height 0).2.2]⟩
  set η : ℝ := (1 - h) / 3
  have hη : 0 < η := div_pos (sub_pos.2 h.2.2) (by norm_num)
  have hη' : (h : ℝ) + 2 * η < 1 := by
    have : (3 : ℝ) * η = 1 - h := by simp only [η]; ring
    linarith
  obtain ⟨sg, ρ, τ, Ψ, hS⟩ := D.exists_isSlideCap he hcore hh hη
  obtain ⟨a, g, ha, hgs, hgbij, hgd, hgfix, hg0, hg1⟩ := exists_chordMove
  refine ⟨ρ, hS.pos, hS.lt_one, fun L hL n x hx hzone O hO hOz => ?_⟩
  obtain ⟨L₁, hiso₁, hv₁, hinj₁, hsh₁, hlow, hchord, hnear⟩ :=
    exists_raised he hS.pos hη hη' hL hx hzone
  have hYle : ∀ Y, |Y| ≤ 6 / 5 → 2 * √(1 + Y ^ 2) ≤ 18 / 5 := fun Y hY => by
    have : √(1 + Y ^ 2) ≤ 9 / 5 := (Real.sqrt_le_left (by norm_num)).2 (by
      nlinarith [sq_abs Y, abs_nonneg Y])
    linarith
  have hY12 : ∀ Y, |-2 * sg * Y| = 2 * |Y| := fun Y => by
    rw [abs_mul, abs_mul, hS.abs_sign]; norm_num
  -- the chord and its lift
  have hlift : ∀ Y, |Y| ≤ 6 / 5 → Ψ !₂[-2, -2 * sg * Y, 0] = c (chordPoint e ρ Y, h) :=
    fun Y hY => by rw [hS.apply_chord (by linarith [hYle Y hY]) (by norm_num), hS.apply_zero]
  have hlineY : ∀ p ∈ chordLine, ∃ Y, |Y| ≤ 6 / 5 ∧ p = !₂[-2, -2 * sg * Y, 0] := by
    rintro _ ⟨y, hy, rfl⟩
    have e0 : y = -2 * sg * (-(sg * y) / 2) := by linear_combination (-y) * hS.sign_mul_self
    refine ⟨-(sg * y) / 2, ?_, by rw [← e0]⟩
    have := hY12 (-(sg * y) / 2)
    rw [← e0] at this
    linarith [abs_le.2 hy]
  have hline : ∀ p ∈ chordLine, ∃ q ∈ L₁.image, Ψ p = c q := fun p hp => by
    obtain ⟨Y, hY, rfl⟩ := hlineY p hp
    exact ⟨_, hchord Y (hYle Y hY), hlift Y hY⟩
  have hmeet : ∀ p ∈ moveBox, ∀ q ∈ L₁.image, Ψ p = c q → p ∈ chordLine := by
    rintro p hp ⟨y, k⟩ hq hpq
    obtain ⟨hr2, hp2⟩ := mem_moveBox hp
    obtain ⟨t, r, hr0, hre, hyt⟩ :=
      hS.mem_band p y k (hr2.trans (by norm_num)) hp2 (hlow _ hq) hpq
    have hr18 : r ≤ 18 / 5 := (abs_lt_of_sq_lt_sq' (hre ▸ hr2) (by norm_num)).2.le
    rcases hnear _ hq t r hr0 hr18 hyt with ⟨hhigh, -⟩ | ⟨Y, hY, hqY⟩
    · exact absurd ⟨_, ⟨trivial, hhigh.le⟩, hpq.symm⟩
        (disjoint_left.1 hS.disjoint ⟨p, ⟨hr2.trans (by norm_num), hp2⟩, rfl⟩)
    · have hp' : p = !₂[-2, -2 * sg * Y, 0] := hS.isPositiveEmbedding.1.injective
        (hpq.trans (by rw [hqY, hS.apply_chord (by linarith) (by norm_num), hS.apply_zero]))
      refine ⟨-2 * sg * Y, abs_le.1 ?_, hp'.symm⟩
      have h5 := hp.2.1
      rw [hp'] at h5
      simpa using h5
  obtain ⟨L₂, hv₂, himg₂, hiso₂⟩ :=
    exists_moved hc hS ha hgs hgbij hgd hgfix hg0 hg1 hv₁ hmeet hline
  set old : F × openUnitInterval → Prop := fun q => q ∈ L₁.image ∧ c q ∉ Ψ '' chordLine
  set new : F × openUnitInterval → Prop := fun q => c q ∈ Ψ '' movedLine a
  have hclass : ∀ i s, old (L₂.curve i s) ∨ new (L₂.curve i s) := fun i s =>
    (himg₂ _).1 (L₂.proj_band_mem_image i s)
  have hnew : ∀ q, new q → q.2 = h ∧ ∃ r t y, |y| ≤ 12 / 5 ∧ 1 < r ∧ r < 18 / 5 ∧
      c (q.1, h) = Ψ !₂[movedChord a y, y, 0] ∧ movedChord a y = r * Real.cos (2 * π * t) ∧
      y = r * Real.sin (2 * π * t) ∧ q.1 = e (sg * t, ρ * r) := by
    rintro q ⟨_, ⟨y, hy, rfl⟩, hq⟩
    have hy' : |y| ≤ 12 / 5 := abs_le.2 hy
    obtain ⟨-, h1, h2⟩ := movedChord_bounds ha hy'
    obtain ⟨r, t, hr, -, hX, hyr, hr2, hz⟩ := hS.exists_polar h1 (h2.trans (by norm_num))
    have h3 : q = (e (sg * t, ρ * r), h) :=
      hc.injective (hq.symm.trans (by rw [hz 0 (by norm_num), hS.apply_zero]))
    refine ⟨congrArg Prod.snd h3, r, t, y, hy', hr,
      (abs_lt_of_sq_lt_sq' (hr2 ▸ h2) (by norm_num)).2, ?_, hX, hyr, congrArg Prod.fst h3⟩
    rw [h3] at hq ⊢
    exact hq.symm
  have hinjnew : ∀ q q', new q → new q' → q.1 = q'.1 → q = q' := fun q q' hq hq' e =>
    Prod.ext e ((hnew q hq).1.trans (hnew q' hq').1.symm)
  have hinjold : ∀ q q', old q → old q' → q.1 = q'.1 → q = q' := fun q q' hq hq' e =>
    hinj₁ hq.1 hq'.1 e
  have hcross : ∀ q q', old q → new q' → q.1 = q'.1 → ∃ X y, 0 < X ∧
      c (q.1, h) ∈ Ψ '' capZone ∧ capCoord c Ψ h q.1 = (X, y) ∧ (h : ℝ) + η < q.2 := by
    intro q q' hq hq' hqq
    obtain ⟨-, r, t, y, hy, hr, hr18, hcy, hX, hyr, hqe⟩ := hnew q' hq'
    rw [← hqq] at hcy hqe
    obtain ⟨-, h1, h2⟩ := movedChord_bounds ha hy
    have hmem : c (q.1, h) ∈ Ψ '' capZone :=
      ⟨_, ⟨by simpa using h1, by simpa using h2, by simp⟩, hcy.symm⟩
    have hW : capCoord c Ψ h q.1 = (movedChord a y, y) := by
      rw [capCoord, hcy, leftInverse_invFun hS.isPositiveEmbedding.1.injective]
      rfl
    rcases hnear q hq.1 (sg * t) r (by linarith) hr18.le hqe with ⟨hhigh, hst⟩ | ⟨Y, hY, hqY⟩
    · obtain ⟨j, m, hm⟩ := hst (by linarith)
      refine ⟨_, y, ?_, hmem, hW, hhigh⟩
      rw [hX]
      have hj := abs_lt.1 (hx j)
      refine mul_pos (by linarith) ?_
      have hcos : 0 < Real.cos (2 * π * x j) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      rcases hS.sign with rfl | rfl
      · rw [one_mul] at hm
        rwa [hm, mul_add, mul_comm (2 * π) (m : ℝ), Real.cos_add_int_mul_two_pi]
      · rwa [show t = -(x j + m) by linarith, mul_neg, Real.cos_neg, mul_add,
          mul_comm (2 * π) (m : ℝ), Real.cos_add_int_mul_two_pi]
    · exfalso
      have h3 : Ψ !₂[-2, -2 * sg * Y, 0] = c q := by
        rw [hS.apply_chord (by linarith) (by norm_num), hS.apply_zero, hqY]
      have h4 := hS.isPositiveEmbedding.1.injective
        (h3.trans ((congrArg c (show q = (q.1, h) by rw [hqY])).trans hcy))
      have e1 : -2 * sg * Y = y := congrArg (fun p : Space => p 1) h4
      exact hq.2 ⟨_, ⟨-2 * sg * Y, abs_le.1 (e1.symm ▸ hy), rfl⟩, h3⟩
  have htrans : ∀ i k s t, old (L₂.curve i s) → new (L₂.curve k t) →
      (L₂.curve i s).1 = (L₂.curve k t).1 →
      LinearIndependent ℝ (M := E) ![L₂.shadowVelocity I Prod.fst i s,
        L₂.shadowVelocity I Prod.fst k t] := by
    intro i k s t hs ht est
    obtain ⟨X, y, hX, hz, hW, hlt⟩ := hcross _ _ hs ht est
    have hα := (L₂.contMDiff_curve_fst i).mdifferentiableAt (x := s) (by simp)
    have hne : ∀ᶠ u in 𝓝 s, (L₂.curve i u).2 ≠ h :=
      ((contMDiff_snd.comp (L₂.contMDiff_curve i)).continuous.continuousAt).eventually_ne
        fun (hh : (L₂.curve i s).2 = h) => by rw [hh] at hlt; linarith
    refine linearIndependent_of_ray (a := a) hc hS (by linarith [ha.1]) hα
      ((L₂.contMDiff_curve_fst k).mdifferentiableAt (by simp)) est hz hX hW
      (eventually_mem_ray (x := x) hc hS hα hz hW ?_) ?_ (hv₂.curveVelocity_fst_ne_zero i s)
      (hv₂.curveVelocity_fst_ne_zero k t)
    · filter_upwards [hne] with u hu t' r' hr0 hr' hu'
      have hold : old (L₂.curve i u) := (hclass i u).resolve_right fun hn => hu (hnew _ hn).1
      rcases hnear _ hold.1 t' r' hr0.le hr'.le hu' with ⟨-, hst⟩ | ⟨Y, -, hqY⟩
      · exact hst hr0
      · exact absurd (congrArg Prod.snd hqY) hu
    · have hout : L₂.curve k t ∉ L₁.image := fun hin => by
        have h2 := congrArg (fun q : F × openUnitInterval => (q.2 : ℝ)) (hinj₁ hin hs.1 est.symm)
        simp only [(hnew _ ht).1] at h2
        linarith
      filter_upwards [(L₂.contMDiff_curve k).continuous.continuousAt.preimage_mem_nhds
        (L₁.isCompact_image.isClosed.isOpen_compl.mem_nhds hout)] with u hu
      obtain ⟨-, r', t', y', -, -, -, hy', -⟩ :=
        hnew _ ((hclass k u).resolve_left fun ho => hu ho.1)
      show invFun Ψ _ 0 = movedChord a (invFun Ψ _ 1)
      rw [hy', leftInverse_invFun hS.isPositiveEmbedding.1.injective]
      rfl
  have hr₂ : L₂.IsRegularShadow I (Prod.fst : F × openUnitInterval → F) := by
    refine ⟨fun i t => BoundarylessManifold.isInteriorPoint,
      fun i t => hv₂.curveVelocity_fst_ne_zero i t, fun i k s t est hne => ?_,
      fun p hp q hq w hw hpq hpw => ?_⟩
    · rcases hclass i s with hi | hi <;> rcases hclass k t with hk | hk
      · exact absurd (hinjold _ _ hi hk est) hne
      · exact htrans i k s t hi hk est
      · exact LinearIndependent.pair_symm_iff.1 (htrans k i t s hk hi est.symm)
      · exact absurd (hinjnew _ _ hi hk est) hne
    · rcases (himg₂ p).1 hp with h1 | h1 <;> rcases (himg₂ q).1 hq with h2 | h2 <;>
        rcases (himg₂ w).1 hw with h3 | h3 <;>
        first
          | exact .inl (hinjold _ _ h1 h2 hpq)
          | exact .inl (hinjnew _ _ h1 h2 hpq)
          | exact .inr (.inl (hinjold _ _ h1 h3 hpw))
          | exact .inr (.inl (hinjnew _ _ h1 h3 hpw))
          | exact .inr (.inr (hinjold _ _ h2 h3 (hpq.symm.trans hpw)))
          | exact .inr (.inr (hinjnew _ _ h2 h3 (hpq.symm.trans hpw)))
  have hOoff : ∀ q, new q → q.1 ∉ O := fun q hq hqO => by
    obtain ⟨-, r, t, y, hy, hr, hr18, -, hX, hyr, hqe⟩ := hnew q hq
    have hfr := hOz (sg * t) (ρ * r) (mul_pos hS.pos (by linarith))
      (by nlinarith [hS.lt_one, hS.pos]) (hqe ▸ hqO)
    have harg : 2 * π * (sg * t) = π + ⌊sg * t⌋ * (2 * π) := by
      have := Int.floor_add_fract (sg * t)
      rw [hfr] at this
      linear_combination -(2 * π) * this
    have h4 : Real.cos (2 * π * (sg * t)) = -1 ∧ Real.sin (2 * π * (sg * t)) = 0 := by
      rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact ⟨Real.cos_pi, Real.sin_pi⟩
    have hcs : Real.cos (2 * π * t) = -1 ∧ Real.sin (2 * π * t) = 0 := by
      rcases hS.sign with rfl | rfl
      · rwa [one_mul] at h4
      · rw [neg_one_mul, mul_neg, Real.cos_neg, Real.sin_neg, neg_eq_zero] at h4
        exact h4
    rw [hcs.2, mul_zero] at hyr
    rw [hcs.1, hyr, movedChord, chordWeight_eq_one (by simp)] at hX
    linarith [ha.1]
  have hdisO : Disjoint (L₂.shadowCrossings (Prod.fst : F × openUnitInterval → F)) O := by
    rw [disjoint_left]
    rintro z ⟨p, hp, q, hq, hne, rfl, hqz⟩
    rcases (himg₂ p).1 hp with h1 | h1
    · rcases (himg₂ q).1 hq with h2 | h2
      · exact absurd (hinjold _ _ h1 h2 hqz.symm) hne
      · exact hqz ▸ hOoff q h2
    · exact hOoff p h1
  -- vectors and signs
  have hisoU : (L.map hc.contMDiff hc.injective hc.injective_mfderiv).IsIsotopic
      (L₂.map hc.contMDiff hc.injective hc.injective_mfderiv) :=
    .trans _ _ _ (hiso₁.map hc.contMDiff hc.injective hc.injective_mfderiv) hiso₂
  have hvec : collarVector hc R A (SkeinModule.mk _ R A L) =
      collarVector hc R A (SkeinModule.mk _ R A L₂) := by
    rw [collarVector_mk, collarVector_mk]
    exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hisoU)
  have hsign : collarSigns c L₂ = collarSigns c L := funext fun qh =>
    (FramedLink.windingSign_eq_of_isIsotopic (BHMVPlanar.continuous_holeAngle qh) hisoU).symm
  rw [hvec]
  have hmem := SkeinModule.mk_mem_span_flatResolutions hE o R A hO L₂ hr₂ hdisO
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (collarVector hc R A)
    hmem)
  rintro _ ⟨_, ⟨L', ⟨hflat', ⟨N, hN, hON, hNe⟩, hθ'⟩, rfl⟩, rfl⟩
  refine ⟨L', ⟨hflat', (funext fun qh =>
    hθ' _ (mdifferentiable_collarAngle hc.contMDiff qh)).trans hsign, ?_⟩, rfl⟩
  -- near `O` the moved shadow is the old one without the chord
  set M : Set F := {z | new (z, h)}
  have hM : IsClosed M := ((isCompact_movedLine a).image
    hS.isPositiveEmbedding.2.1.continuous).isClosed.preimage (IsSlideCap.continuous_level hc h)
  refine ⟨N ∩ Mᶜ, hN.inter hM.isOpen_compl,
    subset_inter hON fun z hz hzM => hOoff (z, h) hzM hz, ?_⟩
  have hL₂sh : ∀ z ∉ M,
      (z ∈ L₂.shadow ↔ z ∈ L.shadow \ chordPoint e ρ '' Icc (-(6 / 5)) (6 / 5)) := fun z hz => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases (himg₂ q).1 hq with ⟨h1, h2⟩ | h1
      · refine ⟨hsh₁ ▸ ⟨q, h1, rfl⟩, fun ⟨Y, hY, hYq⟩ => ?_⟩
        have h3 : q = (chordPoint e ρ Y, h) :=
          hinj₁ h1 (hchord Y (hYle Y (abs_le.2 hY))) hYq.symm
        refine h2 ⟨_, ⟨-2 * sg * Y, abs_le.1 ?_, rfl⟩, ?_⟩
        · linarith [hY12 Y, abs_le.2 hY]
        · rw [hlift Y (abs_le.2 hY), h3]
      · refine absurd ?_ hz
        show new (q.1, h)
        rwa [show (q.1, h) = q from Prod.ext rfl (hnew q h1).1.symm]
    · rintro ⟨hsh, hzC⟩
      rw [← hsh₁] at hsh
      obtain ⟨q, hq, rfl⟩ := hsh
      refine ⟨q, (himg₂ _).2 (.inl ⟨hq, fun ⟨p, hp, hpq⟩ => ?_⟩), rfl⟩
      obtain ⟨Y, hY, rfl⟩ := hlineY p hp
      rw [hlift Y hY] at hpq
      exact hzC ⟨Y, abs_le.1 hY, congrArg Prod.fst (hc.injective hpq)⟩
  rw [← inter_assoc, ← inter_assoc, hNe, inter_right_comm, inter_right_comm _ N]
  congr 1
  ext z
  exact ⟨fun ⟨hz, hzM⟩ => ⟨(hL₂sh z hzM).1 hz, hzM⟩,
    fun ⟨hz, hzM⟩ => ⟨(hL₂sh z hzM).2 hz, hzM⟩⟩

end Main

end Canon

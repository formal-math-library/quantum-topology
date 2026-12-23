import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Expansion
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscBox
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LevelSlide

/-!
# The curve of a meridian disc is triangular on flat diagrams

The operator of a curve of a diagram that bounds a meridian disc multiplies a flat diagram crossing
the curve `n` times by the value of a loop round `n` strands, up to flat diagrams with fewer
crossings with that curve, the same crossings with the others and the same signs: the loop round
the strands in a box across the disc expands into tangles that narrow, and the narrow level slides
onto the curve.

## Main results

* `Canon.DiscPlane.vector_mem_crossingSpan_of_holdsInBox`
* `Canon.IsMeridianDisc.apply_sub_smul_mem_crossingSpan`
* `Canon.IsMeridianDisc.apply_sub_smul_mem_crossingSpan_of_isTransverseFlat`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Real

namespace Canon

open Skein (liftPoint modelBox vertical)
open Skein.LineKink (Space framed)
open Skein.Encircling (HoldsInBox planarLift inBox lineSet loopedRow loopEigen)
open BHMVPlanar (holeAngle)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- Outside the box a link consists of the fixed points. -/
lemma Skein.Encircling.HoldsInBox.image_sdiff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {φ : Skein.LineKink.Space → M} {C : Set (TangentBundle (𝓡 3) M)}
    {Q : Set (Skein.LineKink.Space × Skein.LineKink.Space)} {L : FramedLink (𝓡 3) M}
    (h : HoldsInBox φ C Q L) : L.image \ φ '' modelBox = TotalSpace.proj '' C := by
  rw [FramedLink.image, h.2, image_union, union_sdiff_distrib, h.1.sdiff_eq_left, union_eq_left]
  rintro _ ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hq'⟩
  exact absurd ⟨_, hq.2, rfl⟩ hq'

/-- A flat link is isotopic to the lift of its shadow to a constant height with a constant
vertical framing. -/
theorem FramedLink.IsFlat.exists_isIsotopic_support_eq [T2Space F]
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat) (z : openUnitInterval)
    {k : ℝ} (hk : 0 < k) :
    ∃ N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsIsotopic N ∧ N.support = (fun x => liftPoint I x z k) '' L.shadow := by
  have hband := Skein.isFramedLinkBand_liftPoint (c := fun i t => (L.curve i t).1)
    (h := fun _ _ => z) L.contMDiff_curve_fst
    (fun i t => congrArg Prod.fst (L.periodic_band_proj i t))
    hL.isVerticallyFramed.curveVelocity_fst_ne_zero (fun _ => contDiff_const) (fun _ _ => rfl)
    (fun i j s t e _ => L.isFramedLinkBand.injective i j s t
      (hL.injOn_fst (L.proj_band_mem_image i s) (L.proj_band_mem_image j t) e)) hk.ne'
  refine ⟨⟨_, _, hband⟩, hL.isIsotopic_of_shadow_eq ⟨fun i t => ⟨k, hk, rfl⟩, ?_⟩ ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hy
    exact Prod.ext e rfl
  · ext x
    rw [FramedLink.mem_shadow, FramedLink.mem_shadow]
    exact Iff.rfl
  · ext p
    simp only [FramedLink.support, mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, FramedLink.mem_shadow.2 ⟨i, t, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_shadow.1 hx
      exact ⟨i, t, rfl⟩

variable [I.Boundaryless] {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The framed point of the handlebody over a point of the surface, at a height in the collar and
with a vertical framing. -/
def collarFrame (c : F × openUnitInterval → standardHandlebodyUnion genera) (z : openUnitInterval)
    (k : ℝ) (x : F) : TangentBundle (𝓡 3) (standardHandlebodyUnion genera) :=
  tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c (liftPoint I x z k)

/-- A link over a set of points of the surface at one height comes from a flat link of the
collar with that shadow. -/
theorem exists_isFlat_of_support_eq_collarFrame (hc : IsBoundaryCollar
    (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    {L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera)} {S : Set F} {z : openUnitInterval}
    {k : ℝ} (hk : 0 < k) (h : L'.support = collarFrame (I := I) c z k '' S) :
    ∃ K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), K.IsFlat ∧ K.shadow = S ∧
      K.map hc.contMDiff hc.injective hc.injective_mfderiv = L' := by
  obtain ⟨K, hK⟩ := FramedLink.exists_map_eq hc.contMDiff hc.injective hc.bijective_mfderiv L'
    (by rintro _ ⟨p, hp, rfl⟩
        obtain ⟨x, -, rfl⟩ := h.subset hp
        exact ⟨(x, z), rfl⟩)
  have hsup : K.support = (fun x => liftPoint I x z k) '' S :=
    (injective_tangentMap hc.injective hc.injective_mfderiv).image_injective (by
      rw [← FramedLink.support_map K hc.contMDiff hc.injective hc.injective_mfderiv, hK, h,
        image_image]
      rfl)
  have himg : K.image = (fun x => (x, z)) '' S := by
    rw [FramedLink.image, hsup, image_image]
    rfl
  refine ⟨K, ⟨fun i t => ?_, fun p hp q hq e => ?_⟩, ?_, hK⟩
  · obtain ⟨x, -, e⟩ := hsup.subset (mem_iUnion.2 ⟨i, t, rfl⟩)
    exact ⟨k, hk, (congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
      (p.2 : E × ℝ)) e).symm⟩
  · rw [himg] at hp hq
    obtain ⟨x, -, rfl⟩ := hp
    obtain ⟨y, -, rfl⟩ := hq
    exact Prod.ext e rfl
  · rw [FramedLink.shadow, himg, image_image, image_id']

variable {γ : SimpleClosedCurve I F} {d : openUnitDisc → standardHandlebodyUnion genera}
  {φ : Space → standardHandlebodyUnion genera} {e : ℝ × ℝ → F} {a κ σ₀ : ℝ}

omit [I.Boundaryless] in
/-- In a box across a meridian disc the vertical vectors of the middle plane are the vertical
framings of the points of the band. -/
lemma DiscPlane.framed_vertical_eq_collarFrame (D : DiscPlane hc γ d)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hbox : ∀ p ∈ modelBox, φ p = c (e (a * p 0, κ * p 1), D.height (σ₀ + a * p 2)))
    {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    framed (𝓡 3) φ (!₂[x, y, 0], vertical) = collarFrame (I := I) c (D.height σ₀)
      (a * deriv (fun u => (D.height u : ℝ)) σ₀) (e (a * x, κ * y)) := by
  set P : F := e (a * x, κ * y)
  set f : ℝ → Space := fun u => !₂[x, y, u]
  set g : ℝ → F × openUnitInterval := fun u => (P, D.height (σ₀ + a * u))
  have hf : HasFDerivAt f ((1 : ℝ →L[ℝ] ℝ).smulRight vertical) 0 := by
    have h : HasDerivAt (fun u : ℝ => !₂[x, y, 0] + u • vertical) ((1 : ℝ) • vertical) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add _
    rw [one_smul] at h
    refine h.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun u => ?_)
    ext i
    fin_cases i <;> simp [f, vertical]
  have hlin : HasFDerivAt (fun u : ℝ => σ₀ + a * u) (a • (1 : ℝ →L[ℝ] ℝ)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).const_mul a).const_add σ₀
  have hg : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) g 0 ((0 : ℝ →L[ℝ] E).prod
      ((mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height (σ₀ + a * 0)).comp (a • (1 : ℝ →L[ℝ] ℝ)))) :=
    (hasMFDerivAt_const P 0).prodMk
      ((D.contMDiff_height.mdifferentiable (by simp) _).hasMFDerivAt.comp 0 hlin.hasMFDerivAt)
  have hev : φ ∘ f =ᶠ[nhds 0] c ∘ g := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with u hu
    show φ (f u) = _
    rw [hbox (f u) fun i => by fin_cases i <;> simp [f, hx, hy, abs_lt.2 hu]]
    simp [f, g, P]
  have h1 := ((hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hf.hasMFDerivAt).mfderiv
  have h2 := ((hc.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hg).mfderiv
  have h := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
    (h1.symm.trans ((hev.mfderiv_eq (I := 𝓘(ℝ))).trans h2))
  have hz : σ₀ + a * 0 = σ₀ := by ring
  rw [show collarFrame (I := I) c (D.height σ₀) (a * deriv (fun u => (D.height u : ℝ)) σ₀) P =
    tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c (liftPoint I P (D.height (σ₀ + a * 0))
      (a * deriv (fun u => (D.height u : ℝ)) (σ₀ + a * 0))) by rw [hz]; rfl]
  refine TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (mfderiv (𝓡 3) (𝓡 3) φ (f 0)) ?_
    show @Eq Space vertical ((1 : ℝ) • vertical)
    rw [one_smul]
  · refine congrArg (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c (g 0)) (Prod.ext rfl ?_)
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height (σ₀ + a * 0) (a * (1 : ℝ)) = _
    rw [D.mfderiv_height, mul_one]
    show (_ * a : ℝ) = a * _
    exact mul_comm (G := ℝ) _ _

omit [I.Boundaryless] in
/-- The part of a flat tangle of the middle plane in a box across a meridian disc is the lift of
the points of the band under it. -/
lemma DiscPlane.image_framed_planarLift (D : DiscPlane hc γ d)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hbox : ∀ p ∈ modelBox, φ p = c (e (a * p 0, κ * p 1), D.height (σ₀ + a * p 2)))
    (S : Set (ℝ × ℝ)) :
    framed (𝓡 3) φ '' inBox (planarLift S) = collarFrame (I := I) c (D.height σ₀)
      (a * deriv (fun u => (D.height u : ℝ)) σ₀) ''
        ((fun q : ℝ × ℝ => e (a * q.1, κ * q.2)) '' (S ∩ {q | |q.1| < 1 ∧ |q.2| < 1})) := by
  ext w
  constructor
  · rintro ⟨⟨p, v⟩, ⟨⟨hS, hp2, rfl⟩, hp⟩, rfl⟩
    refine ⟨_, ⟨(p 0, p 1), ⟨hS, hp 0, hp 1⟩, rfl⟩, ?_⟩
    rw [← D.framed_vertical_eq_collarFrame hφ hbox (hp 0) (hp 1)]
    congr 2
    ext i
    fin_cases i <;> simp [show p 2 = 0 from hp2]
  · rintro ⟨_, ⟨⟨x, y⟩, ⟨hS, hx, hy⟩, rfl⟩, rfl⟩
    exact ⟨(!₂[x, y, 0], vertical), ⟨⟨by simpa using hS, by simp, rfl⟩, fun i => by
      fin_cases i <;> simp [hx, hy]⟩, D.framed_vertical_eq_collarFrame hφ hbox hx hy⟩

/-- **A narrow level across the curve.** A link that is straight at the bands, changed inside a box
across the disc of one band to a flat tangle with a level at which it consists of `k` straight
strands, lies in the span of the diagrams with `k` crossings at that band. -/
theorem DiscPlane.vector_mem_crossingSpan_of_holdsInBox [T2Space F] {P : SimpleDiagram I F}
    {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ j, IsAnnularBand I (b j) ∧ ∀ t, b j (t, 0) = P.component j t)
    (hdisj : Pairwise (Disjoint on fun j => range (b j))) {i : Fin P.numComponents}
    (D : DiscPlane hc (P.component i) d)
    (hφ : Skein.IsPositiveEmbedding (standardHandlebodyOrientation genera) φ)
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hκ : |κ| = 1)
    (hbox : ∀ p ∈ modelBox, φ p = c (b i (a * p 0, κ * p 1), D.height (σ₀ + a * p 2)))
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {n : Fin P.numComponents → ℕ}
    {x : ∀ j, Fin (n j) → ℝ} (hst : ∀ j, L.IsStraightAt (b j) (x j))
    (hxi : ∀ l, |x i l| < a)
    {N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hN : L.IsIsotopic N)
    {C : Set (TangentBundle (𝓡 3) (standardHandlebodyUnion genera))}
    (hC : C = collarFrame (I := I) c (D.height σ₀) (a * deriv (fun u => (D.height u : ℝ)) σ₀) ''
      (L.shadow \ (fun q : ℝ × ℝ => b i (a * q.1, κ * q.2)) '' {q | |q.1| < 1 ∧ |q.2| < 1}))
    {Q : Set (Space × Space)}
    (hNC : HoldsInBox φ C Q (N.map hc.contMDiff hc.injective hc.injective_mfderiv))
    {S : Set (ℝ × ℝ)} {L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (h : HoldsInBox φ C (planarLift S) L') {l w : ℝ} (hw : 0 < w) (hlw : |l| + w ≤ 1) {k : ℕ}
    {y : Fin k → ℝ} (hyi : Injective y) (hy : ∀ m, |y m| < 1)
    (hzone : ∀ q : ℝ × ℝ, |q.1| < 1 → |q.2 - l| < w → (q ∈ S ↔ ∃ m, q.1 = y m)) :
    bhmvStateSpace.vector R A L' ∈ crossingSpan hc R A P (collarSigns c L)
      fun m => m i = k ∧ ∀ j ≠ i, m j = crossingNumbers P L j := by
  set z := D.height σ₀
  set k₀ := a * deriv (fun u => (D.height u : ℝ)) σ₀
  set G : ℝ × ℝ → F := fun q => b i (a * q.1, κ * q.2)
  set B := G '' {q | |q.1| < 1 ∧ |q.2| < 1}
  have hκ0 : κ ≠ 0 := fun h0 => by simp [h0] at hκ
  have hk₀ : 0 < k₀ := mul_pos ha (D.deriv_height_pos _)
  have hout : ∀ {t s : ℝ}, |s| < 1 → b i (t, s) ∈ L.shadow → b i (t, s) ∈ B := fun {t s} hs ht => by
    obtain ⟨j, m, rfl⟩ := (hst i t s hs.le).1 ht
    refine ⟨(x i j / a, s / κ), ⟨?_, ?_⟩, ?_⟩
    · rw [abs_div, abs_of_pos ha, div_lt_one ha]; exact hxi j
    · rw [abs_div, hκ, div_one]; exact hs
    · show b i (a * (x i j / a), κ * (s / κ)) = _
      rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hκ0]
      exact ((hb i).1.apply_add_int _ _ m).symm
  set S' : Set F := (L.shadow \ B) ∪ G '' (S ∩ {q | |q.1| < 1 ∧ |q.2| < 1})
  obtain ⟨K, hKf, hKs, hKm⟩ := exists_isFlat_of_support_eq_collarFrame hc (S := S') hk₀
    (show L'.support = collarFrame (I := I) c z k₀ '' S' by
      rw [h.2, D.image_framed_planarLift hφ.2.1 hbox, hC, image_union])
  have hsign : collarSigns c K = collarSigns c L := by
    rw [collarSigns_eq_of_isIsotopic hc hN]
    funext q
    show FramedLink.windingSign (holeAngle q)
        (K.map hc.contMDiff hc.injective hc.injective_mfderiv) =
      FramedLink.windingSign (holeAngle q) (N.map hc.contMDiff hc.injective hc.injective_mfderiv)
    refine FramedLink.windingSign_eq_of_sdiff_eq hφ (BHMVPlanar.mdifferentiable_holeAngle q) ?_
    rw [hKm, h.image_sdiff, hNC.image_sdiff]
  have hzone' : ∀ t s, |s - κ * l| < w →
      (b i (t, s) ∈ K.shadow ↔ ∃ j, ∃ m : ℤ, t = a * y j + m) := fun t s hs => by
    have hs1 : |s| < 1 := by
      calc |s| = |(s - κ * l) + κ * l| := by ring_nf
        _ ≤ |s - κ * l| + |κ * l| := abs_add_le _ _
        _ < 1 := by rw [abs_mul, hκ, one_mul]; linarith
    have hs2 : |s / κ - l| < w := by
      rwa [show s / κ - l = (s - κ * l) / κ by field_simp, abs_div, hκ, div_one]
    rw [hKs]
    constructor
    · rintro (⟨hL, hB⟩ | ⟨q, ⟨hq, hq1, -⟩, e⟩)
      · exact absurd (hout hs1 hL) hB
      · obtain ⟨e2, m, e1⟩ := (hb i).1.injective_mod _ _ e
        have hq2 : q.2 = s / κ := by rw [eq_div_iff hκ0, mul_comm]; exact e2
        obtain ⟨j, hj⟩ := (hzone q hq1 (hq2 ▸ hs2)).1 hq
        exact ⟨j, m, by rw [← hj]; exact e1⟩
    · rintro ⟨j, m, rfl⟩
      refine .inr ⟨(y j, s / κ), ⟨(hzone _ (hy j) hs2).2 ⟨j, rfl⟩, hy j, ?_⟩, ?_⟩
      · rw [abs_div, hκ, div_one]; exact hs1
      · show b i (a * y j, κ * (s / κ)) = _
        rw [mul_div_cancel₀ _ hκ0]
        exact ((hb i).1.apply_add_int _ _ m).symm
  obtain ⟨K', hKK', hK'f, hK'i, hK'out⟩ := hKf.exists_isStraightAt_of_level (hb i).1 hw
    (by rw [abs_mul, hκ, one_mul]; exact hlw) hzone'
  have hother : ∀ j ≠ i, ∀ p ∈ range (b j), (p ∈ K'.shadow ↔ p ∈ L.shadow) := fun j hj p hp => by
    have hpi : p ∉ range (b i) := fun hpi => disjoint_left.1 (hdisj hj) hp hpi
    rw [hK'out p hpi, hKs]
    refine ⟨?_, fun hL => .inl ⟨hL, fun hB => hpi (image_subset_range G _ |>.trans ?_ hB)⟩⟩
    · rintro (⟨hL, -⟩ | ⟨q, -, rfl⟩)
      exacts [hL, absurd (mem_range_self _) hpi]
    · rintro _ ⟨q, rfl⟩; exact mem_range_self _
  have hcore : ∀ j, ∀ p ∈ (P.component j).range, p ∈ range (b j) := fun j p ⟨t, ht⟩ =>
    ⟨(t, 0), ((hb j).2 t).trans ht⟩
  have hvec : bhmvStateSpace.vector R A L' =
      collarVector hc R A (SkeinModule.mk _ R A K') := by
    rw [← SkeinModule.mk_eq_mk_of_isIsotopic hKK', collarVector_mk, hKm]
  rw [hvec]
  refine collarVector_mk_mem_crossingSpan hc ⟨hK'f, fun j => ?_⟩
    ((collarSigns_eq_of_isIsotopic hc hKK').symm.trans hsign) ⟨?_, fun j hj => ?_⟩
  · by_cases hj : j = i
    · subst hj
      exact hK'f.isShadowTransverse_of_isStraightAt (hb j).1 (hb j).2 hK'i
    · exact hK'f.isShadowTransverse_of_isStraightAt (hb j).1 (hb j).2 (x := x j)
        fun t s hs => (hother j hj _ (mem_range_self _)).trans (hst j t s hs)
  · refine hK'i.ncard_inter (hb i).1 (hb i).2 (fun j => ?_)
      fun p q e => hyi (mul_left_cancel₀ ha.ne' e)
    rw [abs_mul, abs_of_pos ha]
    nlinarith [hy j, abs_nonneg (y j)]
  · refine congrArg Set.ncard (Set.ext fun p => and_congr_left fun hp => ?_)
    exact hother j hj p (hcore j p hp)

/-- A planar tangle lies between the levels of its sides. -/
lemma Skein.IsPlanarTangle.snd_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {u v : ℝ}
    {T : Set (ℝ × ℝ)} {M : PlanarMatching m n} {r : ℕ}
    (h : Skein.IsPlanarTangle x y u v T M r) {p : ℝ × ℝ} (hp : p ∈ T) :
    p.2 ∈ Icc u v := by
  obtain ⟨K, O, hT, hK, hO, -⟩ := h.exists_pieces
  rcases hT.subset hp with hp | hp
  · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    exact ((hK z).2.2.2.2 p hz).1
  · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    exact Ioo_subset_Icc_self ((hO z).2.2 p hz)

/-- **The operator of the curve of a meridian disc is triangular.** On a flat diagram straight at
the bands of the curves it is the value of a loop round the strands that cross the curve, up to
diagrams with fewer crossings with it, the same crossings with the other curves and the same
signs. -/
theorem IsMeridianDisc.apply_sub_smul_mem_crossingSpan [T2Space F] {P : SimpleDiagram I F}
    {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ j, IsAnnularBand I (b j) ∧ ∀ t, b j (t, 0) = P.component j t)
    (hdisj : Pairwise (Disjoint on fun j => range (b j))) {i : Fin P.numComponents}
    (hd : IsMeridianDisc hc (P.component i) d) {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : IsTQFTOperator hc (P.component i).flatLift T)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat)
    {n : Fin P.numComponents → ℕ} {x : ∀ j, Fin (n j) → ℝ}
    (hst : ∀ j, L.IsStraightAt (b j) (x j)) (hmono : StrictMono (x i))
    (hxi : ∀ l, |x i l| < 1 / 2000) :
    T (collarVector hc R A (SkeinModule.mk _ R A L)) -
        loopEigen A (crossingNumbers P L i) • collarVector hc R A (SkeinModule.mk _ R A L) ∈
      crossingSpan hc R A P (collarSigns c L) fun m => m i < crossingNumbers P L i ∧
        ∀ j ≠ i, m j = crossingNumbers P L j := by
  classical
  obtain ⟨D⟩ := hd.nonempty_discPlane
  obtain ⟨he, hcore⟩ := hb i
  have hπ := Real.pi_pos
  obtain ⟨φ, hφ, hslice, hlevel, κ, hκ, hbox⟩ :=
    D.exists_boxChart he hcore one_pos 0 (σ₀ := 1) (show (0 : ℝ) < 1 / 16 by norm_num) le_rfl
      (by nlinarith [Real.pi_gt_three])
  simp only [zero_add] at hbox
  set a : ℝ := 1 / 16 / (2 * π) with ha_def
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
  have ha2 : (1 / 2000 : ℝ) < a / 16 := by
    rw [ha_def, div_div, lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hxa : ∀ l, |x i l| < a := fun l => by linarith [hxi l]
  have hκ0 : κ ≠ 0 := fun h0 => by simp [h0] at hκ
  set y : Fin (n i) → ℝ := fun l => x i l / a
  have hy : ∀ l, |y l| < 1 / 16 := fun l => by
    rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    linarith [hxi l]
  have hymono : StrictMono y := fun p q h => div_lt_div_of_pos_right (hmono h) ha
  have hn : crossingNumbers P L i = n i :=
    (hst i).ncard_inter he hcore (fun l => by linarith [hxi l]) hmono.injective
  set z := D.height 1
  set k₀ := a * deriv (fun u => (D.height u : ℝ)) 1
  have hk₀ : 0 < k₀ := mul_pos ha (D.deriv_height_pos _)
  set G : ℝ × ℝ → F := fun q => b i (a * q.1, κ * q.2)
  set B := G '' {q | |q.1| < 1 ∧ |q.2| < 1}
  set C := collarFrame (I := I) c z k₀ '' (L.shadow \ B) with hC
  obtain ⟨N, hLN, hNsup⟩ := hL.exists_isIsotopic_support_eq z hk₀
  set M := N.map hc.contMDiff hc.injective hc.injective_mfderiv
  have hline : L.shadow ∩ B = G '' ({q | ∃ l, q.1 = y l} ∩ {q | |q.1| < 1 ∧ |q.2| < 1}) := by
    ext p
    constructor
    · rintro ⟨hp, q, hq, rfl⟩
      obtain ⟨l, m, e⟩ := (hst i _ _ (by rw [abs_mul, hκ, one_mul]; exact hq.2.le)).1 hp
      have hm : m = 0 := by
        have h1 : |a * q.1| < 1 / 2 := by
          rw [abs_mul, abs_of_pos ha]; nlinarith [hq.1, abs_nonneg q.1]
        have h2 : |x i l| < 1 / 2 := by linarith [hxi l]
        have h3 : |(m : ℝ)| < 1 := by
          rw [show (m : ℝ) = a * q.1 - x i l by linarith]
          linarith [abs_sub (a * q.1) (x i l)]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      subst hm
      exact ⟨q, ⟨⟨l, by rw [eq_div_iff ha.ne']; simpa [mul_comm] using e⟩, hq⟩, rfl⟩
    · rintro ⟨q, ⟨⟨l, hl⟩, hq⟩, rfl⟩
      refine ⟨(hst i _ _ (by rw [abs_mul, hκ, one_mul]; exact hq.2.le)).2 ⟨l, 0, ?_⟩, q, hq, rfl⟩
      rw [hl, mul_div_cancel₀ _ ha.ne']; simp
  have hplane : lineSet (Finset.univ.image y) = planarLift {q : ℝ × ℝ | ∃ l, q.1 = y l} := by
    ext q
    simp [lineSet, planarLift, eq_comm]
  have hbox' : TotalSpace.proj '' C ⊆ (φ '' modelBox)ᶜ := by
    rintro _ ⟨_, ⟨p, ⟨-, hpB⟩, rfl⟩, rfl⟩ ⟨q, hq, e⟩
    rw [hbox q hq] at e
    obtain ⟨e1, -⟩ := Prod.ext_iff.1 (hc.injective e)
    exact hpB ⟨(q 0, q 1), ⟨hq 0, hq 1⟩, e1⟩
  have hdisjC : Disjoint (TotalSpace.proj '' C) (φ '' modelBox) :=
    subset_compl_iff_disjoint_right.1 hbox'
  have hM : HoldsInBox φ C (lineSet (Finset.univ.image y)) M := by
    refine ⟨hdisjC, ?_⟩
    rw [hplane, D.image_framed_planarLift hφ.2.1 hbox, ← image_union]
    show (N.map _ _ _).support = _
    rw [FramedLink.support_map, hNsup, image_image,
      ← hline, sdiff_union_inter]
    rfl
  have hv : collarVector hc R A (SkeinModule.mk _ R A L) = bhmvStateSpace.vector R A M := by
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hLN, collarVector_mk]
  have hmono' : StrictMono fun u => (D.height u : ℝ) := strictMono_of_deriv_pos D.deriv_height_pos
  have hout : Disjoint (TotalSpace.proj '' C) (range d) := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨p, ⟨hp, hpB⟩, rfl⟩, rfl⟩ hpd
    obtain ⟨t, rfl⟩ := D.mem_range_of_lt (p, z) (hmono' zero_lt_one) hpd
    rw [← hcore] at hp
    obtain ⟨l, m, rfl⟩ := (hst i t 0 (by simp)).1 hp
    refine hpB ⟨(y l, 0), ⟨by linarith [hy l], by norm_num⟩, ?_⟩
    show b i (a * (x i l / a), κ * 0) = _
    rw [mul_div_cancel₀ _ ha.ne', mul_zero, ← he.apply_add_int _ _ m, hcore]
  obtain ⟨Lk, hLk, hTk⟩ := D.exists_encircled_eq hT hφ.2.1 (by norm_num : (0 : ℝ) < 1 / 16) le_rfl
    (by nlinarith [Real.pi_gt_three]) hslice hlevel (X := Finset.univ.image y)
    (fun u hu => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hu
      linarith [hy l]) hout N hM (fun p hp => by
      rw [FramedLink.image, hNsup, image_image] at hp
      obtain ⟨_, -, rfl⟩ := hp
      exact hmono' (show (1 : ℝ) < 1 + Real.log 3 / (2 * π) by
        linarith [div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
          (by positivity : (0 : ℝ) < 2 * π)]))
  rw [hv, hTk, hn]
  have hrow₀ : HoldsInBox φ C (loopedRow y ∅) M := hM.congr (by simp [loopedRow])
  have hrow : HoldsInBox φ C (loopedRow y {0}) Lk :=
    hLk.congr (by simp [loopedRow, Skein.Encircling.meridianAt_zero])
  have key : ∀ {u u' : SkeinModule (standardHandlebodyOrientation genera) R A} {r : R},
      u = r • u' → (Submodule.mkQ _ u : bhmvStateSpace R A genera) - r • Submodule.mkQ _ u' = 0 :=
    fun h => by rw [h, map_smul, sub_self]
  have hcast : ∀ {m} (hm : n i = m) τ,
      loopedRow (y ∘ Fin.cast hm.symm) τ = loopedRow y τ := fun hm τ => by
    subst hm
    rfl
  obtain ⟨m, hm⟩ : ∃ m, n i = m := ⟨_, rfl⟩
  match m, hm with
  | 0, hm =>
    have hempty : Finset.univ.image y = ∅ := by
      refine Finset.image_eq_empty.2 (Finset.univ_eq_empty_iff.2 ⟨fun l => ?_⟩)
      exact (hm ▸ l : Fin 0).elim0
    rw [hempty] at hLk hM
    have h0 := HoldsInBox.mk_eq_smul_of_meridianAt (o := standardHandlebodyOrientation genera)
      (R := R) (A := A) hφ (τ := 0) (ε := 1) (Q := lineSet ∅)
      (by rwa [Skein.Encircling.meridianAt_zero]) hM one_pos (by norm_num)
      (fun q hq => by simp [lineSet] at hq)
    rw [show loopEigen A (n i) = -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) by
      rw [hm, loopEigen]; ring]
    have := key h0
    simp only [bhmvStateSpace.vector]
    rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, this]
    exact zero_mem _
  | 1, hm =>
    have h1 := Skein.Encircling.oneStrandValue (R := R) (A := A) (y ∘ Fin.cast hm.symm)
      (hy _) φ hφ C Lk M (by rw [hcast hm]; exact hrow) (by rw [hcast hm]; exact hrow₀)
    have := key h1
    rw [hm]
    simp only [bhmvStateSpace.vector]
    rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, this]
    exact zero_mem _
  | k + 2, hm =>
    obtain ⟨ι, _, coef, Tn, hTn⟩ := Skein.Encircling.exists_expands
      (o := standardHandlebodyOrientation genera) (R := R) (A := A) (y ∘ Fin.cast hm.symm)
      (hymono.comp fun p q h => h) (fun l => hy _)
    obtain ⟨W, hW, hsum⟩ := hTn φ hφ C Lk M (by rw [hcast hm]; exact hrow)
      (by rw [hcast hm]; exact hrow₀)
    have hsum' := congrArg (Submodule.mkQ _ : _ →ₗ[R] bhmvStateSpace R A genera) hsum
    rw [map_sub, map_smul, map_sum, ← hm] at hsum'
    simp only [bhmvStateSpace.vector]
    rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, hsum']
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hmem := D.vector_mem_crossingSpan_of_holdsInBox (R := R) (A := A) hb hdisj hφ ha ha1 hκ
      hbox hst hxa hLN hC hM (hW j) (l := (Tn j).level) (w := (Tn j).width) (Tn j).width_pos
      (by linarith [(Tn j).abs_level_lt]) (Tn j).middle_strictMono.injective
      (fun l => by linarith [(Tn j).abs_middle_lt l]) ?_
    · exact crossingSpan_mono hc (fun μ hμ => ⟨by omega, hμ.2⟩) hmem
    · intro q hq hlev
      obtain ⟨h1, h2⟩ := abs_lt.1 hlev
      constructor
      · rintro ((hl | hs) | hu)
        · linarith [((Tn j).isPlanarTangle_lower.snd_mem hl).2]
        · exact hs.2
        · linarith [((Tn j).isPlanarTangle_upper.snd_mem hu).1]
      · exact fun hs => .inl (.inr ⟨hlev.le, hs⟩)

/-- **Triangularity on transversal diagrams.** The operator of the curve of a meridian disc is the
value of a loop round the strands that cross the curve, up to transversal flat diagrams with fewer
crossings with it, the same crossings with the other curves and the same signs. -/
theorem IsMeridianDisc.apply_sub_smul_mem_crossingSpan_of_isTransverseFlat [T2Space F]
    {P : SimpleDiagram I F} {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ j, IsAnnularBand I (b j) ∧ ∀ t, b j (t, 0) = P.component j t)
    (hdisj : Pairwise (Disjoint on fun j => range (b j))) {i : Fin P.numComponents}
    (hd : IsMeridianDisc hc (P.component i) d) {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : IsTQFTOperator hc (P.component i).flatLift T)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsTransverseFlat P) :
    T (collarVector hc R A (SkeinModule.mk _ R A L)) -
        loopEigen A (crossingNumbers P L i) • collarVector hc R A (SkeinModule.mk _ R A L) ∈
      crossingSpan hc R A P (collarSigns c L) fun m => m i < crossingNumbers P L i ∧
        ∀ j ≠ i, m j = crossingNumbers P L j := by
  set x : ∀ j, Fin (crossingNumbers P L j) → ℝ := fun j l =>
    (l : ℝ) / (4000 * (crossingNumbers P L j + 1))
  have hx : ∀ j, StrictMono (x j) := fun j p q h =>
    div_lt_div_of_pos_right (Nat.cast_lt.2 h) (by positivity)
  have hsmall : ∀ j l, |x j l| < 1 / 2000 := fun j l => by
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    have : (l : ℝ) < crossingNumbers P L j := Nat.cast_lt.2 l.2
    linarith
  obtain ⟨L', hiso, hL', hn, hst⟩ := hL.exists_isStraightAt (fun j => (hb j).1)
    (fun j => (hb j).2) hdisj x hx fun j l => (hsmall j l).trans (by norm_num)
  have h := hd.apply_sub_smul_mem_crossingSpan (R := R) (A := A) hb hdisj hT hL'.1 hst (hx i)
    (hsmall i)
  rwa [hn, ← collarSigns_eq_of_isIsotopic hc hiso, ← SkeinModule.mk_eq_mk_of_isIsotopic hiso] at h

end Canon

end

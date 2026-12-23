/-
Tests for framings of links.
-/
import Canon.Skein.Framing
import Canon.Skein.Framing.Witnesses.MoebiusEvenTwist
import Canon.Skein.Cores
import Canon.Skein.TwistedBand.Sanity
import Canon.Manifold.IBundle
import Canon.Manifold.Models.MoebiusThickening
import Canon.Surface.SmoothMulticurve
import Canon.Lemmas.Knot.PlaneCircleComplement
import Canon.Lemmas.Manifold.CubeLine
import Canon.Lemmas.Manifold.TwoOriginLine
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.CoreIsotopy
import Canon.Lemmas.Skein.Fibred.Multicurve
import Canon.Lemmas.Skein.FlatBand
import Canon.Lemmas.Skein.FlatBandShift
import Canon.Lemmas.Topology.TwistedNecklace

/-!
# Tests for `Skein.FramedLink.IsFramingOf`

* Properties: every framed link frames some subset; a framed subset lies inside the framed link,
  is compact, and is a link in the usual sense, a finite union of pairwise disjoint simple closed
  curves, namely the core curves of `Skein.FramedLink.HasCores`; only the empty link frames the
  empty set, and it frames nothing else; two subsets framed by the same framed link consist of
  the same number of closed curves, homotopic in pairs up to reversal, and they are isotopic
  inside the framed link.
* The ambient space: in a Hausdorff smooth manifold the relation is the existence of the annuli
  alone, the relation of the sources, and a framed subset is a union of pairwise disjoint
  embedded circles; nothing is framed in the line with two origins, which is not Hausdorff, nor
  in the line with the charts `x` and `x ^ 3`, which are not smoothly compatible.
* Existence: every link of a three-manifold, a finite union of pairwise disjoint smooth simple
  closed curves in its interior, has a framing; no orientation and no side of the curves is
  needed.
* The blackboard framing and the vertical framing: for disjoint annuli in a surface `F`, both
  the annuli themselves, placed at height `0` in `F × ℝ`, and the vertical bands over their
  cores are framed links and framings of the cores at height `0`.
* Examples: the cylinder `S¹ × [-1, 1]` in `ℂ × ℝ` and the flat annulus `1/2 ≤ ‖z‖ ≤ 3/2` at
  height `0` are framings of the unit circle at height `0`; the two cylinders `S¹ × [-1, 1]` and
  `S¹ × [2, 4]` together are a framing of the two unit circles at the heights `0` and `3`.
* One framed link frames several links: the flat annulus is also a framing of the concentric
  circle of radius `6 / 5`, its centre line in another parametrisation.
* Non-examples: the cylinder is not a framing of its top circle `S¹ × {1}`, nor of the empty
  set; the empty link is not a framing of the unit circle; the two cylinders are not a framing
  of one of the two circles alone.
* Möbius bands and half twists: a union of annuli and Möbius bands which contains a Möbius band
  is not a framed link, so it is not a framing of anything; the framings are the unions of
  annuli and Möbius bands without Möbius bands, each band around its core.  The Möbius band around the unit
  circle of `ℝ³` is not a framing of the circle; the band obtained from it by one more half
  twist is an annulus and a framing of the circle, and so is the flat annulus, obtained by
  undoing the half twist.  In general the band with `k` half twists around the unit circle is a
  framing of the circle exactly when `k` is even.
* Curves on a surface in an `I`-bundle over it: every smooth multicurve of the base, read in
  the zero section, has a framing, whether or not the base is orientable.  In the twisted
  `I`-bundle over the open Möbius strip the core circle of the zero section, along which the
  orientation of the strip is reversed, has a framing, although its neighbourhood in the zero
  section is a Möbius band and not a framed link: that neighbourhood with `k` half twists added
  is a framing of the core circle exactly when `k` is odd.
-/

namespace Skein.FramingSanity

open Set
open scoped Manifold ContDiff

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every framed link of a Hausdorff smooth manifold is a framing of some subset: the union of
the centre lines of any family of bands sweeping it out. -/
theorem exists_isFramingOf [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) :
    ∃ K : Set M, L.IsFramingOf K := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact ⟨_, inferInstance, inferInstance, n, b, hb, hL, rfl⟩

/-- **Every link of a three-manifold has a framing.**  Let `c i : ℝ → M`, `i : Fin n`, be smooth
closed curves of period `1` in the interior of a three-manifold, with nowhere vanishing velocity,
simple and pairwise disjoint.  Then some framed link is a framing of the link that they form, the
union of their images.  No orientation of the manifold and no side of the curves is used: a curve
along which a surface through it reverses its orientation, whose regular neighbourhood in the
surface is a Möbius band, has a framing as well. -/
theorem exists_isFramingOf_of_curves [T2Space M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {c : Fin n → ℝ → M}
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) (hper : ∀ i s, c i (s + 1) = c i s)
    (himm : ∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (c i) s))
    (hinj : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k)
    (hint : ∀ i s, I.IsInteriorPoint (c i s)) :
    ∃ L : FramedLink I M, L.IsFramingOf (⋃ i, range (c i)) := by
  obtain ⟨b, hb, hbc⟩ := Fibred.IsCoreSystem.exists_isBandFamily hE
    (show Fibred.IsCoreSystem I c from ⟨hsm, hper, himm, hinj, hint⟩)
  refine ⟨⟨bandSet b, n, b, hb, rfl⟩, inferInstance, inferInstance, n, b, hb, rfl, ?_⟩
  ext x
  simp only [mem_iUnion, mem_range, mem_ofPred_eq, hbc]

/-- A subset lies inside each of its framings. -/
theorem subset_of_isFramingOf {L : FramedLink I M} {K : Set M} (h : L.IsFramingOf K) :
    K ⊆ (L : Set M) := by
  obtain ⟨-, -, n, b, hb, hL, rfl⟩ := h
  rintro x ⟨i, s, rfl⟩
  rw [hL]
  exact ⟨i, s, 0, by simp, rfl⟩

/-- In a Hausdorff smooth manifold the empty link is a framing of the empty set and of nothing
else. -/
theorem isFramingOf_empty_iff [IsManifold I ∞ M] [T2Space M] (K : Set M) :
    (∅ : FramedLink I M).IsFramingOf K ↔ K = ∅ := by
  constructor
  · intro h
    have := subset_of_isFramingOf h
    rw [FramedLink.coe_empty] at this
    exact subset_empty_iff.1 this
  · rintro rfl
    obtain ⟨n, b, hb, hL⟩ := (∅ : FramedLink I M).exists_bands
    refine ⟨inferInstance, inferInstance, n, b, hb, hL, ?_⟩
    symm
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨i, s, rfl⟩
    have hx : b i (s, 0) ∈ bandSet b := ⟨i, s, 0, by simp, rfl⟩
    change (∅ : Set M) = bandSet b at hL
    rw [← hL] at hx
    exact hx

/-- In a Hausdorff smooth manifold only the empty link is a framing of the empty set. -/
theorem isFramingOf_empty_right_iff [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) :
    L.IsFramingOf ∅ ↔ L = ∅ := by
  constructor
  · rintro ⟨-, -, n, b, hb, hL, hK⟩
    apply FramedLink.ext
    rw [hL, FramedLink.coe_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨i, s, t, -, rfl⟩
    have hx : b i (0, 0) ∈ ({x | ∃ i s, b i (s, 0) = x} : Set M) := ⟨i, 0, rfl⟩
    rw [← hK] at hx
    exact hx
  · rintro rfl
    exact (isFramingOf_empty_iff ∅).2 rfl

/-- In a Hausdorff smooth manifold a framed link is a framing of `K` exactly when `K` is the
union of the core curves of the link, in the sense of `Skein.FramedLink.HasCores`. -/
theorem isFramingOf_iff_exists_hasCores [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M)
    (K : Set M) :
    L.IsFramingOf K ↔
      ∃ (n : ℕ) (c : Fin n → C(Circle, M)), L.HasCores c ∧ K = ⋃ i, range (c i) := by
  constructor
  · rintro ⟨-, -, n, b, hb, hL, rfl⟩
    refine ⟨n, fun i => hb.coreLoop i, ⟨b, hb, hL, fun i s => hb.coreLoop_exp i s⟩, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, Circle.exp (2 * Real.pi * s), hb.coreLoop_exp i s⟩
    · rintro ⟨i, z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
      exact ⟨i, s, (hb.coreLoop_exp i s).symm⟩
  · rintro ⟨n, c, ⟨b, hb, hL, hc⟩, rfl⟩
    refine ⟨inferInstance, inferInstance, n, b, hb, hL, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
      exact ⟨i, s, (hc i s).symm⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, Circle.exp (2 * Real.pi * s), hc i s⟩

/-- A framed subset is a link in the usual sense: the union of finitely many pairwise disjoint
simple closed curves, each inside one annulus of the framed link. -/
theorem exists_simple_closed_curves_of_isFramingOf {L : FramedLink I M} {K : Set M}
    (h : L.IsFramingOf K) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, M)), (∀ i, Function.Injective (c i)) ∧
      Pairwise (Function.onFun Disjoint fun i => range (c i)) ∧ K = ⋃ i, range (c i) := by
  obtain ⟨-, -, n, b, hb, hL, rfl⟩ := h
  refine ⟨n, fun i => hb.coreLoop i, fun i => hb.coreLoop_injective i, fun i j hij => ?_, ?_⟩
  · exact (hb.pairwise_disjoint_band hij).mono (hb.range_coreLoop_subset i)
      (hb.range_coreLoop_subset j)
  · ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, Circle.exp (2 * Real.pi * s), hb.coreLoop_exp i s⟩
    · rintro ⟨i, z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
      exact ⟨i, s, (hb.coreLoop_exp i s).symm⟩

/-- The links framed by a given framed link all have the same shape: if `L` is a framing of `K`
and of `K'`, then `K` and `K'` are unions of the same number of closed curves, and each curve of
`K` is homotopic in `M` to the corresponding curve of `K'` or to that curve run backwards.  So
the choice of the annuli and of their centre lines in the definition does not matter up to
deformation. -/
theorem homotopic_of_isFramingOf [T2Space M] {L : FramedLink I M} {K K' : Set M}
    (h : L.IsFramingOf K) (h' : L.IsFramingOf K') :
    ∃ (n : ℕ) (c c' : Fin n → C(Circle, M)), K = ⋃ i, range (c i) ∧ K' = ⋃ i, range (c' i) ∧
      ∀ i, (c i).Homotopic (c' i) ∨
        (c i).Homotopic ((c' i).comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩) := by
  obtain ⟨-, -, n, b, hb, hL, rfl⟩ := h
  obtain ⟨-, -, n', b', hb', hL', rfl⟩ := h'
  obtain ⟨e, he⟩ := hb.exists_equiv_coreLoop_homotopic hb' (hL.symm.trans hL')
  have hrange : ∀ {m : ℕ} {β : Fin m → ℝ × ℝ → M} (hβ : IsBandFamily I β) (i : Fin m),
      range (hβ.coreLoop i) = {x | ∃ s, β i (s, 0) = x} := by
    intro m β hβ i
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
      exact ⟨s, (hβ.coreLoop_exp i s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨Circle.exp (2 * Real.pi * s), hβ.coreLoop_exp i s⟩
  refine ⟨n, fun i => hb.coreLoop i, fun i => hb'.coreLoop (e i), ?_, ?_, he⟩
  · ext x
    simp only [hrange hb, mem_iUnion, mem_ofPred_eq]
  · ext x
    simp only [hrange hb', mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨j, s, hs⟩ => ⟨e.symm j, s, by simpa using hs⟩, fun ⟨i, s, hs⟩ => ⟨e i, s, hs⟩⟩

/-- The links framed by a given framed link are isotopic inside it.  If `L` is a framing of `K`
and of `K'`, there is a family of links inside `L`, one for each `t ∈ [0, 1]` and depending
continuously on `t`, each made of the same number of pairwise disjoint simple closed curves
`G i (t, ·)`, which is `K` for `t = 0` and `K'` for `t = 1`.  So the choice of the annuli and of
their centre lines in the definition does not matter: a framed link determines the link that it
frames up to isotopy inside its annuli. -/
theorem isotopic_of_isFramingOf [T2Space M] [IsManifold I ∞ M] {L : FramedLink I M}
    {K K' : Set M} (h : L.IsFramingOf K) (h' : L.IsFramingOf K') :
    ∃ (n : ℕ) (G : Fin n → C(unitInterval × Circle, M)),
      K = (⋃ i, range fun z => G i (0, z)) ∧ K' = (⋃ i, range fun z => G i (1, z)) ∧
      (∀ t, Function.Injective fun p : Fin n × Circle => G p.1 (t, p.2)) ∧
      ∀ i t z, G i (t, z) ∈ (L : Set M) := by
  obtain ⟨-, -, n, b, hb, hL, rfl⟩ := h
  obtain ⟨-, -, n', b', hb', hL', rfl⟩ := h'
  obtain ⟨G, hG0, hG1, hGinj, hGmem⟩ := hb.exists_isotopy_coreLoops hb' (hL.symm.trans hL')
  refine ⟨n, G, ?_, ?_, hGinj, fun i t z => ?_⟩
  · have h0 : ∀ i, (range fun z => G i (0, z)) = range (hb.coreLoop i) := fun i =>
      congrArg range (funext (hG0 i))
    ext x
    simp only [h0, hb.range_coreLoop, mem_iUnion, mem_ofPred_eq]
  · ext x
    simp only [hG1, hb'.range_coreLoop, mem_iUnion, mem_ofPred_eq]
  · rw [hL, bandSet_eq_iUnion]
    exact mem_iUnion.2 ⟨i, hGmem i t z⟩

/-- A framed subset is compact. -/
theorem isCompact_of_isFramingOf {L : FramedLink I M} {K : Set M} (h : L.IsFramingOf K) :
    IsCompact K := by
  obtain ⟨n, c, -, -, rfl⟩ := exists_simple_closed_curves_of_isFramingOf h
  exact isCompact_iUnion fun i => isCompact_range (c i).continuous

/-- In a Hausdorff smooth manifold the relation is the existence of the annuli alone, as in the
sources: a family of pairwise disjoint embedded annuli sweeping out `L`, whose centre lines make
up `K`. -/
theorem isFramingOf_iff [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) (K : Set M) :
    L.IsFramingOf K ↔ ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧
      (L : Set M) = bandSet b ∧ K = {x | ∃ i s, b i (s, 0) = x} :=
  ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩

/-- A framed subset is a union of pairwise disjoint embedded circles: the ambient space is
Hausdorff, so each of its simple closed curves is a topological embedding of the circle. -/
theorem exists_isEmbedding_of_isFramingOf {L : FramedLink I M} {K : Set M}
    (h : L.IsFramingOf K) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, M)), (∀ i, Topology.IsEmbedding (c i)) ∧
      Pairwise (Function.onFun Disjoint fun i => range (c i)) ∧ K = ⋃ i, range (c i) := by
  have := h.2.1
  obtain ⟨n, c, hc, hd, hK⟩ := exists_simple_closed_curves_of_isFramingOf h
  exact ⟨n, c, fun i => ((c i).continuous.isClosedEmbedding (hc i)).isEmbedding, hd, hK⟩

end Properties

section Ambient

/-- Nothing is framed in the line with two origins.  Its charts are smoothly compatible, but it
is not Hausdorff: no framed link of it is a framing of any subset, not even the empty link of
the empty set. -/
theorem not_isFramingOf_twoOriginLine
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) TwoOriginLine) (K : Set TwoOriginLine) :
    ¬ L.IsFramingOf K :=
  fun h => TwoOriginLine.not_t2Space h.2.1

/-- Nothing is framed in the line with the two charts `x` and `x ^ 3`.  It is Hausdorff, but its
charts are not smoothly compatible: no framed link of it is a framing of any subset, not even
the empty link of the empty set. -/
theorem not_isFramingOf_cubeLine (L : FramedLink 𝓘(ℝ, ℝ) CubeLine) (K : Set CubeLine) :
    ¬ L.IsFramingOf K :=
  fun h => CubeLine.not_isManifold h.1

end Ambient

section Thickened

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The blackboard framing.  Let `τ` be a family of pairwise disjoint annuli in a Hausdorff
smooth surface `F`.  These annuli, placed at height `0` in `F × ℝ`, make up a framed link, and it
is a framing of their core curves `t ↦ τ i (t, 0)` at height `0`. -/
theorem isFramingOf_flat [IsManifold I ∞ F] [T2Space F] {n : ℕ} {τ : Fin n → ℝ × ℝ → F}
    (hτ : IsBandFamily I τ) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = bandSet τ ×ˢ {0} ∧
      L.IsFramingOf ((⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ {0}) := by
  refine ⟨⟨_, n, fun i => tilt (τ i) 0, isBandFamily_tilt hτ 0, (bandSet_tilt_zero τ).symm⟩, rfl,
    inferInstance, inferInstance,
    n, fun i => tilt (τ i) 0, isBandFamily_tilt hτ 0, (bandSet_tilt_zero τ).symm, ?_⟩
  ext ⟨x, y⟩
  simp only [tilt, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, mem_prod, mem_iUnion,
    mem_range, mem_singleton_iff, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl, rfl⟩
  · rintro ⟨i, t, rfl, rfl⟩
    exact ⟨⟨i, t, rfl⟩, rfl⟩

/-- The vertical framing.  Let `τ` be a family of pairwise disjoint annuli in a Hausdorff smooth
surface `F`.  The vertical bands of heights `[-1, 1]` over the core curves `t ↦ τ i (t, 0)` make
up a framed link of `F × ℝ`, and it is a framing of these curves at height `0`.  So the curves
have at least the two framings of this test and of the previous one. -/
theorem isFramingOf_vertical [IsManifold I ∞ F] [T2Space F] {n : ℕ} {τ : Fin n → ℝ × ℝ → F}
    (hτ : IsBandFamily I τ) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = (⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ Icc (-1 : ℝ) 1 ∧
      L.IsFramingOf ((⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ {0}) := by
  refine ⟨⟨_, n, fun i => tilt (τ i) (Real.pi / 2), isBandFamily_tilt hτ _,
      (bandSet_tilt_pi_div_two τ).symm⟩, rfl, inferInstance, inferInstance,
    n, fun i => tilt (τ i) (Real.pi / 2), isBandFamily_tilt hτ _,
    (bandSet_tilt_pi_div_two τ).symm, ?_⟩
  ext ⟨x, y⟩
  simp only [tilt, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, mem_prod,
    mem_iUnion, mem_range, mem_singleton_iff, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl, rfl⟩
  · rintro ⟨i, t, rfl, rfl⟩
    exact ⟨⟨i, t, rfl⟩, rfl⟩

end Thickened

section Concrete

/-- Example, a vertical framing: the cylinder `S¹ × [-1, 1]` in `ℂ × ℝ` is a framed link, and
it is a framing of the unit circle at height `0`. -/
theorem isFramingOf_cylinder :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ |x.2| ≤ 1} ∧
      L.IsFramingOf {x | ‖x.1‖ = 1 ∧ x.2 = 0} := by
  refine ⟨⟨_, 1, fun _ => CircleBand.band, CircleBand.isBandFamily_band,
      CircleBand.bandSet_band.symm⟩, rfl, inferInstance, inferInstance,
    1, fun _ => CircleBand.band, CircleBand.isBandFamily_band, CircleBand.bandSet_band.symm, ?_⟩
  ext x
  simp only [mem_ofPred_eq, CircleBand.band_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x.1 ∈ range CircleBand.curve := by
      rw [CircleBand.range_curve]
      exact h1
    obtain ⟨t, ht⟩ := h3
    exact ⟨0, t, Prod.ext ht h2.symm⟩
  · rintro ⟨-, t, rfl⟩
    exact ⟨CircleBand.norm_curve t, rfl⟩

/-- Example, a blackboard framing: the flat annulus `1/2 ≤ ‖z‖ ≤ 3/2` at height `0` in `ℂ × ℝ`
is a framed link, and it is a framing of the unit circle at height `0`, the core of the
annulus.  So the unit circle at height `0` has the two framings of this test and of the previous
one. -/
theorem isFramingOf_flat_annulus :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {x | 1 / 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 / 2 ∧ x.2 = 0} ∧
      L.IsFramingOf {x | ‖x.1‖ = 1 ∧ x.2 = 0} := by
  obtain ⟨L, hL, hK⟩ := isFramingOf_flat CircleBand.isBandFamily_flat
  refine ⟨L, ?_, ?_⟩
  · rw [hL, CircleBand.bandSet_flat]
    ext x
    simp [and_assoc]
  · have hcore : ((⋃ _ : Fin 1, range fun t : ℝ => CircleBand.flat (t, 0)) ×ˢ ({0} : Set ℝ)) =
        {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ x.2 = 0} := by
      ext x
      simp only [CircleBand.flat_zero, iUnion_const, mem_prod, mem_singleton_iff, mem_ofPred_eq]
      rw [show (range fun t : ℝ => CircleBand.curve t) = range CircleBand.curve from rfl,
        CircleBand.range_curve]
      rfl
    rw [← hcore]
    exact hK

/-- A framed link frames more than one link: the flat annulus `1/2 ≤ ‖z‖ ≤ 3/2` at height `0` in
`ℂ × ℝ` is a framing of the unit circle at height `0` and also of the concentric circle of radius
`6 / 5`, which is the centre line of the same annulus when its width is parametrised otherwise.
The relation does not single out one central curve of an annulus given as a set. -/
theorem isFramingOf_flat_annulus_two_circles :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {x | 1 / 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 / 2 ∧ x.2 = 0} ∧
      L.IsFramingOf {x | ‖x.1‖ = 1 ∧ x.2 = 0} ∧ L.IsFramingOf {x | ‖x.1‖ = 6 / 5 ∧ x.2 = 0} := by
  obtain ⟨L, hL, hK⟩ := isFramingOf_flat_annulus
  obtain ⟨L', hL', hK'⟩ := isFramingOf_flat CircleBand.isBandFamily_flat_widthShift
  have hLL : L' = L := by
    apply FramedLink.ext
    rw [hL, hL', CircleBand.bandSet_flat_widthShift, CircleBand.bandSet_flat]
    ext x
    simp [and_assoc]
  refine ⟨L, hL, hK, ?_⟩
  rw [← hLL]
  have hcore : ((⋃ _ : Fin 1, range fun t : ℝ =>
      CircleBand.flat (t, CircleBand.widthShift (t, 0))) ×ˢ ({0} : Set ℝ)) =
      {x : ℂ × ℝ | ‖x.1‖ = 6 / 5 ∧ x.2 = 0} := by
    ext x
    simp only [iUnion_const, CircleBand.range_flat_widthShift_zero, mem_prod, mem_singleton_iff,
      mem_ofPred_eq]
  rw [← hcore]
  exact hK'

/-- Non-example: the cylinder `S¹ × [-1, 1]` is not a framing of its top circle `S¹ × {1}`: an
edge of a band is not its centre line.  Along a centre line the band covers a neighbourhood of
the curve inside the cylinder, which is impossible at the top, where the height is maximal. -/
theorem not_isFramingOf_cylinder_top (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ))
    (hL : (L : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) :
    ¬ L.IsFramingOf {x | ‖x.1‖ = 1 ∧ x.2 = 1} := by
  rintro ⟨-, -, n, b, ⟨h1, -, h3, -, -⟩, hLb, hK⟩
  have htop : ((1 : ℂ), (1 : ℝ)) ∈ ({x | ‖x.1‖ = 1 ∧ x.2 = 1} : Set (ℂ × ℝ)) := by simp
  rw [hK] at htop
  obtain ⟨i, s₀, hs₀⟩ := htop
  have hmem : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → ‖(b i q).1‖ = 1 ∧ |(b i q).2| ≤ 1 := by
    intro q hq
    have : b i q ∈ (L : Set (ℂ × ℝ)) := by
      rw [hLb]
      exact ⟨i, q.1, q.2, hq, rfl⟩
    rw [hL] at this
    exact this
  have hsm := h1 i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hsm
  have hdiff : DifferentiableAt ℝ (b i) (s₀, 0) :=
    (contMDiff_iff_contDiff.1 hsm).differentiable (by simp) _
  have hinj := h3 i s₀ 0 (by simp)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at hinj
  have hopen : {q : ℝ × ℝ | |q.2| < 1} ∈ nhds ((s₀, 0) : ℝ × ℝ) :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by simp)
  refine CircleBand.not_injective_fderiv_of_isLocalMax_height hdiff ?_ ?_ hinj
  · filter_upwards [hopen] with q hq
    exact (hmem q (le_of_lt hq)).1
  · filter_upwards [hopen] with q hq
    rw [hs₀]
    exact (abs_le.1 (hmem q (le_of_lt hq)).2).2

/-- Non-example: the cylinder `S¹ × [-1, 1]` is not a framing of the empty set. -/
theorem not_isFramingOf_cylinder_empty (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ))
    (hL : (L : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) : ¬ L.IsFramingOf ∅ := by
  intro h
  have h0 : ((1 : ℂ), (0 : ℝ)) ∈ (L : Set (ℂ × ℝ)) := by
    rw [hL]
    simp
  rw [(isFramingOf_empty_right_iff L).1 h] at h0
  exact h0

/-- Non-example: the empty link is not a framing of the unit circle. -/
theorem not_isFramingOf_empty_circle :
    ¬ (∅ : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)).IsFramingOf {x | ‖x.1‖ = 1 ∧ x.2 = 0} := by
  intro h
  have h0 : ((1 : ℂ), (0 : ℝ)) ∈ ({x | ‖x.1‖ = 1 ∧ x.2 = 0} : Set (ℂ × ℝ)) := by simp
  rw [(isFramingOf_empty_iff _).1 h] at h0
  exact h0

/-- Example with two components: the cylinders `S¹ × [-1, 1]` and `S¹ × [2, 4]` in `ℂ × ℝ`
together are a framed link, and it is a framing of the two unit circles at the heights `0` and
`3`. -/
theorem isFramingOf_two_cylinders :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ (|x.2| ≤ 1 ∨ |x.2 - 3| ≤ 1)} ∧
      L.IsFramingOf {x | ‖x.1‖ = 1 ∧ (x.2 = 0 ∨ x.2 = 3)} := by
  refine ⟨⟨_, 2, CircleBand.pair, CircleBand.isBandFamily_pair, CircleBand.bandSet_pair.symm⟩,
    rfl, inferInstance, inferInstance,
    2, CircleBand.pair, CircleBand.isBandFamily_pair, CircleBand.bandSet_pair.symm, ?_⟩
  ext x
  simp only [mem_ofPred_eq, CircleBand.pair_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x.1 ∈ range CircleBand.curve := by
      rw [CircleBand.range_curve]
      exact h1
    obtain ⟨t, ht⟩ := h3
    rcases h2 with h2 | h2
    · exact ⟨0, t, Prod.ext ht (by simp [h2])⟩
    · exact ⟨1, t, Prod.ext ht (by simp [h2])⟩
  · rintro ⟨i, t, rfl⟩
    refine ⟨CircleBand.norm_curve t, ?_⟩
    fin_cases i
    · left
      simp
    · right
      simp

/-- Non-example: the two cylinders `S¹ × [-1, 1]` and `S¹ × [2, 4]` together are not a framing
of the unit circle at height `0` alone: a framed link frames the cores of all its annuli. -/
theorem not_isFramingOf_two_cylinders_one_circle
    (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ))
    (hL : (L : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ (|x.2| ≤ 1 ∨ |x.2 - 3| ≤ 1)}) :
    ¬ L.IsFramingOf {x | ‖x.1‖ = 1 ∧ x.2 = 0} := by
  rintro ⟨-, -, n, b, hb, hLb, hK⟩
  have h3 : ((1 : ℂ), (3 : ℝ)) ∈ (L : Set (ℂ × ℝ)) := by
    rw [hL]
    simp
  rw [hLb] at h3
  obtain ⟨j, s, t, ht, hst⟩ := h3
  have hc : b j (s, 0) ∈ ({x | ‖x.1‖ = 1 ∧ x.2 = 0} : Set (ℂ × ℝ)) := by
    rw [hK]
    exact ⟨j, s, rfl⟩
  have hg : Continuous fun t' : ℝ => (b j (s, t')).2 :=
    continuous_snd.comp ((hb.continuous j).comp (by fun_prop))
  have hmid : (3 / 2 : ℝ) ∈ uIcc (b j (s, 0)).2 (b j (s, t)).2 := by
    rw [hc.2, hst, mem_uIcc]
    left
    norm_num
  obtain ⟨t', ht', hval⟩ := intermediate_value_uIcc hg.continuousOn hmid
  have ht'1 : |t'| ≤ 1 := by
    rw [abs_le] at ht ⊢
    rcases mem_uIcc.1 ht' with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmem : b j (s, t') ∈ (L : Set (ℂ × ℝ)) := by
    rw [hLb]
    exact ⟨j, s, t', ht'1, rfl⟩
  rw [hL] at hmem
  simp only [] at hval
  rcases hmem.2 with h | h
  · rw [hval, abs_le] at h
    norm_num at h
  · rw [hval, abs_le] at h
    norm_num at h

end Concrete

section Moebius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Each band of a family of annuli and Möbius bands is the image of the compact rectangle
`[0, 2π] × [-1, 1]`. -/
theorem band_eq_image_of_isTwistedBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) (j : Fin n) :
    band b j = b j '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-1 : ℝ) 1) := by
  apply subset_antisymm
  · rintro x ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
    obtain ⟨s', hs', u', hu', h⟩ := hb.exists_mem_Ico j s hu
    exact ⟨(s', u'), ⟨⟨hs'.1, hs'.2.le⟩, hu'⟩, h⟩
  · exact image_mono (prod_mono (subset_univ _) subset_rfl)

/-- **A Möbius band is not a framed link.**  If one band of a family of pairwise disjoint
annuli and Möbius bands is a Möbius band, then the union of the family is not the set of points
of any framed link: the bands of a framed link are annuli. -/
theorem coe_ne_bandSet_of_mobius {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) {i : Fin n}
    (hi : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) (L : FramedLink I M) :
    (L : Set M) ≠ bandSet b := by
  intro hL
  obtain ⟨n', b', hb', hLb'⟩ := L.exists_bands
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : ∀ j, Continuous (b j) := fun j => (hb.1 j).continuous
  have hR : IsCompact (Icc 0 (2 * Real.pi) ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hclosed : ∀ j, IsClosed (band b j) := fun j => by
    rw [band_eq_image_of_isTwistedBandFamily hb j]
    exact (hR.image (hcont j)).isClosed
  have hconn : ∀ j, IsConnected (band b j) := fun j =>
    (isConnected_univ.prod (isConnected_Icc (by norm_num))).image _ (hcont j).continuousOn
  have hdisj : Pairwise (Function.onFun Disjoint (band b)) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩ ⟨⟨s', u'⟩, ⟨-, hu'⟩, h⟩
    exact hjk (hb.eq_of_apply_eq hu' hu h).symm
  have hsets : bandSet b' = bandSet b := hLb'.symm.trans hL
  -- the Möbius band is one band of the framed link
  obtain ⟨j, hj⟩ := FinitePieces.exists_subset (fun k => (hb'.isCompact_band k).isClosed)
    hb'.pairwise_disjoint_band (hconn i)
    (by rw [← bandSet_eq_iUnion, hsets, bandSet_eq_iUnion]; exact subset_iUnion _ i)
  obtain ⟨k, hk⟩ := FinitePieces.exists_subset hclosed hdisj (hb'.isConnected_band j)
    (by rw [← bandSet_eq_iUnion, ← hsets, bandSet_eq_iUnion]; exact subset_iUnion _ j)
  have hki : k = i := by
    by_contra hne
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    exact Set.disjoint_left.mp (hdisj hne) (hk (hj hx)) hx
  subst hki
  have hKeq : band b k = range (hb'.annulus j) := by
    rw [hb'.range_annulus]
    exact subset_antisymm hj hk
  -- the two halves of the Möbius band
  have hmem : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      Real.pi * p.1 ∈ Icc 0 Real.pi := fun p hp =>
    ⟨mul_nonneg hpi.le hp.1.1, by nlinarith [hp.1.2]⟩
  have hinj := hb.2.2.2.1
  have hpair : ∀ {s u s' u' : ℝ}, s ∈ Ico 0 (2 * Real.pi) → u ∈ Icc (-1 : ℝ) 1 →
      s' ∈ Ico 0 (2 * Real.pi) → u' ∈ Icc (-1 : ℝ) 1 → b k (s, u) = b k (s', u') →
      s = s' ∧ u = u' := by
    intro s u s' u' hs hu hs' hu' h
    have h1 := @hinj (k, s, u) ⟨hs, hu⟩ (k, s', u') ⟨hs', hu'⟩ h
    exact ⟨congrArg (fun x : Fin n × ℝ × ℝ => x.2.1) h1,
      congrArg (fun x : Fin n × ℝ × ℝ => x.2.2) h1⟩
  have hneg : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → -u ∈ Icc (-1 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h2pi : ∀ u, b k (2 * Real.pi, u) = b k (0, -u) := fun u => by
    have := hi 0 u
    rwa [zero_add] at this
  refine Necklace.not_twisted (hb'.annulus j) (hb'.annulus_injective j)
    (fun p => b k (Real.pi * p.1, p.2)) (fun p => b k (Real.pi + Real.pi * p.1, p.2))
    ((hcont k).comp (by fun_prop)).continuousOn ((hcont k).comp (by fun_prop)).continuousOn
    ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hq h
    have hs := hmem _ hp
    have hs' := hmem _ hq
    obtain ⟨h1, h2⟩ := hpair ⟨hs.1, by linarith [hs.2]⟩ hp.2 ⟨hs'.1, by linarith [hs'.2]⟩ hq.2 h
    exact Prod.ext (mul_left_cancel₀ hpi.ne' h1) h2
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hq h
    have hs := hmem _ hp
    have hs' := hmem _ hq
    simp only at h hs hs'
    rcases eq_or_lt_of_le hp.1.2 with e | e <;> rcases eq_or_lt_of_le hq.1.2 with e' | e'
    · simp only at e e'
      subst e e'
      rw [mul_one, ← two_mul, h2pi, h2pi] at h
      obtain ⟨-, h2⟩ := hpair ⟨le_rfl, by positivity⟩ (hneg hp.2) ⟨le_rfl, by positivity⟩
        (hneg hq.2) h
      exact Prod.ext rfl (neg_injective h2)
    · simp only at e e'
      subst e
      rw [mul_one, ← two_mul, h2pi] at h
      obtain ⟨h1, -⟩ := hpair ⟨le_rfl, by positivity⟩ (hneg hp.2)
        ⟨by linarith [hs'.1], by nlinarith⟩ hq.2 h
      linarith [hs'.1]
    · simp only at e e'
      subst e'
      rw [mul_one, ← two_mul, h2pi] at h
      obtain ⟨h1, -⟩ := hpair ⟨by linarith [hs.1], by nlinarith⟩ hp.2
        ⟨le_rfl, by positivity⟩ (hneg hq.2) h
      linarith [hs.1]
    · simp only at e e'
      obtain ⟨h1, h2⟩ := hpair ⟨by linarith [hs.1], by nlinarith⟩ hp.2
        ⟨by linarith [hs'.1], by nlinarith⟩ hq.2 h
      exact Prod.ext (mul_left_cancel₀ hpi.ne' (add_left_cancel h1)) h2
  · intro t _
    simp
  · intro t _
    simp only [mul_one, mul_zero]
    rw [← two_mul, h2pi]
  · intro u hu t ht u' hu' t' ht' h
    simp only at h
    by_contra hcon
    push Not at hcon
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 hcon.2
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hcon.1)
    rcases eq_or_lt_of_le hu'.2 with e | e
    · subst e
      rw [mul_one, ← two_mul, h2pi] at h
      obtain ⟨h1, -⟩ := hpair ⟨by positivity, by nlinarith⟩ ht ⟨le_rfl, by positivity⟩
        (hneg ht') h
      have : 0 < Real.pi * u := by positivity
      linarith
    · obtain ⟨h1, -⟩ := hpair ⟨by positivity, by nlinarith⟩ ht
        ⟨by nlinarith [hu'.1], by nlinarith⟩ ht' h
      nlinarith [hu'.1]
  · rw [← hKeq, band_eq_image_of_isTwistedBandFamily hb k]
    ext x
    constructor
    · rintro (⟨⟨u, t⟩, hp, rfl⟩ | ⟨⟨u, t⟩, hp, rfl⟩)
      · exact ⟨(Real.pi * u, t), ⟨⟨mul_nonneg hpi.le hp.1.1, by nlinarith [hp.1.2]⟩, hp.2⟩, rfl⟩
      · exact ⟨(Real.pi + Real.pi * u, t),
          ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩, hp.2⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      rcases le_total s Real.pi with h | h
      · left
        refine ⟨(s / Real.pi, t), ⟨⟨div_nonneg hs.1 hpi.le, (div_le_one hpi).2 h⟩, ht⟩, ?_⟩
        simp only
        rw [mul_div_cancel₀ _ hpi.ne']
      · right
        refine ⟨((s - Real.pi) / Real.pi, t),
          ⟨⟨div_nonneg (by linarith) hpi.le, (div_le_one hpi).2 (by linarith [hs.2])⟩, ht⟩, ?_⟩
        simp only
        rw [mul_div_cancel₀ _ hpi.ne', add_sub_cancel]

/-- **A family of bands with a Möbius band is not a framing.**  A framed link which is a framing
of some link is never the union of a family of pairwise disjoint annuli and Möbius bands one of
which is a Möbius band.  So a curve whose neighbourhood in a surface is a Möbius band is not
framed by that neighbourhood. -/
theorem coe_ne_bandSet_of_isFramingOf_of_mobius {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) {i : Fin n}
    (hi : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) {L : FramedLink I M} {K : Set M}
    (_h : L.IsFramingOf K) : (L : Set M) ≠ bandSet b :=
  coe_ne_bandSet_of_mobius hb hi L

/-- **Framings among the unions of annuli and Möbius bands.**  In a Hausdorff smooth manifold a
framed link `L` is a framing of `K` exactly when `L` is the union of a family of pairwise
disjoint annuli and Möbius bands, in the sense of `Skein.IsTwistedBandFamily`, all of whose
bands close up after one turn, that is, are annuli, and `K` is the union of the cores of the
bands.  So a framing is a framed link with half-integer framings, each band around its core,
in which no Möbius band occurs. -/
theorem isFramingOf_iff_exists_isTwistedBandFamily (L : FramedLink I M) (K : Set M) :
    L.IsFramingOf K ↔ ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsTwistedBandFamily I b ∧
      (∀ i s u, b i (s + 2 * Real.pi, u) = b i (s, u)) ∧ (L : Set M) = bandSet b ∧
      K = {x | ∃ i s, b i (s, 0) = x} := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · rintro ⟨-, -, n, b, hb, hL, hK⟩
    obtain ⟨hb', hper⟩ := (isBandFamily_iff_isTwistedBandFamily b).1 hb
    refine ⟨n, fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2), hb', fun i s u => ?_, ?_, ?_⟩
    · show b i ((s + 2 * Real.pi) / (2 * Real.pi), u) = b i (s / (2 * Real.pi), u)
      rw [add_div, div_self hpi, hper]
    · rw [hL]
      ext x
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        refine ⟨i, 2 * Real.pi * s, t, ht, ?_⟩
        show b i (2 * Real.pi * s / (2 * Real.pi), t) = b i (s, t)
        rw [mul_div_cancel_left₀ _ hpi]
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, s / (2 * Real.pi), t, ht, rfl⟩
    · rw [hK]
      ext x
      constructor
      · rintro ⟨i, s, rfl⟩
        refine ⟨i, 2 * Real.pi * s, ?_⟩
        show b i (2 * Real.pi * s / (2 * Real.pi), 0) = b i (s, 0)
        rw [mul_div_cancel_left₀ _ hpi]
      · rintro ⟨i, s, rfl⟩
        exact ⟨i, s / (2 * Real.pi), rfl⟩
  · rintro ⟨n, b, hb, hper, hL, hK⟩
    have hfun : (fun i (x : ℝ × ℝ) => b i (2 * Real.pi * (x.1 / (2 * Real.pi)), x.2)) = b := by
      funext i x
      rw [mul_div_cancel₀ _ hpi]
    have hb0 : IsBandFamily I (fun i (x : ℝ × ℝ) => b i (2 * Real.pi * x.1, x.2)) := by
      refine (isBandFamily_iff_isTwistedBandFamily _).2 ⟨?_, fun i s u => ?_⟩
      · rw [hfun]
        exact hb
      · show b i (2 * Real.pi * (s + 1), u) = b i (2 * Real.pi * s, u)
        rw [mul_add, mul_one, hper]
    refine ⟨inferInstance, inferInstance, n, _, hb0, ?_, ?_⟩
    · rw [hL]
      ext x
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        refine ⟨i, s / (2 * Real.pi), t, ht, ?_⟩
        show b i (2 * Real.pi * (s / (2 * Real.pi)), t) = b i (s, t)
        rw [mul_div_cancel₀ _ hpi]
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, 2 * Real.pi * s, t, ht, rfl⟩
    · rw [hK]
      ext x
      constructor
      · rintro ⟨i, s, rfl⟩
        refine ⟨i, s / (2 * Real.pi), ?_⟩
        show b i (2 * Real.pi * (s / (2 * Real.pi)), 0) = b i (s, 0)
        rw [mul_div_cancel₀ _ hpi]
      · rintro ⟨i, s, rfl⟩
        exact ⟨i, 2 * Real.pi * s, rfl⟩

end Moebius

section HalfTwist

/-- Framings of the unit circle of `ℝ³` by twisted bands.  Let `θ` be a smooth angle which
grows by a whole number `m` of full turns along the circle.  The band around the unit circle of
the plane `z = 0` whose segment over the point `(cos s, sin s, 0)`, of length `1`, makes the
angle `θ s` with the plane, closes up after one turn; it is a framed link, and it is a framing
of the unit circle.  So the framings of the circle obtained from one another by full twists
are all framings of it. -/
theorem isFramingOf_twistBand {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {m : ℤ}
    (hm : ∀ s, θ (s + 2 * Real.pi) = θ s + m * (2 * Real.pi)) :
    ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧
        x = !₂[(1 + u / 2 * Real.cos (θ s)) * Real.cos s,
          (1 + u / 2 * Real.cos (θ s)) * Real.sin s, u / 2 * Real.sin (θ s)]} ∧
      L.IsFramingOf {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  change ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
    (L : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧ x = twistBand θ (s, u)} ∧
    L.IsFramingOf {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}
  have hper : ∀ s u, twistBand θ (s + 2 * Real.pi, u) = twistBand θ (s, u) := fun s u => by
    simp only [twistBand, hm, Real.cos_add_two_pi, Real.sin_add_two_pi,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun (_ : Fin 1) (x : ℝ × ℝ) => twistBand θ (2 * Real.pi * x.1, x.2)) := by
    refine (isBandFamily_iff_isTwistedBandFamily _).2 ⟨?_, fun _ s u => ?_⟩
    · have e : (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          twistBand θ (2 * Real.pi * (x.1 / (2 * Real.pi)), x.2)) = fun _ => twistBand θ := by
        funext _ x
        rw [mul_div_cancel₀ _ hpi]
      rw [e]
      refine ⟨fun _ => (contDiff_twistBand hθ).contMDiff, fun _ => Or.inl hper,
        fun _ s u hu => injective_mfderiv_twistBand hθ s hu, ?_,
        fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
      intro x hx y hy hxy
      exact Prod.ext (Subsingleton.elim _ _) (injOn_twistBand θ hx hy hxy)
    · show twistBand θ (2 * Real.pi * (s + 1), u) = twistBand θ (2 * Real.pi * s, u)
      rw [mul_add, mul_one, hper]
  have hset : bandSet (fun (_ : Fin 1) (x : ℝ × ℝ) => twistBand θ (2 * Real.pi * x.1, x.2)) =
      {x | ∃ s u : ℝ, |u| ≤ 1 ∧ x = twistBand θ (s, u)} := by
    ext x
    constructor
    · rintro ⟨-, s, u, hu, rfl⟩
      exact ⟨2 * Real.pi * s, u, hu, rfl⟩
    · rintro ⟨s, u, hu, rfl⟩
      exact ⟨0, s / (2 * Real.pi), u, hu, by simp only [mul_div_cancel₀ _ hpi]⟩
  refine ⟨⟨_, 1, _, hb, hset.symm⟩, rfl, inferInstance, inferInstance, 1, _, hb, hset.symm, ?_⟩
  have hcore : ∀ s : ℝ, twistBand θ (s, 0) = Knot.unknotCurve s := by
    intro s
    simp [twistBand, Knot.unknotCurve]
  change Knot.planeCircle = _
  rw [← Knot.range_unknotCurve]
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨0, s / (2 * Real.pi), by simp only [mul_div_cancel₀ _ hpi, hcore]⟩
  · rintro ⟨-, s, rfl⟩
    exact ⟨2 * Real.pi * s, (hcore _).symm⟩

/-- A Möbius band is not a framing.  The Möbius band around the unit circle of the plane
`z = 0` of `ℝ³`, whose segment over the point `(cos s, sin s, 0)` makes the angle `s / 2` with
the plane, is not the set of points of any framed link; in particular it is not a framing of
its core, the unit circle.  Such a band is the neighbourhood, in a surface, of a curve along
which the orientation of the surface is reversed. -/
theorem not_isFramingOf_mobius :
    ¬ ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧
        x = !₂[(1 + u / 2 * Real.cos (s / 2)) * Real.cos s,
          (1 + u / 2 * Real.cos (s / 2)) * Real.sin s, u / 2 * Real.sin (s / 2)]} ∧
      L.IsFramingOf {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  rintro ⟨L, hL, -⟩
  refine coe_ne_bandSet_of_mobius isTwistedBandFamily_mobius (i := 0) (fun s u => ?_) L ?_
  · have e : (s + 2 * Real.pi) / 2 = s / 2 + Real.pi := by ring
    have e1 : u / 2 * -Real.cos (s / 2) = -u / 2 * Real.cos (s / 2) := by ring
    have e2 : u / 2 * -Real.sin (s / 2) = -u / 2 * Real.sin (s / 2) := by ring
    simp only [e, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_pi, Real.sin_add_pi,
      e1, e2]
  · rw [hL]
    ext x
    constructor
    · rintro ⟨s, u, hu, rfl⟩
      exact ⟨0, s, u, hu, rfl⟩
    · rintro ⟨-, s, u, hu, rfl⟩
      exact ⟨s, u, hu, rfl⟩

/-- A half twist makes a Möbius band into a framing.  Adding a half twist to the Möbius band of
the previous test, in the direction of its own twist, gives the band around the unit circle
whose segment over the point `(cos s, sin s, 0)` makes the angle `s` with the plane of the
circle: it turns once around the circle.  This band is a framed link, and it is a framing of
the unit circle. -/
theorem isFramingOf_mobius_add_half_twist :
    ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧
        x = !₂[(1 + u / 2 * Real.cos s) * Real.cos s,
          (1 + u / 2 * Real.cos s) * Real.sin s, u / 2 * Real.sin s]} ∧
      L.IsFramingOf {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} :=
  isFramingOf_twistBand (θ := fun s => s) contDiff_id (m := 1) fun s => by
    push_cast
    ring

/-- Removing the half twist of the Möbius band, that is, adding a half twist in the other
direction, gives the flat annulus between the circles of radius `1 / 2` and `3 / 2`, another
framing of the unit circle. -/
theorem isFramingOf_mobius_sub_half_twist :
    ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧
        x = !₂[(1 + u / 2) * Real.cos s, (1 + u / 2) * Real.sin s, 0]} ∧
      L.IsFramingOf {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  obtain ⟨L, hL, hK⟩ := isFramingOf_twistBand (θ := fun _ => 0) contDiff_const (m := 0)
    fun s => by simp
  refine ⟨L, ?_, hK⟩
  rw [hL]
  simp

/-- **Half twists around the unit circle of `ℝ³`.**  The band around the unit circle of the
plane `z = 0` whose segment over the point `(cos s, sin s, 0)` makes the angle `k s / 2` with
the plane turns by `k` half turns along the circle.  For every integer `k` it is an embedded
annulus or Möbius band with the unit circle as its core: a band of the framed links with
half-integer framings.  It is a framed link, and then a framing of the circle, exactly when `k`
is even, that is, when it makes a whole number `k / 2` of full twists; for odd `k` it is a
Möbius band. -/
theorem isFramingOf_half_twists_iff (k : ℤ) :
    IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun (_ : Fin 1) (x : ℝ × ℝ) =>
        (!₂[(1 + x.2 / 2 * Real.cos (k * x.1 / 2)) * Real.cos x.1,
          (1 + x.2 / 2 * Real.cos (k * x.1 / 2)) * Real.sin x.1,
          x.2 / 2 * Real.sin (k * x.1 / 2)] : EuclideanSpace ℝ (Fin 3))) ∧
      ((∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (L : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧
          x = !₂[(1 + u / 2 * Real.cos (k * s / 2)) * Real.cos s,
            (1 + u / 2 * Real.cos (k * s / 2)) * Real.sin s, u / 2 * Real.sin (k * s / 2)]} ∧
        L.IsFramingOf {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}) ↔ Even k) := by
  change IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun _ : Fin 1 => twistBand fun s => (k : ℝ) * s / 2) ∧
    ((∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) =
        {x | ∃ s u : ℝ, |u| ≤ 1 ∧ x = twistBand (fun s => (k : ℝ) * s / 2) (s, u)} ∧
      L.IsFramingOf {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}) ↔ Even k)
  have hθ : ContDiff ℝ ∞ (fun s : ℝ => (k : ℝ) * s / 2) :=
    (contDiff_const.mul contDiff_id).div_const 2
  have e : ∀ s : ℝ, (k : ℝ) * (s + 2 * Real.pi) / 2 = k * s / 2 + (k : ℝ) * Real.pi := fun s => by
    ring
  have heven : Even k → ∀ s u : ℝ, twistBand (fun s => (k : ℝ) * s / 2) (s + 2 * Real.pi, u) =
      twistBand (fun s => (k : ℝ) * s / 2) (s, u) := by
    intro hk s u
    simp only [twistBand, e, Real.cos_add_two_pi, Real.sin_add_two_pi,
      Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, hk.neg_one_zpow, one_mul]
  have hodd : Odd k → ∀ s u : ℝ, twistBand (fun s => (k : ℝ) * s / 2) (s + 2 * Real.pi, u) =
      twistBand (fun s => (k : ℝ) * s / 2) (s, -u) := by
    intro hk s u
    have e1 : u / 2 * -Real.cos (k * s / 2) = -u / 2 * Real.cos (k * s / 2) := by ring
    have e2 : u / 2 * -Real.sin (k * s / 2) = -u / 2 * Real.sin (k * s / 2) := by ring
    simp only [twistBand, e, Real.cos_add_two_pi, Real.sin_add_two_pi,
      Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, hk.neg_one_zpow, neg_one_mul, e1, e2]
  have hb : IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun _ : Fin 1 => twistBand fun s => (k : ℝ) * s / 2) := by
    refine ⟨fun _ => (contDiff_twistBand hθ).contMDiff, fun _ => ?_,
      fun _ s u hu => injective_mfderiv_twistBand hθ s hu, ?_,
      fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
    · rcases Int.even_or_odd k with hk | hk
      · exact Or.inl (heven hk)
      · exact Or.inr (hodd hk)
    · intro x hx y hy hxy
      exact Prod.ext (Subsingleton.elim _ _) (injOn_twistBand _ hx hy hxy)
  refine ⟨hb, ?_, fun hk => ?_⟩
  swap
  · obtain ⟨m, rfl⟩ := hk
    obtain ⟨L, hL, hK⟩ := isFramingOf_twistBand hθ (m := m) fun s => by
      push_cast
      ring
    refine ⟨L, ?_, hK⟩
    rw [hL]
    rfl
  rintro ⟨L, hL, -⟩
  by_contra hk
  refine coe_ne_bandSet_of_mobius hb (i := 0) (hodd (Int.not_even_iff_odd.1 hk)) L ?_
  rw [hL]
  ext x
  constructor
  · rintro ⟨s, u, hu, rfl⟩
    exact ⟨0, s, u, hu, rfl⟩
  · rintro ⟨-, s, u, hu, rfl⟩
    exact ⟨s, u, hu, rfl⟩

end HalfTwist

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **Links in a surface have framings in an `I`-bundle over it.**  Let `M` be a three-manifold
which is a smooth `I`-bundle over a surface `F`, with projection `p` and zero section `s`; the
surface need not be orientable and the bundle may be twisted.  Every smooth multicurve `C` of
`F`, read in the zero section, has a framing: some framed link of `M` is a framing of `s '' C`.
A curve of `C` along which the orientation of `F` is reversed has a Möbius band as
neighbourhood in the zero section, and its framing is another band, an annulus. -/
theorem exists_isFramingOf_zeroSection (hE : Module.finrank ℝ E = 3) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {C : Set F}
    (hC : Surface.IsSmoothMulticurve C) : ∃ L : FramedLink I M, L.IsFramingOf (s '' C) :=
  Fibred.exists_framedLink_isFramingOf hE hps.isSectioned hC

end Bundle

section TwistedBundle

open Manifold.MoebiusStrip

/-- **The core of the Möbius strip in the twisted `I`-bundle.**  The open Möbius strip is not
orientable; its twisted thickening is orientable and is an `I`-bundle over the strip with a zero
section.  The core circle of the strip reverses the orientation of the strip.  Its
neighbourhood in the zero section, the part of the zero section over the closed band
`|y| ≤ 1 / 2` around the core, is a Möbius band and is not the set of points of any framed link
of the thickening.  Still the core circle in the zero section has a framing. -/
theorem exists_isFramingOf_moebius_core :
    ¬ Manifold.IsOrientableB 𝓘(ℝ, ℝ × ℝ) Manifold.MoebiusStrip ∧
      Manifold.IsOrientableB (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening ∧
      Manifold.IsIBundleWithZeroSection (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ)
        thickeningCore.proj Thickening.zero ∧
      (¬ ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening,
        (L : Set Thickening) =
          Thickening.zero '' {p : Manifold.MoebiusStrip | |p.1.2| ≤ 1 / 2}) ∧
      ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening,
        L.IsFramingOf (Thickening.zero '' range coreLoop) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun ⟨o⟩ => not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩,
    Thickening.isOrientable, fun b => ⟨thickeningCore.localTriv (thickeningCore.indexAt b),
      thickeningCore.mem_baseSet_at b, Thickening.contMDiffOn_localTriv _,
      Thickening.contMDiffOn_localTriv_symm _, fun y _ => ⟨rfl, Thickening.localTriv_zero _ y⟩⟩,
    ?_, ?_⟩
  · -- the Möbius band of the zero section is no framed link
    rintro ⟨L, hL⟩
    have hb : IsTwistedBandFamily (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
        (fun _ : Fin 1 => Thickening.band) := by
      refine ⟨fun _ => Thickening.contMDiff_band, fun _ => Or.inr Thickening.band_add_two_pi,
        fun _ s u _ => Thickening.injective_mfderiv_band (s, u), ?_,
        fun _ s u _ => Thickening.isInteriorPoint_zero _⟩
      rintro ⟨i, x⟩ hx ⟨j, y⟩ hy hxy
      exact Prod.ext (Subsingleton.elim i j) (Thickening.injOn_band hx.1 hy.1 hxy)
    refine coe_ne_bandSet_of_mobius hb (i := 0) Thickening.band_add_two_pi L ?_
    rw [hL, ← Thickening.band_image]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨0, y.1, y.2, hy, rfl⟩
    · rintro ⟨_, s, t, ht, rfl⟩
      exact ⟨(s, t), ht, rfl⟩
  · -- the core circle is a smooth simple closed curve in the interior, so it has a framing
    have hE : Module.finrank ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) = 3 := by simp
    have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ)) := by
      refine ContDiff.contMDiff ?_
      fun_prop
    obtain ⟨L, hL⟩ := exists_isFramingOf_of_curves (I := 𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) hE
      (c := fun (_ : Fin 1) (s : ℝ) => Thickening.band (2 * Real.pi * s, 0))
      (fun _ => Thickening.contMDiff_band.comp hι)
      (fun _ s => by
        show Thickening.band (2 * Real.pi * (s + 1), 0) = Thickening.band (2 * Real.pi * s, 0)
        rw [mul_add, mul_one, Thickening.band_add_two_pi, neg_zero])
      (fun _ s => by
        let Lι : ℝ →L[ℝ] ℝ × ℝ := (2 * Real.pi) • ContinuousLinearMap.inl ℝ ℝ ℝ
        have hLι : (fun s : ℝ => ((2 * Real.pi * s, 0) : ℝ × ℝ)) = Lι := by
          funext t
          simp [Lι]
        have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) Lι s := Lι.mdifferentiableAt
        have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening.band
            (Lι s) := (Thickening.contMDiff_band _).mdifferentiableAt (by simp)
        have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (Thickening.band ∘ Lι) s =
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening.band (Lι s)).comp
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) Lι s) := mfderiv_comp s h2 h1
        have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) Lι s = Lι := Lι.mfderiv_eq
        have h5 : (fun s : ℝ => Thickening.band (2 * Real.pi * s, 0)) = Thickening.band ∘ Lι := by
          funext t
          exact congrArg Thickening.band (congrFun hLι t)
        have hLinj : Function.Injective Lι := by
          intro t t' htt
          have h6 : (2 * Real.pi * t, (0 : ℝ)) = (2 * Real.pi * t', (0 : ℝ)) := by
            have := htt
            rw [← hLι] at this
            exact this
          exact mul_left_cancel₀ hpi (congrArg Prod.fst h6)
        rw [h5, h3, h4]
        exact (Thickening.injective_mfderiv_band _).comp hLinj)
      (fun i j s s' h => by
        refine ⟨Subsingleton.elim i j, ?_⟩
        have h1 : coreLoop (2 * Real.pi * s) = coreLoop (2 * Real.pi * s') :=
          congrArg thickeningCore.proj h
        obtain ⟨k, hk⟩ := exists_int_of_coreLoop_eq h1
        refine ⟨-k, ?_⟩
        have h2 : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
        have h3 := mul_left_cancel₀ hpi h2
        push_cast
        linarith)
      (fun _ s => Thickening.isInteriorPoint_zero _)
    refine ⟨L, ?_⟩
    have hrange : (⋃ _ : Fin 1, range fun s : ℝ => Thickening.band (2 * Real.pi * s, 0)) =
        Thickening.zero '' range coreLoop := by
      ext x
      simp only [mem_iUnion, mem_range, mem_image, exists_const]
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨coreLoop (2 * Real.pi * s), ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s / (2 * Real.pi), by rw [mul_div_cancel₀ _ hpi]; rfl⟩
    rw [← hrange]
    exact hL

/-- **The framing of a curve which reverses the orientation of the surface.**  In the twisted
thickening of the open Möbius strip let `halfTwistBand k` be the band around the core circle of
the zero section which turns by `k` half turns, relative to the zero section, while the core is
run through once.  Without twists it is the neighbourhood of the core in the zero section, the
part of the zero section over the closed band `|y| ≤ 1 / 3` of the strip: the blackboard band
of the core.  For every `k` the band is an embedded annulus or Möbius band around the core, a
band of the framed links with half-integer framings.  It is a framed link, and then a framing
of the core circle, exactly when `k` is odd: the neighbourhood in the surface is a Möbius band
and no framing, and one half twist, in either direction, makes a framing of it. -/
theorem isFramingOf_halfTwistBand_iff :
    {x | ∃ s u : ℝ, |u| ≤ 1 ∧ x = halfTwistBand 0 (s, u)} =
        Thickening.zero '' {p : Manifold.MoebiusStrip | |p.1.2| ≤ 1 / 3} ∧
      ∀ k : ℤ, IsTwistedBandFamily (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
          (fun (_ : Fin 1) (x : ℝ × ℝ) => halfTwistBand k (x.1 / (2 * Real.pi), x.2)) ∧
        ((∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening,
          (L : Set Thickening) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧ x = halfTwistBand k (s, u)} ∧
          L.IsFramingOf (Thickening.zero '' range coreLoop)) ↔ Odd k) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hzero : ∀ s u : ℝ, halfTwistBand 0 (s, u) = Thickening.zero (proj (s, bandProfile u)) := by
    intro s u
    rw [halfTwistBand_zero]
    show Thickening.zero (proj (2 * Real.pi * s / (2 * Real.pi), 2 * bandProfile u / 2)) = _
    rw [mul_div_cancel_left₀ _ hpi, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  have hband : ∀ k : ℤ, IsTwistedBandFamily (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
      (fun (_ : Fin 1) (x : ℝ × ℝ) => halfTwistBand k (x.1 / (2 * Real.pi), x.2)) := by
    intro k
    rcases Int.even_or_odd k with hk | hk
    · exact isTwistedBandFamily_halfTwistBand hk
    · exact ((isBandFamily_iff_isTwistedBandFamily _).1 (isBandFamily_halfTwistBand hk)).1
  refine ⟨?_, fun k => ⟨hband k, ?_, exists_isFramingOf_halfTwistBand⟩⟩
  · ext x
    constructor
    · rintro ⟨s, u, hu, rfl⟩
      refine ⟨proj (s, bandProfile u), ?_, (hzero s u).symm⟩
      show |(proj (s, bandProfile u)).1.2| ≤ 1 / 3
      have h : (0 : ℝ) < 2 + u ^ 2 := by positivity
      rw [abs_proj_snd]
      show |bandProfile u| ≤ 1 / 3
      rw [bandProfile, abs_div, abs_of_pos h, div_le_iff₀ h]
      nlinarith [sq_abs u, abs_nonneg u]
    · rintro ⟨p, hp, rfl⟩
      have hp' : |p.1.2| ≤ 1 / 3 := hp
      have h1 : bandProfile (-1) = -(1 / 3) := by norm_num [bandProfile]
      have h2 : bandProfile 1 = 1 / 3 := by norm_num [bandProfile]
      have hmem : p.1.2 ∈ Icc (bandProfile (-1)) (bandProfile 1) := by
        rw [h1, h2]
        exact abs_le.1 hp'
      obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        contDiff_bandProfile.continuous.continuousOn hmem
      refine ⟨p.1.1, u, abs_le.2 hu, ?_⟩
      rw [hzero, hfu]
      exact congrArg Thickening.zero (proj_val p).symm
  · rintro ⟨L, hL, -⟩
    by_contra hk
    have hk' : Even k := Int.not_odd_iff_even.1 hk
    refine coe_ne_bandSet_of_mobius (hband k) (i := 0) (fun s u => ?_) L ?_
    · show halfTwistBand k ((s + 2 * Real.pi) / (2 * Real.pi), u) =
        halfTwistBand k (s / (2 * Real.pi), -u)
      rw [add_div, div_self hpi, halfTwistBand_add_one_of_even hk']
    · rw [hL]
      ext x
      constructor
      · rintro ⟨s, u, hu, rfl⟩
        refine ⟨0, 2 * Real.pi * s, u, hu, ?_⟩
        show halfTwistBand k (2 * Real.pi * s / (2 * Real.pi), u) = halfTwistBand k (s, u)
        rw [mul_div_cancel_left₀ _ hpi]
      · rintro ⟨-, s, u, hu, rfl⟩
        exact ⟨s / (2 * Real.pi), u, hu, rfl⟩

end TwistedBundle

end Skein.FramingSanity

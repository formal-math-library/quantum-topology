/-
Tests for relative framed links and the relative Kauffman bracket skein module.
-/
import Canon.Skein.Relative
import Canon.Skein.Framing
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.FurtherTheory.ReversedColumn
import Canon.Lemmas.FurtherTheory.SkeinFinger.Triple
import Canon.Lemmas.FurtherTheory.TwoHandle.Epimorphism
import Canon.Lemmas.FurtherTheory.TwoHandle.FullHandle
import Canon.Lemmas.FurtherTheory.TwoHandle.Gluing
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.FurtherNotions.TransverseEnds.DentQuotient
import Canon.Lemmas.FurtherNotions.TransverseEnds.Directions
import Canon.Lemmas.FurtherNotions.TransverseEnds.FramingRelation
import Canon.Lemmas.FurtherNotions.TransverseEnds.Reparam
import Canon.Lemmas.Skein.AnnulusMeridian
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.HalfSpaceBands
import Canon.Lemmas.Skein.Kink.Mirror
import Canon.Lemmas.Skein.Kink.SkewLine
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.PillarParity
import Canon.Lemmas.Skein.PillarRing
import Canon.Lemmas.Skein.PillarSlide
import Canon.Lemmas.Skein.RelKauffman.ArcCrossing
import Canon.Lemmas.Skein.Relative.Ambient.Isotopy
import Canon.Lemmas.Skein.Relative.Dent
import Canon.Lemmas.Skein.Relative.DentNhd
import Canon.Lemmas.Skein.Relative.EitherWayModule
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.Skein.Relative.TransverseExamples
import Canon.Lemmas.Skein.Relative.TransverseMap
import Canon.Lemmas.Skein.Relative.UnionRest
import Canon.Lemmas.Skein.Relative.WithoutFramedPoints
import Canon.Lemmas.Skein.RelativeClosed
import Canon.Lemmas.Skein.RelativeColumn
import Canon.Lemmas.Skein.RelatorFunctional
import Canon.Lemmas.Skein.SideBubble
import Canon.Lemmas.Skein.SkeinTripleLinking
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.SqrtSignOpens
import Canon.Lemmas.Skein.StalledSlabBand
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Topology.SqrtLoop
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Canon.Lemmas.Skein.HalfTwistedBand
import Canon.Lemmas.Skein.MoebiusBand

/-!
# Tests for relative framed links and the relative skein module

## Relative framed links

* A link meets the boundary exactly in the framed points, which are twice as many as its arcs
  (`Skein.IsRelLink.inter_regionBoundary`, `Skein.IsRelLinkParam.card_eq`); without framed points it
  is a framed link of the interior (`Skein.isRelLink_fin_zero_iff`).
* Closed bands are annuli: a Möbius band is no relative framed link and belongs to no skein triple
  (`Supplements.not_isRelLink_moebiusBand`, `Supplements.ne_moebiusBand_of_isRelSkeinTriple`).
* The directions of the framed points do not matter (`Skein.isRelLink_redirect_iff`).  Every link
  respects some choice of directions (`Skein.isRelLink_iff_exists_isDirectedRelLink`), and between
  two framed points exactly one of the two choices (`Skein.IsRelLink.isDirectedRelLink_iff_not`).
* In the thickened half-plane the flat half annulus and a half-twisted band join the same two
  intervals and respect different directions; a band which is tangent to the boundary is no link
  (`Skein.isRelLink_halfAnnulus`, `Skein.isRelLink_parityBand`, `Skein.not_isRelLink_tangentBand`).
  In a manifold with boundary, transversality says that the tangent spaces of the band and of the
  boundary span the tangent space of the manifold (`Skein.isTransverseToBoundary_univ_iff`).

## Isotopy

* In a manifold with boundary, isotopy is ambient isotopy fixing the boundary
  (`Skein.relIsotopic_iff_ambient`).
* The framed points which a link joins and the empty link are invariants
  (`Skein.RelIsotopic.joined_iff`, `Skein.RelIsotopic.eq_empty_iff`); flat bands across a slab of
  `ℝ³` are isotopic (`Skein.relIsotopic_band`), the crossing of two arcs and its `0`-smoothing are
  not.

## Skein triples and the relative skein module

* The two skein relations hold, the classes of links span, and maps to other modules are given by
  their values on links (`Skein.RelSkeinModule.existsUnique_lift`).  A full twist of the framing
  multiplies the class by `-A³` (`Skein.RelSkeinModule.mk_of_isRelFramingTwist`).  Without framed
  points the module is the Kauffman bracket skein module of the interior.
* An interval may be turned round: the module stays the same, with the same classes
  (`Skein.RelSkeinModule.exists_linearEquiv_redirect`), and the flat half annulus is not zero either
  way (`Skein.RelSkeinModule.mk_halfAnnulus_ne_zero`).
* On two framed points the module is the direct sum of the parts of the two parities of bands
  (`Skein.RelSkeinModule.exists_parity`); it is not spanned by the flat bands, nor by any one class.
* The kink in `ℝ³` and the crossing of two arcs in a column are skein triples; the two smoothings
  cannot be exchanged, and a finger is no crossing strand.
* A Hopf link is not the union of one of its components with a trivial framed knot
  (`Skein.not_isRelTrivialUnion_annulusWithRing`).

## Attaching a 2-handle

* The handle over a disc of a surface and a pillar in a pierced slab; the region with the handle is
  glued from both, and handles are attached only in dimension three.
* The inclusion of the region induces an epimorphism
  (`Skein.IsTwoHandleAttachment.exists_surjective_map`).  A band and a ring slide over the pillar,
  the band not to itself and not past a hole which the handle leaves open.  The slides are the
  relations which the handle adds
  (`Skein.IsTwoHandleAttachment.exists_linearEquiv_disc_prod`).
-/

namespace Skein

open scoped Manifold ContDiff TensorProduct Topology
open Set

section General

/-- A family of no rectangles sweeps out the empty set. -/
theorem arcSet_fin_zero {W : Type*} (a : Fin 0 → ℝ × ℝ → W) : arcSet a = ∅ := by
  ext x
  simp only [arcSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨j, -⟩
  exact j.elim0

/-- A point of a rectangle, with its coordinates in range, lies in the set swept out. -/
theorem mem_arcSet {W : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → W) (j : Fin m) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : a j (s, t) ∈ arcSet a :=
  ⟨j, s, t, hs.1, hs.2, abs_le.2 ht, rfl⟩

/-- The set swept out by one rectangle is the image of `[0, 1] × [-1, 1]`. -/
theorem arcSet_fin_one {W : Type*} (a : ℝ × ℝ → W) :
    arcSet (fun _ : Fin 1 => a) = a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨-, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨(s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact mem_arcSet _ 0 hs ht

/-- The set swept out by the images of a family of rectangles under a map is the image of the set
swept out. -/
theorem arcSet_comp {W X : Type*} (g : W → X) {m : ℕ} (a : Fin m → ℝ × ℝ → W) :
    arcSet (fun j p => g (a j p)) = g '' arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨_, ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The boundary of a manifold, regarded as a region of itself, is its boundary: for `N` the
whole manifold the notions of this file are those of the source. -/
theorem regionBoundary_univ : regionBoundary I (univ : Set W) = I.boundary W := by
  simp [regionBoundary]

/-- In a manifold without boundary, the boundary of a region is its topological frontier. -/
theorem regionBoundary_of_boundaryless [BoundarylessManifold I W] (N : Set W) :
    regionBoundary I N = frontier N := by
  simp [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- No point of the interior of a region that is an interior point of the manifold lies on the
boundary of the region. -/
theorem notMem_regionBoundary {N : Set W} {x : W} (hx : x ∈ interior N)
    (hx' : I.IsInteriorPoint x) : x ∉ regionBoundary I N := by
  rintro (h | h)
  · exact h.2 hx
  · exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx' h.2

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- The centres of the framed points are pairwise distinct. -/
theorem IsFramedPoints.centre_injective (h : IsFramedPoints I N ξ) :
    Function.Injective fun i => ξ i 0 := fun i j hij =>
  (h.2.2.1 i j 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩ hij).1

/-- Each framed point is an embedded arc. -/
theorem IsFramedPoints.injOn (h : IsFramedPoints I N ξ) (i : Fin k) :
    InjOn (ξ i) (Icc (-1 : ℝ) 1) :=
  fun t ht t' ht' e => (h.2.2.1 i i t ht t' ht' e).2

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- A sign maps the interval `[-1, 1]` to itself. -/
theorem sign_mul_mem {ε t : ℝ} (hε : |ε| = 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ε * t ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)

/-- The directions of the framed points may be changed: intervals some of which are run through
backwards are framed points again. -/
theorem IsFramedPoints.redirect (h : IsFramedPoints I N ξ) {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1) :
    IsFramedPoints I N fun i t => ξ i (δ i * t) := by
  have hne : ∀ i, δ i ≠ 0 := fun i h0 => by simpa [h0] using hδ i
  have hmaps : ∀ i, MapsTo (fun t : ℝ => δ i * t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun i t ht => sign_mul_mem (hδ i) ht
  have hmul : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => δ i * t := fun i =>
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨fun i => (h.1 i).comp (hmul i).contMDiffOn (hmaps i), fun i t ht h0 => ?_,
    fun i j t ht t' ht' e => ?_, fun i t ht => h.2.2.2 i _ (hmaps i ht)⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
    have hcomp := mfderivWithin_comp t ((h.1 i).mdifferentiableOn (by simp) _ (hmaps i ht))
      ((hmul i).mdifferentiableAt (by simp)).mdifferentiableWithinAt (hmaps i) hu
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => δ i * t) (Icc (-1) 1) t
        (δ i • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).const_mul (δ i)).hasFDerivWithinAt.hasMFDerivWithinAt
    have key : ∀ D : ℝ →L[ℝ] E, D.comp (δ i • ContinuousLinearMap.id ℝ ℝ) = 0 → D = 0 :=
      fun D hD => ContinuousLinearMap.ext_ring <| by
        have h1 := congrArg (fun T : ℝ →L[ℝ] E => T 1) hD
        simpa [hne i] using h1
    exact h.2.1 i _ (hmaps i ht) (key _ ((hd.mfderivWithin hu ▸ hcomp).symm.trans h0))
  · obtain ⟨rfl, h1⟩ := h.2.2.1 i j _ (hmaps i ht) _ (hmaps j ht') e
    exact ⟨rfl, mul_left_cancel₀ (hne i) h1⟩

end General

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {L L' K : Set W}

/-- The bands of a relative framed link, spelt out: closed annuli in the interior of the region and
rectangles, embedded and pairwise disjoint, each rectangle meeting the boundary exactly in its two
ends, transversally; each end runs through one of the framed points in *either* direction, and
every framed point is an end. -/
theorem isRelBandSystem_iff :
    IsRelBandSystem I N ξ b a ↔
    (IsBandFamily I b ∧ (∀ i s t, |t| ≤ 1 → b i (s, t) ∈ interior N) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
    (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) p)) ∧
    (∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a j p = a j' p' → j = j' ∧ p = p') ∧
    (∀ i j s t, |t| ≤ 1 → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b i (s, t) ≠ a j p) ∧
    (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a j p ∈ N ∧ (a j p ∈ regionBoundary I N ↔ p.1 = 0 ∨ p.1 = 1)) ∧
    (∀ j, ∃ i i', ∃ ε ε' : ℝ, |ε| = 1 ∧ |ε'| = 1 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (ε * t) ∧ a j (1, t) = ξ i' (ε' * t)) ∧
    ∀ i, ∃ j, a j (0, 0) = ξ i 0 ∨ a j (1, 0) = ξ i 0) ∧ IsTransverseToBoundary I N a := by
  classical
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun j => ?_, fun i => by simpa using h9 i⟩
    obtain ⟨i, i', h⟩ := h8 j
    refine ⟨i, i', -δ i, δ i', by rw [abs_neg, hδ], hδ i', fun t ht => ?_⟩
    simpa [mul_neg, neg_mul] using h t ht
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    choose I₀ I₁ ε ε' hε hε' hends using h8
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have p0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, h0⟩
    have p1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨zero_le_one, le_rfl⟩, h0⟩
    have e0 : ∀ j, a j (0, 0) = ξ (I₀ j) 0 := fun j => by simpa using (hends j 0 h0).1
    have e1 : ∀ j, a j (1, 0) = ξ (I₁ j) 0 := fun j => by simpa using (hends j 0 h0).2
    have u0 : ∀ j j', I₀ j = I₀ j' → j = j' := fun j j' e =>
      (h5 j j' _ p0 _ p0 (by rw [e0, e0, e])).1
    have u1 : ∀ j j', I₁ j = I₁ j' → j = j' := fun j j' e =>
      (h5 j j' _ p1 _ p1 (by rw [e1, e1, e])).1
    have u01 : ∀ j j', I₀ j ≠ I₁ j' := fun j j' e => by
      simpa using (h5 j j' _ p0 _ p1 (by rw [e0, e1, e])).2
    -- the sign of the interval in which an end lies
    let δ : Fin k → ℝ := fun i =>
      if h : ∃ j, I₀ j = i then -ε h.choose else if h : ∃ j, I₁ j = i then ε' h.choose else 1
    have hδ0 : ∀ j, δ (I₀ j) = -ε j := fun j => by
      have h : ∃ j', I₀ j' = I₀ j := ⟨j, rfl⟩
      simp only [δ, dif_pos h, u0 _ _ h.choose_spec]
    have hδ1 : ∀ j, δ (I₁ j) = ε' j := fun j => by
      have h : ∃ j', I₁ j' = I₁ j := ⟨j, rfl⟩
      have h' : ¬ ∃ j', I₀ j' = I₁ j := fun ⟨j', e⟩ => u01 _ _ e
      simp only [δ, dif_neg h', dif_pos h, u1 _ _ h.choose_spec]
    refine ⟨δ, fun i => ?_, h1, h2, h3, h4, h5, h6, h7, fun j => ⟨I₀ j, I₁ j, fun t ht => ?_⟩,
      fun i => by simpa using h9 i⟩
    · simp only [δ]
      split_ifs
      exacts [by rw [abs_neg, hε], hε' _, abs_one]
    · beta_reduce
      rw [hδ0, hδ1, neg_mul_neg]
      exact hends j t ht

/-- With no framed points a relative framed link has no rectangles. -/
theorem IsRelLinkParam.eq_zero_of_fin_zero {ξ : Fin 0 → ℝ → W} (h : IsRelLinkParam I N ξ b a) :
    m = 0 := by
  by_contra hm
  obtain ⟨i, -⟩ := h.2.2.2.2.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩
  exact i.elim0

/-- With no framed points, the bands of a relative framed link are a family of closed bands, in the
sense of `Skein.IsBandFamily`, in the interior of the region. -/
theorem isRelLinkParam_fin_zero_iff {ξ : Fin 0 → ℝ → W} {a : Fin 0 → ℝ × ℝ → W} :
    IsRelLinkParam I N ξ b a ↔ IsBandFamily I b ∧ ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ interior N :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩⟩

/-- With no framed points, the relative framed links in a region are the unions of families of
closed bands in its interior. -/
theorem isRelLink_fin_zero_iff_exists {ξ : Fin 0 → ℝ → W} :
    IsRelLink I N ξ L ↔ ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → W),
      (IsBandFamily I b ∧ ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ interior N) ∧ L = bandSet b := by
  constructor
  · rintro ⟨n, m, b, a, h, rfl⟩
    obtain rfl : m = 0 := by
      obtain ⟨⟨δ, -, h⟩, -⟩ := h
      exact h.eq_zero_of_fin_zero
    exact ⟨n, b, isRelLinkParam_fin_zero_iff.1 (isRelBandSystem_fin_zero_iff.1 h), by
      rw [arcSet_fin_zero, union_empty]⟩
  · rintro ⟨n, b, h, rfl⟩
    exact ⟨n, 0, b, fun j => j.elim0,
      isRelBandSystem_fin_zero_iff.2 (isRelLinkParam_fin_zero_iff.2 h), by
        rw [arcSet_fin_zero, union_empty]⟩

/-- With no framed points and the whole manifold as region, the relative framed links are the
framed links of `Skein.FramedLink`. -/
theorem isRelLink_fin_zero_iff {ξ : Fin 0 → ℝ → W} :
    IsRelLink I univ ξ L ↔ ∃ L' : FramedLink I W, (L' : Set W) = L := by
  rw [isRelLink_fin_zero_iff_exists]
  constructor
  · rintro ⟨n, b, h, rfl⟩
    exact ⟨⟨bandSet b, n, b, h.1, rfl⟩, rfl⟩
  · rintro ⟨L', rfl⟩
    obtain ⟨n, b, hb, hL⟩ := L'.exists_bands
    exact ⟨n, b, ⟨hb, fun i s t _ => by simp⟩, hL⟩

/-- With no framed points and the whole manifold as region, a relative framed link frames a
system of curves exactly when the corresponding framed link does, in the sense of
`Skein.FramedLink.IsFramingOf`. -/
theorem isRelFramingOf_fin_zero_iff {ξ : Fin 0 → ℝ → W} (L : FramedLink I W) (K : Set W) :
    IsRelFramingOf I univ ξ (L : Set W) K ↔ L.IsFramingOf K := by
  constructor
  · rintro ⟨-, n, m, b, a, h, hL, rfl⟩
    obtain rfl := h.eq_zero_of_fin_zero
    refine ⟨inferInstance, inferInstance, n, b, h.1, ?_, ?_⟩
    · rw [hL, arcSet_fin_zero, union_empty]
    · ext x
      simp only [mem_ofPred_eq, or_iff_left_iff_imp]
      rintro ⟨j, -⟩
      exact j.elim0
  · rintro ⟨-, -, n, b, hb, hL, rfl⟩
    have hp : IsRelLinkParam I univ ξ b (fun j : Fin 0 => j.elim0) :=
      isRelLinkParam_fin_zero_iff.2 ⟨hb, fun i s t _ => by simp⟩
    have hL' : (L : Set W) = bandSet b ∪ arcSet fun j : Fin 0 => j.elim0 := by
      rw [arcSet_fin_zero, union_empty]
      exact hL
    refine ⟨⟨n, 0, b, _, hp.isRelBandSystem fun j => j.elim0, hL'⟩, n, 0, b, _, hp, hL', ?_⟩
    ext x
    simp only [mem_ofPred_eq, IsEmpty.exists_iff, or_false]

/-- The relative framed links which respect the directions of the framed points are those which
are framings of some system of curves. -/
theorem isDirectedRelLink_iff_exists_isRelFramingOf :
    IsDirectedRelLink I N ξ L ↔ ∃ K, IsRelFramingOf I N ξ L K := by
  constructor
  · rintro ⟨h, n, m, b, a, hp, hL⟩
    exact ⟨_, h, n, m, b, a, hp, hL, rfl⟩
  · rintro ⟨K, h, n, m, b, a, hp, hL, -⟩
    exact ⟨h, n, m, b, a, hp, hL⟩

/-- The system of curves framed by a relative framed link lies inside the link. -/
theorem IsRelFramingOf.subset (h : IsRelFramingOf I N ξ L K) : K ⊆ L := by
  obtain ⟨-, n, m, b, a, -, rfl, rfl⟩ := h
  rintro x (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
  · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
  · exact Or.inr ⟨j, s, 0, hs0, hs1, by simp, rfl⟩

/-- As in the source, the system of curves framed by a relative framed link meets the boundary
exactly in the centres of the framed points: its circles avoid the boundary, and its arcs meet it
in their two ends. -/
theorem IsRelFramingOf.inter_regionBoundary (h : IsRelFramingOf I N ξ L K) :
    K ∩ regionBoundary I N = range fun i => ξ i 0 := by
  obtain ⟨-, n, m, b, a, hp, rfl, rfl⟩ := h
  obtain ⟨hb, hbN, -, -, -, -, haN, hends, hall⟩ := hp
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  ext x
  constructor
  · rintro ⟨⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, hx⟩
    · exact absurd hx (notMem_regionBoundary (hbN i s 0 (by simp)) (hb.2.2.2.2 i s 0 (by simp)))
    · obtain ⟨i, i', he⟩ := hends j
      rcases (haN j (s, 0) ⟨⟨hs0, hs1⟩, h0⟩).2.1 hx with hs | hs <;> simp only at hs <;> subst hs
      · exact ⟨i, by simpa using (he 0 h0).1.symm⟩
      · exact ⟨i', (he 0 h0).2.symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj | hj⟩ := hall i
    · exact ⟨Or.inr ⟨j, 0, le_rfl, zero_le_one, hj⟩, show ξ i 0 ∈ regionBoundary I N from
        hj ▸ (haN j (0, 0) ⟨⟨le_rfl, zero_le_one⟩, h0⟩).2.2 (Or.inl rfl)⟩
    · exact ⟨Or.inr ⟨j, 1, zero_le_one, le_rfl, hj⟩, show ξ i 0 ∈ regionBoundary I N from
        hj ▸ (haN j (1, 0) ⟨⟨zero_le_one, le_rfl⟩, h0⟩).2.2 (Or.inr rfl)⟩

/-- The bands of a relative framed link do not meet: if the link is connected, it has one band, so
the system of curves that it frames is connected too. -/
theorem IsRelFramingOf.isPreconnected (h : IsRelFramingOf I N ξ L K) (hL : IsPreconnected L) :
    IsPreconnected K := by
  obtain ⟨-, n, m, b, a, hp, rfl, rfl⟩ := h
  obtain ⟨hb, -, hsm, -, hinj, hba, -⟩ := hp
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let P : Fin n ⊕ Fin m → Set W :=
    Sum.elim (band b) fun j => a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  let c : Fin n ⊕ Fin m → Set W :=
    Sum.elim (fun i => range fun s => b i (s, 0)) fun j => (fun s => a j (s, 0)) '' Icc (0 : ℝ) 1
  have hcP : ∀ p, c p ⊆ P p := by
    rintro (i | j)
    · rintro _ ⟨s, rfl⟩
      exact ⟨(s, 0), ⟨mem_univ _, h0⟩, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(s, 0), ⟨hs, h0⟩, rfl⟩
  have hc : ∀ p, IsPreconnected (c p) := by
    rintro (i | j)
    · exact isPreconnected_range ((hb.continuous i).comp (by fun_prop))
    · exact isPreconnected_Icc.image _ ((hsm j).continuousOn.comp (by fun_prop)
        fun s hs => ⟨hs, h0⟩)
  have hcl : ∀ p, IsClosed (P p) := by
    rintro (i | j)
    · exact (hb.isCompact_band i).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hsm j).continuousOn).isClosed
  have hd : Pairwise (Function.onFun Disjoint P) := by
    have hba' : ∀ i j, Disjoint (P (.inl i)) (P (.inr j)) := fun i j => disjoint_left.2 <| by
      rintro _ ⟨⟨s, t⟩, ht, rfl⟩ ⟨p, hp, he⟩
      exact hba i j s t (abs_le.2 ht.2) p hp he.symm
    rintro (i | j) (i' | j') hne
    · exact hb.pairwise_disjoint_band fun h => hne (congrArg _ h)
    · exact hba' i j'
    · exact (hba' i' j).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
      exact hne (congrArg _ (hinj j j' p hp p' hp' he.symm).1)
  have hL' : bandSet b ∪ arcSet a = ⋃ p, P p := by
    rw [bandSet_eq_iUnion]
    ext x
    simp only [mem_union, mem_iUnion, Sum.exists]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨j, ⟨s, t⟩, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
      exact ⟨j, s, t, hs0, hs1, abs_le.2 ht, rfl⟩
  have hK : {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x} = ⋃ p, c p := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Sum.exists]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, s, hs0, hs1, rfl⟩
      exact ⟨j, s, ⟨hs0, hs1⟩, rfl⟩
    · rintro ⟨j, s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨j, s, hs0, hs1, rfl⟩
  rw [hK]
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨p, hxp⟩ := mem_iUnion.1 hx
  obtain ⟨q, hyq⟩ := mem_iUnion.1 hy
  have hxL : x ∈ ⋃ p, P p := mem_iUnion.2 ⟨p, hcP p hxp⟩
  have hyL : y ∈ ⋃ p, P p := mem_iUnion.2 ⟨q, hcP q hyq⟩
  have hyp : y ∈ P p := FinitePieces.subset_of_inter_nonempty hcl hd (hL' ▸ hL) subset_rfl
    ⟨x, hxL, hcP p hxp⟩ hyL
  obtain rfl : p = q := by
    by_contra hne
    exact (disjoint_left.1 (hd hne)) hyp (hcP q hyq)
  exact ⟨c p, subset_iUnion c p, hxp, hyq, hc p⟩

/-- A closed component: in `ℝ³` the flat annulus `1 ≤ r ≤ 2` frames the circle of radius `3/2`. -/
theorem isRelFramingOf_annulus (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelFramingOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ standardAnnulus
      (range fun s => tiltedBand 0 (s, 0)) := by
  have hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun _ : Fin 1 => tiltedBand 0 :=
    SkeinModule.isBandFamily_comp_tiltedBand (o := Manifold.Orientation.euclidean 3)
      isOrientedBall_id 0
  have h := (isRelFramingOf_fin_zero_iff (ξ := ξ)
    (⟨standardAnnulus, 1, _, hb, (bandSet_tiltedBand_zero).symm⟩ : FramedLink _ _)
    (range fun s => tiltedBand 0 (s, 0))).2
  exact h ⟨inferInstance, inferInstance, 1, _, hb, bandSet_tiltedBand_zero.symm, by ext x; simp⟩

/-- A relative framed link lies in its region. -/
theorem IsRelLink.subset (h : IsRelLink I N ξ L) : L ⊆ N := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  obtain ⟨⟨-, hbN, -, -, -, -, haN, -⟩, -⟩ := isRelBandSystem_iff.1 hp
  rintro x (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
  · exact interior_subset (hbN i s t ht)
  · exact (haN j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1

/-- Every end point of a rectangle is in a framed point and every point of a framed point is on an
end of a rectangle. -/
theorem IsRelLinkParam.iUnion_eq (hξ : IsFramedPoints I N ξ) (h : IsRelLinkParam I N ξ b a) :
    (bandSet b ∪ arcSet a) ∩ regionBoundary I N = ⋃ i, ξ i '' Icc (-1 : ℝ) 1 := by
  obtain ⟨hb, hbN, -, -, -, -, haN, hends, hall⟩ := h
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩, hx⟩
    · exact absurd hx (notMem_regionBoundary (hbN i s t ht) (hb.2.2.2.2 i s t ht))
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      obtain ⟨i, i', hii'⟩ := hends j
      rcases ((haN j (s, t) ⟨⟨hs0, hs1⟩, ht'⟩).2).1 hx with h0 | h1
      · obtain rfl : s = 0 := h0
        exact ⟨i, -t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, ((hii' t ht').1).symm⟩
      · obtain rfl : s = 1 := h1
        exact ⟨i', t, ht', ((hii' t ht').2).symm⟩
  · rintro ⟨i, t, ht, rfl⟩
    refine ⟨Or.inr ?_, hξ.2.2.2 i t ht⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨j, hj | hj⟩ := hall i
    · obtain ⟨i₁, i₂, hi⟩ := hends j
      have e : i₁ = i := by
        have := (hi 0 h0).1
        rw [neg_zero, hj] at this
        exact ((hξ.2.2.1 i i₁ 0 h0 0 h0 this).1).symm
      subst e
      have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := (hi (-t) ht').1
      rw [neg_neg] at this
      rw [← this]
      exact mem_arcSet a j ⟨le_rfl, zero_le_one⟩ ht'
    · obtain ⟨i₁, i₂, hi⟩ := hends j
      have e : i₂ = i := by
        have := (hi 0 h0).2
        rw [hj] at this
        exact ((hξ.2.2.1 i i₂ 0 h0 0 h0 this).1).symm
      subst e
      rw [← (hi t ht).2]
      exact mem_arcSet a j ⟨zero_le_one, le_rfl⟩ ht

/-- A relative framed link meets the boundary of its region exactly in the framed points: the
property `L ∩ ∂M = ∂L = {xᵢ}` of the source. -/
theorem IsRelLink.inter_regionBoundary (hξ : IsFramedPoints I N ξ) (h : IsRelLink I N ξ L) :
    L ∩ regionBoundary I N = ⋃ i, ξ i '' Icc (-1 : ℝ) 1 := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, rfl⟩ := h
  rw [hp.iUnion_eq (hξ.redirect hδ)]
  refine iUnion_congr fun i => ?_
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, sign_mul_mem (hδ i) ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨δ i * t, sign_mul_mem (hδ i) ht, ?_⟩
    beta_reduce
    rw [← mul_assoc, ← abs_mul_abs_self, hδ, one_mul, one_mul]

/-- With no framed points the empty set is a relative framed link, the empty link. -/
theorem isRelLink_empty (N : Set W) (ξ : Fin 0 → ℝ → W) : IsRelLink I N ξ ∅ := by
  refine isRelLink_fin_zero_iff_exists.2 ⟨0, fun i => i.elim0, ⟨⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩, ?_⟩
  ext x
  simp [bandSet]

/-- As soon as there is a framed point, the empty set is not a relative framed link: every framed
point is an end of the link. -/
theorem not_isRelLink_empty (N : Set W) (ξ : Fin (k + 1) → ℝ → W) : ¬ IsRelLink I N ξ ∅ := by
  rintro ⟨n, m, b, a, ⟨⟨_, _, hp⟩, _⟩, hL⟩
  obtain ⟨j, -⟩ := hp.2.2.2.2.2.2.2.2 0
  have : a j (0, 0) ∈ (∅ : Set W) := by
    rw [hL]
    exact Or.inr (mem_arcSet a j ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩)
  exact this

/-- There are twice as many framed points as rectangles: each rectangle has two ends, each end is
a framed point, and each framed point is an end of exactly one rectangle. -/
theorem IsRelLinkParam.card_eq (hξ : IsFramedPoints I N ξ) (h : IsRelLinkParam I N ξ b a) :
    k = 2 * m := by
  obtain ⟨-, -, -, -, hinj, -, -, hends, hall⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have p0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have p1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, h0⟩
  choose f₀ f₁ hf using hends
  have e0 : ∀ j, a j (0, 0) = ξ (f₀ j) 0 := fun j => by simpa using (hf j 0 h0).1
  have e1 : ∀ j, a j (1, 0) = ξ (f₁ j) 0 := fun j => (hf j 0 h0).2
  have hbij : Function.Bijective (Sum.elim f₀ f₁) := by
    constructor
    · rintro (j | j) (j' | j') hjj'
      · simp only [Sum.elim_inl] at hjj'
        rw [(hinj j j' _ p0 _ p0 (by rw [e0, e0, hjj'])).1]
      · simp only [Sum.elim_inl, Sum.elim_inr] at hjj'
        simpa using congrArg Prod.fst (hinj j j' _ p0 _ p1 (by rw [e0, e1, hjj'])).2
      · simp only [Sum.elim_inl, Sum.elim_inr] at hjj'
        simpa using congrArg Prod.fst (hinj j j' _ p1 _ p0 (by rw [e0, e1, hjj'])).2
      · simp only [Sum.elim_inr] at hjj'
        rw [(hinj j j' _ p1 _ p1 (by rw [e1, e1, hjj'])).1]
    · intro i
      obtain ⟨j, hj | hj⟩ := hall i
      · exact ⟨Sum.inl j, (hξ.2.2.1 _ _ 0 h0 0 h0 ((e0 j).symm.trans hj)).1⟩
      · exact ⟨Sum.inr j, (hξ.2.2.1 _ _ 0 h0 0 h0 ((e1 j).symm.trans hj)).1⟩
  have := Fintype.card_of_bijective hbij
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- The first of two sets joined by an isotopy of bands is a relative framed link. -/
theorem RelBandIsotopic.isRelLink_left (h : RelBandIsotopic I N ξ L L') : IsRelLink I N ξ L := by
  obtain ⟨n, m, b, a, -, -, hp, hL, -⟩ := h
  exact ⟨n, m, b 0, a 0, hp 0 ⟨le_rfl, zero_le_one⟩, hL⟩

/-- A relative framed link is joined to itself by an isotopy of bands, the constant family. -/
theorem IsRelLink.relBandIsotopic (h : IsRelLink I N ξ L) : RelBandIsotopic I N ξ L L := by
  obtain ⟨n, m, b, a, hp, hL⟩ := h
  obtain ⟨δ, -, h⟩ := hp.1
  refine ⟨n, m, fun _ => b, fun _ => a, fun i => ?_, fun j => ?_, fun _ _ => hp, hL, hL⟩
  · exact (h.1.1 i).comp contDiff_snd.contMDiff
  · exact (h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2

/-- Being joined by an isotopy of bands is symmetric: run the family backwards. -/
theorem RelBandIsotopic.symm (h : RelBandIsotopic I N ξ L L') : RelBandIsotopic I N ξ L' L := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  have hrev : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (1 - q.1, q.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨n, m, fun u => b (1 - u), fun u => a (1 - u), fun i => ?_, fun j => ?_, fun u hu => ?_,
    ?_, ?_⟩
  · exact (hb i).comp hrev.contMDiff
  · exact (ha j).comp hrev.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  · exact hp (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · simpa using hL'
  · simpa using hL

/-- The second of two sets joined by an isotopy of bands is a relative framed link. -/
theorem RelBandIsotopic.isRelLink_right (h : RelBandIsotopic I N ξ L L') : IsRelLink I N ξ L' :=
  h.symm.isRelLink_left

/-- An isotopy of bands joins the empty link only to itself. -/
theorem RelBandIsotopic.eq_empty (h : RelBandIsotopic I N ξ ∅ L) : L = ∅ := by
  obtain ⟨n, m, b, a, -, -, -, hL, hL'⟩ := h
  have hn : n = 0 := by
    by_contra hn
    have hmem : b 0 ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ (∅ : Set W) := by
      rw [hL]
      exact Or.inl ⟨_, 0, 0, by simp, rfl⟩
    exact hmem
  have hm : m = 0 := by
    by_contra hm
    have hmem : a 0 ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0) ∈ (∅ : Set W) := by
      rw [hL]
      exact Or.inr (mem_arcSet _ _ ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩)
    exact hmem
  subst hn hm
  rw [hL', arcSet_fin_zero, union_empty]
  ext x
  simp [bandSet]

/-- A point of a rectangle of a relative framed link that is the centre of a framed point is the
centre of one of the two ends of the rectangle. -/
theorem IsRelLinkParam.eq_end_of_eq_centre (hξ : IsFramedPoints I N ξ)
    (h : IsRelLinkParam I N ξ b a) {j : Fin m} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) {i : Fin k} (he : a j p = ξ i 0) :
    p = (0, 0) ∨ p = (1, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨i₁, i₂, hends⟩ := h.2.2.2.2.2.2.2.1 j
  have hmem : a j p ∈ regionBoundary I N := he ▸ hξ.2.2.2 i 0 h0
  obtain ⟨s, t⟩ := p
  rcases (h.2.2.2.2.2.2.1 j _ hp).2.1 hmem with h1 | h1
  · left
    simp only at h1
    subst h1
    rw [(hends t hp.2).1] at he
    have := (hξ.2.2.1 _ _ (-t) ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩ 0 h0 he).2
    rw [neg_eq_zero.1 this]
  · right
    simp only at h1
    subst h1
    rw [(hends t hp.2).2] at he
    rw [(hξ.2.2.1 _ _ t hp.2 0 h0 he).2]

/-- An isotopy does not change which framed points are joined.  If the centres of two framed
points lie in a connected subset of a relative framed link `L`, then they lie in a connected
subset of every relative framed link isotopic to `L`: the ends of the rectangles cannot move
from one framed point to another during an isotopy. -/
theorem RelBandIsotopic.exists_isPreconnected (hξ : IsFramedPoints I N ξ)
    (h : RelBandIsotopic I N ξ L L') {i i' : Fin k} {C : Set W} (hC : IsPreconnected C)
    (hCL : C ⊆ L) (hi : ξ i 0 ∈ C) (hi' : ξ i' 0 ∈ C) :
    ∃ C' ⊆ L', IsPreconnected C' ∧ ξ i 0 ∈ C' ∧ ξ i' 0 ∈ C' := by
  obtain ⟨n, m, b, a, -, ha, hpar, hL, hL'⟩ := h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨δ, hδ, hp0⟩, -⟩ := hpar 0 z0
  obtain ⟨⟨_, _, hp1⟩, _⟩ := hpar 1 z1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  -- the rectangles of `L` are closed sets
  have hAcl : ∀ j, IsClosed (a 0 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := fun j =>
    (hcomp.image_of_continuousOn (hp0.2.2.1 j).continuousOn).isClosed
  have harc : ∀ x ∈ arcSet (a 0), ∃ j, x ∈ a 0 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
  have hbcl : IsClosed (bandSet (b 0)) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hp0.1.isCompact_band i).isClosed
  -- the centre of the framed point `i` lies on a rectangle
  have hiL := hCL hi
  rw [hL] at hiL
  rcases hiL with ⟨i₁, s, t, ht, he⟩ | hia
  · exact absurd (he ▸ hξ.2.2.2 i 0 h0)
      (notMem_regionBoundary (hp0.2.1 i₁ s t ht) (hp0.1.2.2.2.2 i₁ s t ht))
  obtain ⟨j, hj⟩ := harc _ hia
  -- `C` lies in this rectangle: the rest of the link is a closed set disjoint from it
  set R : Set W := bandSet (b 0) ∪
    ⋃ j' ∈ {j' | j' ≠ j}, a 0 j' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) with hR
  have hRcl : IsClosed R := hbcl.union ((Set.toFinite _).isClosed_biUnion fun j' _ => hAcl j')
  have hdisj : Disjoint (a 0 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) R := by
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ (⟨i₁, s, t, ht, he⟩ | hx)
    · exact hp0.2.2.2.2.2.1 i₁ j s t ht p hp he
    · obtain ⟨j', hne, p', hp', he⟩ := mem_iUnion₂.1 hx
      exact hne (hp0.2.2.2.2.1 j' j p' hp' p hp he).1
  have hCsub : C ⊆ a 0 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ R := by
    intro x hx
    have hxL := hCL hx
    rw [hL] at hxL
    rcases hxL with hb | ha
    · exact Or.inr (Or.inl hb)
    · obtain ⟨j', hj'⟩ := harc _ ha
      by_cases hjj : j' = j
      · exact Or.inl (hjj ▸ hj')
      · exact Or.inr (Or.inr (mem_biUnion (show j' ∈ {j' | j' ≠ j} from hjj) hj'))
  have hCA : C ⊆ a 0 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro x hx
    rcases hCsub hx with h | h
    · exact h
    · obtain ⟨y, -, hyA, hyR⟩ := (isPreconnected_closed_iff.1 hC) _ _ (hAcl j) hRcl hCsub
        ⟨_, hi, hj⟩ ⟨x, hx, h⟩
      exact (Set.disjoint_left.1 hdisj hyA hyR).elim
  -- both centres are ends of the rectangle
  have hend : ∀ l, ξ l 0 ∈ C → ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ a 0 j (e, 0) = ξ l 0 := fun l hl => by
    obtain ⟨p, hp, hpe⟩ := hCA hl
    rcases hp0.eq_end_of_eq_centre (hξ.redirect hδ) hp (i := l) (by simpa using hpe) with rfl | rfl
    exacts [⟨0, Or.inl rfl, hpe⟩, ⟨1, Or.inr rfl, hpe⟩]
  -- the ends do not move: they stay in the finite set of the centres of the framed points
  have hconst : ∀ e : ℝ, e = 0 ∨ e = 1 → a 1 j (e, 0) = a 0 j (e, 0) := by
    intro e he
    have hemem : e ∈ Icc (0 : ℝ) 1 := by
      rcases he with rfl | rfl
      exacts [z0, z1]
    have hcont : ContinuousOn (fun u : ℝ => a u j (e, 0)) (Icc 0 1) := by
      have h1 : Continuous fun u : ℝ => (u, (e, (0 : ℝ))) := by fun_prop
      exact (ha j).continuousOn.comp h1.continuousOn fun u _ => ⟨mem_univ _, hemem, h0⟩
    have hmaps : MapsTo (fun u : ℝ => a u j (e, 0)) (Icc 0 1) (range fun i => ξ i 0) := by
      intro u hu
      obtain ⟨⟨_, _, h⟩, _⟩ := hpar u hu
      obtain ⟨i₁, i₂, hends⟩ := h.2.2.2.2.2.2.2.1 j
      rcases he with rfl | rfl
      · exact ⟨i₁, by simpa using ((hends 0 h0).1).symm⟩
      · exact ⟨i₂, by simpa using ((hends 0 h0).2).symm⟩
    exact isPreconnected_Icc.constant_of_mapsTo (finite_range _).isDiscrete hcont hmaps z1 z0
  have hmem : ∀ l, ξ l 0 ∈ C → ξ l 0 ∈ a 1 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun l hl => by
    obtain ⟨e, he, hl⟩ := hend l hl
    refine ⟨(e, 0), ⟨?_, h0⟩, (hconst e he).trans hl⟩
    rcases he with rfl | rfl
    exacts [z0, z1]
  refine ⟨a 1 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), ?_,
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image _
      (hp1.2.2.1 j).continuousOn, hmem i hi, hmem i' hi'⟩
  rw [hL']
  rintro x ⟨q, hq, rfl⟩
  exact Or.inr (mem_arcSet _ j hq.1 hq.2)

/-- Isotopy of relative framed links is an equivalence relation. -/
theorem relIsotopic_equivalence (N : Set W) (ξ : Fin k → ℝ → W) :
    Equivalence (RelIsotopic I N ξ) :=
  Relation.EqvGen.is_equivalence _

/-- Relative framed links joined by an isotopy of bands are isotopic. -/
theorem RelBandIsotopic.relIsotopic {L L' : RelLink I N ξ} (h : RelBandIsotopic I N ξ L.1 L'.1) :
    RelIsotopic I N ξ L L' :=
  Relation.EqvGen.rel _ _ h

/-- A quantity of relative framed links that does not change along an isotopy of bands is the
same for isotopic links. -/
theorem RelIsotopic.eq_of_forall_relBandIsotopic {α : Sort*} (f : RelLink I N ξ → α)
    (hf : ∀ L L' : RelLink I N ξ, RelBandIsotopic I N ξ L.1 L'.1 → f L = f L')
    {L L' : RelLink I N ξ} (h : RelIsotopic I N ξ L L') : f L = f L' := by
  induction h with
  | rel _ _ h => exact hf _ _ h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two relative framed links have the same isotopy class exactly if they are isotopic. -/
theorem RelLinkClass.mk_eq_mk_iff {L L' : RelLink I N ξ} :
    (Quot.mk _ L : RelLinkClass I N ξ) = Quot.mk _ L' ↔ RelIsotopic I N ξ L L' :=
  ⟨fun h => (relIsotopic_equivalence N ξ).eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Only the empty link is isotopic to the empty link. -/
theorem RelIsotopic.eq_empty_iff {L L' : RelLink I N ξ} (h : RelIsotopic I N ξ L L') :
    L.1 = ∅ ↔ L'.1 = ∅ := by
  refine iff_of_eq (RelIsotopic.eq_of_forall_relBandIsotopic (fun L => L.1 = ∅)
    (fun L₁ L₂ h12 => propext ⟨fun h0 => ?_, fun h0 => ?_⟩) h)
  · rw [h0] at h12
    exact h12.eq_empty
  · have h21 := h12.symm
    rw [h0] at h21
    exact h21.eq_empty

/-- An isotopy does not change which framed points are joined: for isotopic relative framed
links, the centres of two framed points lie in a connected subset of the one if and only if they
lie in a connected subset of the other. -/
theorem RelIsotopic.joined_iff (hξ : IsFramedPoints I N ξ) {L L' : RelLink I N ξ}
    (h : RelIsotopic I N ξ L L') (i i' : Fin k) :
    (∃ C ⊆ L.1, IsPreconnected C ∧ ξ i 0 ∈ C ∧ ξ i' 0 ∈ C) ↔
      ∃ C ⊆ L'.1, IsPreconnected C ∧ ξ i 0 ∈ C ∧ ξ i' 0 ∈ C :=
  iff_of_eq (RelIsotopic.eq_of_forall_relBandIsotopic
    (fun L : RelLink I N ξ => ∃ C ⊆ L.1, IsPreconnected C ∧ ξ i 0 ∈ C ∧ ξ i' 0 ∈ C)
    (fun _ _ h12 => propext
      ⟨fun ⟨_, hCL, hC, hi, hi'⟩ => h12.exists_isPreconnected hξ hC hCL hi hi',
        fun ⟨_, hCL, hC, hi, hi'⟩ => h12.symm.exists_isPreconnected hξ hC hCL hi hi'⟩) h)

/-- A diffeomorphism that carries the region to itself and fixes every point of its boundary
carries the bands of a relative framed link to such bands. -/
theorem IsRelLinkParam.comp_of_leftInverse {F G : W → W} (h : IsRelLinkParam I N ξ b a)
    (hF : ContMDiff I I ∞ F) (hG : ContMDiff I I ∞ G) (hGF : ∀ x, G (F x) = x) (hN : F '' N = N)
    (hfix : ∀ x ∈ regionBoundary I N, F x = x) :
    IsRelLinkParam I N ξ (fun i p => F (b i p)) fun j p => F (a j p) := by
  have hinj : Function.Injective F := Function.LeftInverse.injective hGF
  refine h.comp_left hF hinj.injOn (fun x _ => injective_mfderiv_of_leftInverse
    (hF.mdifferentiable (by simp) x) (hG.mdifferentiable (by simp) _) hGF)
    (fun x hx hx' => ⟨?_, fun hc => hx' ?_⟩) (fun x hx hx' => ?_) fun i t _ _ hx' => hfix _ hx'
  · exact hN ▸ mem_image_of_mem F (h.subset hx)
  · exact hinj (hfix _ hc) ▸ hc
  · exact (hfix x hx').symm ▸ ⟨h.subset hx, hx'⟩

/-- A motion of the ambient manifold that fixes the boundary of the region carries a relative framed
link through an isotopy.  Let `F u`, for real `u`, be maps of `W` to itself that depend smoothly on
`u` and on the point, with `F 0` the identity.  Suppose that for `0 ≤ u ≤ 1` the map `F u` has a
smooth left inverse `G u`, carries the region `N` onto itself and fixes every point of the boundary
of `N`.  Then every relative framed link `L` in `N` is isotopic to its image under `F 1`. -/
theorem IsRelLink.relBandIsotopic_image (hL : IsRelLink I N ξ L) (F G : ℝ → W → W)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × W => F p.1 p.2)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, ContMDiff I I ∞ (G u))
    (hGF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, G u (F u x) = x) (h0 : ∀ x, F 0 x = x)
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, F u '' N = N)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ regionBoundary I N, F u x = x) :
    RelBandIsotopic I N ξ L (F 1 '' L) := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, rfl⟩ := hL
  have hFu : ∀ u : ℝ, ContMDiff I I ∞ (F u) := fun u =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGx : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ regionBoundary I N, G u x = x := fun u hu x hx => by
    conv_lhs => rw [← hfix u hu x hx, hGF u hu]
  refine ⟨n, m, fun u i p => F u (b i p), fun u j p => F u (a j p), fun i => ?_, fun j => ?_,
    fun u hu => ⟨⟨δ, hδ, hp.comp_of_leftInverse (hFu u) (hG u hu) (hGF u hu) (hN u hu)
      (hfix u hu)⟩, ht.comp_left hp.2.2.1 (hFu u) (hG u hu) (hGF u hu) fun _ _ _ _ =>
        .of_forall fun x hx => (hGx u hu x hx).symm ▸ hx⟩, ?_, ?_⟩
  · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, b i q.2)) :=
      contDiff_fst.contMDiff.prodMk ((hp.1.1 i).comp contDiff_snd.contMDiff)
    exact hF.comp h2
  · have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, a j q.2)) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((hp.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    exact hF.comp_contMDiffOn h2
  · simp only [h0]
  · rw [image_union, bandSet_comp, arcSet_comp]

/-- An ambient isotopy that fixes the boundary of the region carries a relative framed link
through an isotopy.  The ambient isotopy is a diffeomorphism `Φ` of `ℝ × W` that preserves the
first coordinate, the time, and is the identity at time `0`; its maps at the times in `[0, 1]`
carry the region `N` onto itself and fix every point of the boundary of `N`.  Then every relative
framed link in `N` is isotopic to its image under the time-`1` map. -/
theorem IsRelLink.relBandIsotopic_of_ambient (hL : IsRelLink I N ξ L)
    (Φ : (ℝ × W) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × W))
    (h1 : ∀ p, (Φ p).1 = p.1) (h0 : ∀ x, Φ (0, x) = (0, x))
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, (fun x => (Φ (u, x)).2) '' N = N)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ regionBoundary I N, Φ (u, x) = (u, x)) :
    RelBandIsotopic I N ξ L ((fun x => (Φ (1, x)).2) '' L) := by
  refine hL.relBandIsotopic_image (fun u x => (Φ (u, x)).2) (fun u y => (Φ.symm (u, y)).2)
    (contMDiff_snd.comp Φ.contMDiff)
    (fun u _ => contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)))
    (fun u _ x => ?_) (fun x => by rw [h0]) hN fun u hu x hx => by rw [hfix u hu x hx]
  have : (u, (Φ (u, x)).2) = Φ (u, x) := Prod.ext (h1 (u, x)).symm rfl
  rw [this, Φ.symm_apply_apply]

/-- **Isotopy is ambient isotopy fixing the boundary.**  In a 3-manifold with boundary, two relative
framed links are isotopic exactly when one is carried to the other by the end of a smooth family of
diffeomorphisms which starts at the identity and fixes every point of the boundary. -/
theorem relIsotopic_iff_ambient {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W] [T2Space W] [IsManifold (𝓡∂ 3) ∞ W] {k : ℕ}
    {ξ : Fin k → ℝ → W} {L L' : RelLink (𝓡∂ 3) (univ : Set W) ξ} :
    RelIsotopic (𝓡∂ 3) univ ξ L L' ↔ ∃ Φ : ℝ → W ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun z : ℝ × W => Φ z.1 z.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 3).boundary W, Φ u x = x) ∧ Φ 1 '' L.1 = L'.1 :=
  relIsotopic_iff_exists_ambient

/-- A manifold without boundary, regarded as a region of itself, carries no framed points: framed
points lie on the boundary. -/
theorem IsFramedPoints.eq_zero_of_boundaryless [BoundarylessManifold I W]
    (h : IsFramedPoints I (univ : Set W) ξ) : k = 0 := by
  by_contra hk
  have h0 := h.2.2.2 ⟨0, Nat.pos_of_ne_zero hk⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [regionBoundary_univ, ModelWithCorners.Boundaryless.boundary_eq_empty] at h0
  exact h0

/-- The directions of the framed points do not matter for the bands of a relative framed link. -/
theorem isRelBandSystem_redirect_iff {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1) :
    IsRelBandSystem I N (fun i t => ξ i (δ i * t)) b a ↔ IsRelBandSystem I N ξ b a := by
  have hsq : ∀ i t, δ i * (δ i * t) = t := fun i t => by
    rw [← mul_assoc, ← abs_mul_abs_self, hδ, one_mul, one_mul]
  have hmul : ∀ δ' : Fin k → ℝ, (∀ i, |δ' i| = 1) → ∀ i, |δ i * δ' i| = 1 := fun δ' hδ' i => by
    rw [abs_mul, hδ, hδ', one_mul]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨δ', hδ', h⟩
    exact ⟨fun i => δ i * δ' i, hmul δ' hδ', by simpa only [mul_assoc] using h⟩
  · rintro ⟨δ', hδ', h⟩
    exact ⟨fun i => δ i * δ' i, hmul δ' hδ', by simpa only [mul_assoc, hsq] using h⟩

/-- The directions of the framed points do not matter for relative framed links: a band may run
through each interval in either direction. -/
theorem isRelLink_redirect_iff {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1) :
    IsRelLink I N (fun i t => ξ i (δ i * t)) L ↔ IsRelLink I N ξ L := by
  simp only [IsRelLink, isRelBandSystem_redirect_iff hδ]

/-- The directions of the framed points do not matter for isotopies. -/
theorem relBandIsotopic_redirect_iff {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1) :
    RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L L' ↔ RelBandIsotopic I N ξ L L' := by
  simp only [RelBandIsotopic, isRelBandSystem_redirect_iff hδ]

/-- The directions of the framed points do not matter for skein triples. -/
theorem isRelSkeinTriple_redirect_iff {o : Manifold.Orientation I W} {Lp L0 Li : Set W}
    {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1) :
    IsRelSkeinTriple o N (fun i t => ξ i (δ i * t)) Lp L0 Li ↔
      IsRelSkeinTriple o N ξ Lp L0 Li := by
  simp only [IsRelSkeinTriple, isRelLink_redirect_iff hδ, isRelBandSystem_redirect_iff hδ]

/-- Every relative framed link respects the directions of its framed points after some of them have
been reversed, and conversely. -/
theorem isRelLink_iff_exists_isDirectedRelLink :
    IsRelLink I N ξ L ↔ ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      IsDirectedRelLink I N (fun i t => ξ i (δ i * t)) L := by
  constructor
  · intro h
    obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, hL⟩ := id h
    exact ⟨δ, hδ, (isRelLink_redirect_iff hδ).2 h, n, m, b, a, hp, hL⟩
  · rintro ⟨δ, hδ, h, -⟩
    exact (isRelLink_redirect_iff hδ).1 h

/-- Transversality to the boundary is a property of the link, not of the parametrisation of its
bands. -/
theorem IsRelLinkParam.isTransverseToBoundary_congr {k' n' m' : ℕ} {ξ' : Fin k' → ℝ → W}
    {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ' b' a') (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a')
    (ht : IsTransverseToBoundary I N a) : IsTransverseToBoundary I N a' :=
  ht.of_union_eq h h' hL

/-- The relative framed links which respect the directions of the framed points: each rectangle
starts in one framed point, run through against its direction, and finishes in another one, run
through along its direction, and it is transverse to the boundary. -/
theorem isDirectedRelLink_iff :
    IsDirectedRelLink I N ξ L ↔ ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b a ∧ IsTransverseToBoundary I N a ∧ L = bandSet b ∪ arcSet a := by
  constructor
  · rintro ⟨⟨n', m', b', a', ⟨⟨δ, -, h'⟩, ht⟩, hL'⟩, n, m, b, a, h, hL⟩
    exact ⟨n, m, b, a, h, h'.isTransverseToBoundary_congr h (hL'.symm.trans hL) ht, hL⟩
  · rintro ⟨n, m, b, a, h, ht, hL⟩
    exact ⟨⟨n, m, b, a, h.isRelBandSystem ht, hL⟩, n, m, b, a, h, hL⟩

/-- The rectangles of a relative framed link may be reparametrised by a smooth involution `ρ` of
the rectangle `[0, 1] × [-1, 1]` that preserves the pair of its ends, provided that the new ends
are matched with framed points `ξ'`. -/
theorem IsRelLinkParam.comp_involution (h : IsRelLinkParam I N ξ b a)
    {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ) (hinv : ∀ p, ρ (ρ p) = p)
    (hmaps : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ρ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hside : ∀ p, ((ρ p).1 = 0 ∨ (ρ p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1))
    {k' : ℕ} {ξ' : Fin k' → ℝ → W}
    (h8 : ∀ j, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1,
      a j (ρ (0, t)) = ξ' i (-t) ∧ a j (ρ (1, t)) = ξ' i' t)
    (h9 : ∀ i, ∃ j, a j (ρ (0, 0)) = ξ' i 0 ∨ a j (ρ (1, 0)) = ξ' i 0) :
    IsRelLinkParam I N ξ' b (fun j p => a j (ρ p)) ∧ arcSet (fun j p => a j (ρ p)) = arcSet a := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, haN, -, -⟩ := h
  have hρd : ∀ p : ℝ × ℝ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ρ p := fun p =>
    hρ.contMDiff.mdifferentiableAt (by simp)
  refine ⟨⟨hb, hbN, fun j => (hsm j).comp hρ.contMDiff.contMDiffOn hmaps, fun j p hp => ?_,
    fun j j' p hp p' hp' e => ?_, fun i j s t ht p hp => hba i j s t ht _ (hmaps p hp),
    fun j p hp => ⟨(haN j _ (hmaps p hp)).1, (haN j _ (hmaps p hp)).2.trans (hside p)⟩, h8, h9⟩, ?_⟩
  · have hu := SlabBand.uniqueMDiffOn_rect p hp
    have hcomp := mfderivWithin_comp p
      ((hsm j).mdifferentiableOn (by simp) (ρ p) (hmaps p hp)) (hρd p).mdifferentiableWithinAt
      hmaps hu
    show Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j ∘ ρ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)
    rw [hcomp]
    exact (himm j _ (hmaps p hp)).comp
      (injective_mfderivWithin_of_leftInverse (hρd p).mdifferentiableWithinAt (hρd (ρ p)) hinv hu)
  · obtain ⟨hj, e'⟩ := hinj j j' _ (hmaps p hp) _ (hmaps p' hp') e
    refine ⟨hj, ?_⟩
    rw [← hinv p, ← hinv p', e']
  · ext x
    constructor
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      have := hmaps (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      exact mem_arcSet a j this.1 this.2
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      have := hmaps (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      rw [← hinv (s, t)]
      exact mem_arcSet (fun j p => a j (ρ p)) j this.1 this.2

/-- The directions of the framed points matter only up to reversing all of them at once: the
relative framed links which respect the directions of `ξ` respect the reversed ones, too. -/
theorem isDirectedRelLink_comp_neg :
    IsDirectedRelLink I N (fun i t => ξ i (-t)) L ↔ IsDirectedRelLink I N ξ L := by
  have key : ∀ {ξ : Fin k → ℝ → W}, IsDirectedRelLink I N ξ L →
      IsDirectedRelLink I N (fun i t => ξ i (-t)) L := by
    rintro ξ ⟨h, n, m, b, a, hp, hL⟩
    obtain ⟨hp', hs⟩ := hp.comp_involution (ρ := fun p => (p.1, -p.2)) (by fun_prop)
      (fun p => by simp) (fun p hp => ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩)
      (fun p => Iff.rfl) (ξ' := fun i t => ξ i (-t))
      (fun j => by
        obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
        exact ⟨i, i', fun t ht => hi (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩)
      (fun i => by simpa using hp.2.2.2.2.2.2.2.2 i)
    refine ⟨?_, n, m, b, _, hp', by rw [hs, hL]⟩
    simpa only [neg_one_mul] using (isRelLink_redirect_iff (δ := fun _ => -1) fun _ => by simp).2 h
  exact ⟨fun h => by simpa using key h, key⟩

/-- Two framed points and the two parities of a band.  A relative framed link that ends in two given
intervals either respects their directions, or it does so after the first interval has been
reversed, but not both: a half twist more in the band changes the one into the other. -/
theorem IsRelLink.isDirectedRelLink_iff_not {ξ : Fin 2 → ℝ → W} (hξ : IsFramedPoints I N ξ)
    (h : IsRelLink I N ξ L) :
    IsDirectedRelLink I N ξ L ↔ ¬ IsDirectedRelLink I N ![fun t => ξ 0 (-t), ξ 1] L := by
  have hturn : EitherWay.turned ξ = ![fun t => ξ 0 (-t), ξ 1] := by
    ext i t
    fin_cases i <;> simp [EitherWay.turned]
  rw [← hturn]
  constructor
  · clear h
    rintro ⟨-, n, m, b, a, h, rfl⟩ ⟨-, n', m', b', a', h', hL'⟩
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨j, -⟩ := h.2.2.2.2.2.2.2.2 0
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    have hii : i ≠ i' := by
      rintro rfl
      have := (h.2.2.2.2.1 j j (0, 0) ⟨left_mem_Icc.2 zero_le_one, hz⟩ (1, 0)
        ⟨right_mem_Icc.2 zero_le_one, hz⟩ (by rw [(hi 0 hz).1, (hi 0 hz).2, neg_zero])).2
      simp at this
    have key := IsRelLinkParam.mul_eq_mul_of_union_eq hξ (δ := fun _ => 1) (δ' := ![-1, 1])
      (fun _ => abs_one) (fun i => by fin_cases i <;> simp) (by simpa using h) h' hL'
      (j := j) (i := i) (i' := i') (by simpa using hi)
    fin_cases i <;> fin_cases i' <;> first | exact hii rfl | norm_num at key
  · intro hn
    obtain ⟨δ, hδ, hd⟩ := isRelLink_iff_exists_isDirectedRelLink.1 h
    exact (EitherWay.redirect_cases hδ (p := fun η => IsDirectedRelLink I N η L)
      (fun _ => isDirectedRelLink_comp_neg.2) hd).resolve_right hn

/-- In the setting of the source, where the region is the whole manifold, the bands of a relative
framed link which respects the directions of the framed points are a system of bands in the sense of
`Skein.IsBandSystem`, annuli in the interior and rectangles meeting the boundary of the manifold
exactly in their ends, whose ends are the framed points. -/
theorem isRelLinkParam_univ_iff :
    IsRelLinkParam I univ ξ b a ↔ IsBandSystem I b a ∧
      (∀ j, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t) ∧
      ∀ i, ∃ j, a j (0, 0) = ξ i 0 ∨ a j (1, 0) = ξ i 0 := by
  have hdisj : (∀ i j s t, |t| ≤ 1 → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b i (s, t) ≠ a j p) ↔
      Disjoint (bandSet b) (arcBandSet a) := by
    rw [Set.disjoint_left]
    constructor
    · rintro h x ⟨i, s, t, ht, rfl⟩ hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp, hpe⟩ := hj
      exact h i j s t ht p hp hpe.symm
    · intro h i j s t ht p hp he
      exact h ⟨i, s, t, ht, rfl⟩ (mem_iUnion.2 ⟨j, p, hp, he.symm⟩)
  simp only [IsRelLinkParam, IsBandSystem, interior_univ, mem_univ, true_and, implies_true,
    regionBoundary_univ, hdisj, bandRect]
  tauto

/-- The relative framed links of Przytycki and Sikora are given back.  For two fixed parametrised
arcs `γ₀`, `γ₁` in the boundary, the relative framed links which respect the directions of the
framed points `t ↦ γ₀ (-t)` and `γ₁` are exactly the disjoint unions of one special framed arc, a
band `ι` transverse to the boundary with `ι (0, t) = γ₀ t` and `ι (1, t) = γ₁ t`, and a framed link
in the interior. -/
theorem isDirectedRelLink_pair_iff {γ₀ γ₁ : ℝ → W}
    (hξ : IsFramedPoints I univ ![fun t => γ₀ (-t), γ₁]) :
    IsDirectedRelLink I univ ![fun t => γ₀ (-t), γ₁] L ↔
      ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → W) (ι : ℝ × ℝ → W), IsBandSystem I b (fun _ : Fin 1 => ι) ∧
        IsTransverseToBoundary I univ (fun _ : Fin 1 => ι) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, ι (0, t) = γ₀ t ∧ ι (1, t) = γ₁ t) ∧
        L = bandSet b ∪ ι '' bandRect := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [isDirectedRelLink_iff]
  constructor
  · rintro ⟨n, m, b, a, hp, ht, rfl⟩
    have hm : 2 = 2 * m := hp.card_eq hξ
    obtain rfl : m = 1 := by omega
    obtain ⟨ι, rfl⟩ : ∃ ι, a = fun _ => ι := ⟨a 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
    obtain ⟨i, i', he⟩ := hp.2.2.2.2.2.2.2.1 0
    have hne : i ≠ i' := by
      rintro rfl
      have e := (he 0 h0).1.trans ((congrArg _ neg_zero).trans (he 0 h0).2.symm)
      simpa using (hp.2.2.2.2.1 0 0 _ ⟨⟨le_rfl, zero_le_one⟩, h0⟩ _
        ⟨⟨zero_le_one, le_rfl⟩, h0⟩ e).2
    fin_cases i <;> fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one] at he hne
    · exact absurd rfl hne
    · exact ⟨n, b, ι, (isRelLinkParam_univ_iff.1 hp).1, ht, fun t ht => by simpa using he t ht,
        by rw [arcSet_fin_one]; rfl⟩
    · -- the rectangle is run through backwards
      have he' : ∀ t ∈ Icc (-1 : ℝ) 1, ι (1 - 0, -t) = γ₀ t ∧ ι (1 - 1, -t) = γ₁ t := fun t ht => by
        have := he (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa using And.symm this
      obtain ⟨hp', hs⟩ := hp.comp_involution (ρ := fun p => (1 - p.1, -p.2)) (by fun_prop)
        (fun p => by simp)
        (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2],
          by linarith [hp.2.1]⟩)
        (fun p => by
          constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith))
        (ξ' := ![fun t => γ₀ (-t), γ₁]) (fun j => ⟨0, 1, fun t ht => by simpa using he' t ht⟩)
        (fun i => ⟨0, by
          have := he' 0 h0
          fin_cases i
          · exact Or.inl (by simpa using this.1)
          · exact Or.inr (by simpa using this.2)⟩)
      exact ⟨n, b, _, (isRelLinkParam_univ_iff.1 hp').1,
        hp.isTransverseToBoundary_congr hp' (by rw [hs]) ht, he', by rw [← hs, arcSet_fin_one]; rfl⟩
    · exact absurd rfl hne
  · rintro ⟨n, b, ι, hsys, ht, he, rfl⟩
    refine ⟨n, 1, b, fun _ => ι, isRelLinkParam_univ_iff.2 ⟨hsys, fun _ => ⟨0, 1, fun t ht => ?_⟩,
      fun i => ⟨0, ?_⟩⟩, ht, by rw [arcSet_fin_one]; rfl⟩
    · simpa using he t ht
    · fin_cases i
      · left
        simpa using (he 0 h0).1
      · right
        simpa using (he 0 h0).2

end General

section SmoothBoundary

variable {d : ℕ} [NeZero d] {W : Type*} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace d) W] [IsManifold (𝓡∂ d) ∞ W]

omit [T2Space W] in
/-- The velocity of a path in a smooth boundary is tangent to the boundary. -/
theorem mfderivWithin_mem_boundaryTangentSpace {p : ℝ → W} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (hu : UniqueDiffWithinAt ℝ J t) (hp : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ d) p J t)
    (hb : ∀ u ∈ J, p u ∈ (𝓡∂ d).boundary W) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ d) p J t (1 : ℝ) ∈ Manifold.boundaryTangentSpace (𝓡∂ d) (p t) := by
  refine (Manifold.mem_boundaryTangentSpace_iff (hb t ht) _).2 ?_
  have hd := Manifold.differentiableWithinAt_path hp
  have hev : (fun u => (extChartAt (𝓡∂ d) (p t) (p u)) 0) =ᶠ[𝓝[J] t] fun _ => (0 : ℝ) := by
    filter_upwards [hp.continuousWithinAt.preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := 𝓡∂ d) (p t)), self_mem_nhdsWithin] with u hu huJ
    exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hu).1 (hb u huJ)
  have h0 := hev.fderivWithin_eq (𝕜 := ℝ) (hev.self_of_nhdsWithin ht)
  rw [show (fun u => (extChartAt (𝓡∂ d) (p t) (p u)) 0) =
    ⇑(EuclideanSpace.proj (0 : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘
      fun u => extChartAt (𝓡∂ d) (p t) (p u) from rfl,
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).hasFDerivAt.comp_hasFDerivWithinAt t
      hd.hasFDerivWithinAt).fderivWithin hu, fderivWithin_fun_const] at h0
  exact (congrArg (fun u : EuclideanSpace ℝ (Fin d) => u 0)
    (Manifold.mfderivWithin_path_apply_one hp)).trans (congrArg (fun L => L 1) h0)

omit [T2Space W] in
/-- In a manifold with smooth boundary transversality has its usual meaning: at each point of an end
of a rectangle the tangent plane of the rectangle and the tangent space of the boundary span the
tangent space of the manifold. -/
theorem isTransverseToBoundary_univ_iff {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ d) ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hb : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 →
      a j q ∈ (𝓡∂ d).boundary W) :
    IsTransverseToBoundary (𝓡∂ d) univ a ↔
      ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 →
        Manifold.boundaryTangentSpace (𝓡∂ d) (a j q) ⊔
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ d) (a j) (Icc 0 1 ×ˢ Icc (-1) 1) q).range = ⊤ := by
  refine forall_congr' fun j => forall₂_congr fun q hq => forall_congr' fun hq1 => ?_
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbd := hb j q hq hq1
  have hmem : ∀ v : EuclideanSpace ℝ (Fin d),
      v ∈ Manifold.boundaryTangentSpace (𝓡∂ d) (a j q) ↔ v 0 = 0 :=
    Manifold.mem_boundaryTangentSpace_iff hbd
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ d) (a j) (Icc 0 1 ×ˢ Icc (-1) 1) q with hD
  -- the end is tangent to the boundary
  have hend : D (0, 1) 0 = 0 := by
    have hcurve : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (q.1, t)) (Icc (-1) 1) q.2
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasFDerivWithinAt.hasMFDerivWithinAt
    have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) q.2 := uniqueDiffOn_Icc (by norm_num) _ hq.2
    have hmaps : Icc (-1 : ℝ) 1 ⊆ (fun t : ℝ => (q.1, t)) ⁻¹' (Icc 0 1 ×ˢ Icc (-1) 1) :=
      fun t ht => ⟨hq.1, ht⟩
    have hcomp := ((ha j).mdifferentiableOn (by simp) q hq).hasMFDerivWithinAt.comp q.2 hcurve
      hmaps
    have h := mfderivWithin_mem_boundaryTangentSpace hq.2 hu hcomp.mdifferentiableWithinAt
      fun t ht => hb j (q.1, t) ⟨hq.1, ht⟩ hq1
    rw [hcomp.mfderivWithin hu.uniqueMDiffWithinAt] at h
    exact (hmem _).1 h
  have hlin : ∀ v : ℝ × ℝ, D v 0 = v.1 * D (1, 0) 0 := fun v => by
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, hend, smul_zero, add_zero, smul_eq_mul]
  trans D (1, 0) 0 ≠ 0
  · constructor
    · -- if the rectangle is tangent to the boundary, a path in the boundary has its velocity
      intro h h0
      set q₁ : ℝ × ℝ := (1 - q.1, q.2) with hq₁
      have hq₁m : q₁ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
      have hne : q₁.1 - q.1 ≠ 0 := by
        rcases hq1 with h | h <;> simp [hq₁, h]
      obtain ⟨ε, hε, p, hp, hpb, hp0, hpv⟩ :=
        Manifold.exists_boundary_path hbd (v := D (q₁ - q)) (by rw [hlin, h0, mul_zero])
      set c : ℝ := min 1 (ε / 2) with hc
      have hc0 : 0 < c := lt_min one_pos (by linarith)
      have hcε : c < ε := (min_le_right _ _).trans_lt (by linarith)
      have hmaps : MapsTo (fun u : ℝ => c * u) (Icc 0 1) (Ioo (-ε) ε) := fun u hu =>
        ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩
      have hmul : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => c * u) (Icc 0 1) 0
          (c • ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id (0 : ℝ)).const_mul c).hasFDerivWithinAt.hasMFDerivWithinAt
      have hpd : ∀ x, x = (0 : ℝ) → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ d) p x ∧
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ d) p x : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) 1 = D (q₁ - q) := by
        rintro _ rfl
        exact ⟨((hp 0 ⟨by linarith, hε⟩).contMDiffAt
          (Ioo_mem_nhds (by linarith) hε)).mdifferentiableAt (by simp), hpv⟩
      refine h (q + c • (q₁ - q)) ?_ ?_ (fun u => p (c * u))
        (hp.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn hmaps)
        (fun u hu => by rw [regionBoundary_univ]; exact hpb _ (hmaps hu)) (by rw [mul_zero, hp0]) ?_
      · exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).add_smul_sub_mem hq hq₁m
          ⟨hc0.le, min_le_left _ _⟩
      · simpa [hc0.ne'] using hne
      · have h1 := ((hpd _ (mul_zero c)).1.hasMFDerivAt.comp_hasMFDerivWithinAt 0
          hmul).mfderivWithin (uniqueDiffOn_Icc_zero_one 0 hz).uniqueMDiffWithinAt
        have h2 : ∀ P : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d), P 1 = D (q₁ - q) →
            (P.comp (c • ContinuousLinearMap.id ℝ ℝ)) 1 = D (q + c • (q₁ - q) - q) := by
          intro P hP
          rw [add_sub_cancel_left, map_smul, ← hP, ContinuousLinearMap.comp_apply, ← map_smul]
          simp
        exact (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) => T 1) h1).trans
          (h2 _ (hpd _ (mul_zero c)).2)
    · intro h q' hq' hne p hp hpN hp0 heq
      have h1 := mfderivWithin_mem_boundaryTangentSpace hz (uniqueDiffOn_Icc_zero_one 0 hz)
        ((hp 0 hz).mdifferentiableWithinAt (by simp)) fun u hu => by
          simpa only [regionBoundary_univ] using hpN u hu
      rw [heq] at h1
      have h2 : D (q' - q) 0 = 0 :=
        (Manifold.mem_boundaryTangentSpace_iff (hp0 ▸ hbd) (D (q' - q))).1 h1
      rw [hlin] at h2
      exact (mul_ne_zero (sub_ne_zero.2 hne) h) h2
  · rw [eq_top_iff]
    constructor
    · intro h v _
      obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin d), w = v := ⟨v, rfl⟩
      have h1 : (w - D (w 0 / D (1, 0) 0, 0)) 0 = 0 := by
        rw [PiLp.sub_apply, hlin, div_mul_cancel₀ _ h, sub_self]
      refine Submodule.mem_sup.2 ⟨_, (hmem _).2 h1, _, ⟨(w 0 / D (1, 0) 0, 0), rfl⟩, ?_⟩
      exact (sub_add_cancel w _).trans hw
    · intro h h0
      have hle : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ d) (a j) (Icc 0 1 ×ˢ Icc (-1) 1) q).range ≤
          Manifold.boundaryTangentSpace (𝓡∂ d) (a j q) := by
        rintro _ ⟨v, rfl⟩
        exact (hmem _).2 ((hlin v).trans (by rw [h0, mul_zero]))
      rw [sup_eq_left.2 hle] at h
      have h1 := (hmem (EuclideanSpace.single 0 1)).1 (h Submodule.mem_top)
      simp at h1

end SmoothBoundary

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
variable [T2Space W] [IsManifold I ∞ W]

section Module

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
  (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a relative framed link is the class of the corresponding generator. -/
theorem RelSkeinModule.mk_of_isRelLink {L : Set W} (h : IsRelLink I N ξ L) :
    RelSkeinModule.mk o N ξ R A L = Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, h⟩) 1) :=
  dif_pos h

/-- The class of a subset that is not a relative framed link is zero. -/
theorem RelSkeinModule.mk_of_not_isRelLink {L : Set W} (h : ¬ IsRelLink I N ξ L) :
    RelSkeinModule.mk o N ξ R A L = 0 :=
  dif_neg h

/-- Isotopic relative framed links have the same class. -/
theorem RelSkeinModule.mk_eq_of_relIsotopic {L L' : RelLink I N ξ} (h : RelIsotopic I N ξ L L') :
    RelSkeinModule.mk o N ξ R A L.1 = RelSkeinModule.mk o N ξ R A L'.1 := by
  rw [RelSkeinModule.mk_of_isRelLink o N ξ R A L.2, RelSkeinModule.mk_of_isRelLink o N ξ R A L'.2]
  congr 2
  exact Quot.sound h

/-- Relative framed links joined by an isotopy of bands have the same class. -/
theorem RelSkeinModule.mk_eq_of_relBandIsotopic {L L' : Set W} (h : RelBandIsotopic I N ξ L L') :
    RelSkeinModule.mk o N ξ R A L = RelSkeinModule.mk o N ξ R A L' :=
  RelSkeinModule.mk_eq_of_relIsotopic o N ξ R A (L := ⟨L, h.isRelLink_left⟩)
    (L' := ⟨L', h.isRelLink_right⟩) (RelBandIsotopic.relIsotopic h)

/-- The first link of a skein triple of relative framed links is a relative framed link. -/
theorem IsRelSkeinTriple.isRelLink {o : Manifold.Orientation I W} {N : Set W} {ξ : Fin k → ℝ → W}
    {Lp L0 Li : Set W} (h : IsRelSkeinTriple o N ξ Lp L0 Li) : IsRelLink I N ξ Lp := by
  obtain ⟨-, -, φ, -, -, ⟨n, m, b, a, hp, hL, -⟩, -⟩ := h
  exact ⟨n, m, b, a, hp, hL⟩

/-- The Kauffman bracket skein relation `L₊ = A L₀ + A⁻¹ L∞` holds in the relative skein module
for every skein triple of relative framed links. -/
theorem RelSkeinModule.mk_skeinTriple {Lp L0 Li : Set W} (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    RelSkeinModule.mk o N ξ R A Lp = (A : R) • RelSkeinModule.mk o N ξ R A L0 +
      ((A⁻¹ : Rˣ) : R) • RelSkeinModule.mk o N ξ R A Li := by
  have hp : IsRelLink I N ξ Lp := h.isRelLink
  have h0 : IsRelLink I N ξ L0 := h.1
  have hi : IsRelLink I N ξ Li := h.2.1
  rw [RelSkeinModule.mk_of_isRelLink o N ξ R A hp, RelSkeinModule.mk_of_isRelLink o N ξ R A h0,
    RelSkeinModule.mk_of_isRelLink o N ξ R A hi]
  have key : (Submodule.Quotient.mk
      (Finsupp.single (Quot.mk _ ⟨Lp, hp⟩) (1 : R) -
        (A : R) • Finsupp.single (Quot.mk _ ⟨L0, h0⟩) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ ⟨Li, hi⟩) 1) :
      RelSkeinModule o N ξ R A) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl
      ⟨⟨Lp, hp⟩, ⟨L0, h0⟩, ⟨Li, hi⟩, h, rfl⟩))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at key
  exact key

/-- The relation `L ⊔ O = -(A² + A⁻²) L` holds in the relative skein module for every union of a
relative framed link with a trivial framed knot. -/
theorem RelSkeinModule.mk_trivialUnion {L L' : Set W} (h : IsRelTrivialUnion o N ξ L L') :
    RelSkeinModule.mk o N ξ R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        RelSkeinModule.mk o N ξ R A L) := by
  have h0 : IsRelLink I N ξ L := h.1
  have h1 : IsRelLink I N ξ L' := h.2.1
  rw [RelSkeinModule.mk_of_isRelLink o N ξ R A h0, RelSkeinModule.mk_of_isRelLink o N ξ R A h1]
  have key : (Submodule.Quotient.mk
      (Finsupp.single (Quot.mk _ ⟨L', h1⟩) (1 : R) +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (Quot.mk _ ⟨L, h0⟩) 1) : RelSkeinModule o N ξ R A) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr
      ⟨⟨L, h0⟩, ⟨L', h1⟩, h, rfl⟩))
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, ← eq_neg_iff_add_eq_zero] at key
  exact key

/-- The classes of the relative framed links span the relative skein module. -/
theorem RelSkeinModule.span_range_mk :
    Submodule.span R (range (RelSkeinModule.mk o N ξ R A)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single c r =>
    obtain ⟨⟨L, hL⟩⟩ := c
    have h1 : (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, hL⟩) r) :
        (RelLinkClass I N ξ →₀ R) ⧸ Submodule.span R (relSkeinRelators o N ξ R A)) =
        r • Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, hL⟩) 1) := by
      rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : r • RelSkeinModule.mk o N ξ R A L ∈
        Submodule.span R (range (RelSkeinModule.mk o N ξ R A)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self L))
    rw [RelSkeinModule.mk_of_isRelLink o N ξ R A hL] at h2
    rw [h1]
    exact h2

/-- **The universal property of the relative skein module.**  A function on the relative framed
links with values in a module which does not change under isotopy and satisfies the two skein
relations is induced by one linear map on the relative skein module. -/
theorem RelSkeinModule.existsUnique_lift {M : Type*} [AddCommGroup M] [Module R M] (f : Set W → M)
    (hiso : ∀ L L', RelBandIsotopic I N ξ L L' → f L = f L')
    (hskein : ∀ Lp L0 Li, IsRelSkeinTriple o N ξ Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L', IsRelTrivialUnion o N ξ L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)) :
    ∃! F : RelSkeinModule o N ξ R A →ₗ[R] M,
      ∀ L, IsRelLink I N ξ L → F (RelSkeinModule.mk o N ξ R A L) = f L := by
  let w : RelLinkClass I N ξ → M := Quot.lift (fun L => f L.1) fun L L' h =>
    RelIsotopic.eq_of_forall_relBandIsotopic (fun L => f L.1) (fun L L' h => hiso _ _ h) h
  have hw : Submodule.span R (relSkeinRelators o N ξ R A) ≤
      LinearMap.ker (Finsupp.linearCombination R w) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · have h1 := hskein _ _ _ h
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [sub_sub, sub_eq_zero]
      exact h1
    · have h1 := htriv _ _ h
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [← eq_neg_iff_add_eq_zero]
      exact h1
  obtain ⟨G, hG⟩ : ∃ G : RelSkeinModule o N ξ R A →ₗ[R] M,
      ∀ L, IsRelLink I N ξ L → G (RelSkeinModule.mk o N ξ R A L) = f L := by
    refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R w) hw, fun L hL => ?_⟩
    rw [RelSkeinModule.mk_of_isRelLink o N ξ R A hL]
    exact (Finsupp.linearCombination_single R 1 _).trans (one_smul R (f L))
  refine ⟨G, hG, fun F hF => LinearMap.ext_on (RelSkeinModule.span_range_mk o N ξ R A) ?_⟩
  rintro _ ⟨L, rfl⟩
  by_cases hL : IsRelLink I N ξ L
  · rw [hF L hL, hG L hL]
  · rw [RelSkeinModule.mk_of_not_isRelLink o N ξ R A hL, map_zero, map_zero]

/-- The directions of the framed points do not matter for the relative skein module: when some of
the intervals are turned round, the module is the same and every link keeps its class. -/
theorem RelSkeinModule.exists_linearEquiv_redirect {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1) :
    ∃ e : RelSkeinModule o N ξ R A ≃ₗ[R] RelSkeinModule o N (fun i t => ξ i (δ i * t)) R A,
      ∀ L, e (RelSkeinModule.mk o N ξ R A L) =
        RelSkeinModule.mk o N (fun i t => ξ i (δ i * t)) R A L := by
  obtain ⟨F, hF, -⟩ := RelSkeinModule.existsUnique_lift o N ξ R A
    (RelSkeinModule.mk o N (fun i t => ξ i (δ i * t)) R A)
    (fun _ _ h => RelSkeinModule.mk_eq_of_relBandIsotopic _ _ _ _ _
      ((relBandIsotopic_redirect_iff hδ).2 h))
    (fun _ _ _ h => RelSkeinModule.mk_skeinTriple _ _ _ _ _
      ((isRelSkeinTriple_redirect_iff hδ).2 h))
    fun _ _ h => RelSkeinModule.mk_trivialUnion _ _ _ _ _
      ⟨(isRelLink_redirect_iff hδ).2 h.1, (isRelLink_redirect_iff hδ).2 h.2.1, h.2.2⟩
  obtain ⟨G, hG, -⟩ := RelSkeinModule.existsUnique_lift o N (fun i t => ξ i (δ i * t)) R A
    (RelSkeinModule.mk o N ξ R A)
    (fun _ _ h => RelSkeinModule.mk_eq_of_relBandIsotopic _ _ _ _ _
      ((relBandIsotopic_redirect_iff hδ).1 h))
    (fun _ _ _ h => RelSkeinModule.mk_skeinTriple _ _ _ _ _
      ((isRelSkeinTriple_redirect_iff hδ).1 h))
    fun _ _ h => RelSkeinModule.mk_trivialUnion _ _ _ _ _
      ⟨(isRelLink_redirect_iff hδ).1 h.1, (isRelLink_redirect_iff hδ).1 h.2.1, h.2.2⟩
  have hF' : ∀ L, F (RelSkeinModule.mk o N ξ R A L) =
      RelSkeinModule.mk o N (fun i t => ξ i (δ i * t)) R A L := fun L => by
    by_cases hL : IsRelLink I N ξ L
    · exact hF L hL
    · rw [RelSkeinModule.mk_of_not_isRelLink _ _ _ _ _ hL, map_zero,
        RelSkeinModule.mk_of_not_isRelLink _ _ _ _ _ ((isRelLink_redirect_iff hδ).not.2 hL)]
  have hG' : ∀ L, G (RelSkeinModule.mk o N (fun i t => ξ i (δ i * t)) R A L) =
      RelSkeinModule.mk o N ξ R A L := fun L => by
    by_cases hL : IsRelLink I N (fun i t => ξ i (δ i * t)) L
    · exact hG L hL
    · rw [RelSkeinModule.mk_of_not_isRelLink _ _ _ _ _ hL, map_zero,
        RelSkeinModule.mk_of_not_isRelLink _ _ _ _ _ ((isRelLink_redirect_iff hδ).not.1 hL)]
  refine ⟨.ofLinearMap F G (LinearMap.ext_on (RelSkeinModule.span_range_mk _ _ _ _ _) ?_)
    (LinearMap.ext_on (RelSkeinModule.span_range_mk _ _ _ _ _) ?_), hF'⟩
  · rintro _ ⟨L, rfl⟩
    exact (congrArg F (hG' L)).trans (hF' L)
  · rintro _ ⟨L, rfl⟩
    exact (congrArg G (hF' L)).trans (hG' L)

/-- When `A + A⁻¹ = 1` there is a linear functional on the relative skein module that takes the
value `1` on the class of every relative framed link: both skein relations have coefficient
sum zero.  In particular no relative framed link has class zero over a nontrivial such ring. -/
theorem RelSkeinModule.exists_augmentation (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : RelSkeinModule o N ξ R A →ₗ[R] R,
      ∀ L, IsRelLink I N ξ L → ε (RelSkeinModule.mk o N ξ R A L) = 1 :=
  PillarSlide.exists_augmentation o N ξ R A hA

/-- Over a nontrivial ring with `A + A⁻¹ = 1`, the class of a relative framed link is not
zero. -/
theorem RelSkeinModule.mk_ne_zero [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    {L : Set W} (hL : IsRelLink I N ξ L) : RelSkeinModule.mk o N ξ R A L ≠ 0 := by
  obtain ⟨ε, hε⟩ := RelSkeinModule.exists_augmentation o N ξ R A hA
  intro h
  have := hε L hL
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- With an odd number of framed points there are no relative framed links, and the relative
skein module is zero. -/
theorem RelSkeinModule.subsingleton_of_odd (hξ : IsFramedPoints I N ξ) (hk : Odd k) :
    Subsingleton (RelSkeinModule o N ξ R A) := by
  have hno : ∀ L : Set W, ¬ IsRelLink I N ξ L := by
    rintro L ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, -⟩
    have := hp.card_eq (hξ.redirect hδ)
    rw [this] at hk
    exact (Nat.not_odd_iff_even.2 (even_two_mul m)) hk
  have hspan := RelSkeinModule.span_range_mk o N ξ R A
  have hrange : range (RelSkeinModule.mk o N ξ R A) ⊆ {0} := by
    rintro x ⟨L, rfl⟩
    exact RelSkeinModule.mk_of_not_isRelLink o N ξ R A (hno L)
  have hbot : (⊤ : Submodule R (RelSkeinModule o N ξ R A)) = ⊥ := by
    rw [← hspan, eq_bot_iff, Submodule.span_le]
    exact hrange.trans (by simp)
  exact (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top hbot.symm)

/-- **Universal coefficient property** (Przytycki, Proposition 3.9 (d)).  For a homomorphism of
commutative rings `R → R'`, the relative skein module over `R'` at the image of `A` is the
relative skein module over `R` at `A` tensored with `R'`, by an isomorphism which is the identity
on relative framed links. -/
theorem RelSkeinModule.exists_linearEquiv_tensorProduct (R' : Type*) [CommRing R']
    [Algebra R R'] :
    ∃ e : R' ⊗[R] RelSkeinModule o N ξ R A ≃ₗ[R']
        RelSkeinModule o N ξ R' (Units.map (algebraMap R R' : R →* R') A),
      ∀ (r : R') (L : Set W), IsRelLink I N ξ L →
        e (r ⊗ₜ[R] RelSkeinModule.mk o N ξ R A L) =
          r • RelSkeinModule.mk o N ξ R' (Units.map (algebraMap R R' : R →* R') A) L := by
  have himg : BaseChange.coeffMap R R' (RelLinkClass I N ξ) '' relSkeinRelators o N ξ R A =
      relSkeinRelators o N ξ R' (Units.map (algebraMap R R' : R →* R') A) := by
    have h3 : ∀ x y z : RelLinkClass I N ξ, BaseChange.coeffMap R R' (RelLinkClass I N ξ)
        (Finsupp.single x 1 - (A : R) • Finsupp.single y 1 -
          ((A⁻¹ : Rˣ) : R) • Finsupp.single z 1) =
        Finsupp.single x 1 -
          ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') • Finsupp.single y 1 -
          (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') • Finsupp.single z 1 := by
      intro x y z
      simp only [map_sub, Finsupp.smul_single, smul_eq_mul, mul_one, BaseChange.coeffMap_single,
        map_one, ← map_inv, Units.coe_map, MonoidHom.coe_coe]
    have h2 : ∀ x y : RelLinkClass I N ξ, BaseChange.coeffMap R R' (RelLinkClass I N ξ)
        (Finsupp.single x 1 +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Finsupp.single y 1) =
        Finsupp.single x 1 +
          (((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') *
              ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') +
            (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') *
              (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R')) •
            Finsupp.single y 1 := by
      intro x y
      simp only [map_add, map_mul, Finsupp.smul_single, smul_eq_mul, mul_one,
        BaseChange.coeffMap_single, map_one, ← map_inv, Units.coe_map, MonoidHom.coe_coe]
    ext x
    simp only [relSkeinRelators, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩), rfl⟩
      · exact Or.inl ⟨Lp, L0, Li, h, h3 _ _ _⟩
      · exact Or.inr ⟨L, L', h, h2 _ _⟩
    · rintro (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
      · exact ⟨_, Or.inl ⟨Lp, L0, Li, h, rfl⟩, h3 _ _ _⟩
      · exact ⟨_, Or.inr ⟨L, L', h, rfl⟩, h2 _ _⟩
  have hspan := congrArg (Submodule.span R') himg.symm
  refine ⟨BaseChange.equiv hspan, fun r L hL => ?_⟩
  rw [RelSkeinModule.mk_of_isRelLink o N ξ R A hL, RelSkeinModule.mk_of_isRelLink o N ξ R' _ hL]
  exact BaseChange.equiv_tmul_mk_single hspan r _

/-- A region without interior points carries only the empty link and no skein relation: with no
framed points, its relative skein module is free of rank one on the class of the empty link. -/
theorem RelSkeinModule.exists_linearEquiv_of_interior_eq_empty (ξ : Fin 0 → ℝ → W)
    (hN : interior N = ∅) :
    ∃ e : RelSkeinModule o N ξ R A ≃ₗ[R] R, e (RelSkeinModule.mk o N ξ R A ∅) = 1 := by
  have hlink : ∀ L : Set W, IsRelLink I N ξ L → L = ∅ := by
    intro L hL
    obtain ⟨n, b, hp, rfl⟩ := isRelLink_fin_zero_iff_exists.1 hL
    have hn : n = 0 := by
      by_contra hn
      have hmem := hp.2 ⟨0, Nat.pos_of_ne_zero hn⟩ 0 0 (by simp)
      rw [hN] at hmem
      exact hmem
    subst hn
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  let e0 : RelLinkClass I N ξ := Quot.mk _ ⟨∅, isRelLink_empty N ξ⟩
  have huniq : ∀ c : RelLinkClass I N ξ, c = e0 := by
    rintro ⟨L⟩
    exact congrArg (Quot.mk _) (Subtype.ext (hlink L.1 L.2))
  have hsub : Subsingleton (RelLinkClass I N ξ) :=
    ⟨fun c c' => (huniq c).trans (huniq c').symm⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by simp
  have hball : ∀ φ : EuclideanSpace ℝ (Fin 3) → W, ¬ φ '' standardBall ⊆ interior N :=
    fun φ h => by
      have := h ⟨0, h0, rfl⟩
      rw [hN] at this
      exact this
  have hrel : relSkeinRelators o N ξ R A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x (⟨Lp, L0, Li, ⟨-, -, φ, -, hφ, -⟩, -⟩ | ⟨L, L', ⟨-, -, φ, -, hφ, -⟩, -⟩)
    · exact hball φ hφ
    · exact hball φ hφ
  have hbot : Submodule.span R (relSkeinRelators o N ξ R A) = ⊥ := by
    rw [hrel, Submodule.span_empty]
  let e : ((RelLinkClass I N ξ →₀ R) ⧸ Submodule.span R (relSkeinRelators o N ξ R A)) ≃ₗ[R] R :=
    (Submodule.quotEquivOfEqBot _ hbot).trans (Finsupp.uniqueLinearEquiv R R e0)
  refine ⟨e, ?_⟩
  rw [RelSkeinModule.mk_of_isRelLink o N ξ R A (isRelLink_empty N ξ)]
  show Finsupp.uniqueLinearEquiv R R e0
    (Submodule.quotEquivOfEqBot _ hbot (Submodule.Quotient.mk (Finsupp.single e0 1))) = 1
  rw [Submodule.quotEquivOfEqBot_apply_mk, Finsupp.uniqueLinearEquiv_apply,
    Finsupp.single_eq_same]

omit [TopologicalSpace W] in
/-- A strand of a standard picture that is a piece of a rectangle lies in the set swept out by
the rectangles. -/
theorem IsArcCrossStrip.mem_arcSet {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    φ (σ (t, s)) ∈ arcSet a := by
  obtain ⟨j, t₀, c, e, -, he, hts⟩ := h
  obtain ⟨h0, h1, heq⟩ := hts t ht s hs
  rw [← heq]
  refine ⟨j, _, _, h0, h1, ?_, rfl⟩
  rw [abs_mul, he, one_mul]
  exact abs_le.2 hs

end Module

section TrivialUnion

/-- A relative framed link all of whose components are arcs, together with the trivial framed
knot of an oriented coordinate ball that lies in the interior of the region and misses the link,
is a relative framed link, the union of the given one with a trivial framed knot. -/
theorem IsRelLinkParam.isRelTrivialUnion {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → W)) a)
    (ht : IsTransverseToBoundary I N a)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hN : φ '' standardBall ⊆ interior N) (hd : Disjoint (φ '' standardBall) (arcSet a)) :
    IsRelTrivialUnion o N ξ (arcSet a) (arcSet a ∪ φ '' standardAnnulus) := by
  have hb0 : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → W)) = ∅ := by
    ext x
    simp [bandSet]
  have hset : bandSet (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hmem : ∀ s t : ℝ, |t| ≤ 1 → φ (tiltedBand 0 (s, t)) ∈ φ '' standardBall := fun s t ht =>
    mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)
  have h' := h
  obtain ⟨-, -, h3, h4, h5, -, h7, h8, h9⟩ := h'
  refine ⟨⟨0, m, _, a, h.isRelBandSystem ht, by rw [hb0, empty_union]⟩,
    ⟨1, m, fun _ p => φ (tiltedBand 0 p), a, IsRelLinkParam.isRelBandSystem
      ⟨SkeinModule.isBandFamily_comp_tiltedBand hφ 0, fun _ s t ht => hN (hmem s t ht), h3, h4,
        h5, fun _ j s t ht p hp he => ?_, h7, h8, h9⟩ ht, by rw [hset, union_comm]⟩,
    φ, hφ, hN, hd, rfl⟩
  have he' : φ (tiltedBand 0 (s, t)) = a j p := he
  have h1 := hmem s t ht
  rw [he'] at h1
  exact Set.disjoint_left.1 hd h1 (mem_arcSet a j hp.1 hp.2)

end TrivialUnion

section Inclusion

variable {N N' : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- The bands of a relative framed link in a region `N` are bands of a relative framed link in
every larger region `N'` on whose boundary the framed points still lie. -/
theorem IsRelLinkParam.mono (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) :
    IsRelLinkParam I N' ξ b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, fun i s t ht => interior_mono hN (h2 i s t ht), h3, h4, h5, h6,
    fun j p hp => ⟨hN (h7 j p hp).1, fun hb => ?_, ?_⟩, h8, h9⟩
  · by_contra hne
    have hnot : a j p ∉ regionBoundary I N := fun hh => hne ((h7 j p hp).2.1 hh)
    have hint : a j p ∈ interior N := by
      by_contra hi
      exact hnot (Or.inl ⟨subset_closure (h7 j p hp).1, hi⟩)
    rcases hb with hf | hb'
    · exact hf.2 (interior_mono hN hint)
    · exact hnot (Or.inr ⟨(h7 j p hp).1, hb'.2⟩)
  · obtain ⟨i, i', hi⟩ := h8 j
    rintro (h0 | h1)
    · have hp' : p = (0, p.2) := Prod.ext h0 rfl
      rw [hp', (hi p.2 hp.2).1]
      exact hξ.2.2.2 i (-p.2) ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    · have hp' : p = (1, p.2) := Prod.ext h1 rfl
      rw [hp', (hi p.2 hp.2).2]
      exact hξ.2.2.2 i' p.2 hp.2

/-- The bands of a relative framed link in a region `N` are the bands of a relative framed link in
every larger region `N'` which agrees with `N` near the framed points. -/
theorem IsRelBandSystem.mono (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N') {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I N ξ b a) : IsRelBandSystem I N' ξ b a := by
  obtain ⟨⟨δ, hδ, h⟩, ht⟩ := h
  have h' := h.mono hN (hξ.redirect hδ)
  have hV : IsOpen {x | N =ᶠ[𝓝 x] N'} := isOpen_setOfPred_eventually_nhds
  exact ⟨⟨δ, hδ, h'⟩, ht.of_inter_subset h h' hV
    (Set.ext fun x => and_congr_left fun hx => iff_of_eq hx.self_of_nhds)
    (fun i t ht => hξN i _ (sign_mul_mem (hδ i) ht)) inter_subset_left⟩

/-- A relative framed link in a region is a relative framed link in every larger region which
agrees with it near the framed points. -/
theorem IsRelLink.mono (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N') {L : Set W}
    (h : IsRelLink I N ξ L) : IsRelLink I N' ξ L := by
  obtain ⟨n, m, b, a, hp, hL⟩ := h
  exact ⟨n, m, b, a, hp.mono hN hξ hξN, hL⟩

/-- An isotopy of relative framed links in a region is an isotopy in every larger region which
agrees with it near the framed points. -/
theorem RelBandIsotopic.mono (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N') {L L' : Set W}
    (h : RelBandIsotopic I N ξ L L') : RelBandIsotopic I N' ξ L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  exact ⟨n, m, b, a, hb, ha, fun u hu => (hp u hu).mono hN hξ hξN, hL, hL'⟩

/-- Isotopic relative framed links in a region are isotopic in every larger region which
agrees with it near the framed points. -/
theorem RelIsotopic.mono (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N') {L L' : RelLink I N ξ}
    (h : RelIsotopic I N ξ L L') :
    RelIsotopic I N' ξ ⟨L.1, L.2.mono hN hξ hξN⟩ ⟨L'.1, L'.2.mono hN hξ hξN⟩ := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (h.mono hN hξ hξN)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

variable {o : Manifold.Orientation I W}

/-- A skein triple of relative framed links in a region is a skein triple in every larger region
which agrees with it near the framed points. -/
theorem IsRelSkeinTriple.mono (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N') {Lp L0 Li : Set W}
    (h : IsRelSkeinTriple o N ξ Lp L0 Li) : IsRelSkeinTriple o N' ξ Lp L0 Li := by
  obtain ⟨h0, hi, φ, hφ, hsub, ⟨n, m, b, a, hp, hrest⟩, h5⟩ := h
  exact ⟨h0.mono hN hξ hξN, hi.mono hN hξ hξN, φ, hφ, hsub.trans (interior_mono hN),
    ⟨n, m, b, a, hp.mono hN hξ hξN, hrest⟩, h5⟩

/-- A union with a trivial framed knot in a region is one in every larger region which
agrees with it near the framed points. -/
theorem IsRelTrivialUnion.mono (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N') {L L' : Set W}
    (h : IsRelTrivialUnion o N ξ L L') : IsRelTrivialUnion o N' ξ L L' := by
  obtain ⟨h0, h1, φ, hφ, hsub, hrest⟩ := h
  exact ⟨h0.mono hN hξ hξN, h1.mono hN hξ hξN, φ, hφ, hsub.trans (interior_mono hN), hrest⟩

/-- **Functoriality for inclusions** (Przytycki, Proposition 3.9 (a)).  Let `N ⊆ N'` be regions
which agree near the framed points.  There is a linear map from the relative skein module of `N` to
that of `N'` which sends the class of each relative framed link in `N` to its class in `N'`. -/
theorem RelSkeinModule.exists_map_of_subset (o : Manifold.Orientation I W) (hN : N ⊆ N')
    (hξ : IsFramedPoints I N' ξ) (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N')
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : RelSkeinModule o N ξ R A →ₗ[R] RelSkeinModule o N' ξ R A, ∀ L : Set W,
      IsRelLink I N ξ L → f (RelSkeinModule.mk o N ξ R A L) = RelSkeinModule.mk o N' ξ R A L :=
  (RelSkeinModule.existsUnique_lift o N ξ R A (RelSkeinModule.mk o N' ξ R A)
    (fun _ _ h => RelSkeinModule.mk_eq_of_relBandIsotopic _ _ _ _ _ (h.mono hN hξ hξN))
    (fun _ _ _ h => RelSkeinModule.mk_skeinTriple _ _ _ _ _ (h.mono hN hξ hξN))
    fun _ _ h => RelSkeinModule.mk_trivialUnion _ _ _ _ _ (h.mono hN hξ hξN)).exists

end Inclusion

end General

section Diffeomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- A diffeomorphism of the manifold carries the bands of a relative framed link to the bands of one
with the moved framed points. -/
theorem IsRelBandSystem.image_diffeomorph {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I univ ξ b a) (Θ : W ≃ₘ⟮I, I⟯ W) :
    IsRelBandSystem I univ (fun i t => Θ (ξ i t)) (fun i p => Θ (b i p)) fun j p => Θ (a j p) := by
  obtain ⟨⟨δ, hδ, h⟩, ht⟩ := h
  exact ⟨⟨δ, hδ, h.image_diffeomorph Θ fun _ _ _ => rfl⟩,
    ht.comp_left h.2.2.1 Θ.contMDiff Θ.symm.contMDiff Θ.symm_apply_apply fun _ _ _ _ =>
      .of_forall fun x hx => (mem_regionBoundary_univ_diffeomorph_iff Θ.symm x).2 hx⟩

/-- A diffeomorphism carries relative framed links to relative framed links. -/
theorem IsRelLink.image_diffeomorph {L : Set W} (h : IsRelLink I univ ξ L) (Θ : W ≃ₘ⟮I, I⟯ W) :
    IsRelLink I univ (fun i t => Θ (ξ i t)) (Θ '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact ⟨n, m, _, _, hp.image_diffeomorph Θ, by rw [image_union, bandSet_comp, arcSet_comp]⟩

/-- A diffeomorphism carries isotopies to isotopies. -/
theorem RelBandIsotopic.image_diffeomorph {L L' : Set W} (h : RelBandIsotopic I univ ξ L L')
    (Θ : W ≃ₘ⟮I, I⟯ W) : RelBandIsotopic I univ (fun i t => Θ (ξ i t)) (Θ '' L) (Θ '' L') := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  exact ⟨n, m, fun u i p => Θ (b u i p), fun u j p => Θ (a u j p),
    fun i => Θ.contMDiff.comp (hb i), fun j => Θ.contMDiff.comp_contMDiffOn (ha j),
    fun u hu => (hp u hu).image_diffeomorph Θ, by rw [image_union, bandSet_comp, arcSet_comp],
    by rw [image_union, bandSet_comp, arcSet_comp]⟩

/-- An orientation-preserving diffeomorphism carries skein triples to skein triples. -/
theorem IsRelSkeinTriple.image_diffeomorph {Lp L0 Li : Set W}
    (h : IsRelSkeinTriple o univ ξ Lp L0 Li) (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ) :
    IsRelSkeinTriple o univ (fun i t => Θ (ξ i t)) (Θ '' Lp) (Θ '' L0) (Θ '' Li) := by
  obtain ⟨h0, hi, φ, hφ, -, ⟨n, m, b, a, hp, rfl, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  have hinj : Function.Injective (Θ : W → W) := Θ.injective
  refine ⟨h0.image_diffeomorph Θ, hi.image_diffeomorph Θ, Θ ∘ φ,
    hφ.comp Θ.contMDiff Θ.injective hΘ, by simp, ⟨n, m, _, _, hp.image_diffeomorph Θ,
      by rw [image_union, bandSet_comp, arcSet_comp],
      hover.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ),
      hunder.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter hinj, e1]
  · rw [image_comp, image_comp, ← image_inter hinj, e2]
  · rw [image_comp, image_comp, ← image_inter hinj, e3]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e4]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e5]

/-- An orientation-preserving diffeomorphism carries unions with a trivial framed knot to such
unions. -/
theorem IsRelTrivialUnion.image_diffeomorph {L L' : Set W} (h : IsRelTrivialUnion o univ ξ L L')
    (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ) :
    IsRelTrivialUnion o univ (fun i t => Θ (ξ i t)) (Θ '' L) (Θ '' L') := by
  obtain ⟨hL, hL', φ, hφ, -, hd, rfl⟩ := h
  refine ⟨hL.image_diffeomorph Θ, hL'.image_diffeomorph Θ, Θ ∘ φ,
    hφ.comp Θ.contMDiff Θ.injective hΘ, by simp, ?_, by rw [image_union, image_comp]⟩
  rw [image_comp]
  exact (disjoint_image_iff Θ.injective).2 hd

/-- **Functoriality** (Przytycki, Proposition 3.9 (a)).  An orientation-preserving diffeomorphism
`Θ` induces a linear isomorphism of relative skein modules, from the framed points `ξ` to the framed
points `Θ ∘ ξ`, which sends the class of `L` to the class of `Θ '' L`. -/
theorem RelSkeinModule.exists_linearEquiv_image (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : RelSkeinModule o univ ξ R A ≃ₗ[R] RelSkeinModule o univ (fun i t => Θ (ξ i t)) R A,
      ∀ L, IsRelLink I univ ξ L → e (RelSkeinModule.mk o univ ξ R A L) =
        RelSkeinModule.mk o univ (fun i t => Θ (ξ i t)) R A (Θ '' L) := by
  have key : ∀ (ξ ξ' : Fin k → ℝ → W) (Θ : W ≃ₘ⟮I, I⟯ W), o.Preserves o Θ →
      (fun i t => Θ (ξ i t)) = ξ' →
      ∃ f : RelSkeinModule o univ ξ R A →ₗ[R] RelSkeinModule o univ ξ' R A,
        ∀ L, IsRelLink I univ ξ L → IsRelLink I univ ξ' (Θ '' L) ∧
          f (RelSkeinModule.mk o univ ξ R A L) = RelSkeinModule.mk o univ ξ' R A (Θ '' L) := by
    rintro ξ _ Θ hΘ rfl
    obtain ⟨f, hf, -⟩ := RelSkeinModule.existsUnique_lift o univ ξ R A
      (fun L => RelSkeinModule.mk o univ (fun i t => Θ (ξ i t)) R A (Θ '' L))
      (fun _ _ h => RelSkeinModule.mk_eq_of_relBandIsotopic _ _ _ _ _ (h.image_diffeomorph Θ))
      (fun _ _ _ h => RelSkeinModule.mk_skeinTriple _ _ _ _ _ (h.image_diffeomorph Θ hΘ))
      fun _ _ h => RelSkeinModule.mk_trivialUnion _ _ _ _ _ (h.image_diffeomorph Θ hΘ)
    exact ⟨f, fun L hL => ⟨hL.image_diffeomorph Θ, hf L hL⟩⟩
  obtain ⟨f, hf⟩ := key ξ _ Θ hΘ rfl
  obtain ⟨g, hg⟩ := key (fun i t => Θ (ξ i t)) ξ Θ.symm hΘ.diffeomorph_symm (by simp)
  refine ⟨LinearEquiv.ofLinearMap f g
    (LinearMap.ext_on (RelSkeinModule.span_range_mk o univ _ R A) ?_)
    (LinearMap.ext_on (RelSkeinModule.span_range_mk o univ ξ R A) ?_), fun L hL => (hf L hL).2⟩
  · rintro _ ⟨L, rfl⟩
    by_cases hL : IsRelLink I univ (fun i t => Θ (ξ i t)) L
    · simp [(hg L hL).2, (hf _ (hg L hL).1).2, image_image]
    · simp [RelSkeinModule.mk_of_not_isRelLink o univ _ R A hL]
  · rintro _ ⟨L, rfl⟩
    by_cases hL : IsRelLink I univ ξ L
    · simp [(hf L hL).2, (hg _ (hf L hL).1).2, image_image]
    · simp [RelSkeinModule.mk_of_not_isRelLink o univ _ R A hL]

end Diffeomorphism

/-! ### A relative framed link in a manifold with boundary

The setting of the source itself: the manifold is the thickened closed half-plane, a manifold
with boundary regarded as a region of itself, with two framed points on its boundary plane, and
the relative framed link is a flat half annulus joining them.  It is a link for both directions of
the two intervals, but it respects only one of them: the directions fix the parity of the half
twists of the bands. -/

section HalfSpace

open HalfPlaneBand

attribute [local instance] t2Space_euclideanHalfSpace

/-- Pairwise disjoint horizontal intervals of the boundary plane of the thickened closed half-plane
are framed points. -/
theorem isFramedPoints_boundaryInterval {k : ℕ} {h c d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0)
    (hdisj : ∀ i j, i ≠ j → h i ≠ h j ∨ |d i| + |d j| < |c i - c j|) :
    IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      fun i => boundaryInterval (h i) (c i) (d i) := by
  have hform : ∀ i, boundaryInterval (h i) (c i) (d i) = HalfPlaneBand.band (fun _ : ℝ => (0 : ℝ))
      (fun t => c i + d i * t) fun _ => h i := fun i => rfl
  refine ⟨fun i => ?_, fun i t ht h0 => ?_, fun i j t ht t' ht' e => ?_, fun i t ht => ?_⟩
  · beta_reduce
    rw [hform]
    exact contMDiffOn_band contDiffOn_const (by fun_prop) contDiffOn_const fun _ _ => le_rfl
  · have hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (boundaryInterval (h i) (c i) (d i)) (Icc (-1) 1) t) := by
      rw [hform]
      exact injective_mfderivWithin_band ht
        ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht)
        (hasFDerivWithinAt_const (0 : ℝ) t _)
        (((hasDerivAt_id' t).const_mul (d i)).const_add _).hasFDerivAt.hasFDerivWithinAt
        (hasFDerivWithinAt_const (h i) t _) (fun _ _ => le_rfl)
        fun v _ hv _ => by simpa [hd i] using hv
    rw [h0] at hinj
    have h1 : (1 : ℝ) = 0 := hinj rfl
    exact one_ne_zero h1
  · have h1 : c i + d i * t = c j + d j * t' := pt_zero_eq_iff.1 (Prod.ext_iff.1 e).1
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, mul_left_cancel₀ (hd i) (by linarith)⟩
    · refine absurd ?_ ((hdisj i j hij).resolve_left fun hne => hne (Prod.ext_iff.1 e).2).not_ge
      have h2 : c i - c j = d j * t' - d i * t := by linarith
      have hle : ∀ x y : ℝ, y ∈ Icc (-1 : ℝ) 1 → |x * y| ≤ |x| := fun x y hy => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 hy)
      rw [h2]
      linarith [abs_sub (d j * t') (d i * t), hle (d j) t' ht', hle (d i) t ht]
  · beta_reduce
    rw [regionBoundary_univ, hform, band_mem_boundary_iff]

/-- The two choices of directions of the two intervals. -/
theorem halfSpacePoints_redirect (e : ℝ) :
    (fun i t => halfSpacePoints 1 i ((![e, 1] : Fin 2 → ℝ) i * t)) = halfSpacePoints e := by
  funext i t
  fin_cases i
  · simp only [halfSpacePoints, boundaryInterval, Fin.zero_eta, Matrix.cons_val_zero]
    congr 2
    ring
  · simp [halfSpacePoints]

theorem halfSpacePoints_turned :
    ![fun t => halfSpacePoints 1 0 (-t), halfSpacePoints 1 1] = halfSpacePoints (-1) := by
  rw [← halfSpacePoints_redirect (-1)]
  funext i t
  fin_cases i <;> simp

/-- Two intervals of a line in the boundary plane of the thickened closed half-plane, with either
direction on the first, are framed points of this manifold with boundary. -/
theorem isFramedPoints_halfSpacePoints {e : ℝ} (he : |e| = 1) :
    IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      (halfSpacePoints e) := by
  refine isFramedPoints_boundaryInterval (h := fun _ => 0) (fun i => ?_) fun i j hij => Or.inr ?_
  · have he0 : e ≠ 0 := fun h => by simp [h] at he
    fin_cases i <;> simp [he0]
  · have h4 : |e / 4| = 1 / 4 := by rw [abs_div, he]; norm_num
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (norm_num [h4])

/-- The same two intervals are no framed points of the region of the points at distance at least one
from the boundary plane: the boundary of this region does not reach the boundary plane. -/
theorem not_isFramedPoints_deepHalfSpace :
    ¬ IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) {x : EuclideanHalfSpace 2 × ℝ | 1 ≤ x.1.1 0}
      (halfSpacePoints 1) := by
  intro h
  have hcl : IsClosed {x : EuclideanHalfSpace 2 × ℝ | 1 ≤ x.1.1 0} :=
    isClosed_le continuous_const (by fun_prop)
  have hmem : halfSpacePoints 1 0 0 ∈ {x : EuclideanHalfSpace 2 × ℝ | 1 ≤ x.1.1 0} :=
    (h.2.2.2 0 0 (by simp)).elim (fun hf => hcl.frontier_subset hf) fun hb => hb.1
  have h0 : (halfSpacePoints 1 0 0).1.1 0 = 0 := (pt_val_zero _ _).trans (max_self 0)
  exact absurd (hmem.trans_eq h0) (by norm_num)

/-- A band over the half-plane whose first coordinate function vanishes on both ends, with a nonzero
derivative along the band there, is transverse to the boundary plane. -/
theorem isTransverseToBoundary_band {x y z : ℝ × ℝ → ℝ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) (h0 : ∀ p ∈ bandRect, 0 ≤ x p)
    (hend : ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, x (s, t) = 0 ∧
      ∃ c ≠ 0, HasDerivAt (fun u => x (u, t)) c s) :
    IsTransverseToBoundary ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ
      fun _ : Fin 1 => HalfPlaneBand.band x y z := by
  intro _ q hq hs q' _ hne p hp hpb hpq
  obtain ⟨c, hc, hd⟩ := (hend q.1 hs q.2 hq.2).2
  rw [regionBoundary_univ] at hpb
  exact HalfPlaneBand.mfderivWithin_ne hx hy hz h0 hq (fun t ht => (hend q.1 hs t ht).1) hc hd hp
    hpb hpq hne

end HalfSpace

section HalfSpace

open HalfPlaneBand

attribute [local instance] t2Space_euclideanHalfSpace

/-- A rectangle `g` of the thickened half-plane that runs from the first of the two intervals to the
second one, with all conditions on the bands of a relative framed link. -/
theorem isRelLinkParam_halfSpace {e : ℝ} {g : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hg : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 => g)
    (h0 : ∀ t, g (0, t) = halfSpacePoints e 0 (-t)) (h1 : ∀ t, g (1, t) = halfSpacePoints e 1 t) :
    IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
        (halfSpacePoints e) (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => g) ∧
      g '' bandRect = bandSet (Fin.elim0 : Fin 0 → _) ∪ arcSet fun _ : Fin 1 => g := by
  refine ⟨isRelLinkParam_univ_iff.2 ⟨hg, fun _ => ⟨0, 1, fun t _ => ⟨h0 t, h1 t⟩⟩,
    fun i => ⟨0, ?_⟩⟩, by rw [bandSet_elim0, arcSet_fin_one, empty_union]; rfl⟩
  fin_cases i
  · left
    rw [h0, neg_zero]
    rfl
  · right
    rw [h1]
    rfl

theorem isRelLinkParam_halfAnnulusBand :
    IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
        (halfSpacePoints 1) (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => halfAnnulusBand) ∧
      halfAnnulusBand '' bandRect =
        bandSet (Fin.elim0 : Fin 0 → _) ∪ arcSet fun _ : Fin 1 => halfAnnulusBand :=
  isRelLinkParam_halfSpace isBandSystem_halfAnnulusBand (fun t => (halfAnnulusBand_ends t).1)
    fun t => (halfAnnulusBand_ends t).2

theorem isTransverseToBoundary_halfAnnulusBand :
    IsTransverseToBoundary ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ fun _ : Fin 1 => halfAnnulusBand := by
  intro _ q hq hend q' _ hne p hp hpb hpq
  rw [regionBoundary_univ] at hpb
  exact mfderivWithin_halfAnnulusBand_ne hq hend hne hp hpb hpq

/-- A relative framed link in a manifold with boundary, the setting of the source: the flat half
annulus is a relative framed link in the thickened closed half-plane, and it respects the directions
of the two intervals on the boundary plane when both are directed towards increasing `y`. -/
theorem isDirectedRelLink_halfAnnulus :
    IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      (halfSpacePoints 1) (halfAnnulusBand '' bandRect) :=
  isDirectedRelLink_iff.2 ⟨0, 1, _, _, isRelLinkParam_halfAnnulusBand.1,
    isTransverseToBoundary_halfAnnulusBand, isRelLinkParam_halfAnnulusBand.2⟩

/-- The flat half annulus is a relative framed link for both directions of the first interval: a
band may run through the two intervals in which it ends in either direction. -/
theorem isRelLink_halfAnnulus {e : ℝ} (he : |e| = 1) :
    IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ)) (halfSpacePoints e)
      (halfAnnulusBand '' bandRect) := by
  rw [← halfSpacePoints_redirect, isRelLink_redirect_iff fun i => by fin_cases i <;> simp [he]]
  exact isDirectedRelLink_halfAnnulus.1

/-- The flat half annulus is a framing of its centre line, a half circle of radius `7 / 8` joining
the centres of the two framed points. -/
theorem isRelFramingOf_halfAnnulus :
    IsRelFramingOf ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      (halfSpacePoints 1) (halfAnnulusBand '' bandRect)
      ((fun s : ℝ => halfAnnulusBand (s, 0)) '' Icc 0 1) := by
  refine ⟨isDirectedRelLink_halfAnnulus.1, 0, 1, _, _, isRelLinkParam_halfAnnulusBand.1,
    isRelLinkParam_halfAnnulusBand.2, ?_⟩
  ext x
  simp only [mem_image, mem_Icc, mem_ofPred_eq, IsEmpty.exists_iff, false_or, exists_const,
    and_assoc]

/-- The directions of the framed points fix the parity of the half twists of a band.  When the first
framed point is run through in the other direction, no relative framed link that lies in the plane
of height `0` respects the directions: a band that does so needs a half twist. -/
theorem not_isDirectedRelLink_reversed_of_flat {L : Set (EuclideanHalfSpace 2 × ℝ)}
    (hL : ∀ x ∈ L, x.2 = 0) :
    ¬ IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      (halfSpacePoints (-1)) L := by
  rintro ⟨-, n, m, b, a, hp, rfl⟩
  have hm : 2 = 2 * m := hp.card_eq (isFramedPoints_halfSpacePoints (by norm_num))
  obtain rfl : m = 1 := by omega
  obtain ⟨-, -, hsm, hinjd, hinj, -, -, hends, -⟩ := hp
  obtain ⟨i, i', he⟩ := hends 0
  have hflat : ∀ p ∈ bandRect, (a 0 p).2 = 0 := fun p hp =>
    hL _ (Or.inr (mem_arcSet a 0 hp.1 hp.2))
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have p0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, h0m⟩
  have p1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, h0m⟩
  have hne : a 0 (0, 0) ≠ a 0 (1, 0) := fun h => by
    have := (hinj 0 0 _ p0 _ p1 h).2
    simp at this
  by_cases hii : i = i'
  · subst hii
    exact hne (by rw [(he 0 h0m).1, (he 0 h0m).2, neg_zero])
  · have hdir : -((![-1 / 4, 1 / 4] : Fin 2 → ℝ) i) = (![-1 / 4, 1 / 4] : Fin 2 → ℝ) i' := by
      fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hii | norm_num
    refine false_of_codirected_ends (hsm 0) (hinjd 0) hflat (y0 := (![-7 / 8, 7 / 8] : Fin 2 → ℝ) i)
      (d := (![-1 / 4, 1 / 4] : Fin 2 → ℝ) i') ?_ (fun t ht => ?_) (fun t ht => (he t ht).2)
    · fin_cases i' <;> norm_num
    · rw [(he t ht).1, ← hdir]
      simp only [halfSpacePoints, boundaryInterval]
      congr 2
      ring

/-- The flat half annulus does not respect the directions of its ends when the first of its two
framed points is run through in the other direction, though it is a relative framed link. -/
theorem not_isDirectedRelLink_halfAnnulus_reversed :
    ¬ IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      (halfSpacePoints (-1)) (halfAnnulusBand '' bandRect) :=
  not_isDirectedRelLink_reversed_of_flat fun x hx => by
    obtain ⟨p, -, rfl⟩ := hx
    rfl

/-! ### The two parities of a band with given end intervals -/

/-- The first coordinate of the half-twisted band over the two intervals: the polar radius, which
is `7/8 - cos (π s) t / 4`, times the sine of the angle `π s`. -/
noncomputable def parityX (p : ℝ × ℝ) : ℝ :=
  7 / 8 * Real.sin (Real.pi * p.1) +
    Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.1) * (-p.2 / 4)

/-- The second coordinate of the half-twisted band over the two intervals: minus the polar radius
times the cosine of the angle. -/
noncomputable def parityY (p : ℝ × ℝ) : ℝ :=
  -(7 / 8 * Real.cos (Real.pi * p.1)) +
    -Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.1) * (-p.2 / 4)

/-- The height of the half-twisted band over the two intervals. -/
noncomputable def parityZ (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.1) * (-p.2 / 4)

/-- The half-twisted band with the same two end intervals as the flat half annulus. -/
noncomputable def parityBand : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  HalfPlaneBand.band parityX parityY parityZ

/-- The polar radius of the half-twisted band is positive on the rectangle. -/
theorem parity_radius_pos {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 < 7 / 8 + -p.2 / 4 * Real.cos (Real.pi * p.1) := by
  have h := bandRect_snd hp
  nlinarith [Real.cos_le_one (Real.pi * p.1), Real.neg_one_le_cos (Real.pi * p.1),
    mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 (Real.cos_le_one (Real.pi * p.1))),
    mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 (Real.neg_one_le_cos (Real.pi * p.1))),
    mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 (Real.neg_one_le_cos (Real.pi * p.1))),
    mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 (Real.cos_le_one (Real.pi * p.1)))]

/-- The half-twisted band is an embedded rectangle meeting the boundary exactly in its two
ends, transversally. -/
theorem isBandSystem_parityBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (fun _ : Fin 1 => parityBand) ∧
      IsTransverseToBoundary ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ fun _ : Fin 1 => parityBand := by
  have hX : ∀ p, parityX p =
      (7 / 8 + -p.2 / 4 * Real.cos (Real.pi * p.1)) * Real.sin (Real.pi * p.1) := fun p => by
    unfold parityX; ring
  have hY : ∀ p, parityY p =
      -((7 / 8 + -p.2 / 4 * Real.cos (Real.pi * p.1)) * Real.cos (Real.pi * p.1)) := fun p => by
    unfold parityY; ring
  have h0 : ∀ p ∈ bandRect, 0 ≤ parityX p := fun p hp => by
    rw [hX]
    exact mul_nonneg (parity_radius_pos hp).le (sin_pi_mul_nonneg (bandRect_fst hp))
  have cX : ContDiff ℝ ∞ parityX := by unfold parityX; fun_prop
  have cY : ContDiff ℝ ∞ parityY := by unfold parityY; fun_prop
  have cZ : ContDiff ℝ ∞ parityZ := by unfold parityZ; fun_prop
  refine ⟨isBandSystem_single (contMDiffOn_band cX.contDiffOn cY.contDiffOn cZ.contDiffOn h0)
    (fun p hp => ?_) (fun p hp q hq h => ?_) (fun p hp => ?_),
    isTransverseToBoundary_band cX cY cZ h0 fun s hs t ht => ?_⟩
  · have hw : HasDerivAt (fun t : ℝ => -t / 4) (-1 / 4) p.2 := by
      simpa using ((hasDerivAt_id p.2).neg.div_const (4 : ℝ))
    have hneg : HasDerivAt (fun t => -Real.cos (Real.pi * t))
        (Real.pi * Real.sin (Real.pi * p.1)) p.1 := by
      simpa using hasDerivAt_neg_cos_pi 1 p.1
    have dX : HasFDerivAt parityX _ p := hasFDerivAt_add_mul_fst_snd
      ((hasDerivAt_sin_pi' p.1).const_mul (7 / 8))
      ((hasDerivAt_cos_pi p.1).mul (hasDerivAt_sin_pi' p.1)) hw
    have dY : HasFDerivAt parityY _ p := hasFDerivAt_add_mul_fst_snd
      (hasDerivAt_neg_cos_pi (7 / 8) p.1) (hneg.mul (hasDerivAt_cos_pi p.1)) hw
    have dZ : HasFDerivAt parityZ _ p := hasFDerivAt_mul_fst_snd (hasDerivAt_sin_pi' p.1) hw
    refine injective_mfderivWithin_band hp (uniqueMDiffOn_bandRect p hp) dX.hasFDerivWithinAt
      dY.hasFDerivWithinAt dZ.hasFDerivWithinAt h0 fun v h1 h2 h3 => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Pi.mul_apply] at h1 h2 h3
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
    have key : Real.pi * v.1 * (7 / 8 + -p.2 / 4 * Real.cos (Real.pi * p.1)) = 0 := by
      linear_combination Real.cos (Real.pi * p.1) * h1 + Real.sin (Real.pi * p.1) * h2 -
        Real.pi * v.1 * (7 / 8 + -p.2 / 4 * Real.cos (Real.pi * p.1)) * hsc
    have hv1 : v.1 = 0 := by
      rcases mul_eq_zero.1 key with h | h
      · exact (mul_eq_zero.1 h).resolve_left Real.pi_ne_zero
      · exact absurd h (parity_radius_pos hp).ne'
    rw [hv1] at h2 h3
    have hv2 : v.2 = 0 := by
      linear_combination 4 * h2 - 4 * Real.sin (Real.pi * p.1) * h3 - v.2 * hsc
    exact Prod.ext hv1 hv2
  · obtain ⟨h1, h2, h3⟩ := (band_eq_iff (h0 p hp) (h0 q hq)).1 h
    rw [hX, hX] at h1
    rw [hY, hY, neg_inj] at h2
    obtain ⟨hR, ht⟩ := polar_injective (parity_radius_pos hp) (parity_radius_pos hq)
      (bandRect_fst hp) (bandRect_fst hq) h1 h2
    refine Prod.ext ht ?_
    simp only [parityZ] at h3
    rw [← ht] at hR h3
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
    linear_combination (-4) * Real.cos (Real.pi * p.1) * hR -
      4 * Real.sin (Real.pi * p.1) * h3 - (p.2 - q.2) * hsc
  · rw [parityBand, band_mem_boundary_iff, ← sin_pi_mul_eq_zero_iff (bandRect_fst hp), hX]
    have hs := sin_pi_mul_nonneg (bandRect_fst hp)
    have hr := parity_radius_pos hp
    refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
    by_contra hne
    exact absurd (mul_pos hr (lt_of_le_of_ne hs (Ne.symm hne))) (not_lt.2 h)
  · have hd := ((hasDerivAt_sin_pi' s).const_mul (7 / 8)).add
      (((hasDerivAt_cos_pi s).mul (hasDerivAt_sin_pi' s)).mul_const (-t / 4))
    have hπ := Real.pi_pos
    refine ⟨?_, _, ?_, hd⟩
    · rcases hs with rfl | rfl <;> simp [parityX]
    · rcases hs with rfl | rfl <;> norm_num <;> nlinarith [ht.1, ht.2]

/-- A band with a half twist between the same two intervals is a relative framed link as well, and
it respects the directions of the intervals when the first one is run through the other way: the two
intervals carry two parities of bands, and the directions select one of them. -/
theorem isDirectedRelLink_parityBand :
    IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (univ : Set (EuclideanHalfSpace 2 × ℝ))
      (halfSpacePoints (-1)) (parityBand '' bandRect) := by
  have h := isRelLinkParam_halfSpace (e := -1) isBandSystem_parityBand.1 (fun t => ?_) fun t => ?_
  · exact isDirectedRelLink_iff.2 ⟨0, 1, _, _, h.1, isBandSystem_parityBand.2, h.2⟩
  · simp only [parityBand, HalfPlaneBand.band, parityX, parityY, parityZ, halfSpacePoints,
      Matrix.cons_val_zero, boundaryInterval, mul_zero, Real.sin_zero, Real.cos_zero]
    refine Prod.ext ?_ (by simp)
    refine pt_eq_iff.2 ⟨by simp, by ring⟩
  · simp only [parityBand, HalfPlaneBand.band, parityX, parityY, parityZ, halfSpacePoints,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, Real.sin_pi, Real.cos_pi]
    simp only [boundaryInterval]
    refine Prod.ext ?_ (by simp)
    refine pt_eq_iff.2 ⟨by simp, by ring⟩

/-! ### A band which touches the boundary -/

/-- The band `Skein.HalfPlaneBand.tangentBand` satisfies all conditions on the bands of a relative
framed link except for transversality. -/
theorem isRelLinkParam_tangentBand :
    IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ tangentPoints (Fin.elim0 : Fin 0 → _)
      fun _ : Fin 1 => tangentBand := by
  refine isRelLinkParam_univ_iff.2 ⟨isBandSystem_tangentBand,
    fun _ => ⟨0, 1, fun t _ => tangentBand_ends t⟩, fun i => ⟨0, ?_⟩⟩
  fin_cases i
  · exact Or.inl ((tangentBand_ends 0).1.trans (by rw [neg_zero]; rfl))
  · exact Or.inr (tangentBand_ends 0).2

/-- The ends of the band `Skein.HalfPlaneBand.tangentBand` are framed points. -/
theorem isFramedPoints_tangentPoints :
    IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ tangentPoints := by
  refine isFramedPoints_boundaryInterval (c := fun _ => 0) (fun i => ?_) fun i j hij => Or.inl ?_
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

/-- A band which is tangent to the boundary is not a relative framed link, however its rectangle is
parametrised. -/
theorem not_isRelLink_tangentBand :
    ¬ IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ tangentPoints (tangentBand '' bandRect) := by
  rintro ⟨n, m, b, a, ⟨⟨δ, -, h⟩, ht⟩, hL⟩
  have hset : bandSet b ∪ arcSet a =
      bandSet (Fin.elim0 : Fin 0 → _) ∪ arcSet fun _ : Fin 1 => tangentBand := by
    rw [← hL, bandSet_elim0, arcSet_fin_one, empty_union]
    rfl
  have ht' := h.isTransverseToBoundary_congr isRelLinkParam_tangentBand hset ht
  have z0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := by simp [bandRect]
  have z1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := by simp [bandRect]
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the path straight up in the boundary plane has the velocity of the band
  refine ht' 0 (0, 0) z0 (Or.inl rfl) (1, 0) z1 one_ne_zero
    (HalfPlaneBand.band (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) fun u => u)
    (contMDiffOn_band contDiffOn_const contDiffOn_const contDiffOn_id fun _ _ => le_rfl)
    (fun u _ => by rw [regionBoundary_univ]; exact band_mem_boundary_iff.2 le_rfl)
    (by simp [tangentBand, HalfPlaneBand.band, tangentX]) ?_
  have hX : HasFDerivAt tangentX (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * (1 - p.1))
        (fderiv ℝ (fun p : ℝ × ℝ => p.1 * (1 - p.1)) (0, 0)) (0, 0) :=
      (by fun_prop : Differentiable ℝ fun p : ℝ × ℝ => p.1 * (1 - p.1)) (0, 0) |>.hasFDerivAt
    have h2 : HasFDerivAt tangentX _ (0, 0) := h1.pow 2
    simpa using h2
  have h1 := ((hasMFDerivWithinAt_pt (T := Icc (0 : ℝ) 1) hz (hasFDerivWithinAt_const (0 : ℝ) 0 _)
    (hasFDerivWithinAt_const (0 : ℝ) 0 _) fun _ _ => le_rfl).prodMk
      (hasFDerivWithinAt_id (0 : ℝ) _).hasMFDerivWithinAt).mfderivWithin
        (uniqueDiffOn_Icc_zero_one 0 hz).uniqueMDiffWithinAt
  have h2 := ((hasMFDerivWithinAt_pt z0 hX.hasFDerivWithinAt
    (hasFDerivAt_snd.const_mul (1 / 4)).hasFDerivWithinAt fun p _ => sq_nonneg _).prodMk
      (hasFDerivAt_fst (𝕜 := ℝ)).hasFDerivWithinAt.hasMFDerivWithinAt).mfderivWithin
        (uniqueMDiffOn_bandRect _ z0)
  refine (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => D 1) h1).trans (Eq.trans ?_
    (congrArg (fun D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => D ((1, 0) - (0, 0))) h2).symm)
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · fin_cases i
    · change (0 : ℝ) = 0
      rfl
    · change (0 : ℝ) = 1 / 4 * (0 - 0)
      simp
  · change (1 : ℝ) = 1 - 0
    simp

end HalfSpace

section Parity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W} {L L' : Set W}

/-- The links of a smooth family of relative framed links respect common directions of the framed
points. -/
theorem RelBandIsotopic.exists_isDirectedRelLink {N : Set W} (hξ : IsFramedPoints I N ξ)
    (h : RelBandIsotopic I N ξ L L') : ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      IsDirectedRelLink I N (fun i t => ξ i (δ i * t)) L ∧
      IsDirectedRelLink I N (fun i t => ξ i (δ i * t)) L' := by
  obtain ⟨n, m, b, a, -, ha, hp, hL, hL'⟩ := id h
  obtain ⟨δ, hδ, hpar⟩ := exists_sign_forall_isRelLinkParam hξ (fun j p hp =>
    (ha j).continuousOn.comp (f := fun u : ℝ => ((u, p) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun u _ => ⟨mem_univ _, hp⟩) fun u hu => (hp u hu).1
  exact ⟨δ, hδ, ⟨(isRelLink_redirect_iff hδ).2 h.isRelLink_left, n, m, b 0, a 0,
    hpar 0 ⟨le_rfl, zero_le_one⟩, hL⟩, (isRelLink_redirect_iff hδ).2 h.isRelLink_right, n, m, b 1,
    a 1, hpar 1 ⟨zero_le_one, le_rfl⟩, hL'⟩

/-- The three links of a skein triple respect common directions of the framed points. -/
theorem IsRelSkeinTriple.exists_isDirectedRelLink {o : Manifold.Orientation I W} {N : Set W}
    {Lp L0 Li : Set W} (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧ ∀ L ∈ ({Lp, L0, Li} : Set (Set W)),
      IsDirectedRelLink I N (fun i t => ξ i (δ i * t)) L := by
  have hp := h.isRelLink
  obtain ⟨h0, hi, φ, hφ, hN, ⟨n, m, b, a, ⟨⟨δ, hδ, hba⟩, -⟩, hL, hov, hun⟩, e1, e2, e3, e4, e5⟩ :=
    id h
  obtain ⟨δ₀, -, -, d0⟩ := isRelLink_iff_exists_isDirectedRelLink.1 h0
  obtain ⟨δ₁, -, -, d1⟩ := isRelLink_iff_exists_isDirectedRelLink.1 hi
  obtain ⟨δ', hδ', t0, ti, φ', -, -, ⟨n', m', b', a', hba', hL', -⟩, -⟩ :=
    exists_isRelSkeinTriple hδ d0 d1 hφ hN hba hL hov hun e1 e2 e3 e4 e5
  refine ⟨δ', hδ', ?_⟩
  rintro L (rfl | rfl | rfl)
  exacts [⟨(isRelLink_redirect_iff hδ').2 hp, n', m', b', a', hba', hL'⟩,
    ⟨(isRelLink_redirect_iff hδ').2 h0, t0⟩, ⟨(isRelLink_redirect_iff hδ').2 hi, ti⟩]

end Parity

section ParityModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ} {L L' : Set W}

/-- For two framed points, links which respect common directions have the same parity. -/
theorem isDirectedRelLink_congr {N : Set W} {ξ : Fin 2 → ℝ → W} (hξ : IsFramedPoints I N ξ)
    {δ : Fin 2 → ℝ} (hδ : ∀ i, |δ i| = 1)
    (h : IsDirectedRelLink I N (fun i t => ξ i (δ i * t)) L)
    (h' : IsDirectedRelLink I N (fun i t => ξ i (δ i * t)) L') :
    IsDirectedRelLink I N ξ L ↔ IsDirectedRelLink I N ξ L' := by
  have hturn : EitherWay.turned ξ = ![fun t => ξ 0 (-t), ξ 1] := by
    ext i t
    fin_cases i <;> simp [EitherWay.turned]
  have key := EitherWay.redirect_cases hδ
    (p := fun η => IsDirectedRelLink I N η L ∧ IsDirectedRelLink I N η L')
    (fun _ h => ⟨isDirectedRelLink_comp_neg.2 h.1, isDirectedRelLink_comp_neg.2 h.2⟩) ⟨h, h'⟩
  have hL := ((isRelLink_redirect_iff hδ).1 h.1).isDirectedRelLink_iff_not hξ
  have hL' := ((isRelLink_redirect_iff hδ).1 h'.1).isDirectedRelLink_iff_not hξ
  rw [hturn] at key
  tauto

/-- **The two parities of bands.**  On two framed points the relative skein module is the direct sum
of the part of the links which respect the directions and of the part of the others: there is a
linear projection which keeps the former and kills the latter, since no isotopy and no skein
relation changes the parity of the half twists. -/
theorem RelSkeinModule.exists_parity {ξ : Fin 2 → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ P : RelSkeinModule o univ ξ R A →ₗ[R] RelSkeinModule o univ ξ R A, ∀ L, IsRelLink I univ ξ L →
      (IsDirectedRelLink I univ ξ L → P (RelSkeinModule.mk o univ ξ R A L) =
        RelSkeinModule.mk o univ ξ R A L) ∧
      (¬ IsDirectedRelLink I univ ξ L → P (RelSkeinModule.mk o univ ξ R A L) = 0) := by
  classical
  refine Exists.imp (fun P hP L hL => ?_) (RelSkeinModule.existsUnique_lift o univ ξ R A
    (fun L => if IsDirectedRelLink I univ ξ L then RelSkeinModule.mk o univ ξ R A L else 0)
    (fun L L' h => ?_) (fun Lp L0 Li h => ?_) fun L L' h => ?_).exists
  · exact ⟨fun h => by rw [hP L hL, if_pos h], fun h => by rw [hP L hL, if_neg h]⟩
  · obtain ⟨δ, hδ, h1, h2⟩ := h.exists_isDirectedRelLink hξ
    simp only [isDirectedRelLink_congr hξ hδ h1 h2,
      RelSkeinModule.mk_eq_of_relBandIsotopic o univ ξ R A h]
  · obtain ⟨δ, hδ, h1⟩ := h.exists_isDirectedRelLink
    have hp := h1 Lp (by simp)
    simp only [isDirectedRelLink_congr hξ hδ (h1 L0 (by simp)) hp,
      isDirectedRelLink_congr hξ hδ (h1 Li (by simp)) hp]
    split_ifs
    · exact RelSkeinModule.mk_skeinTriple o univ ξ R A h
    · simp
  · obtain ⟨δ, hδ, hd⟩ := isRelLink_iff_exists_isDirectedRelLink.1 h.1
    obtain ⟨hL, hL', φ, hφ, hN, hφL, rfl⟩ := id h
    have hd' : IsDirectedRelLink I univ (fun i t => ξ i (δ i * t)) (L ∪ φ '' standardAnnulus) :=
      ⟨(isRelLink_redirect_iff hδ).2 hL', Directed.IsRelLink.union_standardAnnulus hd.2 hφ hN hφL⟩
    simp only [isDirectedRelLink_congr hξ hδ hd' hd]
    split_ifs
    · exact RelSkeinModule.mk_trivialUnion o univ ξ R A h
    · simp

end ParityModule

section HalfSpaceParity

open HalfPlaneBand

attribute [local instance] t2Space_euclideanHalfSpace

variable (o : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
  (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)

/-- The half-twisted band is a relative framed link which does not respect the directions of the two
intervals, when both are directed towards increasing `y`. -/
theorem isRelLink_parityBand :
    IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1) (parityBand '' bandRect) ∧
      ¬ IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1)
        (parityBand '' bandRect) := by
  have h := isDirectedRelLink_parityBand
  have h1 := h.1
  rw [← halfSpacePoints_redirect, isRelLink_redirect_iff fun i => by fin_cases i <;> simp] at h1
  refine ⟨h1, fun hn => ?_⟩
  rw [h1.isDirectedRelLink_iff_not (isFramedPoints_halfSpacePoints abs_one),
    halfSpacePoints_turned] at hn
  exact hn h

/-- A relative framed link which lies in the plane of height `0` respects the directions of the two
intervals, when both are directed towards increasing `y`. -/
theorem isDirectedRelLink_of_flat {L : Set (EuclideanHalfSpace 2 × ℝ)}
    (hL : IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1) L) (h0 : ∀ x ∈ L, x.2 = 0) :
    IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1) L := by
  rw [hL.isDirectedRelLink_iff_not (isFramedPoints_halfSpacePoints abs_one), halfSpacePoints_turned]
  exact not_isDirectedRelLink_reversed_of_flat h0

include hA in
/-- The class of the flat half annulus is not zero, whichever way round the first of its two end
intervals is given. -/
theorem RelSkeinModule.mk_halfAnnulus_ne_zero {e : ℝ} (he : |e| = 1) :
    RelSkeinModule.mk o univ (halfSpacePoints e) R A (halfAnnulusBand '' bandRect) ≠ 0 :=
  RelSkeinModule.mk_ne_zero o univ _ R A hA (isRelLink_halfAnnulus he)

include hA in
/-- Why Theorem 3.10 (a) needs bands which respect the directions of the framed points.  The classes
of the flat links, which lie in the plane of height `0`, do not span the skein module of all
relative framed links over the two intervals of the thickened half-plane: the class of the
half-twisted band is not a linear combination of them. -/
theorem RelSkeinModule.span_flat_ne_top :
    Submodule.span R (RelSkeinModule.mk o univ (halfSpacePoints 1) R A '' {L | ∀ x ∈ L, x.2 = 0}) ≠
      ⊤ := by
  intro htop
  obtain ⟨P, hP⟩ := RelSkeinModule.exists_parity
    (isFramedPoints_halfSpacePoints (abs_one (α := ℝ))) o R A
  have hid : P = LinearMap.id := by
    refine LinearMap.ext_on htop ?_
    rintro _ ⟨L, h0, rfl⟩
    by_cases hL : IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1) L
    · exact (hP L hL).1 (isDirectedRelLink_of_flat hL h0)
    · rw [RelSkeinModule.mk_of_not_isRelLink _ _ _ _ _ hL, map_zero, map_zero]
  obtain ⟨hL, hn⟩ := isRelLink_parityBand
  have h0 := (hP _ hL).2 hn
  rw [hid] at h0
  exact RelSkeinModule.mk_ne_zero o univ _ R A hA hL h0

include hA in
/-- The skein module of all relative framed links over the two intervals of the thickened half-plane
is not generated by one element, as the count of Corollary 3.12 (a) would have it: that count is the
one of the links which respect the directions. -/
theorem RelSkeinModule.span_singleton_ne_top (x : RelSkeinModule o univ (halfSpacePoints 1) R A) :
    Submodule.span R {x} ≠ ⊤ := by
  intro htop
  obtain ⟨P, hP⟩ := RelSkeinModule.exists_parity
    (isFramedPoints_halfSpacePoints (abs_one (α := ℝ))) o R A
  obtain ⟨ε, hε⟩ := RelSkeinModule.exists_augmentation o univ (halfSpacePoints 1) R A hA
  have hflat := isDirectedRelLink_halfAnnulus
  obtain ⟨hL, hn⟩ := isRelLink_parityBand
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top
    (x := RelSkeinModule.mk o univ (halfSpacePoints 1) R A (halfAnnulusBand '' bandRect)))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top
    (x := RelSkeinModule.mk o univ (halfSpacePoints 1) R A (parityBand '' bandRect)))
  have h1 : r * ε (P x) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, hr, (hP _ hflat.1).1 hflat, hε _ hflat.1]
  have h2 : s * ε (P x) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, hs, (hP _ hL).2 hn, map_zero]
  have h3 : s * ε x = 1 := by
    rw [← smul_eq_mul, ← map_smul, hs, hε _ hL]
  refine one_ne_zero (α := R) ?_
  linear_combination -h3 - s * ε x * h1 + r * ε x * h2

end HalfSpaceParity

section Slab

open SlabBand

/-- The two intervals `Skein.SlabBand.points`, in the planes `x = -4` and `x = 4` of `ℝ³`, are
framed points on the boundary of every region inside the slab `|x| ≤ 4` that contains them. -/
theorem isFramedPoints_points {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ slab)
    (hpts : ∀ i t, points i t ∈ N) :
    IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N points :=
  ⟨fun i => (contDiff_points i).contMDiff.contMDiffOn,
    fun i _ ht => mfderivWithin_points_ne_zero i ht,
    fun _ _ _ _ _ _ h => points_eq_imp h,
    fun i t _ => Or.inl (mem_frontier_of_subset_slab hN (hpts i t) (abs_points_apply_zero i t))⟩

/-- The two intervals are framed points on the boundary of the slab. -/
theorem isFramedPoints_slab :
    IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points :=
  isFramedPoints_points subset_rfl points_mem_slab

/-- An interval in the interior of the slab is not a framed point on its boundary. -/
theorem not_isFramedPoints_interior :
    ¬ IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      (fun (_ : Fin 1) (t : ℝ) => (!₂[0, t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  intro h
  rcases h.2.2.2 0 0 ⟨by norm_num, by norm_num⟩ with hf | hb
  · rw [frontier_slab] at hf
    simp at hf
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.2.elim

/-- The same interval taken twice is not a family of two framed points: framed points are
pairwise disjoint. -/
theorem not_isFramedPoints_repeated :
    ¬ IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab (fun _ : Fin 2 => leftPoint) := by
  intro h
  have h01 := (h.2.2.1 0 1 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩ rfl).1
  exact absurd h01 (by decide)

/-- An interval run through with velocity zero at its centre is not a framed point: the map
`t ↦ leftPoint (t³)` is smooth, injective and lies in the boundary of the slab, but it stops at
`t = 0`. -/
theorem not_isFramedPoints_stopped :
    ¬ IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      (fun (_ : Fin 1) (t : ℝ) => leftPoint (t ^ 3)) := by
  intro h
  apply h.2.1 0 0 ⟨by norm_num, by norm_num⟩
  have hd : HasDerivWithinAt (fun t : ℝ => leftPoint (t ^ 3)) 0 (Icc (-1 : ℝ) 1) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    have hg := (contDiff_leftPoint.differentiable (by simp) ((0 : ℝ) ^ 3)).hasDerivAt
    simpa [Function.comp_def] using
      (HasDerivAt.scomp (h := fun t : ℝ => t ^ 3) (0 : ℝ) hg h3).hasDerivWithinAt
  rw [mfderivWithin_eq_fderivWithin]
  refine ContinuousLinearMap.ext_ring ?_
  rw [hd.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc (by norm_num) 0 ⟨by norm_num, by norm_num⟩)]
  simp
  rfl

/-- An interval that is only continuously differentiable is not a framed point: run through by
`t ↦ t + t|t| / 4`, the left interval of the slab has nowhere vanishing velocity and lies in the
boundary, but it is not twice differentiable at its centre. -/
theorem not_isFramedPoints_once_differentiable :
    ¬ IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      (fun (_ : Fin 1) (t : ℝ) => leftPoint (t + t * |t| / 4)) := by
  intro h
  refine Real.not_contDiff_two_mul_abs (contDiff_iff_contDiffAt.2 fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · have h2 : ContDiffWithinAt ℝ 2 (fun t : ℝ => leftPoint (t + t * |t| / 4)) (Icc (-1) 1) 0 :=
      ((contMDiffOn_iff_contDiffOn.1 (h.1 0)).of_le (by norm_cast) 0 (by norm_num))
    have h3 : ContDiffAt ℝ 2 (fun t : ℝ => leftPoint (t + t * |t| / 4) 1) 0 :=
      (contDiffAt_piLp 2).1 (h2.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))) 1
    have h4 : ContDiffAt ℝ 2
        (fun t : ℝ => -16 * leftPoint (t + t * |t| / 4) 1 - 4 * t) 0 :=
      (contDiffAt_const.mul h3).sub (contDiffAt_const.mul contDiffAt_id)
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [leftPoint]
    ring
  · exact contDiffAt_id.mul (contDiffAt_abs hx)

/-- A single point of the boundary is not a framed point: a framed point is an interval. -/
theorem not_isFramedPoints_const :
    ¬ IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      (fun (_ : Fin 1) (_ : ℝ) => leftPoint 0) := by
  intro h
  have h01 := (h.2.2.1 0 0 0 ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩ rfl).2
  norm_num at h01

/-- The band around the graph of a smooth function `f` vanishing at `-4` and at `4` parametrises
a relative framed link with one rectangle, in every region `N` inside the slab that contains the
band and of which an open subset contains the band except for its two ends. -/
theorem isRelLinkParam_slabBand {N U : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ slab)
    (hU : IsOpen U) (hUN : U ⊆ N) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0)
    (h1 : f 4 = 0)
    (hfN : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, slabBand f p ∈ N)
    (hfU : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → p.1 < 1 → slabBand f p ∈ U) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N points
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => slabBand f) := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0,
    fun _ => (contDiff_slabBand hf).contMDiff.contMDiffOn,
    fun _ p hp => injective_mfderivWithin_slabBand hf hp,
    fun j j' p _ p' _ h => ⟨Subsingleton.elim j j', slabBand_injective f h⟩,
    fun i => i.elim0, fun _ p hp => ⟨hfN p hp, ?_⟩, fun _ => ⟨0, 1, fun t _ => ?_⟩,
    fun i => ⟨0, ?_⟩⟩
  · constructor
    · rintro (h | h)
      · by_contra hne
        rw [not_or] at hne
        have h0' : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hne.1)
        have h1' : p.1 < 1 := lt_of_le_of_ne hp.1.2 hne.2
        exact notMem_frontier_of_isOpen hU hUN (hfU p hp h0' h1') h
      · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
        exact h.2.elim
    · intro h
      refine Or.inl (mem_frontier_of_subset_slab hN (hfN p hp) ?_)
      rw [slabBand_apply_zero]
      rcases h with h | h <;> rw [h] <;> norm_num
  · exact ⟨slabBand_zero_left h0 t, slabBand_one_right h1 t⟩
  · fin_cases i
    · exact Or.inl ((slabBand_zero_left h0 0).trans (by rw [neg_zero]; rfl))
    · exact Or.inr (slabBand_one_right h1 0)

/-- In the slab, the band around the graph of any smooth function vanishing at `-4` and at `4`
parametrises a relative framed link. -/
theorem isRelLinkParam_slabBand_slab {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0)
    (h1 : f 4 = 0) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => slabBand f) := by
  refine isRelLinkParam_slabBand subset_rfl isOpen_openSlab
    (fun p hp => (le_of_lt hp : |p 0| ≤ 4)) hf h0 h1
    (fun p hp => (slabBand_mem_slab_iff f p).2 hp.1) fun p _ hp0 hp1 => ?_
  simp only [mem_ofPred_eq, slabBand_apply_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- In the slab, the band around the graph of any smooth function vanishing at `-4` and at `4`
is transverse to the boundary. -/
theorem isTransverseToBoundary_slabBand_slab {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab fun _ : Fin 1 => slabBand f :=
  PillarSlide.isTransverseToBoundary_slabBand (fun _ _ h _ => le_of_lt h) hf

/-- The rectangles of a relative framed link are immersed: the straight band across the slab,
run through so that it stalls on its middle segment, is no parametrisation of one, although its
ends are the two framed points. -/
theorem not_isRelLinkParam_stalledBand :
    IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points ∧
      ¬ IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => stalledBand) :=
  ⟨isFramedPoints_slab, fun h => not_injective_mfderivWithin_stalledBand
    (h.2.2.2.1 0 ((1 / 2 : ℝ), (0 : ℝ)) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)⟩

/-- The set swept out by no annulus and the one rectangle `slabBand f` is the closed band
around the graph of `f`. -/
theorem bandSet_union_arcSet_slabBand (f : ℝ → ℝ) :
    bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) ∪
      arcSet (fun _ : Fin 1 => slabBand f) = SlabBand.band f := by
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  rw [hb, empty_union, arcSet_fin_one, image_slabBand]
  rfl

/-- A real example: in the slab `|x| ≤ 4` of `ℝ³`, with the two framed points in the planes
`x = ±4`, the flat band around the graph of a smooth function `f` vanishing at `-4` and at `4` is
a relative framed link.  For `f = 0` it is the straight band from one framed point to the
other. -/
theorem isRelLink_band {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0) (h1 : f 4 = 0) :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band f) :=
  ⟨0, 1, _, _, (isRelLinkParam_slabBand_slab hf h0 h1).isRelBandSystem
    (isTransverseToBoundary_slabBand_slab hf), (bandSet_union_arcSet_slabBand f).symm⟩

/-- The straight band is a relative framed link in the slab. -/
theorem isRelLink_band_zero :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band fun _ => 0) :=
  isRelLink_band contDiff_const rfl rfl

/-- The flat band around the graph of `f` is a framing of the graph of `f`. -/
theorem isRelFramingOf_band {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0) (h1 : f 4 = 0) :
    IsRelFramingOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band f) (graph f) := by
  refine ⟨isRelLink_band hf h0 h1, 0, 1, _, _, isRelLinkParam_slabBand_slab hf h0 h1,
    (bandSet_union_arcSet_slabBand f).symm, ?_⟩
  rw [← setOf_slabBand_zero]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs0, hs1, rfl⟩
    exact Or.inr ⟨0, s, hs0, hs1, rfl⟩
  · rintro (⟨i, -⟩ | ⟨-, s, hs0, hs1, rfl⟩)
    · exact i.elim0
    · exact ⟨s, hs0, hs1, rfl⟩

/-- The straight band does not frame the empty system of curves, nor any system of curves that
misses the centre of a framed point. -/
theorem not_isRelFramingOf_band_empty :
    ¬ IsRelFramingOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band fun _ => 0) ∅ :=
  fun h => (h.inter_regionBoundary.symm.subset ⟨0, rfl⟩).1

/-- A band does not frame itself: of each end interval only the centre is on the system of
curves. -/
theorem not_isRelFramingOf_band_self :
    ¬ IsRelFramingOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band fun _ => 0)
      (SlabBand.band fun _ => 0) := by
  intro h
  have hmem : points 1 1 ∈ SlabBand.band (fun _ => (0 : ℝ)) := by
    rw [← bandSet_union_arcSet_slabBand]
    exact Or.inr ⟨0, 1, 1, zero_le_one, le_rfl, by simp, slabBand_one_right rfl 1⟩
  have hbd : points 1 1 ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab :=
    isFramedPoints_slab.2.2.2 1 1 ⟨by norm_num, le_rfl⟩
  obtain ⟨i, hi⟩ := (h.inter_regionBoundary.subset ⟨hmem, hbd⟩ :)
  have := isFramedPoints_slab.2.2.1 i 1 0 ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ hi
  exact absurd this.2 (by norm_num)

/-- The straight band does not frame the parallel line `y = 1/8`, although this line lies in the
band: the centre line of a rectangle ends at the centres of the two framed points, which lie on
the line `y = 0`. -/
theorem not_isRelFramingOf_band_parallel :
    graph (fun _ => 1 / 8) ⊆ SlabBand.band (fun _ => 0) ∧
      ¬ IsRelFramingOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band fun _ => 0)
        (graph fun _ => 1 / 8) := by
  refine ⟨fun p hp => ⟨hp.1, ?_, hp.2.2⟩, fun h => ?_⟩
  · rw [hp.2.1]
    norm_num
  · have h0 : points 0 0 1 = 1 / 8 := (h.inter_regionBoundary.symm.subset ⟨0, rfl⟩).1.2.1
    simp [points, leftPoint] at h0

/-- A real example of an isotopy.  Let `N` be a region inside the slab and `U` an open subset of
`N`.  The flat bands around the graphs of two smooth functions `f` and `g` vanishing at `-4` and
at `4` are isotopic in `N`, through the bands around the graphs of `(1 - u) f + u g`, as soon as
all these bands lie in `N` and, except for their ends, in `U`, and `N` contains all points of the
slab that are close to the two planes and at height between `-1` and `1`. -/
theorem relBandIsotopic_band_of_subset {N U : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ slab)
    (hU : IsOpen U) (hUN : U ⊆ N) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f (-4) = 0)
    (hf1 : f 4 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g (-4) = 0) (hg1 : g 4 = 0)
    (hfN : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      slabBand (fun x => (1 - u) * f x + u * g x) p ∈ N)
    (hfU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → p.1 < 1 →
      slabBand (fun x => (1 - u) * f x + u * g x) p ∈ U)
    (hNs : ∀ x : EuclideanSpace ℝ (Fin 3), 3 < |x 0| → |x 0| < 4 → |x 2| < 1 → x ∈ N) :
    RelBandIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N points (SlabBand.band f)
      (SlabBand.band g) := by
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * f q.2 + q.1 * g q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.2 := hf.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.2 := hg.comp contDiff_snd
    fun_prop
  have hu : ∀ u : ℝ, ContDiff ℝ ∞ fun x : ℝ => (1 - u) * f x + u * g x := fun u => by fun_prop
  refine ⟨0, 1, fun _ i => i.elim0, fun u _ => slabBand fun x => (1 - u) * f x + u * g x,
    fun i => i.elim0,
    fun _ => (contDiff_slabBand_family (F := fun u x => (1 - u) * f x + u * g x)
      hF).contMDiff.contMDiffOn,
    fun u hu' => (isRelLinkParam_slabBand hN hU hUN (hu u) (by rw [hf0, hg0]; ring)
      (by rw [hf1, hg1]; ring) (hfN u hu') (hfU u hu')).isRelBandSystem
        (PillarSlide.isTransverseToBoundary_slabBand hNs (hu u)), ?_, ?_⟩
  · rw [bandSet_union_arcSet_slabBand]
    congr 1
    funext x
    ring
  · rw [bandSet_union_arcSet_slabBand]
    congr 1
    funext x
    ring

/-- In the slab, the flat bands around the graphs of any two smooth functions vanishing at `-4`
and at `4` are isotopic. -/
theorem relBandIsotopic_band {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f (-4) = 0)
    (hf1 : f 4 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g (-4) = 0) (hg1 : g 4 = 0) :
    RelBandIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band f)
      (SlabBand.band g) := by
  refine relBandIsotopic_band_of_subset subset_rfl isOpen_openSlab
    (fun p hp => (le_of_lt hp : |p 0| ≤ 4)) hf hf0 hf1 hg hg0 hg1
    (fun u _ p hp => (slabBand_mem_slab_iff _ p).2 hp.1) (fun u _ p _ hp0 hp1 => ?_)
    fun _ _ h _ => le_of_lt h
  simp only [mem_ofPred_eq, slabBand_apply_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The shear `(x, y, z) ↦ (x, y, z + c · g x)` of `ℝ³`. -/
noncomputable def liftShear (g : ℝ → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  p + (c * g (p 0)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The shear does not change the first coordinate. -/
theorem liftShear_apply_zero (g : ℝ → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    liftShear g c p 0 = p 0 := by
  simp [liftShear]

/-- The shear does not change the second coordinate. -/
theorem liftShear_apply_one (g : ℝ → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    liftShear g c p 1 = p 1 := by
  simp [liftShear]

/-- The shear adds `c · g x` to the third coordinate. -/
theorem liftShear_apply_two (g : ℝ → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    liftShear g c p 2 = p 2 + c * g (p 0) := by
  simp [liftShear]

/-- The shear with the opposite coefficient is the inverse of the shear. -/
theorem liftShear_neg_liftShear (g : ℝ → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    liftShear g (-c) (liftShear g c p) = p := by
  ext i
  fin_cases i
  · show liftShear g (-c) (liftShear g c p) 0 = p 0
    rw [liftShear_apply_zero, liftShear_apply_zero]
  · show liftShear g (-c) (liftShear g c p) 1 = p 1
    rw [liftShear_apply_one, liftShear_apply_one]
  · show liftShear g (-c) (liftShear g c p) 2 = p 2
    rw [liftShear_apply_two, liftShear_apply_two, liftShear_apply_zero]
    ring

/-- The band of half-width `1/4` around the graph of `f` over `[-4, 4]`, lifted to the height
`g x` above the point `x` of the first coordinate axis. -/
def liftedBand (f g : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 4 ∧ |p 1 - f (p 0)| ≤ 1 / 4 ∧ p 2 = g (p 0)}

/-- A band that is not flat, and a real ambient isotopy.  For smooth functions `f` and `g`
vanishing at `-4` and at `4`, the band around the graph of `f` lifted to the height `g x` is
isotopic in the slab to the flat band: the shears `(x, y, z) ↦ (x, y, z + u · g x)` form an
ambient isotopy of the slab that fixes its two boundary planes. -/
theorem relBandIsotopic_band_lift {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f (-4) = 0)
    (hf1 : f 4 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g (-4) = 0) (hg1 : g 4 = 0) :
    RelBandIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band f)
      (liftedBand f g) := by
  unfold liftedBand
  have hsm : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => liftShear g q.1 q.2 := by
    have h0 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd
    exact contDiff_snd.add ((contDiff_fst.mul (hg.comp h0)).smul contDiff_const)
  have hsm' : ∀ c : ℝ, ContDiff ℝ ∞ (liftShear g c) := fun c =>
    hsm.comp (contDiff_const.prodMk contDiff_id)
  have himg : liftShear g 1 '' SlabBand.band f =
      {p | |p 0| ≤ 4 ∧ |p 1 - f (p 0)| ≤ 1 / 4 ∧ p 2 = g (p 0)} := by
    ext p
    constructor
    · rintro ⟨q, ⟨h0, h1, h2⟩, rfl⟩
      simp only [mem_ofPred_eq, liftShear_apply_zero, liftShear_apply_one, liftShear_apply_two]
      exact ⟨h0, h1, by rw [h2]; ring⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨liftShear g (-1) p, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [liftShear_apply_zero]
        exact h0
      · rw [liftShear_apply_one, liftShear_apply_zero]
        exact h1
      · rw [liftShear_apply_two, h2]
        ring
      · have := liftShear_neg_liftShear g (-1) p
        rwa [neg_neg] at this
  rw [← himg]
  refine (isRelLink_band hf hf0 hf1).relBandIsotopic_image (liftShear g) (fun u => liftShear g (-u))
    ?_ (fun u _ => (hsm' _).contMDiff) (fun u _ p => liftShear_neg_liftShear g u p)
    (fun p => ?_) (fun u _ => ?_) fun u _ p hp => ?_
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hsm.contMDiff
  · simp [liftShear]
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      show |liftShear g u q 0| ≤ 4
      rw [liftShear_apply_zero]
      exact hq
    · intro hp
      refine ⟨liftShear g (-u) p, ?_, ?_⟩
      · show |liftShear g (-u) p 0| ≤ 4
        rw [liftShear_apply_zero]
        exact hp
      · have := liftShear_neg_liftShear g (-u) p
        rwa [neg_neg] at this
  · rw [regionBoundary_of_boundaryless, frontier_slab] at hp
    have hz : g (p 0) = 0 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.1 hp with h | h <;> rw [h]
      · exact hg1
      · exact hg0
    simp [liftShear, hz]

/-- A real example of isotopic relative framed links: in the slab, the flat bands around the
graphs of any two smooth functions vanishing at `-4` and at `4` are isotopic. -/
theorem relIsotopic_band {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f (-4) = 0)
    (hf1 : f 4 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g (-4) = 0) (hg1 : g 4 = 0)
    (h : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band f))
    (h' : IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band g)) :
    RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points ⟨SlabBand.band f, h⟩
      ⟨SlabBand.band g, h'⟩ :=
  RelBandIsotopic.relIsotopic (relBandIsotopic_band hf hf0 hf1 hg hg0 hg1)

/-- The lifted band is a relative framed link in the slab. -/
theorem isRelLink_liftedBand {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f (-4) = 0)
    (hf1 : f 4 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g (-4) = 0) (hg1 : g 4 = 0) :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (liftedBand f g) :=
  (relBandIsotopic_band_lift hf hf0 hf1 hg hg0 hg1).isRelLink_right

/-- A chain of isotopies.  In the slab, the band around the graph of `f` lifted to the height
`g x` is isotopic to the band around the graph of `f'` lifted to the height `g' x`: lower the
first to its flat band, move the flat band, and lift it. -/
theorem relIsotopic_band_lift_lift {f g f' g' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f (-4) = 0)
    (hf1 : f 4 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g (-4) = 0) (hg1 : g 4 = 0)
    (hf' : ContDiff ℝ ∞ f') (hf'0 : f' (-4) = 0) (hf'1 : f' 4 = 0) (hg' : ContDiff ℝ ∞ g')
    (hg'0 : g' (-4) = 0) (hg'1 : g' 4 = 0) :
    RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points
      ⟨liftedBand f g, isRelLink_liftedBand hf hf0 hf1 hg hg0 hg1⟩
      ⟨liftedBand f' g', isRelLink_liftedBand hf' hf'0 hf'1 hg' hg'0 hg'1⟩ := by
  have e₁ := relBandIsotopic_band_lift hf hf0 hf1 hg hg0 hg1
  have e₂ := relBandIsotopic_band hf hf0 hf1 hf' hf'0 hf'1
  have e₃ := relBandIsotopic_band_lift hf' hf'0 hf'1 hg' hg'0 hg'1
  exact Relation.EqvGen.trans _ ⟨SlabBand.band f, e₁.isRelLink_left⟩ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ e₁))
    (Relation.EqvGen.trans _ ⟨SlabBand.band f', e₂.isRelLink_right⟩ _
      (Relation.EqvGen.rel _ _ e₂) (Relation.EqvGen.rel _ _ e₃))

/-- The left half of the straight band is not a relative framed link in the slab: it misses the
framed point on the right. -/
theorem not_isRelLink_half_band :
    ¬ IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points
      {p | p 0 ≤ 0 ∧ p ∈ SlabBand.band fun _ => 0} := by
  intro h
  have hsub := (h.inter_regionBoundary isFramedPoints_slab).symm.subset
  have hmem : points 1 0 ∈ ⋃ i, points i '' Icc (-1 : ℝ) 1 :=
    mem_iUnion.2 ⟨1, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h4 : points 1 0 0 ≤ 0 := (hsub hmem).1.1
  have h5 : points 1 0 0 = 4 := rightPoint_apply_zero 0
  rw [h5] at h4
  norm_num at h4

/-- A small coordinate ball of `ℝ³` above the plane `z = 0`: the standard ball shrunk by the
factor `1 / 10` and moved to the point `(0, 0, 2)`. -/
noncomputable def smallBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 2] + (1 / 10 : ℝ) • p

theorem smallBall_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : smallBall p 0 = p 0 / 10 := by
  simp [smallBall]
  ring

theorem smallBall_apply_two (p : EuclideanSpace ℝ (Fin 3)) : smallBall p 2 = 2 + p 2 / 10 := by
  simp [smallBall]
  ring

/-- The small ball is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_smallBall :
    IsOrientedBall (Manifold.Orientation.euclidean 3) smallBall := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · have : ContDiff ℝ ∞ smallBall := contDiff_const.add (contDiff_id.const_smul _)
    exact this.contMDiff
  · have hd : HasFDerivAt smallBall
        ((1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      ((hasFDerivAt_id x).const_smul (1 / 10 : ℝ)).const_add _
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hd.fderiv]
    have : ((1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).det =
        (1 / 10 : ℝ) ^ 3 := by
      simp [ContinuousLinearMap.det, LinearMap.det_smul]
    rw [this]
    norm_num
  · intro p _ q _ h
    exact smul_right_injective _ (by norm_num : (1 / 10 : ℝ) ≠ 0) (add_left_cancel h)

/-- A real example of a union with a trivial component, for a relative framed link with an arc:
a band across the slab together with a small trivial framed knot above it. -/
theorem isRelTrivialUnion_band {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0)
    (h1 : f 4 = 0) :
    IsRelTrivialUnion (Manifold.Orientation.euclidean 3) slab points (SlabBand.band f)
      (SlabBand.band f ∪ smallBall '' standardAnnulus) := by
  have harc : arcSet (fun _ : Fin 1 => slabBand f) = SlabBand.band f := by
    rw [arcSet_fin_one, image_slabBand]
    rfl
  have h := (isRelLinkParam_slabBand_slab hf h0 h1).isRelTrivialUnion
    (isTransverseToBoundary_slabBand_slab hf) isOrientedBall_smallBall (N := slab) ?_ ?_
  · rwa [harc] at h
  · refine (image_subset_iff.2 fun p hp => ?_).trans
      (interior_maximal (fun p hp => (le_of_lt hp : |p 0| ≤ 4)) isOpen_openSlab)
    have h3 := abs_le.1 (((mem_standardBall_iff p).1 hp).1)
    show |smallBall p 0| < 4
    rw [smallBall_apply_zero, abs_lt]
    constructor <;> linarith [h3.1, h3.2]
  · rw [harc, Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ hx
    have h3 := abs_le.1 (((mem_standardBall_iff p).1 hp).2.2)
    have h2 : smallBall p 2 = 0 := hx.2.2
    rw [smallBall_apply_two] at h2
    linarith [h3.1]

/-- The relation `L ⊔ O = -(A² + A⁻²) L` for a band across the slab and a small trivial framed
knot above it. -/
theorem RelSkeinModule.mk_band_union_trivial (R : Type*) [CommRing R] (A : Rˣ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0) (h1 : f 4 = 0) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) slab points R A
        (SlabBand.band f ∪ smallBall '' standardAnnulus) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3) slab points R A (SlabBand.band f)) :=
  RelSkeinModule.mk_trivialUnion _ _ _ R A (isRelTrivialUnion_band hf h0 h1)

/-- No isotopy of bands joins a band across the slab to its union with a trivial framed knot: a
smooth family of relative framed links does not create components.  The band is connected, while
its union with the knot is not. -/
theorem not_relBandIsotopic_band_union_trivial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ¬ RelBandIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab points (SlabBand.band f)
      (SlabBand.band f ∪ smallBall '' standardAnnulus) := by
  rintro ⟨n, m, b, a, -, -, hpar, hL, hL'⟩
  obtain ⟨⟨δ, hδ, hp0⟩, -⟩ := hpar 0 ⟨le_rfl, zero_le_one⟩
  have hm : 2 = 2 * m := hp0.card_eq (isFramedPoints_slab.redirect hδ)
  obtain rfl : m = 1 := by omega
  have hrect : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have harc : ∀ u ∈ Icc (0 : ℝ) 1, arcSet (a u) = a u 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro u _
    rw [← arcSet_fin_one]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
  have hcont : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (a u 0) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun u hu => by
      obtain ⟨⟨_, _, h⟩, _⟩ := hpar u hu
      exact (h.2.2.1 0).continuousOn
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no annulus: the union with the knot would be connected
    have hb : bandSet (b 1) = ∅ := by
      ext x
      simp [bandSet]
    rw [hb, empty_union, harc 1 ⟨zero_le_one, le_rfl⟩] at hL'
    have hpre : IsPreconnected (SlabBand.band f ∪ smallBall '' standardAnnulus) :=
      hL' ▸ hrect.image _ (hcont 1 ⟨zero_le_one, le_rfl⟩)
    have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have hann : tiltedBand 0 (0, 0) ∈ standardAnnulus := by
      rw [← bandSet_tiltedBand_zero]
      exact ⟨0, 0, 0, by simp, rfl⟩
    have hsubball : standardAnnulus ⊆ standardBall := by
      rw [← bandSet_tiltedBand_zero]
      rintro x ⟨-, s, t, ht, rfl⟩
      exact tiltedBand_mem_standardBall 0 ht
    have hhigh : ∀ x ∈ smallBall '' standardAnnulus, (1 : ℝ) < x 2 := by
      rintro x ⟨p, hp, rfl⟩
      have h3 := abs_le.1 (((mem_standardBall_iff p).1 (hsubball hp)).2.2)
      rw [smallBall_apply_two]
      linarith [h3.1]
    have hlow : ∀ x ∈ SlabBand.band f, x 2 < (1 : ℝ) := fun x hx => by
      rw [hx.2.2]
      exact one_pos
    have hmem0 : slabBand f (0, 0) ∈ SlabBand.band f := by
      have h := mem_image_of_mem (slabBand f) h00
      rwa [image_slabBand] at h
    obtain ⟨x, -, hxU, hxV⟩ := hpre {p | p 2 < 1} {p | 1 < p 2}
      (isOpen_lt hc2 continuous_const) (isOpen_lt continuous_const hc2)
      (union_subset (fun x hx => Or.inl (hlow x hx)) fun x hx => Or.inr (hhigh x hx))
      ⟨slabBand f (0, 0), Or.inl hmem0, hlow _ hmem0⟩
      ⟨smallBall (tiltedBand 0 (0, 0)), Or.inr (mem_image_of_mem _ hann),
        hhigh _ (mem_image_of_mem _ hann)⟩
    exact lt_asymm (show x 2 < 1 from hxU) (show 1 < x 2 from hxV)
  · -- an annulus: the band would be the union of two disjoint closed sets
    have hpre : IsPreconnected (SlabBand.band f) := by
      have h := hrect.image _ (contDiff_slabBand hf).continuous.continuousOn
      rwa [image_slabBand] at h
    have hcl1 : IsClosed (bandSet (b 0)) := by
      rw [bandSet_eq_iUnion]
      exact (isCompact_iUnion fun i => hp0.1.isCompact_band i).isClosed
    have hcl2 : IsClosed (arcSet (a 0)) := by
      rw [harc 0 ⟨le_rfl, zero_le_one⟩]
      exact (hcomp.image_of_continuousOn (hcont 0 ⟨le_rfl, zero_le_one⟩)).isClosed
    obtain ⟨x, -, ⟨i, s, t, ht, rfl⟩, ⟨j, s', t', hs0, hs1, ht', he⟩⟩ :=
      (isPreconnected_closed_iff.1 hpre) _ _ hcl1 hcl2 hL.subset
        ⟨b 0 ⟨0, hn⟩ (0, 0), hL ▸ Or.inl ⟨⟨0, hn⟩, 0, 0, by simp, rfl⟩,
          ⟨⟨0, hn⟩, 0, 0, by simp, rfl⟩⟩
        ⟨a 0 0 (0, 0), hL ▸ Or.inr (mem_arcSet _ 0 h00.1 h00.2), mem_arcSet _ 0 h00.1 h00.2⟩
    exact hp0.2.2.2.2.2.1 i j s t ht (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩ he.symm

end Slab

section Slide

open SlabBand

/-- The plateau function is `1` on `[-1, 1]`. -/
theorem plateau_eq_one {x : ℝ} (h : x * x ≤ 1) : plateau x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The plateau function vanishes where `x² ≥ 2`. -/
theorem plateau_eq_zero {x : ℝ} (h : 2 ≤ x * x) : plateau x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The plateau function takes its values in `[0, 1]`. -/
theorem plateau_mem_Icc (x : ℝ) : plateau x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The plateau function is smooth. -/
theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The third coordinate axis lies in the standard cylinder. -/
theorem axis_mem_standardCylinder (z : ℝ) :
    (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardCylinder := by
  simp [standardCylinder]

/-- The standard cylinder has radius `1/2`: the point `(1, 0, 0)` lies outside it. -/
theorem notMem_standardCylinder :
    (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ standardCylinder := by
  simp only [standardCylinder, mem_ofPred_eq, not_le]
  norm_num

/-- For `|ε| = 1`, a point of the plane at vertical distance at most `1/4` from the graph of
`ε · plateau` lies outside the closed disc of radius `1/2`. -/
theorem quarter_lt_of_abs_sub_le {ε : ℝ} (hε : |ε| = 1) {x y : ℝ}
    (h : |y - ε * plateau x| ≤ 1 / 4) : 1 / 4 < x * x + y * y := by
  rw [abs_le] at h
  by_cases hx : x * x ≤ 1
  · rw [plateau_eq_one hx, mul_one] at h
    rcases abs_eq (zero_le_one' ℝ) |>.1 hε with rfl | rfl
    · nlinarith [mul_self_nonneg x, h.1, h.2]
    · nlinarith [mul_self_nonneg x, h.1, h.2]
  · nlinarith [mul_self_nonneg y]

/-- The standard handle is convex. -/
theorem convex_standardHandle : Convex ℝ standardHandle :=
  convex_solidCylinder

/-- The standard handle contains the segment `[-1, 1]` of the third coordinate axis, its cocore,
and the unit disc of the plane `z = 0`, its core; the point `(0, 0, 2)` lies outside it. -/
theorem mem_standardHandle :
    (∀ z ∈ Icc (-1 : ℝ) 1, (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardHandle) ∧
      (∀ x y : ℝ, x * x + y * y ≤ 1 → (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardHandle) ∧
      (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) ∉ standardHandle := by
  refine ⟨fun z hz => ?_, fun x y h => ?_, ?_⟩
  · simpa [standardHandle] using abs_le.2 hz
  · simpa [standardHandle] using h
  · simp [standardHandle]

section Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- A 2-handle is compact. -/
theorem IsTwoHandle.isCompact {N h γ : Set W} (hh : IsTwoHandle I N h γ) : IsCompact h := by
  obtain ⟨-, η, hη, -, -, rfl, -, -⟩ := hh
  exact isCompact_standardHandle.image_of_continuousOn hη.continuousOn

/-- The attaching curve of a 2-handle lies in the handle and in the region. -/
theorem IsTwoHandle.subset_inter {N h γ : Set W} (hh : IsTwoHandle I N h γ) : γ ⊆ h ∩ N := by
  obtain ⟨-, η, -, -, -, -, hA, rfl⟩ := hh
  rw [hA]
  exact image_mono fun p hp => ⟨hp.1, by rw [hp.2]; simp⟩

/-- A 2-handle meets the region only in boundary points of the region: the attaching annulus
lies in the frontier of the region. -/
theorem IsTwoHandle.inter_subset_frontier {N h γ : Set W} (hh : IsTwoHandle I N h γ) :
    h ∩ N ⊆ frontier N := by
  obtain ⟨-, η, hη, -, hinj, rfl, hA, -⟩ := hh
  intro x hx
  refine ⟨subset_closure hx.2, fun hint => ?_⟩
  rw [hA] at hx
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hx
  set u : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, 0] with hu
  have hc0 : ∀ t : ℝ, (p + (t - 1) • u) 0 = t * p 0 := fun t => by
    simp [hu]; ring
  have hc1 : ∀ t : ℝ, (p + (t - 1) • u) 1 = t * p 1 := fun t => by
    simp [hu]; ring
  have hc2 : ∀ t : ℝ, (p + (t - 1) • u) 2 = p 2 := fun t => by
    simp [hu]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p + (t - 1) • u ∈ standardHandle := by
    rintro t ⟨ht0, ht1⟩
    refine ⟨?_, by rw [hc2]; exact hp2⟩
    rw [hc0, hc1]
    nlinarith [mul_nonneg ht0 ht0]
  have hcont : ContinuousOn (fun t : ℝ => η (p + (t - 1) • u)) (Icc 0 1) :=
    hη.continuousOn.comp (by fun_prop) hmem
  have hone : p + ((1 : ℝ) - 1) • u = p := by simp
  have hw : ContinuousWithinAt (fun t : ℝ => η (p + (t - 1) • u)) (Ico 0 1) 1 :=
    (hcont.continuousWithinAt (right_mem_Icc.2 zero_le_one)).mono Ico_subset_Icc_self
  have hint' : interior N ∈ nhds (η (p + ((1 : ℝ) - 1) • u)) := by
    rw [hone]
    exact isOpen_interior.mem_nhds hint
  have : (nhdsWithin (1 : ℝ) (Ico 0 1)).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT zero_lt_one]
    infer_instance
  obtain ⟨t, htN, ht⟩ := ((hw.tendsto.eventually hint').and eventually_mem_nhdsWithin).exists
  have hxN : η (p + (t - 1) • u) ∈ η '' standardHandle ∩ N :=
    ⟨mem_image_of_mem η (hmem t (Ico_subset_Icc_self ht)), interior_subset htN⟩
  rw [hA] at hxN
  obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hxN
  have := hinj ⟨hq1.le, hq2⟩ (hmem t (Ico_subset_Icc_self ht)) hq
  rw [this, hc0, hc1] at hq1
  nlinarith [ht.1, ht.2, mul_nonneg ht.1 ht.1]

/-- The attaching curve of a 2-handle lies on the boundary of the region. -/
theorem IsTwoHandle.subset_regionBoundary {N h γ : Set W} (hh : IsTwoHandle I N h γ) :
    γ ⊆ regionBoundary I N :=
  fun _ hx => Or.inl (hh.inter_subset_frontier (hh.subset_inter hx))

/-- A 2-handle is not contained in the region it is attached to, and it does meet it. -/
theorem IsTwoHandle.not_subset {N h γ : Set W} (hh : IsTwoHandle I N h γ) :
    ¬ h ⊆ N ∧ (h ∩ N).Nonempty := by
  obtain ⟨-, η, -, -, hinj, rfl, hA, -⟩ := hh
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardHandle := by simp [standardHandle]
  have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ |p 2| ≤ 1} := by simp
  refine ⟨fun hsub => ?_, ⟨η !₂[1, 0, 0], ?_⟩⟩
  · have hmem : η 0 ∈ η '' standardHandle ∩ N :=
      ⟨mem_image_of_mem η h0, hsub (mem_image_of_mem η h0)⟩
    rw [hA] at hmem
    obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hmem
    have := hinj ⟨hq1.le, hq2⟩ h0 hq
    rw [this] at hq1
    simp at hq1
  · rw [hA]
    exact mem_image_of_mem η h1

/-- The attaching curve of a 2-handle is a simple closed curve. -/
theorem IsTwoHandle.isSimpleClosedCurve {N h γ : Set W}
    (hh : IsTwoHandle I N h γ) : Surface.IsSimpleClosedCurve γ := by
  obtain ⟨-, η, hη, -, hinj, -, -, rfl⟩ := hh
  have hmem : ∀ z : Circle, (!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} := by
    intro z
    have h1 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      have := Circle.normSq_coe z
      rwa [Complex.normSq_apply] at this
    simpa using h1
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} ⊆
      standardHandle := fun p hp => ⟨hp.1.le, by rw [hp.2]; simp⟩
  have hcont : Continuous fun z : Circle =>
      (!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  have hc : Continuous fun z : Circle => η !₂[(z : ℂ).re, (z : ℂ).im, 0] :=
    hη.continuousOn.comp_continuous hcont fun z => hsub (hmem z)
  have hrange : range (fun z : Circle => η !₂[(z : ℂ).re, (z : ℂ).im, 0]) =
      η '' {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, hmem z, rfl⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨⟨⟨q 0, q 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩, congrArg η ?_⟩
      · rw [Complex.norm_def, Complex.normSq_mk, hq1, Real.sqrt_one]
      · ext i
        fin_cases i
        · simp
        · simp
        · simpa using hq2.symm
  rw [← hrange]
  refine Surface.isSimpleClosedCurve_range_of_injective ⟨_, hc⟩ fun z w hzw => ?_
  have h3 := hinj (hsub (hmem z)) (hsub (hmem w)) hzw
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h3
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Circle.ext (Complex.ext h0 h1)

/-- A 2-handle is attached only in dimension three: the handle `D² × [-1, 1]` has the dimension
of the manifold. -/
theorem IsTwoHandleAttachment.finrank_eq {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') : Module.finrank ℝ E = 3 :=
  ha.1.1

/-- The attaching map of a handle attachment goes into the boundary: the annulus in which the
handle meets the region, and the attaching curve on it, lie on the boundary of the region. -/
theorem IsTwoHandleAttachment.inter_subset_regionBoundary {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') :
    h ∩ N ⊆ regionBoundary I N ∧ γ ⊆ regionBoundary I N :=
  ⟨fun _ hx => Or.inl (ha.1.inter_subset_frontier hx), ha.1.subset_regionBoundary⟩

/-- Attaching a 2-handle determines the result: two regions obtained from the same region by
attaching the same handle coincide. -/
theorem IsTwoHandleAttachment.unique {N h γ N₁ N₂ : Set W}
    (h₁ : IsTwoHandleAttachment I N h γ N₁) (h₂ : IsTwoHandleAttachment I N h γ N₂) : N₁ = N₂ :=
  h₁.2.trans h₂.2.symm

/-- Attaching a 2-handle enlarges the region strictly. -/
theorem IsTwoHandleAttachment.ssubset {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') : N ⊂ N' := by
  obtain ⟨hh, rfl⟩ := ha
  exact ⟨subset_union_left, fun hsub => hh.not_subset.1 (subset_union_right.trans hsub)⟩

/-- What attaching a 2-handle adds to the region is a copy of the product of the open unit disc
with `[-1, 1]`: the handle without its attaching annulus, whose middle circle is the attaching
curve. -/
theorem IsTwoHandleAttachment.exists_diff_eq {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') :
    ∃ η : EuclideanSpace ℝ (Fin 3) → W, ContinuousOn η standardHandle ∧ InjOn η standardHandle ∧
      N' \ N = η '' {p | p 0 * p 0 + p 1 * p 1 < 1 ∧ |p 2| ≤ 1} ∧
      γ = η '' {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} := by
  obtain ⟨⟨-, η, hη, -, hinj, rfl, hA, hγ⟩, rfl⟩ := ha
  refine ⟨η, hη.continuousOn, hinj, ?_, hγ⟩
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ |p 2| ≤ 1} ⊆
      standardHandle := fun p hp => ⟨hp.1.le, hp.2⟩
  rw [union_sdiff_left, ← sdiff_self_inter, hA, ← hinj.image_sdiff_subset hsub]
  congr 1
  ext p
  simp only [standardHandle, mem_sdiff, mem_ofPred_eq, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨lt_of_le_of_ne h1 fun h => h3 h h2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.le, h2⟩, fun h => absurd h h1.ne⟩

/-- Attaching a 2-handle to a compact region gives a compact region. -/
theorem IsTwoHandleAttachment.isCompact {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') (hN : IsCompact N) : IsCompact N' := by
  obtain ⟨hh, rfl⟩ := ha
  exact hN.union hh.isCompact

/-- Attaching a 2-handle to a closed region gives a closed region. -/
theorem IsTwoHandleAttachment.isClosed {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') (hN : IsClosed N) : IsClosed N' := by
  obtain ⟨hh, rfl⟩ := ha
  exact hN.union hh.isCompact.isClosed

/-- The region with the handle attached is glued from the region and the handle: for a closed
region, a map is continuous on the result if and only if it is continuous on the region and on
the handle. -/
theorem IsTwoHandleAttachment.continuousOn_iff {X : Type*} [TopologicalSpace X]
    {N h γ N' : Set W} (ha : IsTwoHandleAttachment I N h γ N') (hN : IsClosed N) (f : W → X) :
    ContinuousOn f N' ↔ ContinuousOn f N ∧ ContinuousOn f h := by
  obtain ⟨hh, rfl⟩ := ha
  exact ⟨fun hf => ⟨hf.mono subset_union_left, hf.mono subset_union_right⟩,
    fun hf => hf.1.union_of_isClosed hf.2 hN hh.isCompact.isClosed⟩

/-- **The handle is attached to the boundary of the manifold.**  If the region `N` is a 3-manifold
with boundary, as in the source, then the annulus `h ∩ N` in which the handle meets it lies in the
boundary of the manifold `N`, without a further condition. -/
theorem IsTwoHandleAttachment.inter_subset_boundary {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') (hN : TopManifold.IsTopologicalManifold 3 N) :
    h ∩ N ⊆ Subtype.val '' TopManifold.boundary 3 N := fun x hx =>
  ⟨⟨x, hx.2⟩, FurtherTheory.TwoHandle.mem_boundary_of_isTwoHandle ha.1 hN ⟨x, hx.2⟩ hx.1, rfl⟩

/-- **The handle attachments of the source.**  Let the closed region `N` be a 3-manifold with
boundary, and let `N'` be obtained from `N` by attaching a 2-handle along `γ`.  Then `N'` is the
adjunction space `N ∪_f D² × D¹` of an embedding `f` of `∂D² × D¹` in the boundary of the manifold
`N` which carries the middle circle onto `γ`: the quotient of the disjoint union of `N` and
`D² × D¹` by the relation `r` that identifies each point of `∂D² × D¹` with its image under `f`. -/
theorem IsTwoHandleAttachment.exists_homeomorph_adjunction {N h γ N' : Set W}
    (ha : IsTwoHandleAttachment I N h γ N') (hN : TopManifold.IsTopologicalManifold 3 N)
    (hNc : IsClosed N) :
    ∃ f : Circle × Icc (-1 : ℝ) 1 → N, Topology.IsEmbedding f ∧
      range f ⊆ TopManifold.boundary 3 N ∧ γ = {x | ∃ a, (a.2 : ℝ) = 0 ∧ (f a : W) = x} ∧
      ∀ r : N ⊕ Metric.closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 →
          N ⊕ Metric.closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → Prop,
        (∀ x y, r x y ↔ ∃ a q, x = Sum.inl (f a) ∧ y = Sum.inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2) →
        ∃ e : Quot r ≃ₜ N', ∀ x : N, (e (Quot.mk r (Sum.inl x)) : W) = x := by
  obtain ⟨hh, rfl⟩ := ha
  obtain ⟨-, η, hη⟩ := id hh
  obtain ⟨f, hf, hfh, hγ, he⟩ := FurtherTheory.TwoHandle.exists_homeomorph_adjunction hNc hη
  refine ⟨f, hf, ?_, hγ, he⟩
  rintro _ ⟨a, rfl⟩
  exact FurtherTheory.TwoHandle.mem_boundary_of_isTwoHandle hh hN (f a) (hfh a)

end Handle

/-- The rescaling `pillarMap` carries the standard handle onto the pillar: the part of the
standard cylinder inside the standard ball. -/
theorem image_pillarMap_standardHandle :
    pillarMap '' standardHandle = standardBall ∩ standardCylinder := by
  rw [image_pillarMap]
  ext q
  simp only [standardHandle, standardCylinder, mem_ofPred_eq, mem_inter_iff, mem_standardBall_iff,
    pillarInv_apply_zero, pillarInv_apply_one, pillarInv_apply_two]
  rw [abs_div, abs_of_pos (zero_lt_three' ℝ), div_le_one (zero_lt_three' ℝ)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 1)], by nlinarith [mul_self_nonneg (q 1)]⟩,
      abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 0)], by nlinarith [mul_self_nonneg (q 0)]⟩, h2⟩,
      by linarith⟩
  · rintro ⟨⟨-, -, h2⟩, h1⟩
    exact ⟨by linarith, h2⟩

/-- A real example of a 2-handle.  In `ℝ³` let the region be the slab with the open cylinder
about the third coordinate axis removed.  The pillar, the part of the closed cylinder inside the
standard ball, is a 2-handle attached to this region along the circle of radius `1/2` in the
plane `z = 0`. -/
theorem isTwoHandle_pillar :
    IsTwoHandle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} := by
  refine ⟨finrank_euclideanSpace_fin, pillarMap, contDiff_pillarMap.contMDiff.contMDiffOn,
    fun p hp => ?_, (Function.LeftInverse.injective pillarInv_pillarMap).injOn,
    image_pillarMap_standardHandle.symm, ?_, ?_⟩
  · exact injective_mfderivWithin_pillarMap hp
  · rw [image_pillarMap]
    ext q
    simp only [standardCylinder, pierced, mem_ofPred_eq, mem_inter_iff, mem_standardBall_iff,
      pillarInv_apply_zero, pillarInv_apply_one, pillarInv_apply_two]
    rw [abs_div, abs_of_pos (zero_lt_three' ℝ), div_le_one (zero_lt_three' ℝ)]
    constructor
    · rintro ⟨⟨⟨-, -, h2⟩, h1⟩, -, h3⟩
      exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      have h0 : |q 0| ≤ 3 :=
        abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 1)], by nlinarith [mul_self_nonneg (q 1)]⟩
      exact ⟨⟨⟨h0, abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 0)],
        by nlinarith [mul_self_nonneg (q 0)]⟩, h2⟩, by linarith⟩, h0.trans (by norm_num),
        by linarith⟩
  · rw [image_pillarMap]
    ext q
    simp only [mem_ofPred_eq, pillarInv_apply_zero, pillarInv_apply_one, pillarInv_apply_two]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by rw [h2, zero_div]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩

/-- The infinite closed cylinder is not a 2-handle attached to the pierced slab, along any curve:
it is not compact. -/
theorem not_isTwoHandle_standardCylinder (γ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsTwoHandle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced standardCylinder γ := by
  intro hh
  obtain ⟨M, hM⟩ := (hh.isCompact.image (continuous_apply 2)).bddAbove
  have hmem : (!₂[0, 0, M + 1] : EuclideanSpace ℝ (Fin 3)) ∈ standardCylinder :=
    axis_mem_standardCylinder _
  have := hM (mem_image_of_mem _ hmem)
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  linarith

/-- The pillar is not attached to the pierced slab along the unit circle of the plane `z = 0`,
which lies off the pillar. -/
theorem not_isTwoHandle_pillar_unit_circle :
    ¬ IsTwoHandle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} := by
  intro hh
  have hmem : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} := by simp
  exact notMem_standardCylinder (hh.subset_inter hmem).1.2

/-- A handle that lies in the region is not attached to it: once the hole is filled, the pillar
is not a 2-handle on the slab. -/
theorem not_isTwoHandle_pillar_slab :
    ¬ IsTwoHandle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} := fun hh =>
  hh.not_subset.1 fun p hp => ((mem_standardBall_iff p).1 hp.1).1.trans (by norm_num)

/-- The pierced slab together with the pillar is the slab without the two ends of the open
cylinder, beyond the heights `3` and `-3`. -/
theorem pierced_union_pillar :
    pierced ∪ standardBall ∩ standardCylinder =
      {p | |p 0| ≤ 4 ∧ (1 / 4 ≤ p 0 * p 0 + p 1 * p 1 ∨ |p 2| ≤ 3)} := by
  ext p
  simp only [pierced, standardCylinder, mem_union, mem_inter_iff, mem_ofPred_eq,
    mem_standardBall_iff]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨⟨h0, -, h2⟩, h1⟩)
    · exact ⟨h0, Or.inl h1⟩
    · exact ⟨h0.trans (by norm_num), Or.inr h2⟩
  · rintro ⟨h0, h1 | h2⟩
    · exact Or.inl ⟨h0, h1⟩
    · by_cases hc : p 0 * p 0 + p 1 * p 1 ≤ 1 / 4
      · exact Or.inr ⟨⟨abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 1)],
          by nlinarith [mul_self_nonneg (p 1)]⟩, abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 0)],
          by nlinarith [mul_self_nonneg (p 0)]⟩, h2⟩, hc⟩
      · exact Or.inl ⟨h0, (not_le.1 hc).le⟩

/-- A real example of a 2-handle attachment.  Attaching the pillar to the pierced slab along the
circle of radius `1/2` in the plane `z = 0` fills the hole between the heights `-3` and `3`: the
result is the slab without the two ends of the open cylinder. -/
theorem isTwoHandleAttachment_pillar :
    IsTwoHandleAttachment 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced
      (standardBall ∩ standardCylinder) {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0}
      {p | |p 0| ≤ 4 ∧ (1 / 4 ≤ p 0 * p 0 + p 1 * p 1 ∨ |p 2| ≤ 3)} :=
  ⟨isTwoHandle_pillar, pierced_union_pillar.symm⟩

/-- The attaching circle of the pillar, which lies on the boundary of the pierced slab, lies in
the interior of the pierced slab with the pillar attached. -/
theorem pillar_circle_subset_interior :
    {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} ⊆
      interior {p | |p 0| ≤ 4 ∧ (1 / 4 ≤ p 0 * p 0 + p 1 * p 1 ∨ |p 2| ≤ 3)} := by
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ |p 2| < 3} :=
    (isOpen_lt (continuous_abs.comp (SlabBand.continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (SlabBand.continuous_apply 2)) continuous_const)
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ |p 2| < 3} ⊆
      {p | |p 0| ≤ 4 ∧ (1 / 4 ≤ p 0 * p 0 + p 1 * p 1 ∨ |p 2| ≤ 3)} :=
    fun q hq => ⟨hq.1.le, Or.inr hq.2.le⟩
  refine fun p hp => interior_maximal hsub hU ⟨?_, ?_⟩
  · exact abs_lt.2 ⟨by nlinarith [mul_self_nonneg (p 1), hp.1], by
      nlinarith [mul_self_nonneg (p 1), hp.1]⟩
  · rw [hp.2]
    norm_num

/-- The slab is not obtained from the pierced slab by attaching the pillar: the pillar fills the
hole only between the heights `-3` and `3`. -/
theorem not_isTwoHandleAttachment_pillar_slab :
    ¬ IsTwoHandleAttachment 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced
      (standardBall ∩ standardCylinder) {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} slab := by
  intro ha
  have hmem : (!₂[0, 0, 5] : EuclideanSpace ℝ (Fin 3)) ∈ slab := by simp [slab]
  rw [ha.unique isTwoHandleAttachment_pillar] at hmem
  have := hmem.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at this
  norm_num at this

/-- The pierced slab and the infinite closed cylinder together are the slab. -/
theorem pierced_union_standardCylinder : pierced ∪ standardCylinder = slab := by
  ext p
  simp only [pierced, standardCylinder, slab, mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 1)], by nlinarith [mul_self_nonneg (p 1)]⟩
  · intro h
    by_cases hc : p 0 * p 0 + p 1 * p 1 ≤ 1 / 4
    · exact Or.inr hc
    · exact Or.inl ⟨h, (not_le.1 hc).le⟩

/-- Filling the whole hole is not a handle attachment: the slab is the union of the pierced slab
and the infinite closed cylinder, but it is not obtained from the pierced slab by attaching this
cylinder, along any curve, since a handle is compact. -/
theorem not_isTwoHandleAttachment_standardCylinder (γ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsTwoHandleAttachment 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced standardCylinder γ slab :=
  fun ha => not_isTwoHandle_standardCylinder γ ha.1

/-- Attaching must add something: the slab is the union of the slab and the pillar, but it is not
obtained from itself by attaching the pillar. -/
theorem not_isTwoHandleAttachment_slab_pillar :
    ¬ IsTwoHandleAttachment 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab
      (standardBall ∩ standardCylinder) {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} slab :=
  fun ha => ha.ssubset.2 subset_rfl

/-- The dimension matters: in `ℝ⁴` a copy of `D² × [-1, 1]` is a thin slab and not a handle, and
no region is obtained from another by attaching a 2-handle. -/
theorem not_isTwoHandleAttachment_euclideanSpace_four
    (N h γ N' : Set (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsTwoHandleAttachment 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) N h γ N' := fun ha => by
  have h4 := ha.finrank_eq
  rw [finrank_euclideanSpace_fin] at h4
  omega

section DiscHandle

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]

/-- The handle of Theorem 3.10 (b): for a smooth embedding `D` of the plane in a surface `F`, the
closed disc times `[3/4, 1]` is a 2-handle attached to the complement of the open disc times
`[0, 1]` along the boundary circle of the disc at height `7/8`. -/
theorem isTwoHandle_disc_prod [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsTwoHandle (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) :=
  isTwoHandle_dent hJ hD

/-- The handle attachment of Theorem 3.10 (b): for a smooth embedding `D` of the plane in a
surface `F`, attaching the closed disc times `[3/4, 1]` to the complement of the open disc times
`[0, 1]`, along the boundary circle of the disc at height `7/8`, gives `F × [0, 1]` without the
open disc times `[0, 3/4)`. -/
theorem isTwoHandleAttachment_disc_prod [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2) {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsTwoHandleAttachment (J.prod (𝓡∂ 1))
      ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8})
      {x | x.1 ∉ D '' Metric.ball 0 1 ∨ 3 / 4 ≤ (x.2 : ℝ)} := by
  refine ⟨isTwoHandle_disc_prod hJ hD, ?_⟩
  ext ⟨x, t⟩
  simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx : x ∈ D '' Metric.ball 0 1
      · exact Or.inr ⟨image_mono Metric.ball_subset_closedBall hx, h⟩
      · exact Or.inl hx
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.2

/-- **A 2-handle adds the relations of sliding over it** (Przytycki, Proposition 3.9 (b) and
Theorem 3.10 (b)).  Let `N'` be obtained from the complement `N` of the open disc times `[0, 1]` by
attaching the closed disc times `[3/4, 1]` as a 2-handle, with framed points on the boundary circle
of the disc below the handle.  Then the relative skein module of `N'` is the quotient of the one of
`N` by the differences `[L] - [L']` for which `L'` is `L` with an arc slid over the handle. -/
theorem IsTwoHandleAttachment.exists_linearEquiv_disc_prod [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2) {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N h γ N' : Set (F × unitInterval)}
    (hN : N = (D '' Metric.ball 0 1)ᶜ ×ˢ univ)
    (hh : h = (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
    (hγ : γ = (D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8})
    (ha : IsTwoHandleAttachment (J.prod (𝓡∂ 1)) N h γ N')
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval)) {k : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval} (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) N ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : (RelSkeinModule o N ξ R A ⧸ Submodule.span R {x | ∃ L L', IsArcSlide o N h γ ξ L L' ∧
        x = RelSkeinModule.mk o N ξ R A L - RelSkeinModule.mk o N ξ R A L'}) ≃ₗ[R]
          RelSkeinModule o N' ξ R A,
      ∀ L, IsRelLink (J.prod (𝓡∂ 1)) N ξ L →
        e (Submodule.Quotient.mk (RelSkeinModule.mk o N ξ R A L)) =
          RelSkeinModule.mk o N' ξ R A L := by
  subst hN hh hγ
  obtain ⟨M, hM, -, he⟩ :=
    FurtherNotions.TransverseEnds.exists_isTwoHandleAttachment_linearEquiv hJ hD o R A
  rw [ha.2, ← hM.2]
  exact (he k ξ hξ hc).2

/-- A thickened surface is obtained from the thickening of the surface without an open disc by
attaching a 2-handle: for a smooth embedding `D` of the plane in a surface `F`, attaching the closed
disc times `[0, 1]` to the complement of the open disc times `[0, 1]`, along the boundary circle of
the disc at height `1/2`, gives the whole of `F × [0, 1]`. -/
theorem isTwoHandleAttachment_disc_prod_univ [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2) {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsTwoHandleAttachment (J.prod (𝓡∂ 1))
      ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ (univ : Set unitInterval))
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 1 / 2}) univ :=
  FurtherTheory.TwoHandle.isTwoHandleAttachment_disc_prod_univ hJ hD

/-- The circle `∂D² × {1/2}`, on which Theorem 3.10 (b) places the framed points, lies on the
boundary of the complement of the open disc times `[0, 1]` and on the boundary of this region
with the handle attached, `F × [0, 1]` without the open disc times `[0, 3/4)`. -/
theorem disc_prod_circle_subset_regionBoundary {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Continuous D) (hinj : Function.Injective D) :
    (D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 1 / 2} ⊆
      regionBoundary (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval)) ∩
        regionBoundary (J.prod (𝓡∂ 1))
          {x : F × unitInterval | x.1 ∉ D '' Metric.ball 0 1 ∨ 3 / 4 ≤ (x.2 : ℝ)} := by
  have key : ∀ (S : Set (F × unitInterval)) (c : ℝ → F × unitInterval), Continuous c →
      c 1 ∈ S → (∀ r ∈ Ico (0 : ℝ) 1, c r ∉ S) → c 1 ∈ frontier S := by
    intro S c hc h1 h
    refine ⟨subset_closure h1, fun hint => ?_⟩
    have : (nhdsWithin (1 : ℝ) (Ico 0 1)).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT zero_lt_one]
      infer_instance
    have hw : ContinuousWithinAt c (Ico 0 1) 1 := hc.continuousAt.continuousWithinAt
    obtain ⟨r, hr, hr'⟩ := ((hw.tendsto.eventually (isOpen_interior.mem_nhds hint)).and
      eventually_mem_nhdsWithin).exists
    exact h r hr' (interior_subset hr)
  rintro ⟨_, t⟩ ⟨⟨u, hu, rfl⟩, ht⟩
  have ht' : (t : ℝ) = 1 / 2 := ht
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  have hc : Continuous fun r : ℝ => ((D (r • u), t) : F × unitInterval) :=
    (hD.comp (continuous_id.smul continuous_const)).prodMk continuous_const
  have hout : D ((1 : ℝ) • u) ∉ D '' Metric.ball 0 1 := by
    rintro ⟨v, hv, hvu⟩
    rw [one_smul] at hvu
    rw [hinj hvu, mem_ball_zero_iff, hu1] at hv
    exact lt_irrefl _ hv
  have hin : ∀ r ∈ Ico (0 : ℝ) 1, D (r • u) ∈ D '' Metric.ball 0 1 := fun r hr =>
    mem_image_of_mem D (by
      rw [mem_ball_zero_iff, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2)
  have h1 : ((D u, t) : F × unitInterval) =
      (fun r : ℝ => ((D (r • u), t) : F × unitInterval)) 1 := by
    simp
  rw [h1]
  refine ⟨Or.inl (key _ _ hc ?_ fun r hr h => ?_), Or.inl (key _ _ hc ?_ fun r hr h => ?_)⟩
  · exact ⟨hout, mem_univ _⟩
  · exact h.1 (hin r hr)
  · exact Or.inl hout
  · rcases h with h | h
    · exact h (hin r hr)
    · have h' : (3 / 4 : ℝ) ≤ (t : ℝ) := h
      rw [ht'] at h'
      norm_num at h'

/-- The framed points of Theorem 3.10 (b) are framed points of the manifold with the handle
attached: framed points of the complement of the open disc times `[0, 1]` that lie on the circle
`∂D² × {1/2}` are framed points of `F × [0, 1]` without the open disc times `[0, 3/4)`. -/
theorem isFramedPoints_disc_prod_attachment [T2Space F] [IsManifold J ∞ F]
    {D : EuclideanSpace ℝ (Fin 2) → F} (hD : Continuous D) (hinj : Function.Injective D) {k : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1))
      ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval)) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) = 1 / 2) :
    IsFramedPoints (J.prod (𝓡∂ 1))
      {x : F × unitInterval | x.1 ∉ D '' Metric.ball 0 1 ∨ 3 / 4 ≤ (x.2 : ℝ)} ξ := by
  obtain ⟨h1, h2, h3, -⟩ := hξ
  exact ⟨h1, h2, h3, fun i t ht =>
    (disc_prod_circle_subset_regionBoundary hD hinj ⟨(hc i t ht).1, (hc i t ht).2⟩).2⟩

end DiscHandle

end Slide

section ArcSlide

open SlabBand

/-- The cocore lies in the standard handle, contains its centre and misses the attaching
annulus. -/
theorem standardCocore_spec :
    standardCocore ⊆ standardHandle ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardCocore ∧
      Disjoint standardCocore {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ |p 2| ≤ 1} := by
  refine ⟨standardCocore_subset, by simp [standardCocore], ?_⟩
  rw [Set.disjoint_left]
  rintro p ⟨h0, h1, -⟩ ⟨h, -⟩
  simp [h0, h1] at h

/-- The centre lines of a parametrisation lie on its bands and rectangles. -/
theorem relCoreSet_subset_sweep {W : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) : relCoreSet b a ⊆ bandSet b ∪ arcSet a :=
  relCoreSet_subset b a

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N h γ N' : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- Framed points on the boundary of a region off a 2-handle are framed points on the boundary of
the region with the handle attached, and the two regions agree near them. -/
theorem IsTwoHandleAttachment.isFramedPoints (ha : IsTwoHandleAttachment I N h γ N')
    (hξ : IsFramedPoints I N ξ) (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) :
    IsFramedPoints I N' ξ ∧ ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N' := by
  obtain ⟨hh, rfl⟩ := ha
  refine ⟨FurtherTheory.TwoHandle.isFramedPoints_union hh.isCompact.isClosed hξ hξh,
    fun i t ht => ?_⟩
  filter_upwards [hh.isCompact.isClosed.isOpen_compl.mem_nhds (hξh i t ht)] with x hx
  exact propext ⟨Or.inl, fun h => h.resolve_right hx⟩

/-- The inclusion of a region in the region with a 2-handle attached off the framed points induces a
linear map of relative skein modules, which sends the class of each relative framed link in the
region to its class in the region with the handle. -/
theorem IsTwoHandleAttachment.exists_map (ha : IsTwoHandleAttachment I N h γ N')
    (o : Manifold.Orientation I W) (hξ : IsFramedPoints I N ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : RelSkeinModule o N ξ R A →ₗ[R] RelSkeinModule o N' ξ R A, ∀ L : Set W,
      IsRelLink I N ξ L → f (RelSkeinModule.mk o N ξ R A L) = RelSkeinModule.mk o N' ξ R A L :=
  RelSkeinModule.exists_map_of_subset o ha.ssubset.1 (ha.isFramedPoints hξ hξh).1
    (ha.isFramedPoints hξ hξh).2 R A

/-- **The epimorphism `i_*`.**  Let the closed region `N` be a 3-manifold with boundary, with framed
points on its boundary, and let `N'` be obtained from `N` by attaching a 2-handle `h` outside these
points.  Then the inclusion of `N` in `N'` induces a surjective linear map of relative skein
modules, because every relative framed link of `N'` is isotopic to one that misses the handle. -/
theorem IsTwoHandleAttachment.exists_surjective_map (ha : IsTwoHandleAttachment I N h γ N')
    (hN : TopManifold.IsTopologicalManifold 3 N) (hNc : IsClosed N) (o : Manifold.Orientation I W)
    (hξ : IsFramedPoints I N ξ) (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ f : RelSkeinModule o N ξ R A →ₗ[R] RelSkeinModule o N' ξ R A, Function.Surjective f ∧
      ∀ L : Set W, IsRelLink I N ξ L →
        f (RelSkeinModule.mk o N ξ R A L) = RelSkeinModule.mk o N' ξ R A L := by
  obtain ⟨hh, rfl⟩ := ha
  exact ⟨_, FurtherTheory.TwoHandle.surjective_inclusion_of_isTwoHandle hh hNc hN hξ hξh o R A,
    fun _ hL => IsEnlargement.inclusion_mk o R A _ hL⟩

/-- The centre lines through which a slide meets the cocore are the system of curves that the
link frames. -/
theorem IsRelLinkParam.isRelFramingOf_relCoreSet {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (ht : IsTransverseToBoundary I N a) :
    IsRelFramingOf I N ξ (bandSet b ∪ arcSet a) (relCoreSet b a) :=
  ⟨⟨n, m, b, a, h.isRelBandSystem ht, rfl⟩, n, m, b, a, h, rfl, rfl⟩

/-- An arc slide is a slide over a 2-handle attached along the given curve. -/
theorem IsArcSlide.isTwoHandle {o : Manifold.Orientation I W} {L L' : Set W}
    (hs : IsArcSlide o N h γ ξ L L') : IsTwoHandle I N h γ :=
  hs.1.1

/-- A handle is a 2-handle exactly when the manifold has dimension three and some map presents
the handle in the sense of the definition of an arc slide. -/
theorem isTwoHandle_iff_exists_isHandleParam :
    IsTwoHandle I N h γ ↔ Module.finrank ℝ E = 3 ∧ ∃ η, IsHandleParam I N h γ η :=
  Iff.rfl

/-- **Slides give isotopies.**  If `L'` is obtained from the relative framed link `L` in the
region `N` by sliding an arc over the 2-handle `h`, then `L` and `L'` are isotopic in the region
`N ∪ h` with the handle attached, with the ends held on the framed points. -/
theorem IsArcSlide.relBandIsotopic_union {o : Manifold.Orientation I W} {L L' : Set W}
    (hs : IsArcSlide o N h γ ξ L L') : RelBandIsotopic I (N ∪ h) ξ L L' := by
  obtain ⟨-, -, -, -, -, n, m, b, a, hb, ha, hp, hL, hL', -⟩ := hs
  exact ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩

/-- **Handle slidings yield relations.**  If `L'` is obtained from the relative framed link `L`
in the region `N` by sliding an arc over the 2-handle `h`, then `L` and `L'` have the same class
in the relative skein module of the region `N ∪ h` with the handle attached. -/
theorem IsArcSlide.mk_union_eq {o : Manifold.Orientation I W} {L L' : Set W}
    (hs : IsArcSlide o N h γ ξ L L') (R : Type*) [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk o (N ∪ h) ξ R A L = RelSkeinModule.mk o (N ∪ h) ξ R A L' :=
  RelSkeinModule.mk_eq_of_relBandIsotopic o (N ∪ h) ξ R A hs.relBandIsotopic_union

/-- **The map of Theorem 3.10 (b).**  Let the region `N'` be obtained from the region `N` by
attaching the 2-handle `h` along `γ` off the framed points on the boundary of `N`.  Then the
inclusion induces a linear map from the quotient of the relative skein module of `N` by the
submodule generated by all differences `[L] - [L']`, where `L'` is obtained from `L` by sliding
an arc over the handle, to the relative skein module of `N'`, which sends the class of each
relative framed link in `N` to its class in `N'`. -/
theorem IsTwoHandleAttachment.exists_map_quotient (ha : IsTwoHandleAttachment I N h γ N')
    (o : Manifold.Orientation I W) (hξ : IsFramedPoints I N ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : (RelSkeinModule o N ξ R A ⧸ Submodule.span R {x | ∃ L L', IsArcSlide o N h γ ξ L L' ∧
        x = RelSkeinModule.mk o N ξ R A L - RelSkeinModule.mk o N ξ R A L'}) →ₗ[R]
        RelSkeinModule o N' ξ R A,
      ∀ L : Set W, IsRelLink I N ξ L →
        f (Submodule.Quotient.mk (RelSkeinModule.mk o N ξ R A L)) =
          RelSkeinModule.mk o N' ξ R A L := by
  obtain ⟨g, hg⟩ := ha.exists_map o hξ hξh R A
  obtain ⟨-, rfl⟩ := ha
  refine ⟨Submodule.liftQ _ g (Submodule.span_le.2 ?_), fun L hL => ?_⟩
  · rintro _ ⟨L, L', hs, rfl⟩
    show g (RelSkeinModule.mk o N ξ R A L - RelSkeinModule.mk o N ξ R A L') = 0
    rw [map_sub, hg L hs.2.1, hg L' hs.2.2.1, hs.mk_union_eq R A, sub_self]
  · rw [Submodule.liftQ_apply]
    exact hg L hL

/-- An isotopy of directed bands that is supported away from the framed points keeps them
transverse: if the bands at every time agree with a transverse link outside a set whose closure
misses the framed points, they are transverse at every time. -/
theorem IsRelLinkParam.isTransverseToBoundary_of_sdiff_eq {U : Set W}
    (hξU : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ closure U) {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (ht : IsTransverseToBoundary I N a)
    (he : (bandSet b' ∪ arcSet a') \ U = (bandSet b ∪ arcSet a) \ U) :
    IsTransverseToBoundary I N a' :=
  ht.of_inter_subset h h' isClosed_closure.isOpen_compl rfl hξU fun _ hx =>
    (he.subset ⟨hx.1, fun hU => hx.2 (subset_closure hU)⟩).1

end General

end ArcSlide

section Pillar

open SlabBand

/-- In every region inside the pierced slab that contains the part `|z| < 1` of it, the flat band
around the graph of `ε · plateau`, `|ε| = 1`, which makes a detour around the cylinder, is a
relative framed link. -/
theorem isRelLink_band_of_subset_pierced {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ pierced)
    (hsub : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ pierced → |p 2| < 1 → p ∈ N) {ε : ℝ}
    (hε : |ε| = 1) :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N points
      (SlabBand.band fun x => ε * plateau x) :=
  ⟨0, 1, _, _, (PillarSlide.isRelLinkParam_band (hN.trans pierced_subset_slab) hsub
    hε).isRelBandSystem (PillarSlide.isTransverseToBoundary_band hsub ε),
    (bandSet_union_arcSet_slabBand _).symm⟩

/-- In the slab with the open cylinder about the third coordinate axis removed, the flat band
around the graph of `ε · plateau`, `|ε| = 1`, which makes a detour around the cylinder, is a
relative framed link. -/
theorem isRelLink_band_pierced {ε : ℝ} (hε : |ε| = 1) :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced points
      (SlabBand.band fun x => ε * plateau x) :=
  isRelLink_band_of_subset_pierced subset_rfl (fun _ hp _ => hp) hε

/-- A real example of an arc slide.  In `ℝ³` let the region be the slab with the open cylinder
about the third coordinate axis removed, and let the handle be the pillar, attached along the
circle of radius `1/2` in the plane `z = 0`.  The band from one framed point to the other that
passes the pillar on the side `y < 0` slides over the handle to the band that passes it on the
side `y > 0`: its sweep crosses the cocore, a segment of the axis, once and transversely. -/
theorem isArcSlide_band :
    IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points
      (SlabBand.band fun x => -1 * plateau x) (SlabBand.band fun x => 1 * plateau x) :=
  PillarSlide.isArcSlide_band

/-- A closed band can slide as well.  In the pierced slab of `Skein.isArcSlide_band`, without framed
points, the flat ring of radii `2/3` and `5/6` around the hole slides over the pillar to the same
ring beside the hole. -/
theorem isArcSlide_ring (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} ξ
      (bandSet fun (_ : Fin 1) q => !₂[(3 / 4 + q.2 / 12) * Real.cos (2 * Real.pi * q.1),
        (3 / 4 + q.2 / 12) * Real.sin (2 * Real.pi * q.1), 0])
      (bandSet fun (_ : Fin 1) q => !₂[(3 / 4 + q.2 / 12) * Real.cos (2 * Real.pi * q.1) + 3 / 2,
        (3 / 4 + q.2 / 12) * Real.sin (2 * Real.pi * q.1), 0]) := by
  simpa +unfoldPartialApp only [PillarSlide.ringBand, add_zero] using PillarSlide.isArcSlide_ring ξ

/-- An isotopy across the handle that returns to the link it started from is not a slide: it
crosses the cocore an even number of times, or touches it without crossing, and a slide crosses
it once and transversely.  So neither band of `Skein.isArcSlide_band` slides to itself. -/
theorem not_isArcSlide_band_self (ε : ℝ) :
    ¬ IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points
      (SlabBand.band fun x => ε * plateau x) (SlabBand.band fun x => ε * plateau x) :=
  PillarSlide.not_isArcSlide_band_self ε

/-- The band around the graph of `plateau x + x² (16 - x²) / 1000`, which passes the pillar on
the side `y > 0` and is shifted sideways arbitrarily near both of its ends, is a relative framed
link of the pierced slab. -/
theorem isRelLink_band_shifted :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced points
      (SlabBand.band fun x => plateau x + x * x * (16 - x * x) / 1000) := by
  set g : ℝ → ℝ := fun x => plateau x + x * x * (16 - x * x) / 1000 with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_plateau.add (by fun_prop)
  have hend : ∀ x : ℝ, x * x = 16 → g x = 0 := fun x hx => by
    simp only [hg, plateau_eq_zero (show 2 ≤ x * x by linarith)]
    rw [hx]; norm_num
  have hq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      1 / 4 < slabBand g p 0 * slabBand g p 0 + slabBand g p 1 * slabBand g p 1 := by
    intro p hp
    rw [slabBand_apply_one, slabBand_apply_zero]
    by_cases hx : (8 * p.1 - 4) * (8 * p.1 - 4) ≤ 1
    · simp only [hg, plateau_eq_one hx]
      have h0 : 0 ≤ (8 * p.1 - 4) * (8 * p.1 - 4) *
          (16 - (8 * p.1 - 4) * (8 * p.1 - 4)) / 1000 :=
        div_nonneg (mul_nonneg (mul_self_nonneg _) (by linarith)) (by norm_num)
      nlinarith [mul_self_nonneg (8 * p.1 - 4), hp.2.1]
    · nlinarith [mul_self_nonneg (p.2 / 4 + g (8 * p.1 - 4))]
  refine ⟨0, 1, _, _, (isRelLinkParam_slabBand pierced_subset_slab isOpen_openPierced
    (fun q hq => ⟨hq.1.le, hq.2.le⟩) hgs (hend _ (by norm_num)) (hend _ (by norm_num))
    (fun p hp => ⟨(slabBand_mem_slab_iff _ p).2 hp.1, (hq p hp).le⟩)
    (fun p hp h0 h1 => ⟨?_, hq p hp⟩)).isRelBandSystem (PillarSlide.isTransverseToBoundary_slabBand
      (N := pierced) (fun x h3 h4 _ => ⟨h4.le, ?_⟩) hgs), (bandSet_union_arcSet_slabBand _).symm⟩
  · rw [slabBand_apply_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have := abs_mul_abs_self (x 0)
    nlinarith [mul_self_nonneg (x 1)]

/-- A slide changes the link only near the handle, away from the framed points.  The band that
passes the pillar on the side `y < 0` does not slide to the band `Skein.isRelLink_band_shifted`
on the other side: the two differ arbitrarily near an end point of a framed interval, so no open
set that contains all of the difference has a closure that misses this end point. -/
theorem not_isArcSlide_band_shifted :
    ¬ IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points
      (SlabBand.band fun x => -1 * plateau x)
      (SlabBand.band fun x => plateau x + x * x * (16 - x * x) / 1000) := by
  rintro ⟨-, -, -, η, -, n, m, b, a, -, -, -, -, hL', ⟨U, -, hξU, hout⟩, -⟩
  set g : ℝ → ℝ := fun x => plateau x + x * x * (16 - x * x) / 1000 with hg
  have h1 : SlabBand.band g \ U = SlabBand.band (fun x => -1 * plateau x) \ U := by
    rw [hL']
    exact hout 1 (right_mem_Icc.2 zero_le_one)
  set P : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x => !₂[x, x * x * (16 - x * x) / 1000 + 1 / 4, 0] with hP
  have hPc : Continuous P := by fun_prop
  have hP0 : P (-4) = points 0 (-1) := by
    ext k
    fin_cases k <;> norm_num [hP, points, leftPoint]
  have hmem : (closure U)ᶜ ∈ nhds (P (-4)) :=
    isClosed_closure.isOpen_compl.mem_nhds (hP0 ▸ hξU 0 (-1) (by norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hPc.continuousAt hmem)
  set x : ℝ := -4 + min (ε / 2) 1
  have hm : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have hm1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hxU : P x ∉ U := by
    refine fun h => hball ?_ (subset_closure h)
    rw [Metric.mem_ball, Real.dist_eq, show x - -4 = min (ε / 2) 1 by ring, abs_of_pos hm]
    linarith [min_le_left (ε / 2) 1]
  have hx : 2 ≤ x * x ∧ x * x < 16 := by constructor <;> nlinarith
  have hin : P x ∈ SlabBand.band g := by
    refine ⟨?_, ?_, by simp [hP]⟩
    · simp only [hP, Matrix.cons_val_zero, PiLp.toLp_apply, abs_le]
      constructor <;> linarith
    · simp [hP, hg, plateau_eq_zero hx.1]
  have h := (Set.ext_iff.1 h1 (P x)).1 ⟨hin, hxU⟩ |>.1.2.1
  simp only [hP, plateau_eq_zero hx.1, mul_zero, sub_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, PiLp.toLp_apply, abs_le] at h
  have : 0 < x * x * (16 - x * x) / 1000 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  linarith [h.2]

end Pillar

section PillarModule

open SlabBand

/-- Once the handle is attached the two bands of the arc slide have the same class: in the
pierced slab together with the pillar they are isotopic, through bands that cross the pillar. -/
theorem RelSkeinModule.mk_band_slide (R : Type*) [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3)
        (pierced ∪ standardBall ∩ standardCylinder) points R A
        (SlabBand.band fun x => -1 * plateau x) =
      RelSkeinModule.mk (Manifold.Orientation.euclidean 3)
        (pierced ∪ standardBall ∩ standardCylinder) points R A
        (SlabBand.band fun x => 1 * plateau x) := by
  have hz : ∀ (ε x : ℝ), 2 ≤ x * x → ε * plateau x = 0 := fun ε x hx => by
    rw [plateau_eq_zero hx, mul_zero]
  have hsub : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0| ≤ 4 → |p 2| < 3 →
      p ∈ pierced ∪ standardBall ∩ standardCylinder := by
    intro p h0 h2
    by_cases hc : p 0 * p 0 + p 1 * p 1 ≤ 1 / 4
    · refine Or.inr ⟨(mem_standardBall_iff p).2 ⟨?_, ?_, h2.le⟩, hc⟩
      · exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 1)], by nlinarith [mul_self_nonneg (p 1)]⟩
      · exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 0)], by nlinarith [mul_self_nonneg (p 0)]⟩
    · exact Or.inl ⟨h0, le_of_lt (not_le.1 hc)⟩
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ |p 2| < 3} :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const)
  refine RelSkeinModule.mk_eq_of_relBandIsotopic _ _ _ R A
    (relBandIsotopic_band_of_subset
      (union_subset pierced_subset_slab fun p hp => ((mem_standardBall_iff p).1 hp.1).1.trans
        (by norm_num))
      hU (fun p hp => hsub p hp.1.le hp.2)
      (contDiff_const.mul contDiff_plateau) (hz _ _ (by norm_num))
      (hz _ _ (by norm_num)) (contDiff_const.mul contDiff_plateau) (hz _ _ (by norm_num))
      (hz _ _ (by norm_num)) (fun u _ p hp => hsub _ ((slabBand_mem_slab_iff _ p).2 hp.1) ?_)
      (fun u _ p _ hp0 hp1 => ⟨?_, ?_⟩) fun x _ h4 h2 => hsub x h4.le (h2.trans (by norm_num)))
  · rw [slabBand_apply_two]
    norm_num
  · rw [slabBand_apply_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rw [slabBand_apply_two]
    norm_num

/-- The map induced by the inclusion of the pierced slab in the pierced slab with the pillar
attached kills the relation of the arc slide: it sends the difference of the classes of the two
bands to zero. -/
theorem RelSkeinModule.map_band_slide (R : Type*) [CommRing R] (A : Rˣ)
    (f : RelSkeinModule (Manifold.Orientation.euclidean 3) pierced points R A →ₗ[R]
      RelSkeinModule (Manifold.Orientation.euclidean 3)
        (pierced ∪ standardBall ∩ standardCylinder) points R A)
    (hf : ∀ L, IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced points L →
      f (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced points R A L) =
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3)
          (pierced ∪ standardBall ∩ standardCylinder) points R A L) :
    f (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced points R A
          (SlabBand.band fun x => -1 * plateau x) -
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced points R A
          (SlabBand.band fun x => 1 * plateau x)) = 0 := by
  rw [map_sub, hf _ (isRelLink_band_pierced (by norm_num)),
    hf _ (isRelLink_band_pierced abs_one), RelSkeinModule.mk_band_slide, sub_self]

/-- For a region obtained from the pierced slab by attaching the pillar, the map induced by the
inclusion kills the relation of the arc slide over the pillar (Theorem 3.10 (b) in the example):
it sends the difference of the classes of the two bands to zero. -/
theorem RelSkeinModule.map_band_slide_of_attachment (R : Type*) [CommRing R] (A : Rˣ)
    {N' : Set (EuclideanSpace ℝ (Fin 3))}
    (ha : IsTwoHandleAttachment 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced
      (standardBall ∩ standardCylinder) {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} N')
    (f : RelSkeinModule (Manifold.Orientation.euclidean 3) pierced points R A →ₗ[R]
      RelSkeinModule (Manifold.Orientation.euclidean 3) N' points R A)
    (hf : ∀ L, IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced points L →
      f (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced points R A L) =
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3) N' points R A L) :
    f (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced points R A
          (SlabBand.band fun x => -1 * plateau x) -
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced points R A
          (SlabBand.band fun x => 1 * plateau x)) = 0 := by
  obtain ⟨-, rfl⟩ := ha
  exact RelSkeinModule.map_band_slide R A f hf

/-- A second 2-handle on the same hole.  Cut the pierced slab in two by removing the layer
`4 < z < 5`.  The upper pillar, the part `7 ≤ z ≤ 13` of the closed cylinder, is a 2-handle
attached to the upper piece of this region, along the circle of radius `1/2` in the plane
`z = 10`. -/
theorem isTwoHandle_upperPillar :
    IsTwoHandle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cutPierced upperPillar
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 10} :=
  ⟨finrank_euclideanSpace_fin, upperPillarMap, contDiff_upperPillarMap.contMDiff.contMDiffOn,
    fun _ hp => injective_mfderivWithin_upperPillarMap hp,
    (Function.LeftInverse.injective upperPillarInv_upperPillarMap).injOn,
    image_upperPillarMap_solidCylinder.symm, upperPillar_inter_cutPierced,
    image_upperPillarMap_circle.symm⟩

/-- The two bands of the arc slide are relative framed links in the cut pierced slab too: they lie
in its lower piece. -/
theorem isRelLink_band_cutPierced {ε : ℝ} (hε : |ε| = 1) :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cutPierced points
      (SlabBand.band fun x => ε * plateau x) :=
  isRelLink_band_of_subset_pierced (N := cutPierced) (fun _ hp => hp.1)
    (fun p hp h2 => ⟨hp, Or.inl (by linarith [(abs_lt.1 h2).2])⟩) hε

/-- Passing a hole that the handle does not fill is not an arc slide.  In the cut pierced slab
the hole of the lower piece is empty, the handle being attached to the upper piece.  The two
bands of `Skein.isArcSlide_band` are relative framed links of this region, but neither slides to
the other: a point of a moving band cannot get from height `0` to the cocore, at height at least
`7`, without passing the removed layer `4 < z < 5`. -/
theorem not_isArcSlide_band_cutPierced :
    ¬ IsArcSlide (Manifold.Orientation.euclidean 3) cutPierced upperPillar
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 10} points
      (SlabBand.band fun x => -1 * plateau x) (SlabBand.band fun x => 1 * plateau x) := by
  rintro ⟨-, -, -, η, hη, n, m, b, a, hb, ha, hp, hL, -, -, u₀, hu₀, -, -, hcross⟩
  choose! δ _ hp using fun u hu => (hp u hu).1
  have key : ∀ P : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn P (Icc 0 u₀) →
      P 0 ∈ SlabBand.band (fun x => -1 * plateau x) →
      (∀ u ∈ Icc (0 : ℝ) u₀, P u ∈ cutPierced ∪ upperPillar) →
      P u₀ ∈ η '' standardCocore → False := by
    intro P hc h0 hmem hend
    have hz0 : P 0 2 = 0 := h0.2.2
    have hz1 : 7 ≤ P u₀ 2 := by
      obtain ⟨p, hp, hpe⟩ := hend
      have hmem : η p ∈ upperPillar :=
        hη.2.2.2.1 ▸ mem_image_of_mem η (standardCocore_subset hp)
      rw [hpe] at hmem
      linarith [(abs_le.1 hmem.2).1]
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hu₀.1.le
      ((SlabBand.continuous_apply 2).comp_continuousOn hc)
      (show (9 / 2 : ℝ) ∈ Icc (P 0 2) (P u₀ 2) from ⟨by rw [hz0]; norm_num, by linarith⟩)
    simp only [Function.comp_apply] at hgu
    rcases hmem u hu with hN | hh
    · rcases hN.2 with h | h <;> rw [hgu] at h <;> norm_num at h
    · have := (abs_le.1 hh.2).1
      rw [hgu] at this
      norm_num at this
  have hIcc : ∀ u ∈ Icc (0 : ℝ) u₀, u ∈ Icc (0 : ℝ) 1 :=
    fun u hu => ⟨hu.1, hu.2.trans hu₀.2.le⟩
  rcases hcross with ⟨i, s, p, hp', hpe, -⟩ | ⟨j, s, hs, p, hp', hpe, -⟩
  · refine key (fun u => b u i (s, 0)) ?_ ?_ (fun u hu => ?_) ⟨p, hp', hpe⟩
    · exact ((hb i).continuous.comp
        (continuous_id.prodMk (continuous_const (y := (s, (0 : ℝ)))))).continuousOn
    · exact hL ▸ Or.inl ⟨i, s, 0, by simp, rfl⟩
    · exact interior_subset ((hp u (hIcc u hu)).2.1 i s 0 (by simp))
  · have hmem : ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self hs, by norm_num⟩
    refine key (fun u => a u j (s, 0)) ?_ ?_ (fun u hu => ?_) ⟨p, hp', hpe⟩
    · exact (ha j).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun u _ => ⟨trivial, hmem⟩
    · exact hL ▸ Or.inr ⟨j, s, 0, hs.1.le, hs.2.le, by simp, rfl⟩
    · exact ((hp u (hIcc u hu)).2.2.2.2.2.2.1 j (s, 0) hmem).1

/-- A third 2-handle: the solid cylinder bent so that a strip of its wall lies in the plane
`y = 0`, attached to the region that consists of its wall and of a bubble on this strip. -/
theorem isTwoHandle_bentHandle :
    IsTwoHandle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) SideBubble.region SideBubble.handle
      SideBubble.rim :=
  ⟨finrank_euclideanSpace_fin, SideBubble.bendMap,
    SideBubble.contDiff_bendMap.contMDiff.contMDiffOn,
    fun _ hp => SideBubble.injective_mfderivWithin_bendMap hp,
    (Function.LeftInverse.injective SideBubble.bendInv_bendMap).injOn, rfl,
    SideBubble.handle_inter_region, rfl⟩

end PillarModule

section SlideProperties

open SlabBand

/-- A crossing of the cocore is a crossing also when the time runs backwards. -/
theorem CrossesCocoreAt.reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] {η : EuclideanSpace ℝ (Fin 3) → W} {c : ℝ × ℝ → W} {u s : ℝ}
    (h : CrossesCocoreAt I η c (u, s)) (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I c (u, s)) :
    CrossesCocoreAt I η (fun q => c (1 - q.1, q.2)) (1 - u, s) := by
  obtain ⟨p, hp, hpe, hli⟩ := h
  refine ⟨p, hp, by simpa using hpe, ?_⟩
  set σ : ℝ × ℝ → ℝ × ℝ := fun q => (1 - q.1, q.2)
  set T : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hσ : HasFDerivAt σ T (1 - u, s) := (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
  have hd := mfderiv_comp_of_eq (f := σ) hc hσ.differentiableAt.mdifferentiableAt
    (x := (1 - u, s)) (by simp [σ])
  rw [mfderiv_eq_fderiv, hσ.fderiv, show σ (1 - u, s) = (u, s) by simp [σ]] at hd
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I c (u, s)
  let D' : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => c (1 - q.1, q.2)) (1 - u, s)
  have hD : ∀ v, D' v = D (T v) := fun v => DFunLike.congr_fun hd v
  have h10 : D' (1, 0) = -D (1, 0) := by
    rw [hD, ← map_neg]
    simp [T]
  have h01 : D' (0, 1) = D (0, 1) := by
    rw [hD]
    simp [T]
  show LinearIndependent ℝ (![D' (1, 0), D' (0, 1), _] : Fin 3 → E)
  rw [h10, h01]
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro r hr
  have h := hli ![-r 0, r 1, r 2] <| by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, smul_neg] at hr ⊢
    rw [neg_smul]
    exact hr
  intro i
  fin_cases i
  exacts [neg_eq_zero.1 (h 0), h 1, h 2]

/-- A slide is undone by a slide: if `L'` is obtained from `L` by sliding an arc over the
handle, then `L` is obtained from `L'` by the same isotopy run backwards. -/
theorem IsArcSlide.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W}
    {N h γ : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {L L' : Set W} (hs : IsArcSlide o N h γ ξ L L') :
    IsArcSlide o N h γ ξ L' L := by
  obtain ⟨hatt, hL, hL', η, hη, n, m, b, a, hb, ha, hp, hL0, hL1, ⟨U, hU, hξU, hout⟩, u₀,
    hu₀, hdis, hone, hcross⟩ := hs
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) ∈ Icc (0 : ℝ) 1 :=
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (1 - q.1, q.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have h1 : (bandSet (b 1) ∪ arcSet (a 1)) \ U = L \ U := hout 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hatt, hL', hL, η, hη, n, m, fun u => b (1 - u), fun u => a (1 - u),
    fun i => (hb i).comp hr.contMDiff,
    fun j => (ha j).comp hr.contMDiff.contMDiffOn fun q hq => ⟨trivial, hq.2⟩,
    fun u hu => hp _ (hI u hu), by simpa only [sub_zero] using hL1,
    by simpa only [sub_self] using hL0,
    ⟨U, hU, hξU, fun u hu => ?_⟩, 1 - u₀, ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩,
    fun u hu hne => hdis _ (hI u hu) fun h => hne (by linarith), ?_, ?_⟩
  · rw [hout _ (hI u hu), hL1, h1]
  · simpa only [sub_sub_cancel] using hone
  · rcases hcross with ⟨i, s, hc⟩ | ⟨j, s, hs, hc⟩
    · exact Or.inl ⟨i, s, hc.reverse (((hb i).comp (contDiff_fst.prodMk
        (contDiff_snd.prodMk contDiff_const)).contMDiff).mdifferentiableAt (by simp))⟩
    · refine Or.inr ⟨j, s, hs, hc.reverse ?_⟩
      have hn : univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈
          nhds ((u₀, (s, 0)) : ℝ × ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem
          (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Icc_mem_nhds (by norm_num) (by norm_num)))
      have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ))) :=
        contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
      exact MDifferentiableAt.comp (g := fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
        (f := fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ)))) (u₀, s)
        (((ha j).contMDiffAt hn).mdifferentiableAt (by simp))
        (hl.contMDiff.mdifferentiableAt (by simp))

/-- The slide of `Skein.isArcSlide_band` undone: the band that passes the pillar on the side
`y > 0` slides over the handle to the band that passes it on the side `y < 0`. -/
theorem isArcSlide_band_symm :
    IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points
      (SlabBand.band fun x => 1 * plateau x) (SlabBand.band fun x => -1 * plateau x) :=
  isArcSlide_band.symm

/-- No slide starts at or ends in the empty link: there must be an arc to slide, and it is
still there after the slide. -/
theorem not_isArcSlide_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] (o : Manifold.Orientation I W)
    (N h γ : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) (L : Set W) :
    ¬ IsArcSlide o N h γ ξ L ∅ ∧ ¬ IsArcSlide o N h γ ξ ∅ L := by
  have key : ∀ L L' : Set W, IsArcSlide o N h γ ξ L L' → L.Nonempty ∧ L'.Nonempty := by
    rintro L L' ⟨-, -, -, η, -, n, m, b, a, -, -, -, rfl, rfl, -, u₀, -, -, -, hcross⟩
    rcases hcross with ⟨i, s, -⟩ | ⟨j, s, -, -⟩
    · exact ⟨⟨b 0 i (0, 0), Or.inl ⟨i, 0, 0, by simp, rfl⟩⟩,
        ⟨b 1 i (0, 0), Or.inl ⟨i, 0, 0, by simp, rfl⟩⟩⟩
    · exact ⟨⟨a 0 j (0, 0), Or.inr ⟨j, 0, 0, le_rfl, zero_le_one, by simp, rfl⟩⟩,
        ⟨a 1 j (0, 0), Or.inr ⟨j, 0, 0, le_rfl, zero_le_one, by simp, rfl⟩⟩⟩
  exact ⟨fun hs => (key _ _ hs).2.ne_empty rfl, fun hs => (key _ _ hs).1.ne_empty rfl⟩

/-- Nothing slides along a curve that is not the attaching curve of the handle: in the pierced
slab with the pillar as handle, no relative framed link is obtained from another by a slide
along the unit circle of the plane `z = 0`. -/
theorem not_isArcSlide_pillar_unit_circle (L L' : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} points L L' :=
  fun hs => not_isTwoHandle_pillar_unit_circle hs.isTwoHandle

/-- Nothing slides over a pillar that lies in the region: once the hole is filled, no relative
framed link of the slab is obtained from another by a slide over the pillar, in particular not
the two bands of `Skein.isArcSlide_band`. -/
theorem not_isArcSlide_pillar_slab (L L' : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsArcSlide (Manifold.Orientation.euclidean 3) slab (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points L L' :=
  fun hs => not_isTwoHandle_pillar_slab hs.isTwoHandle

section SmallNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The twice as thick handle contains the standard handle, the points at distance `19/10` from
the axis and those at height `±19/10`, and no point at distance or height `2`. -/
theorem mem_doubledHandle :
    standardHandle ⊆ doubledHandle ∧
      (!₂[19 / 10, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ doubledHandle ∧
      (!₂[0, 19 / 10, 0] : EuclideanSpace ℝ (Fin 3)) ∈ doubledHandle ∧
      (!₂[0, 0, 19 / 10] : EuclideanSpace ℝ (Fin 3)) ∈ doubledHandle ∧
      (!₂[0, 0, -19 / 10] : EuclideanSpace ℝ (Fin 3)) ∈ doubledHandle ∧
      (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ doubledHandle ∧
      (!₂[0, 2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ doubledHandle ∧
      (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) ∉ doubledHandle := by
  refine ⟨fun p hp => ⟨hp.1.trans_lt (by norm_num), hp.2.trans_lt (by norm_num)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [doubledHandle, abs_lt, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The centre of the handle lies in the twice as thick handle. -/
theorem zero_mem_doubledHandle : (0 : EuclideanSpace ℝ (Fin 3)) ∈ doubledHandle := by
  norm_num [doubledHandle]

/-- A small neighbourhood of a handle is contractible: it is homeomorphic to a convex set. -/
theorem IsHandleNhd.contractibleSpace {η : EuclideanSpace ℝ (Fin 3) → W} {U : Set W}
    (hU : IsHandleNhd I η U) : ContractibleSpace U := by
  obtain ⟨-, hhU, hc, V, κ, -, hV, hinj, hκ, -, -, hconv, -⟩ := hU
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hc
  have he : Topology.IsEmbedding ((closure U).domRestrict κ) :=
    (Continuous.isClosedEmbedding (hκ.continuousOn.mono hV).domRestrict
      (hinj.mono hV).injective).isEmbedding
  have he' : Topology.IsEmbedding (U.domRestrict κ) :=
    he.comp (Topology.IsEmbedding.inclusion subset_closure)
  have : ContractibleSpace (κ '' U) := hconv.contractibleSpace
    (Nonempty.image κ ⟨_, hhU (mem_image_of_mem η
      (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardHandle by simp [standardHandle]))⟩)
  exact (he'.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict]))).contractibleSpace

/-- The closure of a small neighbourhood of a handle is contractible as well: the coordinates reach
beyond it and carry it to a compact convex set. -/
theorem IsHandleNhd.contractibleSpace_closure {η : EuclideanSpace ℝ (Fin 3) → W} {U : Set W}
    (hU : IsHandleNhd I η U) : ContractibleSpace (closure U) := by
  obtain ⟨-, hhU, hc, V, κ, -, hV, hinj, hκ, -, -, hconv, -⟩ := hU
  have hκ' : ContinuousOn κ (closure U) := hκ.continuousOn.mono hV
  have himg : κ '' closure U = closure (κ '' U) :=
    Subset.antisymm hκ'.image_closure
      (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn hκ').isClosed)
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hc
  have he : Topology.IsEmbedding ((closure U).domRestrict κ) :=
    (Continuous.isClosedEmbedding hκ'.domRestrict (hinj.mono hV).injective).isEmbedding
  have : ContractibleSpace (closure (κ '' U)) := hconv.closure.contractibleSpace
    (Nonempty.closure (Nonempty.image κ ⟨_, hhU (mem_image_of_mem η
      (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardHandle by simp [standardHandle]))⟩))
  exact (he.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict, himg]))).contractibleSpace

/-- In `ℝ³` the whole space is not a small neighbourhood of a handle: it is not bounded. -/
theorem not_isHandleNhd_univ (η : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsHandleNhd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) η univ := by
  rintro ⟨-, -, hc, -⟩
  rw [closure_univ] at hc
  exact noncompact_univ _ hc

/-- The pillar with a separate piece beside it is not a small neighbourhood of the pillar: a
small neighbourhood is connected. -/
theorem not_isHandleNhd_two_pieces :
    ¬ IsHandleNhd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pillarMap
      (pillarMap '' ({p | p 0 * p 0 + p 1 * p 1 < 36 / 25 ∧ |p 2| < 6 / 5} ∪
        {p | |p 0 - 17 / 10| < 1 / 5 ∧ |p 1| < 1 / 5 ∧ |p 2| < 1 / 5})) := by
  intro hU
  have := hU.contractibleSpace
  set S : Set (EuclideanSpace ℝ (Fin 3)) := _ ∪ _
  have hS : IsPreconnected (pillarMap '' S) :=
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hA : (0 : EuclideanSpace ℝ (Fin 3)) ∈ S := Or.inl (by norm_num)
  have hB : (!₂[17 / 10, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S := Or.inr ⟨by simp, by simp, by simp⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hS.intermediate_value (mem_image_of_mem pillarMap hA)
    (mem_image_of_mem pillarMap hB) (SlabBand.continuous_apply 0).continuousOn
    (show (27 / 40 : ℝ) ∈ Icc _ _ by norm_num [pillarMap_apply_zero])
  simp only [pillarMap_apply_zero] at he
  rcases hp with ⟨h, -⟩ | ⟨h, -⟩
  · nlinarith [mul_self_nonneg (p 1)]
  · linarith [(abs_lt.1 h).1]

/-- The pillar has a small neighbourhood away from the framed points. -/
theorem exists_isHandleNhd_pillar_avoiding :
    ∃ U, IsHandleNhd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pillarMap U ∧
      ∀ i t, points i t ∉ closure U := by
  obtain ⟨U, hU, hξ, -⟩ := PillarSlide.exists_isHandleNhd_pillar
  exact ⟨U, hU, hξ⟩

/-- The handle over a disc of a surface in Theorem 3.10 (b) has a small neighbourhood whose
closure misses the level `1/2` of the framed points. -/
theorem exists_isHandleNhd_disc {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H' F] [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    ∃ U, IsHandleNhd (J.prod (𝓡∂ 1)) (DiscHandle.discHandleMap D) U ∧
      ∀ x ∈ closure U, (x.2 : ℝ) ≠ 1 / 2 :=
  ⟨_, Dent.isHandleNhd_collar hJ hD, fun x hx h => by
    linarith [Dent.snd_of_mem_closure_collar hx]⟩

variable [T2Space W] [IsManifold I ∞ W]

/-- A slide is local: the two links agree outside an open neighbourhood of the handle which is
contractible, has compact closure and stays away from the framed points. -/
theorem IsArcSlide.exists_local {o : Manifold.Orientation I W} {N h γ : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {L L' : Set W} (hs : IsArcSlide o N h γ ξ L L') :
    ∃ U : Set W, IsOpen U ∧ h ⊆ U ∧ ContractibleSpace U ∧ IsCompact (closure U) ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ closure U) ∧ L \ U = L' \ U := by
  obtain ⟨-, -, -, η, hη, n, m, b, a, -, -, -, -, hL', ⟨U, hU, hξU, hout⟩, -⟩ := hs
  refine ⟨U, hU.1, hη.2.2.2.1 ▸ hU.2.1, hU.contractibleSpace, hU.2.2.1, hξU, ?_⟩
  rw [hL', hout 1 (right_mem_Icc.2 zero_le_one)]

/-- A slide changes nothing in a component of the manifold which the handle does not meet. -/
theorem IsArcSlide.mem_iff_of_notMem_connectedComponent {o : Manifold.Orientation I W}
    {N h γ : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {L L' : Set W}
    (hs : IsArcSlide o N h γ ξ L L') {x : W} (hx : Disjoint (connectedComponent x) h) :
    x ∈ L ↔ x ∈ L' := by
  obtain ⟨η, hη⟩ : ∃ η, IsHandleParam I N h γ η := ⟨_, hs.2.2.2.choose_spec.1⟩
  obtain ⟨U, -, hhU, hc, -, -, hout⟩ := hs.exists_local
  have h0 : η 0 ∈ h := hη.2.2.2.1 ▸ mem_image_of_mem η (by simp [standardHandle])
  have hxU : x ∉ U := fun hxU => disjoint_left.1 hx
    ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponent hxU
      (hhU h0)) h0
  exact ⟨fun h => ((Set.ext_iff.1 hout x).1 ⟨h, hxU⟩).1,
    fun h => ((Set.ext_iff.1 hout x).2 ⟨h, hxU⟩).1⟩

end SmallNeighbourhood

end SlideProperties

section Column

open ColumnBand

/-- A real example of framed points: the four intervals on the faces of the column
`|x| ≤ 4`, `|y| ≤ 4` of `ℝ³`. -/
theorem isFramedPoints_facePoints :
    IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints :=
  ⟨fun i => (contDiff_facePoints i).contMDiff.contMDiffOn,
    fun i _ ht => mfderivWithin_facePoints_ne_zero i ht,
    fun _ _ _ ht _ ht' h => facePoints_eq_imp ht ht' h,
    fun i _ ht => Or.inl (facePoints_mem_frontier i ht)⟩

/-- The two bands of the standard crossing, cut off by the column, parametrise a relative framed
link: the upper band joins the faces `x = -4` and `x = 4`, the lower band the faces `y = -4` and
`y = 4`. -/
theorem isRelLinkParam_crossing :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      (fun i : Fin 0 => i.elim0) ![ColumnBand.overBand, ColumnBand.underBand] :=
  isRelLinkParam_pair 2 0 3 1 ColumnBand.contDiff_overBand ColumnBand.contDiff_underBand
    (fun _ hp => injective_mfderivWithin_overBand hp)
    (fun _ hp => injective_mfderivWithin_underBand hp) overBand_injective.injOn
    underBand_injective.injOn (fun _ hp _ _ => overBand_ne_underBand hp.2)
    (fun _ hp => overBand_mem_column hp) (fun _ hp => underBand_mem_column hp)
    (fun t _ => overBand_ends t) (fun t _ => underBand_ends t) (by decide)

/-- The two bands of the standard crossing leave the faces of the column transversally. -/
theorem isRelBandSystem_crossing :
    IsRelBandSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      (fun i : Fin 0 => i.elim0) ![ColumnBand.overBand, ColumnBand.underBand] :=
  isRelLinkParam_crossing.isRelBandSystem (isTransverseToBoundary_pair ColumnBand.contDiff_overBand
    ColumnBand.contDiff_underBand leavesFaces_overBand leavesFaces_underBand)

/-- The two bands of a smoothing of the standard crossing, cut off by the column, parametrise a
relative framed link, when the two faces where the second band ends are not those of the
first. -/
theorem isRelBandSystem_turn {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (i₀ i₀' i₁ i₁' : Fin 4)
    (h₀ : facePoints i₀ = xPoint α) (h₀' : facePoints i₀' = yPoint β)
    (h₁ : facePoints i₁ = xPoint (-α)) (h₁' : facePoints i₁' = yPoint (-β))
    (hall : ∀ i : Fin 4, i = i₀ ∨ i = i₀' ∨ i = i₁ ∨ i = i₁') :
    IsRelBandSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      (fun i : Fin 0 => i.elim0) ![turnBand α β, turnBand (-α) (-β)] := by
  have hα' : |-α| = 1 := by rw [abs_neg, hα]
  have hβ' : |-β| = 1 := by rw [abs_neg, hβ]
  refine IsRelLinkParam.isRelBandSystem ?_ (isTransverseToBoundary_pair (contDiff_turnBand α β)
    (contDiff_turnBand (-α) (-β)) (leavesFaces_turnBand hα hβ) (leavesFaces_turnBand hα' hβ'))
  refine isRelLinkParam_pair i₀ i₀' i₁ i₁' (contDiff_turnBand α β) (contDiff_turnBand (-α) (-β))
    (fun _ hp => injective_mfderivWithin_turnBand hα hβ hp)
    (fun _ hp => injective_mfderivWithin_turnBand hα' hβ' hp) (turnBand_injOn hα hβ)
    (turnBand_injOn hα' hβ') (fun p hp p' hp' h => ?_)
    (fun p hp => ⟨turnBand_mem_column hα hβ hp, turnBand_lt hα hβ hp⟩)
    (fun p hp => ⟨turnBand_mem_column hα' hβ' hp, turnBand_lt hα' hβ' hp⟩)
    (fun t ht => ?_) (fun t ht => ?_) hall
  · have h1 : turnBand α β p ∈ columnArc α β := by
      rw [← image_turnBand hα hβ]
      exact mem_image_of_mem _ hp
    have h2 : turnBand α β p ∈ columnArc (-α) (-β) := by
      rw [h, ← image_turnBand hα' hβ']
      exact mem_image_of_mem _ hp'
    exact Set.disjoint_left.1 (disjoint_columnArc α β) h1 h2
  · rw [h₀, h₀']
    exact turnBand_ends hα hβ (abs_le.2 ht)
  · rw [h₁, h₁']
    exact turnBand_ends hα' hβ' (abs_le.2 ht)

/-- A real example: the part of the standard crossing in the column is a relative framed link
with the four intervals on the faces as framed points. -/
theorem isRelLink_crossing :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints (crossingTangle ∩ column) :=
  ⟨0, 2, _, _, isRelBandSystem_crossing, by
    rw [bandSet_union_arcSet_pair, image_overBand_union_image_underBand]⟩

/-- The part of the `0`-smoothing in the column is a relative framed link with the same framed
points: its bands join the face `x = -4` to the face `y = 4` and the face `x = 4` to the face
`y = -4`. -/
theorem isRelLink_zeroSmoothing :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints (zeroSmoothing ∩ column) := by
  have hm : |(-1 : ℝ)| = 1 := by norm_num
  refine ⟨0, 2, _, _, isRelBandSystem_turn hm abs_one 2 1 0 3 rfl rfl ?_ rfl (by decide), ?_⟩
  · rw [neg_neg]
    rfl
  · rw [bandSet_union_arcSet_pair, image_turnBand hm abs_one, neg_neg,
      image_turnBand abs_one hm, zeroSmoothing_inter_column]

/-- The part of the `∞`-smoothing in the column is a relative framed link with the same framed
points: its bands join the face `x = 4` to the face `y = 4` and the face `x = -4` to the face
`y = -4`. -/
theorem isRelLink_inftySmoothing :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints (inftySmoothing ∩ column) := by
  have hm : |(-1 : ℝ)| = 1 := by norm_num
  refine ⟨0, 2, _, _, isRelBandSystem_turn abs_one abs_one 0 1 2 3 rfl rfl rfl rfl (by decide), ?_⟩
  rw [bandSet_union_arcSet_pair, image_turnBand abs_one abs_one, image_turnBand hm hm,
    inftySmoothing_inter_column]

/-- The crossing and its `0`-smoothing in the column are not isotopic, although each consists of two
rectangles and no annulus.  The crossing joins the framed points on the faces `x = 4` and `x = -4`;
the `0`-smoothing joins the face `x = -4` to the face `y = 4`, and an isotopy does not move the ends
of a rectangle from one framed point to another. -/
theorem not_relIsotopic_crossing_zeroSmoothing :
    ¬ RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      ⟨crossingTangle ∩ column, isRelLink_crossing⟩
      ⟨zeroSmoothing ∩ column, isRelLink_zeroSmoothing⟩ := by
  intro h
  have hrect : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have z0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have z1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
  have hm : |(-1 : ℝ)| = 1 := by norm_num
  have e0 : facePoints 0 0 = ColumnBand.overBand (1, 0) := (overBand_ends 0).2.symm
  have e2 : facePoints 2 0 = ColumnBand.overBand (0, 0) := by
    rw [(overBand_ends 0).1, neg_zero]
    rfl
  have hsub : ColumnBand.overBand '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
      crossingTangle ∩ column := by
    rw [← image_overBand_union_image_underBand]
    exact subset_union_left
  obtain ⟨C, hCL, hC, h0, h2⟩ := (h.joined_iff isFramedPoints_facePoints 0 2).1
    ⟨ColumnBand.overBand '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), hsub,
      hrect.image _ ColumnBand.contDiff_overBand.continuous.continuousOn,
      e0 ▸ mem_image_of_mem _ z1, e2 ▸ mem_image_of_mem _ z0⟩
  have hCL' : C ⊆ columnArc (-1) 1 ∪ columnArc 1 (-1) := by
    rw [← zeroSmoothing_inter_column]
    exact hCL
  have hcl1 : IsClosed (columnArc (-1) 1) := by
    rw [← image_turnBand hm abs_one]
    exact (hcomp.image (contDiff_turnBand _ _).continuous).isClosed
  have hcl2 : IsClosed (columnArc 1 (-1)) := by
    rw [← image_turnBand abs_one hm]
    exact (hcomp.image (contDiff_turnBand _ _).continuous).isClosed
  have m0 : facePoints 0 0 ∈ columnArc 1 (-1) := by
    rw [← image_turnBand abs_one hm]
    refine ⟨(0, 0), z0, ?_⟩
    rw [(turnBand_ends abs_one hm (by norm_num : |(0 : ℝ)| ≤ 1)).1, neg_zero]
    rfl
  have m2 : facePoints 2 0 ∈ columnArc (-1) 1 := by
    rw [← image_turnBand hm abs_one]
    refine ⟨(0, 0), z0, ?_⟩
    rw [(turnBand_ends hm abs_one (by norm_num : |(0 : ℝ)| ≤ 1)).1, neg_zero]
    rfl
  obtain ⟨x, -, hx1, hx2⟩ := (isPreconnected_closed_iff.1 hC) _ _ hcl1 hcl2 hCL'
    ⟨_, h2, m2⟩ ⟨_, h0, m0⟩
  have hd := disjoint_columnArc (-1) 1
  rw [neg_neg] at hd
  exact Set.disjoint_left.1 hd hx1 hx2

/-- A real skein triple of relative framed links with framed points: in the column, the standard
crossing and its two smoothings, with the four intervals on the faces as framed points.  The
coordinate ball is the identity of `ℝ³`, and the two bands of the crossing are pieces of the two
rectangles of the first link. -/
theorem isRelSkeinTriple_column :
    IsRelSkeinTriple (Manifold.Orientation.euclidean 3) column facePoints
      (crossingTangle ∩ column) (zeroSmoothing ∩ column) (inftySmoothing ∩ column) := by
  have hsub : standardBall ⊆ column := standardBall_subset_interior_column.trans interior_subset
  refine ⟨isRelLink_zeroSmoothing, isRelLink_inftySmoothing, id, isOrientedBall_id, ?_,
    ⟨0, 2, _, _, isRelBandSystem_crossing, ?_, Or.inr ⟨0, 1 / 2, 1 / 8, 1, by norm_num, abs_one,
      fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩,
      Or.inr ⟨1, 1 / 2, 1 / 8, -1, by norm_num, by norm_num,
        fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_id]
    exact standardBall_subset_interior_column
  · rw [bandSet_union_arcSet_pair, image_overBand_union_image_underBand]
  · show ColumnBand.overBand (1 / 2 + 1 / 8 * t, 1 * s) = overStrip (t, s)
    rw [ColumnBand.overBand]
    congr 2
    · ring
    · ring
  · show ColumnBand.underBand (1 / 2 + 1 / 8 * t, -1 * s) = underStrip (t, s)
    rw [ColumnBand.underBand]
    congr 2
    · ring
    · ring
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, crossingTangle_inter_column_diff, zeroSmoothing_inter_column_diff]
  · rw [image_id, crossingTangle_inter_column_diff, inftySmoothing_inter_column_diff]

/-- The Kauffman bracket skein relation for the crossing in the column: the class of the crossing
is `A` times the class of its `0`-smoothing plus `A⁻¹` times the class of its `∞`-smoothing. -/
theorem RelSkeinModule.mk_crossing_column (R : Type*) [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R A
        (crossingTangle ∩ column) =
      (A : R) • RelSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R A
          (zeroSmoothing ∩ column) +
        ((A⁻¹ : Rˣ) : R) • RelSkeinModule.mk (Manifold.Orientation.euclidean 3) column
          facePoints R A (inftySmoothing ∩ column) :=
  RelSkeinModule.mk_skeinTriple _ _ _ R A isRelSkeinTriple_column

end Column

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- With no framed points and the whole manifold as region, an isotopy of relative framed links
is an isotopy of bands between framed links, in the sense of `Skein.FramedLink.BandIsotopic`. -/
theorem relBandIsotopic_fin_zero_iff {ξ : Fin 0 → ℝ → W} (L L' : FramedLink I W) :
    RelBandIsotopic I univ ξ (L : Set W) (L' : Set W) ↔ L.BandIsotopic L' := by
  constructor
  · rintro ⟨n, m, b, a, hb, -, hp, hL, hL'⟩
    simp only [isRelBandSystem_fin_zero_iff] at hp
    obtain rfl := (hp 0 ⟨le_rfl, zero_le_one⟩).eq_zero_of_fin_zero
    refine ⟨n, b, hb, fun u hu => (hp u hu).1, ?_, ?_⟩
    · rw [hL, arcSet_fin_zero, union_empty]
    · rw [hL', arcSet_fin_zero, union_empty]
  · rintro ⟨n, F, hF, hband, hL, hL'⟩
    refine ⟨n, 0, F, fun _ j => j.elim0, hF, fun j => j.elim0,
      fun u hu => isRelBandSystem_fin_zero_iff.2 (isRelLinkParam_fin_zero_iff.2
        ⟨hband u hu, fun i s t _ => by simp⟩), ?_, ?_⟩
    · rw [arcSet_fin_zero, union_empty]
      exact hL
    · rw [arcSet_fin_zero, union_empty]
      exact hL'

/-- The framed link underlying a relative framed link without framed points in the whole
manifold. -/
def RelLink.toFramedLink {ξ : Fin 0 → ℝ → W} (L : RelLink I univ ξ) : FramedLink I W where
  carrier := L.1
  exists_bands := by
    obtain ⟨n, b, h, hL⟩ := isRelLink_fin_zero_iff_exists.1 L.2
    exact ⟨n, b, h.1, hL⟩

/-- With no framed points and the whole manifold as region, the isotopy classes of relative
framed links are the isotopy classes of framed links of `Skein.LinkClass`. -/
def relLinkClassEquiv (ξ : Fin 0 → ℝ → W) : RelLinkClass I univ ξ ≃ LinkClass I W where
  toFun := Quot.lift
    (fun L => Quotient.mk (FramedLink.isotopySetoid I W) (RelLink.toFramedLink L))
    (fun _ _ h => RelIsotopic.eq_of_forall_relBandIsotopic
      (fun L => Quotient.mk (FramedLink.isotopySetoid I W) (RelLink.toFramedLink L))
      (fun L L' h => Quotient.sound (FramedLink.BandIsotopic.isotopic
        ((relBandIsotopic_fin_zero_iff (RelLink.toFramedLink L) (RelLink.toFramedLink L')).1 h))) h)
  invFun := Quotient.lift
    (fun L : FramedLink I W => (Quot.mk _ ⟨(L : Set W), isRelLink_fin_zero_iff.2 ⟨L, rfl⟩⟩ :
      RelLinkClass I univ ξ))
    (fun L L' h => by
      change Relation.EqvGen FramedLink.BandIsotopic L L' at h
      induction h with
      | rel x y hxy =>
        exact Quot.sound (RelBandIsotopic.relIsotopic
          (L := ⟨(x : Set W), isRelLink_fin_zero_iff.2 ⟨x, rfl⟩⟩)
          (L' := ⟨(y : Set W), isRelLink_fin_zero_iff.2 ⟨y, rfl⟩⟩)
          ((relBandIsotopic_fin_zero_iff x y).2 hxy))
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2)
  left_inv := by
    rintro ⟨L⟩
    rfl
  right_inv := by
    rintro ⟨L⟩
    rfl

/-- With no framed points and the whole manifold as region, isotopy of relative framed links is
isotopy of framed links in the sense of `Skein.FramedLink.IsotopicB`. -/
theorem relIsotopic_iff_isotopic {ξ : Fin 0 → ℝ → W} (L L' : RelLink I univ ξ) :
    RelIsotopic I univ ξ L L' ↔
      (RelLink.toFramedLink L).IsotopicB (RelLink.toFramedLink L') := by
  rw [← RelLinkClass.mk_eq_mk_iff, ← (relLinkClassEquiv ξ).apply_eq_iff_eq]
  exact Quotient.eq (r := FramedLink.isotopySetoid I W)

/-- With no framed points and the whole manifold as region, skein triples of relative framed
links are the skein triples of `Skein.IsSkeinTriple`. -/
theorem isRelSkeinTriple_fin_zero_iff (o : Manifold.Orientation I W)
    {ξ : Fin 0 → ℝ → W} (Lp L0 Li : FramedLink I W) :
    IsRelSkeinTriple o univ ξ (Lp : Set W) (L0 : Set W) (Li : Set W) ↔
      IsSkeinTriple o Lp L0 Li := by
  constructor
  · rintro ⟨-, -, φ, hφ, -, ⟨n, m, b, a, hp, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    rw [isRelBandSystem_fin_zero_iff] at hp
    obtain rfl := hp.eq_zero_of_fin_zero
    refine ⟨φ, hφ, ⟨n, b, hp.1, ?_, ?_, ?_⟩, h1, h2, h3, h4, h5⟩
    · rw [hL, arcSet_fin_zero, union_empty]
    · rcases hover with h | ⟨j, -⟩
      · exact h
      · exact j.elim0
    · rcases hunder with h | ⟨j, -⟩
      · exact h
      · exact j.elim0
  · exact fun h => h.isRelSkeinTriple_univ ξ

/-- With no framed points and the whole manifold as region, the unions with a trivial framed
knot are those of `Skein.IsTrivialUnion`. -/
theorem isRelTrivialUnion_fin_zero_iff (o : Manifold.Orientation I W)
    {ξ : Fin 0 → ℝ → W} (L L' : FramedLink I W) :
    IsRelTrivialUnion o univ ξ (L : Set W) (L' : Set W) ↔ IsTrivialUnion o L L' := by
  constructor
  · rintro ⟨-, -, φ, hφ, -, hd, hL'⟩
    exact ⟨φ, hφ, hd, hL'⟩
  · exact fun h => h.isRelTrivialUnion_univ ξ

/-- A point is no framed link, so it has no union with a trivial framed knot. -/
theorem not_isRelTrivialUnion_singleton (o : Manifold.Orientation I W) (N : Set W)
    (ξ : Fin 0 → ℝ → W) (p : W) (L : Set W) : ¬ IsRelTrivialUnion o N ξ {p} L := by
  rintro ⟨h, -⟩
  obtain ⟨n, b, ⟨hb, -⟩, hL⟩ := isRelLink_fin_zero_iff_exists.1 h
  obtain ⟨i, s, -⟩ := hL.subset rfl
  have e {t : ℝ} (ht : |t| ≤ 1) : b i (s, t) = p := hL.superset ⟨i, s, t, ht, rfl⟩
  exact zero_ne_one (hb.2.2.2.1 i i s 0 s 1 (by simp) (by simp)
    ((e (by simp)).trans (e (by simp)).symm)).2.1

/-- With no framed points and the whole manifold as region, the relative Kauffman bracket skein
module is the Kauffman bracket skein module `Skein.SkeinModule`: there is a linear isomorphism
that sends the class of each framed link to its class. -/
theorem RelSkeinModule.exists_linearEquiv_skeinModule
    (o : Manifold.Orientation I W) (ξ : Fin 0 → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : RelSkeinModule o univ ξ R A ≃ₗ[R] SkeinModule o R A, ∀ L : FramedLink I W,
      e (RelSkeinModule.mk o univ ξ R A (L : Set W)) = SkeinModule.mk o R A L := by
  let f : (RelLinkClass I univ ξ →₀ R) ≃ₗ[R] (LinkClass I W →₀ R) :=
    Finsupp.domLCongr (relLinkClassEquiv ξ)
  have hf : ∀ (L : RelLink I univ ξ) (r : R), f (Finsupp.single (Quot.mk _ L) r) =
      Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I W) (RelLink.toFramedLink L)) r :=
    fun L r => Finsupp.domLCongr_single _ _ _
  have hmap : (Submodule.span R (relSkeinRelators o univ ξ R A)).map
      (f : (RelLinkClass I univ ξ →₀ R) →ₗ[R] (LinkClass I W →₀ R)) = skeinSubmodule o R A := by
    rw [Submodule.map_span, skeinSubmodule]
    congr 1
    ext x
    constructor
    · rintro ⟨r, ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩, rfl⟩
      · refine Or.inl ⟨RelLink.toFramedLink Lp, RelLink.toFramedLink L0,
          RelLink.toFramedLink Li, (isRelSkeinTriple_fin_zero_iff o _ _ _).1 h, ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf]
        rfl
      · refine Or.inr ⟨RelLink.toFramedLink L, RelLink.toFramedLink L',
          (isRelTrivialUnion_fin_zero_iff o _ _).1 h, ?_⟩
        simp only [LinearEquiv.coe_coe, map_add, map_smul, hf]
        rfl
    · rintro (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
      · refine ⟨_, Or.inl ⟨⟨(Lp : Set W), isRelLink_fin_zero_iff.2 ⟨Lp, rfl⟩⟩,
          ⟨(L0 : Set W), isRelLink_fin_zero_iff.2 ⟨L0, rfl⟩⟩,
          ⟨(Li : Set W), isRelLink_fin_zero_iff.2 ⟨Li, rfl⟩⟩,
          (isRelSkeinTriple_fin_zero_iff o _ _ _).2 h, rfl⟩, ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf]
        rfl
      · refine ⟨_, Or.inr ⟨⟨(L : Set W), isRelLink_fin_zero_iff.2 ⟨L, rfl⟩⟩,
          ⟨(L' : Set W), isRelLink_fin_zero_iff.2 ⟨L', rfl⟩⟩,
          (isRelTrivialUnion_fin_zero_iff o _ _).2 h, rfl⟩, ?_⟩
        simp only [LinearEquiv.coe_coe, map_add, map_smul, hf]
        rfl
  refine ⟨Submodule.Quotient.equiv _ _ f hmap, fun L => ?_⟩
  rw [RelSkeinModule.mk_of_isRelLink o univ ξ R A (isRelLink_fin_zero_iff.2 ⟨L, rfl⟩)]
  exact congrArg Submodule.Quotient.mk (hf _ 1)

/-- A real skein triple: the kink, the framed knot of `ℝ³` with one crossing, and its two
smoothings form a skein triple of relative framed links without framed points. -/
theorem isRelSkeinTriple_kink (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelSkeinTriple (Manifold.Orientation.euclidean 3) univ ξ
      (Kink.kink : Set (EuclideanSpace ℝ (Fin 3))) (Kink.kinkZero : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) :=
  (isRelSkeinTriple_fin_zero_iff _ _ _ _).2 Kink.isSkeinTriple_kink

/-- **The framing relation.**  In the relative skein module of `ℝ³` without framed points, the
class of the kink, a trivial framed knot with one more twist of the framing, is `-A³` times the
class of a trivial framed knot `O`.  With `A` and `A⁻¹` exchanged in the skein relation the factor
would be `-A⁻³`. -/
theorem RelSkeinModule.mk_kink (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) (R : Type*)
    [CommRing R] (A : Rˣ) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsRelTrivialUnion (Manifold.Orientation.euclidean 3) univ ξ ∅ O) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) univ ξ R A
        (Kink.kink : Set (EuclideanSpace ℝ (Fin 3))) =
      -((A : R) ^ 3 • RelSkeinModule.mk (Manifold.Orientation.euclidean 3) univ ξ R A O) := by
  obtain ⟨O', rfl⟩ := isRelLink_fin_zero_iff.1 hO.2.1
  rw [← FramedLink.coe_empty (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))] at hO
  obtain ⟨e, he⟩ := RelSkeinModule.exists_linearEquiv_skeinModule
    (Manifold.Orientation.euclidean 3) ξ R A
  apply e.injective
  rw [map_neg, map_smul, he, he]
  exact Kink.mk_kink_eq_neg_smul R A ((isRelTrivialUnion_fin_zero_iff _ _ _).1 hO)

/-- The roles of the two smoothings are fixed by the orientation: in Euclidean 3-space with its
standard orientation and without framed points, a skein triple with its two smoothings exchanged
is never a skein triple.  The total self-linking numbers modulo `4` of the three links tell the
two orders apart (`Skein.IsSkeinTriple.selfLinking_cases_euclidean`). -/
theorem IsRelSkeinTriple.not_swap_euclidean {ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)}
    {Lp L0 Li : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsRelSkeinTriple (Manifold.Orientation.euclidean 3) univ ξ Lp L0 Li) :
    ¬ IsRelSkeinTriple (Manifold.Orientation.euclidean 3) univ ξ Lp Li L0 := by
  intro h'
  obtain ⟨Kp, rfl⟩ := isRelLink_fin_zero_iff.1 h.isRelLink
  obtain ⟨K0, rfl⟩ := isRelLink_fin_zero_iff.1 h.1
  obtain ⟨Ki, rfl⟩ := isRelLink_fin_zero_iff.1 h.2.1
  have t := ((isRelSkeinTriple_fin_zero_iff _ _ _ _).1 h).selfLinking_cases_euclidean
  have t' := ((isRelSkeinTriple_fin_zero_iff _ _ _ _).1 h').selfLinking_cases_euclidean
  have two : (1 : ZMod 4) + 1 ≠ 0 := by decide
  rcases t with ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩ <;>
    rcases t' with ⟨ci', c0', si', s0'⟩ | ⟨ci', c0', si', s0'⟩ | ⟨ci', c0', si', s0'⟩ <;>
    first
    | omega
    | (apply two
       have e := s0.symm.trans s0'
       linear_combination (exp := 1) e)
    | (apply two
       have e := s0'.symm.trans s0
       linear_combination (exp := 1) e)

/-- The kink with its two smoothings in the wrong order is not a skein triple: the `0`-smoothing
and the `∞`-smoothing of a crossing cannot be exchanged. -/
theorem not_isRelSkeinTriple_kink_swap (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsRelSkeinTriple (Manifold.Orientation.euclidean 3) univ ξ
      (Kink.kink : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkInfty : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkZero : Set (EuclideanSpace ℝ (Fin 3))) :=
  (isRelSkeinTriple_kink ξ).not_swap_euclidean

end Core

section Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]
  {N : Set W} {ξ : Fin 0 → ℝ → W} {U : TopologicalSpace.Opens W}

/-- With no framed points, the relative framed links in the region `N` are the framed links of
the manifold that lie in the interior of `N`. -/
theorem isRelLink_fin_zero_iff_subset_interior {L : Set W} :
    IsRelLink I N ξ L ↔ ∃ K : FramedLink I W, (K : Set W) = L ∧ L ⊆ interior N := by
  constructor
  · intro h
    obtain ⟨n, b, hp, rfl⟩ := isRelLink_fin_zero_iff_exists.1 h
    refine ⟨⟨bandSet b, n, b, hp.1, rfl⟩, rfl, ?_⟩
    rintro x ⟨i, s, t, ht, rfl⟩
    exact hp.2 i s t ht
  · rintro ⟨K, rfl, hK⟩
    obtain ⟨n, b, hb, hKb⟩ := K.exists_bands
    have hKb' : (K : Set W) = bandSet b := hKb
    refine isRelLink_fin_zero_iff_exists.2 ⟨n, b, ⟨hb, fun i s t ht => hK ?_⟩, hKb'⟩
    rw [hKb']
    exact ⟨i, s, t, ht, rfl⟩

/-- With no framed points, the relative framed links in the region `N` are the framed links of
the interior of `N`, regarded as an open submanifold `U`. -/
theorem isRelLink_fin_zero_iff_opens (hU : (U : Set W) = interior N) {L : Set W} :
    IsRelLink I N ξ L ↔ ∃ K : FramedLink I U, Subtype.val '' (K : Set U) = L := by
  constructor
  · intro h
    obtain ⟨n, b, hp, rfl⟩ := isRelLink_fin_zero_iff_exists.1 h
    obtain ⟨b', hb', hbeq⟩ := hp.1.exists_opens (U := U) fun i s t ht => by
      have := hp.2 i s t ht
      rwa [← hU] at this
    exact ⟨⟨bandSet b', n, b', hb', rfl⟩, image_val_bandSet hbeq⟩
  · rintro ⟨K, rfl⟩
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    have hK' : (K : Set U) = bandSet b := hK
    refine isRelLink_fin_zero_iff_exists.2
      ⟨n, fun i p => (b i p : W), ⟨hb.subtype_val, fun i s t _ => ?_⟩, ?_⟩
    · rw [← hU]
      exact (b i (s, t)).2
    · rw [hK', bandSet_comp]

/-- With no framed points, an isotopy of relative framed links in the region `N` is an isotopy
of bands in the interior of `N`, regarded as an open submanifold `U`. -/
theorem relBandIsotopic_fin_zero_iff_opens (hU : (U : Set W) = interior N) (K K' : FramedLink I U) :
    RelBandIsotopic I N ξ (Subtype.val '' (K : Set U)) (Subtype.val '' (K' : Set U)) ↔
      K.BandIsotopic K' := by
  constructor
  · rintro ⟨n, m, b, a, hb, -, hp, hL, hL'⟩
    simp only [isRelBandSystem_fin_zero_iff] at hp
    obtain rfl := (hp 0 ⟨le_rfl, zero_le_one⟩).eq_zero_of_fin_zero
    obtain ⟨G, hG, hGb, hG0, hG1⟩ := exists_bands_opens_of_family (U := U) hb
      (fun u hu => (hp u hu).1) fun u hu i s t ht => by
        have := (hp u hu).2.1 i s t ht
        rwa [← hU] at this
    refine ⟨n, G, hG, fun u _ => hGb u, ?_, ?_⟩
    · apply Set.image_injective.2 Subtype.val_injective
      rw [hL, arcSet_fin_zero, union_empty]
      exact (image_val_bandSet hG0).symm
    · apply Set.image_injective.2 Subtype.val_injective
      rw [hL', arcSet_fin_zero, union_empty]
      exact (image_val_bandSet hG1).symm
  · rintro ⟨n, F, hF, hband, hK, hK'⟩
    have hK0 : (K : Set U) = bandSet (F 0) := hK
    have hK1 : (K' : Set U) = bandSet (F 1) := hK'
    refine ⟨n, 0, fun u i p => (F u i p : W), fun _ j => j.elim0,
      fun i => contMDiff_subtype_val.comp (hF i), fun j => j.elim0, fun u hu =>
        isRelBandSystem_fin_zero_iff.2 (isRelLinkParam_fin_zero_iff.2
          ⟨(hband u hu).subtype_val, fun i s t _ => ?_⟩), ?_, ?_⟩
    · rw [← hU]
      exact (F u i (s, t)).2
    · rw [arcSet_fin_zero, union_empty, hK0, bandSet_comp]
    · rw [arcSet_fin_zero, union_empty, hK1, bandSet_comp]

/-- The framed link of the interior of the region, regarded as an open submanifold `U`, that
underlies a relative framed link without framed points. -/
def RelLink.toFramedLinkOpens (hU : (U : Set W) = interior N) (L : RelLink I N ξ) :
    FramedLink I U where
  carrier := Subtype.val ⁻¹' L.1
  exists_bands := by
    obtain ⟨K, hK⟩ := (isRelLink_fin_zero_iff_opens hU).1 L.2
    obtain ⟨n, b, hb, hKb⟩ := K.exists_bands
    refine ⟨n, b, hb, ?_⟩
    rw [← hK, preimage_image_eq _ Subtype.val_injective]
    exact hKb

/-- The image in the ambient manifold of the framed link underlying a relative framed link is
the relative framed link. -/
theorem RelLink.image_toFramedLinkOpens (hU : (U : Set W) = interior N) (L : RelLink I N ξ) :
    Subtype.val '' (L.toFramedLinkOpens hU : Set U) = L.1 := by
  obtain ⟨K, hK⟩ := (isRelLink_fin_zero_iff_opens hU).1 L.2
  exact image_preimage_eq_of_subset (hK.symm.subset.trans (image_subset_range _ _))

/-- The relative framed link underlying the image of a framed link `K` of the open submanifold
is `K`. -/
theorem RelLink.toFramedLinkOpens_image (hU : (U : Set W) = interior N) (K : FramedLink I U)
    (h : IsRelLink I N ξ (Subtype.val '' (K : Set U))) :
    RelLink.toFramedLinkOpens hU ⟨Subtype.val '' (K : Set U), h⟩ = K :=
  FramedLink.ext (preimage_image_eq _ Subtype.val_injective)

/-- With no framed points, the isotopy classes of relative framed links in the region `N` are the
isotopy classes of framed links of the interior of `N`, regarded as an open submanifold `U`. -/
noncomputable def relLinkClassEquivOpens (hU : (U : Set W) = interior N) :
    RelLinkClass I N ξ ≃ LinkClass I U where
  toFun := Quot.lift
    (fun L => Quotient.mk (FramedLink.isotopySetoid I U) (RelLink.toFramedLinkOpens hU L))
    (fun _ _ h => RelIsotopic.eq_of_forall_relBandIsotopic
      (fun L => Quotient.mk (FramedLink.isotopySetoid I U) (RelLink.toFramedLinkOpens hU L))
      (fun L L' h => Quotient.sound (FramedLink.BandIsotopic.isotopic
        ((relBandIsotopic_fin_zero_iff_opens hU _ _).1 (by
          rwa [RelLink.image_toFramedLinkOpens, RelLink.image_toFramedLinkOpens])))) h)
  invFun := Quotient.lift
    (fun K : FramedLink I U => (Quot.mk _ ⟨Subtype.val '' (K : Set U),
      (isRelLink_fin_zero_iff_opens hU).2 ⟨K, rfl⟩⟩ : RelLinkClass I N ξ))
    (fun K K' h => by
      change Relation.EqvGen FramedLink.BandIsotopic K K' at h
      induction h with
      | rel x y hxy =>
        exact Quot.sound (RelBandIsotopic.relIsotopic
          (L := ⟨Subtype.val '' (x : Set U), (isRelLink_fin_zero_iff_opens hU).2 ⟨x, rfl⟩⟩)
          (L' := ⟨Subtype.val '' (y : Set U), (isRelLink_fin_zero_iff_opens hU).2 ⟨y, rfl⟩⟩)
          ((relBandIsotopic_fin_zero_iff_opens hU x y).2 hxy))
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2)
  left_inv := by
    rintro ⟨L⟩
    exact congrArg (Quot.mk _) (Subtype.ext (RelLink.image_toFramedLinkOpens hU L))
  right_inv := by
    rintro ⟨K⟩
    exact congrArg (Quotient.mk _) (RelLink.toFramedLinkOpens_image hU K _)


/-- With no framed points, the skein triples of relative framed links in the region `N` are the
skein triples of the interior of `N`, regarded as an open submanifold `U`. -/
theorem isRelSkeinTriple_fin_zero_iff_opens (o : Manifold.Orientation I W)
    (hU : (U : Set W) = interior N) (Kp K0 Ki : FramedLink I U) :
    IsRelSkeinTriple o N ξ (Subtype.val '' (Kp : Set U)) (Subtype.val '' (K0 : Set U))
      (Subtype.val '' (Ki : Set U)) ↔ IsSkeinTriple (o.restrictOpens U) Kp K0 Ki := by
  have hinj := Set.image_injective.2 (Subtype.val_injective (p := fun x : W => x ∈ U))
  constructor
  · rintro ⟨-, -, φ, hφ, hφN, ⟨n, m, b, a, hp, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    rw [isRelBandSystem_fin_zero_iff] at hp
    obtain rfl := hp.eq_zero_of_fin_zero
    rw [arcSet_fin_zero, union_empty] at hL
    obtain ⟨φ', hφ', hφeq⟩ := hφ.exists_opens (U := U) (by rwa [← hU] at hφN)
    obtain ⟨b', hb', hbeq⟩ := hp.1.exists_opens (U := U) fun i s t ht => by
      have := hp.2.1 i s t ht
      rwa [← hU] at this
    have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall →
        Subtype.val '' (φ' '' S) = φ '' S := fun S hS => image_val_image_of_eqOn hφeq hS
    have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall) →
        (IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ) → IsCrossStrip b' φ' σ := by
      rintro σ hσ (⟨i, t₀, c, e, hc, he, h⟩ | ⟨j, -⟩)
      · refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => Subtype.ext ?_⟩
        have hes : |e * s| ≤ 1 := by
          rw [abs_mul, he, one_mul]
          exact abs_le.2 hs
        rw [hbeq i _ _ hes, h t ht s hs, hφeq _ (hσ (t, s) ⟨ht, hs⟩)]
      · exact j.elim0
    refine ⟨φ', hφ', ⟨n, b', hb', ?_, hstrip _ (fun p hp => overStrip_mem_standardBall hp) hover,
      hstrip _ (fun p hp => underStrip_mem_standardBall hp) hunder⟩, ?_, ?_, ?_, ?_, ?_⟩
    · apply hinj
      rw [hL]
      exact (image_val_bandSet hbeq).symm
    · apply hinj
      rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right]
      exact h1
    · apply hinj
      rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right]
      exact h2
    · apply hinj
      rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right]
      exact h3
    · apply hinj
      rw [image_sdiff Subtype.val_injective, image_sdiff Subtype.val_injective,
        himg _ subset_rfl]
      exact h4
    · apply hinj
      rw [image_sdiff Subtype.val_injective, image_sdiff Subtype.val_injective,
        himg _ subset_rfl]
      exact h5
  · rintro ⟨φ', hφ', ⟨n, b', hb', hK, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    have hK' : (Kp : Set U) = bandSet b' := hK
    have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
        Subtype.val '' (φ' '' S) = (fun x => (φ' x : W)) '' S := fun S => image_image _ _ _
    have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsCrossStrip b' φ' σ →
        IsCrossStrip (fun i p => (b' i p : W)) (fun x => (φ' x : W)) σ := by
      rintro σ ⟨i, t₀, c, e, hc, he, h⟩
      exact ⟨i, t₀, c, e, hc, he, fun t ht s hs => congrArg Subtype.val (h t ht s hs)⟩
    refine ⟨(isRelLink_fin_zero_iff_opens hU).2 ⟨K0, rfl⟩,
      (isRelLink_fin_zero_iff_opens hU).2 ⟨Ki, rfl⟩, fun x => (φ' x : W),
      hφ'.comp contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U), ?_,
      ⟨n, 0, fun i p => (b' i p : W), fun j => j.elim0,
        isRelBandSystem_fin_zero_iff.2 (isRelLinkParam_fin_zero_iff.2
          ⟨hb'.subtype_val, fun i s t _ => ?_⟩), ?_,
        Or.inl (hstrip _ hover), Or.inl (hstrip _ hunder)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨y, -, rfl⟩
      rw [← hU]
      exact (φ' y).2
    · rw [← hU]
      exact (b' i (s, t)).2
    · rw [arcSet_fin_zero, union_empty, hK', bandSet_comp]
    · rw [← himg, ← himg, ← image_inter Subtype.val_injective, h1]
    · rw [← himg, ← himg, ← image_inter Subtype.val_injective, h2]
    · rw [← himg, ← himg, ← image_inter Subtype.val_injective, h3]
    · rw [← himg, ← image_sdiff Subtype.val_injective, ← image_sdiff Subtype.val_injective, h4]
    · rw [← himg, ← image_sdiff Subtype.val_injective, ← image_sdiff Subtype.val_injective, h5]

/-- With no framed points, the unions with a trivial framed knot in the region `N` are those of
the interior of `N`, regarded as an open submanifold `U`. -/
theorem isRelTrivialUnion_fin_zero_iff_opens (o : Manifold.Orientation I W)
    (hU : (U : Set W) = interior N) (K K' : FramedLink I U) :
    IsRelTrivialUnion o N ξ (Subtype.val '' (K : Set U)) (Subtype.val '' (K' : Set U)) ↔
      IsTrivialUnion (o.restrictOpens U) K K' := by
  have hinj := Set.image_injective.2 (Subtype.val_injective (p := fun x : W => x ∈ U))
  constructor
  · rintro ⟨-, -, φ, hφ, hφN, hd, hL'⟩
    obtain ⟨φ', hφ', hφeq⟩ := hφ.exists_opens (U := U) (by rwa [← hU] at hφN)
    have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall →
        Subtype.val '' (φ' '' S) = φ '' S := fun S hS => image_val_image_of_eqOn hφeq hS
    refine ⟨φ', hφ', ?_, ?_⟩
    · rw [← himg _ subset_rfl] at hd
      exact (disjoint_image_iff Subtype.val_injective).1 hd
    · apply hinj
      rw [image_union, himg _ standardAnnulus_subset_standardBall]
      exact hL'
  · rintro ⟨φ', hφ', hd, hK'⟩
    have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
        Subtype.val '' (φ' '' S) = (fun x => (φ' x : W)) '' S := fun S => image_image _ _ _
    refine ⟨(isRelLink_fin_zero_iff_opens hU).2 ⟨K, rfl⟩,
      (isRelLink_fin_zero_iff_opens hU).2 ⟨K', rfl⟩, fun x => (φ' x : W),
      hφ'.comp contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U), ?_,
      ?_, ?_⟩
    · rintro x ⟨y, -, rfl⟩
      rw [← hU]
      exact (φ' y).2
    · rw [← himg]
      exact (disjoint_image_iff Subtype.val_injective).2 hd
    · rw [← himg, ← image_union]
      exact congrArg (Subtype.val '' ·) hK'

/-- With no framed points, the relative Kauffman bracket skein module of the region `N` is the
Kauffman bracket skein module `Skein.SkeinModule` of the interior of `N`, regarded as an open
submanifold `U` with the restricted orientation: there is a linear isomorphism that sends the
class of each framed link of `U`, seen in `N`, to its class. -/
theorem RelSkeinModule.exists_linearEquiv_skeinModule_opens (o : Manifold.Orientation I W)
    (hU : (U : Set W) = interior N) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : RelSkeinModule o N ξ R A ≃ₗ[R] SkeinModule (o.restrictOpens U) R A,
      ∀ K : FramedLink I U, e (RelSkeinModule.mk o N ξ R A (Subtype.val '' (K : Set U))) =
        SkeinModule.mk (o.restrictOpens U) R A K := by
  let f : (RelLinkClass I N ξ →₀ R) ≃ₗ[R] (LinkClass I U →₀ R) :=
    Finsupp.domLCongr (relLinkClassEquivOpens hU)
  have hf : ∀ (L : RelLink I N ξ) (r : R), f (Finsupp.single (Quot.mk _ L) r) =
      Finsupp.single
        (Quotient.mk (FramedLink.isotopySetoid I U) (RelLink.toFramedLinkOpens hU L)) r :=
    fun L r => Finsupp.domLCongr_single _ _ _
  have hrel : ∀ K : FramedLink I U, IsRelLink I N ξ (Subtype.val '' (K : Set U)) := fun K =>
    (isRelLink_fin_zero_iff_opens hU).2 ⟨K, rfl⟩
  have hmap : (Submodule.span R (relSkeinRelators o N ξ R A)).map
      (f : (RelLinkClass I N ξ →₀ R) →ₗ[R] (LinkClass I U →₀ R)) =
        skeinSubmodule (o.restrictOpens U) R A := by
    rw [Submodule.map_span, skeinSubmodule]
    congr 1
    ext x
    constructor
    · rintro ⟨r, ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩, rfl⟩
      · refine Or.inl ⟨RelLink.toFramedLinkOpens hU Lp, RelLink.toFramedLinkOpens hU L0,
          RelLink.toFramedLinkOpens hU Li,
          (isRelSkeinTriple_fin_zero_iff_opens (ξ := ξ) o hU _ _ _).1 ?_, ?_⟩
        · rwa [RelLink.image_toFramedLinkOpens, RelLink.image_toFramedLinkOpens,
            RelLink.image_toFramedLinkOpens]
        · simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf]
          rfl
      · refine Or.inr ⟨RelLink.toFramedLinkOpens hU L, RelLink.toFramedLinkOpens hU L',
          (isRelTrivialUnion_fin_zero_iff_opens (ξ := ξ) o hU _ _).1 ?_, ?_⟩
        · rwa [RelLink.image_toFramedLinkOpens, RelLink.image_toFramedLinkOpens]
        · simp only [LinearEquiv.coe_coe, map_add, map_smul, hf]
          rfl
    · rintro (⟨Kp, K0, Ki, h, rfl⟩ | ⟨K, K', h, rfl⟩)
      · refine ⟨_, Or.inl ⟨⟨_, hrel Kp⟩, ⟨_, hrel K0⟩, ⟨_, hrel Ki⟩,
          (isRelSkeinTriple_fin_zero_iff_opens o hU _ _ _).2 h, rfl⟩, ?_⟩
        simp only [LinearEquiv.coe_coe, map_sub, map_smul, hf,
          RelLink.toFramedLinkOpens_image]
        rfl
      · refine ⟨_, Or.inr ⟨⟨_, hrel K⟩, ⟨_, hrel K'⟩,
          (isRelTrivialUnion_fin_zero_iff_opens o hU _ _).2 h, rfl⟩, ?_⟩
        simp only [LinearEquiv.coe_coe, map_add, map_smul, hf,
          RelLink.toFramedLinkOpens_image]
        rfl
  refine ⟨Submodule.Quotient.equiv _ _ f hmap, fun K => ?_⟩
  rw [RelSkeinModule.mk_of_isRelLink o N ξ R A (hrel K)]
  have h1 := hf ⟨_, hrel K⟩ 1
  rw [RelLink.toFramedLinkOpens_image] at h1
  exact congrArg Submodule.Quotient.mk h1

end Interior

section Hole

open SlabBand

/-- The standard flat annulus lies in the interior of the pierced slab; it runs around the
hole. -/
theorem standardAnnulus_subset_interior_pierced : standardAnnulus ⊆ interior pierced := by
  refine Subset.trans (fun p hp => ?_)
    (interior_maximal (fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩) isOpen_openPierced)
  obtain ⟨-, h1, h4⟩ := hp
  refine ⟨?_, by linarith⟩
  rw [abs_lt]
  constructor <;> nlinarith [mul_self_nonneg (p 1), mul_self_nonneg (p 0 - 4),
    mul_self_nonneg (p 0 + 4)]

/-- The standard flat annulus is a relative framed link in the pierced slab. -/
theorem isRelLink_standardAnnulus_pierced (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced ξ standardAnnulus := by
  refine isRelLink_fin_zero_iff_exists.2 ⟨1, fun _ => tiltedBand 0,
    ⟨isBandFamily_tiltedBand 0, fun i s t ht => ?_⟩, bandSet_tiltedBand_zero.symm⟩
  apply standardAnnulus_subset_interior_pierced
  rw [← bandSet_tiltedBand_zero]
  exact ⟨i, s, t, ht, rfl⟩

/-- In the slab, where the hole of the pierced slab is filled, the standard flat annulus is a
trivial framed knot: it is the union of the empty link with a trivial framed knot. -/
theorem isRelTrivialUnion_standardAnnulus_slab (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelTrivialUnion (Manifold.Orientation.euclidean 3) slab ξ ∅ standardAnnulus := by
  refine ⟨isRelLink_empty slab ξ, ?_, id, isOrientedBall_id, ?_, by simp, by simp⟩
  · exact (isRelLink_standardAnnulus_pierced ξ).mono pierced_subset_slab
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ fun i => i.elim0
  · rw [image_id]
    refine Subset.trans (fun p hp => ?_)
      (interior_maximal (fun p hp => (le_of_lt hp : |p 0| ≤ 4)) isOpen_openSlab)
    exact lt_of_le_of_lt (hp 0) (by norm_num)

/-- In the slab, where the hole of the pierced slab is filled, the class of the standard flat
annulus is `-(A² + A⁻²)` times the class of the empty link. -/
theorem RelSkeinModule.mk_standardAnnulus_slab (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3))
    (R : Type*) [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) slab ξ R A standardAnnulus =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3) slab ξ R A ∅) :=
  RelSkeinModule.mk_trivialUnion _ _ _ R A (isRelTrivialUnion_standardAnnulus_slab ξ)

/-- In the pierced slab the standard flat annulus, which runs around the hole, is not a trivial
framed knot: over a ring in which `2 ≠ 0`, for `A + A⁻¹ = 1`, its class is not `-(A² + A⁻²)`
times the class of the empty link.  The two are told apart by the sign functional of the skein
module of the interior of the pierced slab for the function `x + i y`, which has no zeros there
and no continuous square root along the annulus. -/
theorem RelSkeinModule.mk_standardAnnulus_pierced_ne (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3))
    (R : Type*) [CommRing R] (A : Rˣ) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced ξ R A standardAnnulus ≠
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced ξ R A ∅) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨interior pierced, isOpen_interior⟩
  have hU : (U : Set (EuclideanSpace ℝ (Fin 3))) = interior pierced := rfl
  obtain ⟨e, he⟩ := RelSkeinModule.exists_linearEquiv_skeinModule_opens (ξ := ξ)
    (Manifold.Orientation.euclidean 3) hU R A
  let u : U → ℂ := fun p => (((p : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
    (((p : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I
  have hu : Continuous u := by
    have h0 : Continuous fun p : U => (p : EuclideanSpace ℝ (Fin 3)) 0 :=
      (SlabBand.continuous_apply 0).comp continuous_subtype_val
    have h1 : Continuous fun p : U => (p : EuclideanSpace ℝ (Fin 3)) 1 :=
      (SlabBand.continuous_apply 1).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  have hne : ∀ p, u p ≠ 0 := fun p h => by
    have hp : (p : EuclideanSpace ℝ (Fin 3)) ∈ pierced := interior_subset p.2
    have hre : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
      simpa [u] using congrArg Complex.re h
    have him : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simpa [u] using congrArg Complex.im h
    have := hp.2
    rw [hre, him] at this
    norm_num at this
  obtain ⟨b', hb', hbeq⟩ := (isBandFamily_tiltedBand 0).exists_opens (U := U) fun i s t ht => by
    apply standardAnnulus_subset_interior_pierced
    rw [← bandSet_tiltedBand_zero]
    exact ⟨i, s, t, ht, rfl⟩
  let K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U := ⟨bandSet b', 1, b', hb', rfl⟩
  have hK : Subtype.val '' (K : Set U) = standardAnnulus :=
    (image_val_bandSet hbeq).trans bandSet_tiltedBand_zero
  have hcoord : ∀ s : ℝ, u (b' 0 (s, 0)) =
      ((3 / 2 * Real.cos (2 * Real.pi * s) : ℝ) : ℂ) +
        ((3 / 2 * Real.sin (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I := by
    intro s
    have h := hbeq 0 s 0 (by norm_num)
    show (((b' 0 (s, 0) : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
      (((b' 0 (s, 0) : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I = _
    rw [h]
    simp [tiltedBand]
  have hsign : K.sqrtSign u = -1 := by
    rw [K.sqrtSign_eq_prod_band hb' rfl, Fin.prod_univ_one]
    refine pieceSign_of_not_hasSqrtOn (SqrtSection.not_hasSqrtOn_of_half_period
      (γ := fun s => b' 0 (s, 0)) ((hb'.continuous 0).comp (continuous_id.prodMk continuous_const))
      (fun s => ⟨(s, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩) (fun s => hb'.2.1 0 s 0) (fun s => ?_)
      fun s => hne _)
    rw [hcoord, hcoord, show 2 * Real.pi * (s + 1 / 2) = 2 * Real.pi * s + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]
    push_cast
    ring
  have e1 : e (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced ξ R A
      standardAnnulus) = SkeinModule.mk _ R A K := by
    rw [← hK]
    exact he K
  have e0 : e (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced ξ R A ∅) =
      SkeinModule.mk _ R A ∅ := by
    have h := he ∅
    rwa [FramedLink.coe_empty, image_empty] at h
  intro hcon
  have h1 := congrArg (fun x => SkeinModule.sqrtSignHom _ R A u hu hne hA (e x)) hcon
  simp only [map_neg, map_smul, e1, e0, SkeinModule.sqrtSignHom_mk, hsign,
    FramedLink.sqrtSign_empty, smul_eq_mul] at h1
  have hAA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  apply h2
  push_cast at h1
  linear_combination -h1 + ((A : R) + ((A⁻¹ : Rˣ) : R) + 1) * hA - 2 * hAA

/-- In the pierced slab the standard flat annulus is not the union of the empty link with a
trivial framed knot: the annulus runs around the hole, so no coordinate ball inside the pierced
slab has it as its flat annulus, although the standard ball of `ℝ³` does. -/
theorem not_isRelTrivialUnion_standardAnnulus_pierced
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsRelTrivialUnion (Manifold.Orientation.euclidean 3) pierced ξ ∅ standardAnnulus := by
  intro h
  have hA : ((-1 : (ZMod 3)ˣ) : ZMod 3) + (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by
    decide
  exact RelSkeinModule.mk_standardAnnulus_pierced_ne ξ (ZMod 3) (-1) hA (by decide)
    (RelSkeinModule.mk_trivialUnion _ _ _ (ZMod 3) (-1) h)

/-- **A trivial component is unlinked.**  A ring around the standard flat annulus misses it, and the
two form a Hopf link.  This link is not the union of the ring with a trivial framed knot: a ball
with the annulus in it meets the ring. -/
theorem not_isRelTrivialUnion_annulusWithRing (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Disjoint (annulusRing : Set (EuclideanSpace ℝ (Fin 3))) standardAnnulus ∧
      ¬IsRelTrivialUnion (Manifold.Orientation.euclidean 3) univ ξ
        (annulusRing : Set (EuclideanSpace ℝ (Fin 3)))
        (annulusWithRing : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨disjoint_annulusRing, ?_⟩
  rintro ⟨-, -, φ, hφ, -, hd, hL⟩
  have hann : standardAnnulus ⊆ φ '' standardAnnulus := fun x hx =>
    (hL.subset (coe_annulusWithRing.symm.subset (Or.inl hx))).resolve_left fun hxR =>
      disjoint_left.1 disjoint_annulusRing hxR hx
  exact not_disjoint_annulusRing_of_subset hφ.1.continuous hφ.2.2
    (hann.trans (image_mono annulus_subset_cube)) hd

/-- Filling the hole adds relations: over a ring in which `2 ≠ 0`, for `A + A⁻¹ = 1`, the map of
relative skein modules induced by the inclusion of the pierced slab into the slab is not
injective.  It identifies the class of the annulus around the hole with `-(A² + A⁻²)` times the
class of the empty link. -/
theorem RelSkeinModule.not_injective_map_pierced_slab (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3))
    (R : Type*) [CommRing R] (A : Rˣ) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0)
    (f : RelSkeinModule (Manifold.Orientation.euclidean 3) pierced ξ R A →ₗ[R]
      RelSkeinModule (Manifold.Orientation.euclidean 3) slab ξ R A)
    (hf : ∀ L, IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced ξ L →
      f (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) pierced ξ R A L) =
        RelSkeinModule.mk (Manifold.Orientation.euclidean 3) slab ξ R A L) :
    ¬ Function.Injective f := by
  intro hinj
  apply RelSkeinModule.mk_standardAnnulus_pierced_ne ξ R A hA h2
  apply hinj
  rw [map_neg, map_smul, hf _ (isRelLink_standardAnnulus_pierced ξ),
    hf _ (isRelLink_empty pierced ξ)]
  exact RelSkeinModule.mk_standardAnnulus_slab ξ R A

end Hole

section Line

open Kink

/-- The kink and its two smoothings are relative framed links in the complement of the line
through the point `(1, 0, 0)` in the direction `(1, 0, 1)`.  The line passes through the
crossing of the kink, between its two strands, and through the ball in which the three links
differ. -/
theorem isRelLink_kink_compl_skewLine (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) skewLineᶜ ξ
        (kink : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) skewLineᶜ ξ
        (kinkZero : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) skewLineᶜ ξ
        (kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hint : interior skewLineᶜ = skewLineᶜ := isClosed_skewLine.isOpen_compl.interior_eq
  refine ⟨isRelLink_fin_zero_iff_subset_interior.2 ⟨kink, rfl, ?_⟩,
    isRelLink_fin_zero_iff_subset_interior.2 ⟨kinkZero, rfl, ?_⟩,
    isRelLink_fin_zero_iff_subset_interior.2 ⟨kinkInfty, rfl, ?_⟩⟩
  · rw [hint]
    exact disjoint_kink_skewLine.subset_compl_right
  · rw [hint]
    exact disjoint_kinkZero_skewLine.subset_compl_right
  · rw [hint]
    exact disjoint_kinkInfty_skewLine.subset_compl_right

/-- The coordinate ball of a skein triple must lie in the region.  The kink and its two
smoothings, a skein triple of `ℝ³` (`Skein.isRelSkeinTriple_kink`), are relative framed links in
the complement of the line through the crossing of the kink, but they are not a skein triple
there: every ball in which they differ by the standard pictures meets the line.  The function
`x - 1 - z + i y` has no zeros in the complement of the line; it has no continuous square root
along the outer annulus of the `0`-smoothing, and it has one along its inner annulus and along
the `∞`-smoothing, whereas the three links of a skein triple have the same sign
(`Skein.IsSkeinTriple.sqrtSign_eq`). -/
theorem not_isRelSkeinTriple_kink_compl_skewLine (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsRelSkeinTriple (Manifold.Orientation.euclidean 3) skewLineᶜ ξ
      (kink : Set (EuclideanSpace ℝ (Fin 3))) (kinkZero : Set (EuclideanSpace ℝ (Fin 3)))
      (kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro h
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨skewLineᶜ, isClosed_skewLine.isOpen_compl⟩
  have hU : (U : Set (EuclideanSpace ℝ (Fin 3))) = interior skewLineᶜ :=
    isClosed_skewLine.isOpen_compl.interior_eq.symm
  obtain ⟨Kp, hKp⟩ := (isRelLink_fin_zero_iff_opens hU).1 h.isRelLink
  obtain ⟨K0, hK0⟩ := (isRelLink_fin_zero_iff_opens hU).1 h.1
  obtain ⟨Ki, hKi⟩ := (isRelLink_fin_zero_iff_opens hU).1 h.2.1
  rw [← hKp, ← hK0, ← hKi] at h
  have ht := (isRelSkeinTriple_fin_zero_iff_opens (Manifold.Orientation.euclidean 3) hU
    Kp K0 Ki).1 h
  have hu : Continuous fun p : U => skewFun p := continuous_skewFun.comp continuous_subtype_val
  have hne : ∀ p : U, skewFun p ≠ 0 := fun p hp => p.2 (skewFun_eq_zero_iff.1 hp)
  obtain ⟨h0, hi⟩ := ht.sqrtSign_eq hu hne
  rw [FramedLink.sqrtSign_comp_val skewFun hK0, sqrtSign_kinkZero_skewFun] at h0
  rw [FramedLink.sqrtSign_comp_val skewFun hKi, sqrtSign_kinkInfty_skewFun, ← h0] at hi
  norm_num at hi

end Line

section Kauffman

/-! ### The Kauffman relation in the bracket module

The relative Kauffman skein module `Skein.RelKauffmanSkeinModule`, defined over this file, has
two parameters `a`, `x` and the relations `L₊ + L₋ = x (L₀ + L∞)` and `L⁽¹⁾ = a L`, where `L₋` is
`L₊` with the other strand on top.  The module of this file has the one parameter `A`.  Its
classes satisfy the first relation with `x = A + A⁻¹`, and with no other `x` in general. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- A band of a standard picture which is a lengthwise piece of a rectangle of a family stays one
when it is run through with the opposite transverse direction. -/
theorem IsArcCrossStrip.congr_flip {W : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → W} {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ) (hσ : ∀ t s, ψ (σ' (t, s)) = φ (σ (t, -s))) :
    IsArcCrossStrip a ψ σ' := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  refine ⟨j, t₀, c, -e, hc, by rwa [abs_neg], fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h t ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨h0, h1, by rw [hσ, ← h2, neg_mul, mul_neg]⟩

/-- A band of a standard picture which is a lengthwise piece of a rectangle of a family stays one
when it is run through backwards. -/
theorem IsArcCrossStrip.congr_reverse {W : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → W} {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ) (hσ : ∀ t s, ψ (σ' (t, s)) = φ (σ (-t, s))) :
    IsArcCrossStrip a ψ σ' := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  refine ⟨j, t₀, -c, e, neg_ne_zero.2 hc, he, fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs
  rw [mul_neg, ← neg_mul] at h0 h1 h2
  exact ⟨h0, h1, by rw [hσ, ← h2]⟩

variable {o : Manifold.Orientation I W} {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **The crossing with the other strand on top.**  Let `L₋`, `L₀`, `L∞` be relative framed
links that coincide outside an oriented coordinate ball inside the region, and in the ball are
the standard crossing with the other strand on top, the `0`-smoothing and the `∞`-smoothing,
the two bands of the crossing being lengthwise pieces of bands of `L₋`.  Then `(L₋, L∞, L₀)` is
a skein triple, the two smoothings in the other order: seen through the ball turned by a quarter
turn, `L₋` is the standard crossing, `L∞` its `0`-smoothing and `L₀` its `∞`-smoothing. -/
theorem isRelSkeinTriple_of_oppositeCrossing {Lm L0 Li : Set W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hN : φ '' standardBall ⊆ interior N) (hL0 : IsRelLink I N ξ L0) (hLi : IsRelLink I N ξ Li)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hb : IsRelBandSystem I N ξ b a)
    (hLm : Lm = bandSet b ∪ arcSet a)
    (hov : IsCrossStrip b φ oppositeOverStrip ∨ IsArcCrossStrip a φ oppositeOverStrip)
    (hun : IsCrossStrip b φ oppositeUnderStrip ∨ IsArcCrossStrip a φ oppositeUnderStrip)
    (hm : Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall))
    (h0 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hi : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hm0 : Lm \ φ '' standardBall = L0 \ φ '' standardBall)
    (hmi : Lm \ φ '' standardBall = Li \ φ '' standardBall) :
    IsRelSkeinTriple o N ξ Lm Li L0 := by
  have hball := image_comp_quarterTurn_standardBall φ
  refine ⟨hLi, hL0, φ ∘ quarterTurn, hφ.comp_quarterTurn, by rwa [hball],
    ⟨n, m, b, a, hb, hLm, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hov.imp
      (fun h => h.of_eq_flip fun t s => by rw [Function.comp_apply, Kink.quarterTurn_overStrip])
      (fun h => h.congr_flip fun t s => by rw [Function.comp_apply, Kink.quarterTurn_overStrip])
  · exact hun.imp
      (fun h => h.of_eq_reverse fun t s => by
        rw [Function.comp_apply, Kink.quarterTurn_underStrip])
      (fun h => h.congr_reverse fun t s => by
        rw [Function.comp_apply, Kink.quarterTurn_underStrip])
  · rw [hball, hm, image_comp_quarterTurn,
      ← Kink.oppositeCrossingTangle_eq_image_quarterTurn]
  · rw [hball, hi, image_comp_quarterTurn, ← inftySmoothing_eq_image_quarterTurn]
  · rw [hball, h0, image_comp_quarterTurn, ← zeroSmoothing_eq_image_quarterTurn]
  · rw [hball]
    exact hmi
  · rw [hball]
    exact hm0

variable (o N ξ) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The Kauffman relation in the Kauffman bracket skein module.**  Let `(L₊, L₀, L∞)` be a
skein triple of relative framed links and let `(L₋, L∞, L₀)` be a skein triple, as it is when
`L₋` is `L₊` with the other strand on top (`Skein.isRelSkeinTriple_of_oppositeCrossing`).  Then
`[L₊] + [L₋] = (A + A⁻¹) ([L₀] + [L∞])` in the relative Kauffman bracket skein module: the
classes satisfy the skein relation `L₊ + L₋ = x (L₀ + L∞)` of the relative Kauffman skein module
`Skein.RelKauffmanSkeinModule` for `x = A + A⁻¹`. -/
theorem RelSkeinModule.mk_add_mk_of_isRelSkeinTriple {Lp Lm L0 Li : Set W}
    (hp : IsRelSkeinTriple o N ξ Lp L0 Li) (hm : IsRelSkeinTriple o N ξ Lm Li L0) :
    RelSkeinModule.mk o N ξ R A Lp + RelSkeinModule.mk o N ξ R A Lm =
      ((A : R) + ((A⁻¹ : Rˣ) : R)) •
        (RelSkeinModule.mk o N ξ R A L0 + RelSkeinModule.mk o N ξ R A Li) := by
  rw [RelSkeinModule.mk_skeinTriple o N ξ R A hp, RelSkeinModule.mk_skeinTriple o N ξ R A hm]
  simp only [add_smul, smul_add]
  abel

/-- In the Kauffman bracket skein module the coefficient `x` of the relation
`L₊ + L₋ = x (L₀ + L∞)` is not a parameter: when `A + A⁻¹ = 1`, a relation
`[L₁] + [L₂] = x ([L₃] + [L₄])` between classes of relative framed links forces `2 x = 2`. -/
theorem RelSkeinModule.two_mul_eq_two_of_mk_add_mk_eq (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    {x : R} {L₁ L₂ L₃ L₄ : Set W} (h₁ : IsRelLink I N ξ L₁) (h₂ : IsRelLink I N ξ L₂)
    (h₃ : IsRelLink I N ξ L₃) (h₄ : IsRelLink I N ξ L₄)
    (h : RelSkeinModule.mk o N ξ R A L₁ + RelSkeinModule.mk o N ξ R A L₂ =
      x • (RelSkeinModule.mk o N ξ R A L₃ + RelSkeinModule.mk o N ξ R A L₄)) :
    2 * x = 2 := by
  obtain ⟨ε, hε⟩ := RelSkeinModule.exists_augmentation o N ξ R A hA
  have h' := congrArg ε h
  rw [map_add, map_smul, map_add, hε _ h₁, hε _ h₂, hε _ h₃, hε _ h₄, smul_eq_mul] at h'
  linear_combination -h'

end Kauffman

section OppositeCrossing

open ColumnBand

/-- The two bands of the crossing with the other strand on top, cut off by the column
`|x| ≤ 4`, `|y| ≤ 4` of `ℝ³`, parametrise a relative framed link with the four intervals on the
faces as framed points. -/
theorem isRelBandSystem_oppositeCrossing_column :
    IsRelBandSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      (fun i : Fin 0 => i.elim0) ![oppositeUnderBand, oppositeOverBand] :=
  (isRelLinkParam_pair 2 0 3 1 contDiff_oppositeUnderBand contDiff_oppositeOverBand
    (fun _ hp => injective_mfderivWithin_oppositeUnderBand hp)
    (fun _ hp => injective_mfderivWithin_oppositeOverBand hp)
    oppositeUnderBand_injective.injOn oppositeOverBand_injective.injOn
    (fun _ hp _ _ => oppositeUnderBand_ne_oppositeOverBand hp.2)
    (fun _ hp => oppositeUnderBand_mem_column hp) (fun _ hp => oppositeOverBand_mem_column hp)
    (fun t _ => oppositeUnderBand_ends t) (fun t _ => oppositeOverBand_ends t)
    (by decide)).isRelBandSystem (isTransverseToBoundary_pair contDiff_oppositeUnderBand
      contDiff_oppositeOverBand leavesFaces_oppositeUnderBand leavesFaces_oppositeOverBand)

/-- In the column with its four framed points, the crossing with the other strand on top, the
`∞`-smoothing and the `0`-smoothing, in this order, form a skein triple of relative framed
links. -/
theorem isRelSkeinTriple_column_opposite :
    IsRelSkeinTriple (Manifold.Orientation.euclidean 3) column facePoints
      (oppositeCrossingTangle ∩ column) (inftySmoothing ∩ column) (zeroSmoothing ∩ column) := by
  have hsub : standardBall ⊆ column := standardBall_subset_interior_column.trans interior_subset
  refine isRelSkeinTriple_of_oppositeCrossing (φ := id) isOrientedBall_id ?_
    isRelLink_zeroSmoothing isRelLink_inftySmoothing isRelBandSystem_oppositeCrossing_column ?_
    (Or.inr ⟨1, 1 / 2, 1 / 8, -1, by norm_num, by norm_num,
      fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩)
    (Or.inr ⟨0, 1 / 2, 1 / 8, 1, by norm_num, abs_one,
      fun t ht s _ => ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rw [image_id]
    exact standardBall_subset_interior_column
  · rw [bandSet_union_arcSet_pair, image_oppositeUnderBand_union_image_oppositeOverBand]
  · show oppositeOverBand (1 / 2 + 1 / 8 * t, -1 * s) = oppositeOverStrip (t, s)
    rw [oppositeOverBand]
    congr 2
    · ring
    · ring
  · show oppositeUnderBand (1 / 2 + 1 / 8 * t, 1 * s) = oppositeUnderStrip (t, s)
    rw [oppositeUnderBand]
    congr 2
    · ring
    · ring
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, image_id, inter_assoc, inter_eq_self_of_subset_right hsub]
  · rw [image_id, oppositeCrossingTangle_inter_column_diff, zeroSmoothing_inter_column_diff]
  · rw [image_id, oppositeCrossingTangle_inter_column_diff, inftySmoothing_inter_column_diff]

/-- **The Kauffman relation for the two crossings of two arcs.**  In the relative Kauffman
bracket skein module of the column with its four framed points, the classes of the standard
crossing and of the crossing with the other strand on top add up to `A + A⁻¹` times the sum of
the classes of the two smoothings. -/
theorem RelSkeinModule.mk_crossing_add_mk_oppositeCrossing_column (R : Type*) [CommRing R]
    (A : Rˣ) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R A
        (crossingTangle ∩ column) +
      RelSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R A
        (oppositeCrossingTangle ∩ column) =
      ((A : R) + ((A⁻¹ : Rˣ) : R)) •
        (RelSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R A
            (zeroSmoothing ∩ column) +
          RelSkeinModule.mk (Manifold.Orientation.euclidean 3) column facePoints R A
            (inftySmoothing ∩ column)) :=
  RelSkeinModule.mk_add_mk_of_isRelSkeinTriple _ _ _ R A isRelSkeinTriple_column
    isRelSkeinTriple_column_opposite

end OppositeCrossing

section SkeinTriple

/-! ### Elementary properties of skein triples of relative framed links -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {Lp L0 Li : Set W}

/-- Skein triples exist only in dimension three. -/
theorem IsRelSkeinTriple.finrank_eq (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨-, -, φ, hφ, -⟩ := h
  obtain ⟨A, -⟩ := hφ.2.1 0
  exact A.finrank_eq.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))

/-- The three links of a skein triple differ only inside a compact subset of the interior of the
region which stays away from the boundary, so in particular not at the framed points. -/
theorem IsRelSkeinTriple.exists_compact_diff_eq (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    ∃ B : Set W, IsCompact B ∧ B ⊆ interior N ∧ Disjoint B (regionBoundary I N) ∧
      Lp \ B = L0 \ B ∧ Lp \ B = Li \ B := by
  obtain ⟨-, -, φ, hφ, hsub, -, -, -, -, h0, hi⟩ := h
  exact ⟨φ '' standardBall, isCompact_standardBall.image hφ.1.continuous, hsub,
    Set.disjoint_left.2 fun x hx =>
      notMem_regionBoundary (hsub hx) <| by
        obtain ⟨y, -, rfl⟩ := hx
        exact isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint,
      h0, hi⟩

/-- The crossing and its two smoothings are three different links: the point on top of the
crossing lies on neither smoothing, and the two smoothings differ in the plane of the picture. -/
theorem IsRelSkeinTriple.ne_ne_ne (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    Lp ≠ L0 ∧ Lp ≠ Li ∧ L0 ≠ Li := by
  obtain ⟨-, -, φ, hφ, -, -, hp, h0, hi, -, -⟩ := h
  have hh : hill 0 = 1 := by simp [hill, Real.smoothTransition.one_of_one_le]
  have htop : overStrip (0, 0) ∈ crossingTangle ∩ standardBall :=
    ⟨Or.inl ⟨by simp [overStrip], by simp [overStrip]⟩,
      overStrip_mem_standardBall ⟨by norm_num, by norm_num⟩⟩
  have htop' : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → q ≠ overStrip (0, 0) := by
    intro q hq e
    rw [e] at hq
    simp [overStrip, hh] at hq
  set r : EuclideanSpace ℝ (Fin 3) := !₂[-(1 / 2), 1 / 2, 0] with hr
  have hr0 : r ∈ zeroSmoothing ∩ standardBall := by
    refine ⟨⟨by simp [hr], ?_⟩, fun j => by fin_cases j <;> norm_num [hr]⟩
    have e : smoothAbs 0 = 1 := by simp [smoothAbs, Real.smoothTransition.one_of_one_le]
    norm_num [hr, e]
  have hri : ∀ q ∈ inftySmoothing, q ≠ r := by
    rintro q ⟨-, hq⟩ rfl
    have h1 := one_le_smoothAbs ((1 : ℝ) / 2 - -(1 / 2))
    have h2 := abs_le.1 hq
    simp [hr] at h2
    norm_num at h1 h2
    linarith [h2.1]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, h0] at hp
    obtain ⟨q, hq, hqe⟩ := hp.symm.subset (mem_image_of_mem φ htop)
    exact htop' q hq.1.1 (hφ.2.2 hq.2 htop.2 hqe)
  · rw [e, hi] at hp
    obtain ⟨q, hq, hqe⟩ := hp.symm.subset (mem_image_of_mem φ htop)
    exact htop' q hq.1.1 (hφ.2.2 hq.2 htop.2 hqe)
  · rw [e, hi] at h0
    obtain ⟨q, hq, hqe⟩ := h0.symm.subset (mem_image_of_mem φ hr0)
    exact hri q hq.1 (hφ.2.2 hq.2 hr0.2 hqe)

/-- The upper band of the standard crossing is, through the identity, a lengthwise piece of the
rectangle of the column along the first axis: its direction runs along the rectangle. -/
theorem isArcCrossStrip_overBand_column :
    IsArcCrossStrip ![ColumnBand.overBand, ColumnBand.underBand] id overStrip :=
  ⟨0, 1 / 2, 1 / 8, 1, by norm_num, abs_one, fun t ht s _ => ⟨by linarith [ht.1],
    by linarith [ht.2], by
      show ColumnBand.overBand (1 / 2 + 1 / 8 * t, 1 * s) = overStrip (t, s)
      rw [ColumnBand.overBand]
      congr 2
      · ring
      · ring⟩⟩

/-- Which smoothing is `L₀`: turning the upper strand of the crossing anticlockwise sweeps out the
two corners that contain the diagonal `y = x`, and `L₀` joins them.  In the plane of the picture
this diagonal misses `L₀` and meets `L∞`. -/
theorem IsRelSkeinTriple.exists_diagonal (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, φ !₂[t, t, 0] ∉ L0) ∧ φ !₂[1 / 2, 1 / 2, 0] ∈ Li := by
  obtain ⟨-, -, φ, hφ, -, -, -, h0, hi, -, -⟩ := h
  refine ⟨φ, hφ, fun t ht hmem => ?_, ?_⟩
  · have hb : (!₂[t, t, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun j => by
      fin_cases j <;> simp [abs_le, ht.1, ht.2]
    obtain ⟨q, hq, hqe⟩ := h0.subset ⟨hmem, mem_image_of_mem φ hb⟩
    obtain rfl := hφ.2.2 hq.2 hb hqe
    have h1 := one_le_smoothAbs (t + t)
    have h2 := hq.1.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero, zero_sub, abs_neg]
      at h2
    linarith [le_abs_self (smoothAbs (t + t))]
  · refine (hi.symm.subset ⟨!₂[1 / 2, 1 / 2, 0], ⟨⟨by simp, ?_⟩, fun j => ?_⟩, rfl⟩).1
    · have e : smoothAbs 0 = 1 := by simp [smoothAbs, Real.smoothTransition.one_of_one_le]
      norm_num [e]
    · fin_cases j <;> norm_num

/-- A link with a smoothing repeated is not a skein triple: in the column with four framed
points, the crossing with its `0`-smoothing taken for both smoothings is none. -/
theorem not_isRelSkeinTriple_column_repeated :
    ¬ IsRelSkeinTriple (Manifold.Orientation.euclidean 3) ColumnBand.column ColumnBand.facePoints
      (crossingTangle ∩ ColumnBand.column) (zeroSmoothing ∩ ColumnBand.column)
      (zeroSmoothing ∩ ColumnBand.column) :=
  fun h => h.ne_ne_ne.2.2 rfl

/-- Reversing the orientation of the manifold exchanges the two smoothings of a skein triple of
relative framed links, as an orientation reversing embedding exchanges `A` and `A⁻¹`. -/
theorem IsRelSkeinTriple.of_neg (h : IsRelSkeinTriple (-o) N ξ Lp L0 Li) :
    IsRelSkeinTriple o N ξ Lp Li L0 := by
  obtain ⟨hL0, hLi, φ, hφ, hsub, ⟨n, m, b, a, hb, hL, hov, hun⟩, hp, h0, hi, hd0, hdi⟩ := h
  have hball := image_comp_crossingMirror_standardBall φ
  refine ⟨hLi, hL0, φ ∘ crossingMirror, hφ.comp_crossingMirror, by rwa [hball],
    ⟨n, m, b, a, hb, hL, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hov.imp
      (fun h => h.of_eq_reverse fun t s => by rw [Function.comp_apply, crossingMirror_overStrip])
      (fun h => h.congr_reverse fun t s => by rw [Function.comp_apply, crossingMirror_overStrip])
  · exact hun.imp
      (fun h => h.of_eq_flip fun t s => by rw [Function.comp_apply, crossingMirror_underStrip])
      (fun h => h.congr_flip fun t s => by rw [Function.comp_apply, crossingMirror_underStrip])
  · rw [hball, image_comp_crossingMirror, image_crossingMirror_crossingTangle]
    exact hp
  · rw [hball, image_comp_crossingMirror, image_crossingMirror_zeroSmoothing]
    exact hi
  · rw [hball, image_comp_crossingMirror, image_crossingMirror_inftySmoothing]
    exact h0
  · rw [hball]
    exact hdi
  · rw [hball]
    exact hd0

/-- With the orientation reversed, the triple of the column is a skein triple with its two
smoothings in the other order: which smoothing is `L₀` is decided by the orientation. -/
theorem isRelSkeinTriple_column_neg :
    IsRelSkeinTriple (-Manifold.Orientation.euclidean 3) ColumnBand.column ColumnBand.facePoints
      (crossingTangle ∩ ColumnBand.column) (inftySmoothing ∩ ColumnBand.column)
      (zeroSmoothing ∩ ColumnBand.column) := by
  refine IsRelSkeinTriple.of_neg (o := -Manifold.Orientation.euclidean 3) ?_
  rw [Manifold.Orientation.neg_neg]
  exact isRelSkeinTriple_column

end SkeinTriple

section SkeinTripleComponents

/-- The negative kink: with the other strand on top, the kink has the smoothings of the kink in
the other order, `L₀` being the trivial knot and `L∞` the pair of trivial knots. -/
theorem isRelSkeinTriple_kinkMirror (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelSkeinTriple (Manifold.Orientation.euclidean 3) univ ξ
      (Kink.kinkMirror : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkInfty : Set (EuclideanSpace ℝ (Fin 3)))
      (Kink.kinkZero : Set (EuclideanSpace ℝ (Fin 3))) :=
  (isRelSkeinTriple_fin_zero_iff _ _ _ _).2 Kink.isSkeinTriple_kinkMirror

/-- In the relative module of `ℝ³` without framed points the positive and the negative kink are
told apart: over the rationals at `A = 2` their classes differ, as `A³` and `A⁻³` do. -/
theorem RelSkeinModule.mk_kink_ne_mk_kinkMirror (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    RelSkeinModule.mk (Manifold.Orientation.euclidean 3) univ ξ ℚ
        (Units.mk0 2 two_ne_zero) (Kink.kink : Set (EuclideanSpace ℝ (Fin 3))) ≠
      RelSkeinModule.mk (Manifold.Orientation.euclidean 3) univ ξ ℚ
        (Units.mk0 2 two_ne_zero) (Kink.kinkMirror : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro h
  obtain ⟨e, he⟩ := RelSkeinModule.exists_linearEquiv_skeinModule
    (Manifold.Orientation.euclidean 3) ξ ℚ (Units.mk0 2 two_ne_zero)
  have h' := congrArg (SkeinModule.bracket (Units.mk0 (2 : ℚ) two_ne_zero)) (congrArg e h)
  rw [he, he, SkeinModule.bracket_mk, SkeinModule.bracket_mk, Kink.bracket_kink,
    Kink.bracket_kinkMirror] at h'
  norm_num at h'

/-- In `ℝ³` without framed points the components and the total self-linking numbers modulo `4`
of a skein triple follow the three patterns of the resolutions of a crossing. -/
theorem IsRelSkeinTriple.selfLinking_cases_euclidean {ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)}
    {Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsRelSkeinTriple (Manifold.Orientation.euclidean 3) univ ξ
      (Lp : Set (EuclideanSpace ℝ (Fin 3))) (L0 : Set (EuclideanSpace ℝ (Fin 3)))
      (Li : Set (EuclideanSpace ℝ (Fin 3)))) :
    (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - 1 ∧ Li.selfLinking = Lp.selfLinking + 1) ∨
      (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - 1 ∧ Li.selfLinking = Lp.selfLinking - 1) ∨
      (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
        L0.selfLinking = Lp.selfLinking + 1 ∧ Li.selfLinking = Lp.selfLinking + 1) :=
  ((isRelSkeinTriple_fin_zero_iff _ _ _ _).1 h).selfLinking_cases_euclidean

open FurtherTheory.SkeinFinger in
/-- A finger is no crossing strand: two rings of `ℝ³`, one of which sends a finger from its side
over the other, and the two knots which agree with them outside a cube and show the smoothings of
the crossing in it satisfy every clause of a skein triple except that the upper strip is no
lengthwise piece of a band, and they are no skein triple. -/
theorem not_isRelSkeinTriple_finger (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    (IsOrientedBall (Manifold.Orientation.euclidean 3) polar ∧
      (∃ b : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
        IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
          (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b ∧
          IsCrossStrip b polar underStrip) ∧
      (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ polar '' standardBall =
        polar '' (crossingTangle ∩ standardBall) ∧
      (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ polar '' standardBall =
        polar '' (zeroSmoothing ∩ standardBall) ∧
      (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ polar '' standardBall =
        polar '' (inftySmoothing ∩ standardBall) ∧
      (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall =
        (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall ∧
      (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall =
        (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) \ polar '' standardBall) ∧
    ¬ IsRelSkeinTriple (Manifold.Orientation.euclidean 3) univ ξ
      (crossingLink : Set (EuclideanSpace ℝ (Fin 3))) (zeroLink : Set (EuclideanSpace ℝ (Fin 3)))
      (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) :=
  ⟨⟨isOrientedBall_polar, exists_bands_crossStrip_under, crossingLink_inter, zeroLink_inter,
    inftyLink_inter, crossingLink_diff_eq_zeroLink, crossingLink_diff_eq_inftyLink⟩,
    fun h => selfLinking_cases_false h.selfLinking_cases_euclidean⟩

end SkeinTripleComponents

section ReversedColumn

open ColumnBand FurtherTheory

/-- With the two intervals at the ends of the lower band reversed, the links of the column are the
same. -/
theorem isRelLink_reversedColumn_iff {L : Set (EuclideanSpace ℝ (Fin 3))} :
    IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ReversedColumn.points L ↔
      IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints L := by
  rw [← isRelLink_redirect_iff (ξ := facePoints) (δ := ![1, -1, 1, -1])
    (by simp [Fin.forall_fin_succ])]
  refine iff_of_eq (congrArg (IsRelLink _ column · L) (funext fun i => funext fun t => ?_))
  fin_cases i <;> simp [ReversedColumn.points, facePoints]

/-- In the column with the two intervals at the ends of the lower band reversed, the standard
crossing still respects the directions of the framed points. -/
theorem isDirectedRelLink_crossing_reversed :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ReversedColumn.points
      (crossingTangle ∩ column) := by
  refine ⟨isRelLink_reversedColumn_iff.2 isRelLink_crossing, 0, 2, fun i => i.elim0,
    ![ColumnBand.overBand, ReversedColumn.underBand],
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, ?_, ?_, ?_, fun i => i.elim0, ?_, ?_, fun i => ?_⟩, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨ColumnBand.contDiff_overBand.contMDiff.contMDiffOn,
      ReversedColumn.contDiff_underBand.contMDiff.contMDiffOn⟩
  · rw [Fin.forall_fin_two]
    exact ⟨fun _ hp => ColumnBand.injective_mfderivWithin_overBand hp,
      fun _ hp => ReversedColumn.injective_mfderivWithin_underBand hp⟩
  · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    exact ⟨⟨fun p _ q _ h => ⟨rfl, overBand_injective h⟩,
      fun p hp q _ h => absurd h (ReversedColumn.overBand_ne_underBand hp)⟩,
      fun p _ q hq h => absurd h.symm (ReversedColumn.overBand_ne_underBand hq),
      fun p hp q hq h => ⟨rfl, ReversedColumn.injOn_underBand hp hq h⟩⟩
  · have key : ∀ x, x ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ↔
        x ∈ frontier column := fun x => by
      simp [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty]
    rw [Fin.forall_fin_two]
    exact ⟨fun p hp => ⟨(overBand_mem_column hp).1,
      (key _).trans (ReversedColumn.mem_frontier_overBand_iff hp)⟩,
      fun p hp => ⟨(ReversedColumn.underBand_mem_column hp).1,
        (key _).trans (ReversedColumn.mem_frontier_underBand_iff hp)⟩⟩
  · rw [Fin.forall_fin_two]
    exact ⟨⟨2, 0, fun t _ => overBand_ends t⟩,
      ⟨3, 1, fun t _ => ReversedColumn.underBand_ends t⟩⟩
  · fin_cases i
    · exact ⟨0, Or.inr (overBand_ends 0).2⟩
    · exact ⟨1, Or.inr (ReversedColumn.underBand_ends 0).2⟩
    · refine ⟨0, Or.inl ?_⟩
      have h := (overBand_ends 0).1
      rw [neg_zero] at h
      exact h
    · refine ⟨1, Or.inl ?_⟩
      have h := (ReversedColumn.underBand_ends 0).1
      rw [neg_zero] at h
      exact h
  · rw [bandSet_union_arcSet_pair, ← image_overBand_union_image_underBand]
    exact congrArg _ ReversedColumn.image_underBand.symm

/-- The `0`-smoothing in the column, also a relative framed link, does not respect these directions:
each of its two flat turns would need a half twist. -/
theorem not_isDirectedRelLink_zeroSmoothing_reversed :
    ¬ IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ReversedColumn.points
      (zeroSmoothing ∩ column) := by
  rintro ⟨-, n, m, b, a, ⟨-, -, hsm, hd, hinj, -, -, hends, hall⟩, hL⟩
  have hm : |(-1 : ℝ)| = 1 := by norm_num
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hcl : ∀ α β : ℝ, |α| = 1 → |β| = 1 → IsClosed (columnArc α β) := fun α β hα hβ => by
    rw [← image_turnBand hα hβ]
    exact (hcomp.image (contDiff_turnBand _ _).continuous).isClosed
  obtain ⟨j, hj⟩ := hall 0
  have hsub : a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
      columnArc (-1) 1 ∪ columnArc 1 (-1) := by
    rw [← zeroSmoothing_inter_column, hL]
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact Or.inr ⟨j, s, t, hs.1, hs.2, abs_le.2 ht, rfl⟩
  have m0 : ReversedColumn.points 0 0 ∈ columnArc 1 (-1) := by
    rw [← image_turnBand abs_one hm]
    refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, hz⟩, ?_⟩
    rw [(turnBand_ends abs_one hm (by norm_num : |(0 : ℝ)| ≤ 1)).1, neg_zero]
    rfl
  have hd' := disjoint_columnArc (-1) 1
  rw [neg_neg] at hd'
  have harc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∈ columnArc 1 (-1) := by
    intro p hp
    rcases hsub ⟨p, hp, rfl⟩ with h | h
    · exfalso
      obtain ⟨x, -, hx1, hx2⟩ := (isPreconnected_closed_iff.1
        (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image _
          (hsm j).continuousOn)) _ _ (hcl (-1) 1 hm abs_one) (hcl 1 (-1) abs_one hm) hsub
        ⟨_, ⟨p, hp, rfl⟩, h⟩ (by
          rcases hj with h' | h'
          · exact ⟨_, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, hz⟩, h'⟩, m0⟩
          · exact ⟨_, ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, hz⟩, h'⟩, m0⟩)
      exact Set.disjoint_left.1 hd' hx1 hx2
    · exact h
  have hcentre : ∀ i, ReversedColumn.points i 0 ∈ columnArc 1 (-1) → i = 0 ∨ i = 3 := by
    intro i hi
    obtain ⟨-, -, h⟩ := hi
    have e4 : smoothAbs 4 = 4 := by
      rw [smoothAbs_eq_abs_of_le (by norm_num)]
      norm_num
    fin_cases i
    · exact Or.inl rfl
    · simp [ReversedColumn.points, smoothAbs_neg, e4] at h
      norm_num at h
    · simp [ReversedColumn.points, e4] at h
      norm_num at h
    · exact Or.inr rfl
  obtain ⟨i, i', he⟩ := hends j
  have p0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, hz⟩
  have p1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, hz⟩
  have e0 : a j (0, 0) = ReversedColumn.points i 0 := by
    have h := (he 0 hz).1
    rwa [neg_zero] at h
  have e1 : a j (1, 0) = ReversedColumn.points i' 0 := (he 0 hz).2
  have hne : i ≠ i' := fun e => by
    subst e
    have := (hinj j j _ p0 _ p1 (e0.trans e1.symm)).2
    simp at this
  refine ReversedColumn.no_flat_turn (hsm j) (hd j) harc ?_
  rcases hcentre i (e0 ▸ harc _ p0) with rfl | rfl <;>
    rcases hcentre i' (e1 ▸ harc _ p1) with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl he
  · exact Or.inr he
  · exact absurd rfl hne

end ReversedColumn

section FramingTwist

/-- **The framing relation** `[L⁽¹⁾] = -A³ [L]`: if a relative framed link `L'` in a manifold is
obtained from `L` by twisting the framing of a component, closed or with end points, by a full twist
in the positive direction, then its class is `-A³` times the class of `L`. -/
theorem RelSkeinModule.mk_of_isRelFramingTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W]
    {o : Manifold.Orientation I W} {k : ℕ} {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    {L L' : Set W} (h : IsRelFramingTwist o univ ξ L L') (R : Type*) [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk o univ ξ R A L' = -((A : R) ^ 3 • RelSkeinModule.mk o univ ξ R A L) :=
  FurtherNotions.TransverseEnds.mk_eq_neg_pow_three_smul_univ hξ h R A

end FramingTwist

section HalfSpaceTriple

open HalfPlaneBand

attribute [local instance] t2Space_euclideanHalfSpace

/-- A chart of the part `x > 2` of the half-plane by the plane. -/
noncomputable def farChart (q : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  pt (2 + Real.exp (q 0)) (q 1)

theorem contMDiff_farChart : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ farChart := by
  have h := contMDiffOn_pt (E' := EuclideanSpace ℝ (Fin 2)) (n := ∞) (T := univ)
    (x := fun q => 2 + Real.exp (q 0)) (y := fun q => q 1)
    (by fun_prop) (by fun_prop) (fun q _ => (add_pos two_pos (Real.exp_pos _)).le)
  exact contMDiffOn_univ.1 h

theorem preserves_farChart :
    (Manifold.Orientation.euclidean 2).Preserves halfPlaneOrientation farChart := by
  intro x
  have hx : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) => 2 + Real.exp (q 0))
      (Real.exp (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) univ x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.exp).const_add 2).hasFDerivWithinAt
  have hy : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) univ x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.hasFDerivWithinAt
  have h := hasMFDerivWithinAt_pt (mem_univ x) hx hy
    (fun q _ => (add_pos two_pos (Real.exp_pos _)).le)
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (hasMFDerivWithinAt_univ.1 h).mfderiv (by rw [det_planeMap_exp]; exact Real.exp_pos _)

theorem injective_farChart : Function.Injective farChart := by
  intro q q' h
  rw [farChart, farChart, pt_eq_iff, max_eq_left (add_pos two_pos (Real.exp_pos _)).le,
    max_eq_left (add_pos two_pos (Real.exp_pos _)).le] at h
  ext k
  fin_cases k
  · exact Real.exp_injective (add_left_cancel h.1)
  · exact h.2

/-- A coordinate ball of the thickened half-plane far from the half annulus: it lies over
`x > 2`. -/
noncomputable def farBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (farChart !₂[p 0, p 1], p 2)

theorem isOrientedBall_farBall :
    IsOrientedBall (thickenedOrientation halfPlaneOrientation) farBall :=
  isOrientedBall_surfaceChart contMDiff_farChart preserves_farChart injective_farChart.injOn

theorem injective_farBall : Function.Injective farBall := by
  intro p q h
  have h1 : (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[q 0, q 1] :=
    injective_farChart (congrArg Prod.fst h)
  have h2 : p 2 = q 2 := congrArg Prod.snd h
  ext k
  fin_cases k
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  · exact h2

/-- A skein triple in the setting of the source: in the thickened closed half-plane, a manifold
with boundary taken whole, the kink and its two smoothings, each beside the half annulus that
joins two framed points of the boundary plane. -/
theorem isRelSkeinTriple_halfSpace :
    IsRelSkeinTriple (thickenedOrientation halfPlaneOrientation) univ (halfSpacePoints 1)
      (farBall '' (Kink.kink : Set (EuclideanSpace ℝ (Fin 3))) ∪ halfAnnulusBand '' bandRect)
      (farBall '' (Kink.kinkZero : Set (EuclideanSpace ℝ (Fin 3))) ∪ halfAnnulusBand '' bandRect)
      (farBall '' (Kink.kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) ∪
        halfAnnulusBand '' bandRect) := by
  have hball := isOrientedBall_farBall
  have hrest := isRelLinkParam_halfAnnulusBand.2
  have hdisj : Disjoint (range farBall) (halfAnnulusBand '' bandRect) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq, he⟩
    have h := congrArg (fun z : EuclideanHalfSpace 2 × ℝ => z.1.val 0) he
    rw [show (farBall p).1 = pt (2 + Real.exp (p 0)) (p 1) by simp [farBall, farChart],
      halfAnnulusBand, arcBand_fst, pt_val_zero, pt_val_zero] at h
    have h9 : max (arcX 1 q) 0 ≤ 9 / 8 := by
      refine max_le ?_ (by norm_num)
      have hs := Real.sin_le_one (Real.pi * q.1)
      have h1 := rho_le (bandRect_snd hq).2
      have h0 := rho_pos (bandRect_snd hq).1
      have : 1 * Real.sin (Real.pi * q.1) * rho q.2 ≤ rho q.2 := by nlinarith
      exact this.trans h1
    linarith [Real.exp_pos (p 0), le_max_left (2 + Real.exp (p 0)) (0 : ℝ)]
  -- near the framed points the links agree with the half annulus
  have key : ∀ (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      {n m : ℕ} {b : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
      {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ},
      IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1) b a →
      farBall '' (K : Set (EuclideanSpace ℝ (Fin 3))) ∪ halfAnnulusBand '' bandRect =
        bandSet b ∪ arcSet a →
      IsRelBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1) b a := by
    intro K n m b a h hL
    have hK := (K.isCompact_coe.image hball.1.continuous).isClosed
    refine h.isRelBandSystem (isRelLinkParam_halfAnnulusBand.1.isTransverseToBoundary_of_sdiff_eq
      (U := farBall '' (K : Set (EuclideanSpace ℝ (Fin 3)))) (fun i t ht hmem => ?_) h
      isTransverseToBoundary_halfAnnulusBand ?_)
    · rw [hK.closure_eq] at hmem
      have h := ((isRelLink_halfAnnulus abs_one).inter_regionBoundary
        (isFramedPoints_halfSpacePoints abs_one)).symm.subset
          (mem_iUnion_of_mem i (mem_image_of_mem _ ht))
      exact Set.disjoint_left.1 hdisj (image_subset_range _ _ hmem) h.1
    · rw [← hL, ← hrest, union_sdiff_left]
  rw [hrest]
  obtain ⟨⟨n₀, m₀, b₀, a₀, h0, e0⟩, ⟨n₁, m₁, b₁, a₁, h1, e1⟩, φ, hφ, hφN, ⟨n, m, b, a, h, e, hs⟩,
    h'⟩ := isRelLinkParam_halfAnnulusBand.1.isRelSkeinTriple_image_union hball.1 injective_farBall
      hball.2.1 (by simp) (hrest ▸ hdisj) Kink.isSkeinTriple_kink
  exact ⟨⟨n₀, m₀, b₀, a₀, key _ h0 (hrest ▸ e0), e0⟩, ⟨n₁, m₁, b₁, a₁, key _ h1 (hrest ▸ e1), e1⟩,
    φ, hφ, hφN, ⟨n, m, b, a, key _ h (hrest ▸ e), e, hs⟩, h'⟩

end HalfSpaceTriple

end Skein

namespace Supplements

open Set Skein
open scoped Manifold ContDiff

/-- Closed bands are annuli.  Turn a segment half around while its centre runs once around the
circle of radius `2` in the plane `z = 0` of space: the Möbius band that it sweeps out is no relative
framed link. -/
theorem not_isRelLink_moebiusBand (ξ : Fin 0 → ℝ → ℝ × ℝ × ℝ) :
    ¬ IsRelLink 𝓘(ℝ, ℝ × ℝ × ℝ) univ ξ {x | ∃ s t : ℝ, |t| ≤ 1 ∧
      x = ((2 + t * Real.cos (Real.pi * s)) * Real.cos (2 * Real.pi * s),
        (2 + t * Real.cos (Real.pi * s)) * Real.sin (2 * Real.pi * s),
        t * Real.sin (Real.pi * s))} := by
  intro h
  obtain ⟨L, hL⟩ := isRelLink_fin_zero_iff.1 h
  refine L.coe_ne_image_of_halfTwist (contMDiff_iff_contDiff.2 contDiff_halfTwistedBand)
    halfTwistedBand_add_one
    (fun s t ht => by
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_halfTwistedBand s ht)
    (fun s t s' t' => exists_int_of_halfTwistedBand_eq) (hL.trans ?_)
  ext x
  simp [halfTwistedBand, abs_le, eq_comm]

/-- So the three links of a skein triple have annuli for closed bands, and a Möbius band is none of
them. -/
theorem ne_moebiusBand_of_isRelSkeinTriple
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} {ξ : Fin 0 → ℝ → ℝ × ℝ × ℝ}
    {Lp L0 Li : Set (ℝ × ℝ × ℝ)} (h : IsRelSkeinTriple o univ ξ Lp L0 Li) :
    ∀ L ∈ ({Lp, L0, Li} : Set (Set (ℝ × ℝ × ℝ))), L ≠ {x | ∃ s t : ℝ, |t| ≤ 1 ∧
      x = ((2 + t * Real.cos (Real.pi * s)) * Real.cos (2 * Real.pi * s),
        (2 + t * Real.cos (Real.pi * s)) * Real.sin (2 * Real.pi * s),
        t * Real.sin (Real.pi * s))} := by
  rintro L (rfl | rfl | rfl) rfl
  exacts [not_isRelLink_moebiusBand ξ h.isRelLink, not_isRelLink_moebiusBand ξ h.1,
    not_isRelLink_moebiusBand ξ h.2.1]

end Supplements
